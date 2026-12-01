import ReverseYoung.Foundations.Extended

open scoped BigOperators ENNReal
namespace ReverseYoung

noncomputable def sqSum {ι : Type*} (f : ι → ℝ) := ∑' i, (f i)^2
noncomputable def sqNorm {ι : Type*} (f : ι → ℝ) := Real.sqrt (sqSum f)
def SqSummable {ι : Type*} (f : ι → ℝ) := Summable (fun i => (f i)^2)

theorem sqSum_nonneg {ι : Type*} (f : ι → ℝ) : 0 ≤ sqSum f := by
  exact tsum_nonneg (fun i => sq_nonneg (f i))

theorem sqNorm_sq {ι : Type*} (f : ι → ℝ) : (sqNorm f)^2 = sqSum f :=
  Real.sq_sqrt (sqSum_nonneg f)

theorem sqNorm_nonneg {ι : Type*} (f : ι → ℝ) : 0 ≤ sqNorm f := Real.sqrt_nonneg _

theorem quasiNorm_two_eq_sqNorm {ι : Type*} (f : ι → ℝ) : quasiNorm 2 f = sqNorm f := by
  unfold quasiNorm energy sqNorm sqSum
  simp only [Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow]
  norm_num

theorem abs_summable_of_memOne {ι : Type*} {f : ι → ℝ} (h : MemSeq 1 f) : Summable (fun i => |f i|) := by
  simpa only [Real.rpow_one] using h.2

theorem mass_eq_tsum_abs {ι : Type*} (f : ι → ℝ) : quasiNorm 1 f = ∑' i, |f i| := by
  simp [quasiNorm,energy,Real.rpow_one]

theorem abs_le_mass {ι : Type*} {f : ι → ℝ} (h : MemSeq 1 f) (i : ι) : |f i| ≤ quasiNorm 1 f := by
  rw [mass_eq_tsum_abs]
  exact (abs_summable_of_memOne h).le_tsum i (fun j _ => abs_nonneg _)

theorem square_summable_of_memOne {ι : Type*} {f : ι → ℝ} (h : MemSeq 1 f) : SqSummable f := by
  have hs := (abs_summable_of_memOne h).mul_left (quasiNorm 1 f)
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg (f i)) _ hs
  intro i
  have hh := mul_le_mul_of_nonneg_right (abs_le_mass h i) (abs_nonneg (f i))
  calc
    (f i)^2 = |f i| * |f i| := by rw [← pow_two, sq_abs]
    _ ≤ _ := hh

theorem sqSummable_add {ι : Type*} {f g : ι → ℝ} (hf : SqSummable f) (hg : SqSummable g) :
    SqSummable (fun i => f i+g i) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ ((hf.add hg).mul_left (2:ℝ))
  intro i
  nlinarith [sq_nonneg (f i-g i)]

theorem sqSummable_sub {ι : Type*} {f g : ι → ℝ} (hf : SqSummable f) (hg : SqSummable g) :
    SqSummable (fun i => f i-g i) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ ((hf.add hg).mul_left (2:ℝ))
  intro i
  nlinarith [sq_nonneg (f i+g i)]

theorem sqNorm_le_of_pointwise {ι : Type*} {f g : ι → ℝ} (hf : SqSummable f) (hg : SqSummable g)
    (h : ∀ i, (f i)^2 ≤ (g i)^2) : sqNorm f ≤ sqNorm g :=
  Real.sqrt_le_sqrt (hf.tsum_le_tsum h hg)

theorem sqNorm_zero_imp {ι : Type*} {f : ι → ℝ} (hf : SqSummable f) (h : sqNorm f = 0) : f = 0 := by
  funext i
  have hh := hf.le_tsum i (fun j _ => sq_nonneg (f j))
  change (f i)^2 ≤ sqSum f at hh
  rw [← sqNorm_sq f,h] at hh
  simp only [Pi.zero_apply]
  nlinarith

-- A direct proof of the l2 triangle inequality from a pointwise weighted
-- square estimate; no quasi-Banach norm structure is assumed.
theorem sqNorm_triangle {ι : Type*} {f g : ι → ℝ} (hf : SqSummable f) (hg : SqSummable g) :
    sqNorm (fun i => f i+g i) ≤ sqNorm f+sqNorm g := by
  by_cases h0 : sqNorm f = 0
  · rw [sqNorm_zero_imp hf h0]
    simp [sqNorm,sqSum]
  by_cases h1 : sqNorm g = 0
  · rw [sqNorm_zero_imp hg h1]
    simp [sqNorm,sqSum]
  let a := sqNorm f
  let b := sqNorm g
  have ha : 0 < a := lt_of_le_of_ne (sqNorm_nonneg f) (Ne.symm h0)
  have hb : 0 < b := lt_of_le_of_ne (sqNorm_nonneg g) (Ne.symm h1)
  have hp : ∀ i, (f i+g i)^2 ≤ (1+b/a)*(f i)^2+(1+a/b)*(g i)^2 := by
    intro i
    apply (mul_le_mul_iff_left₀ (mul_pos ha hb)).1
    calc
      _ ≤ (f i+g i)^2*(a*b)+(b*f i-a*g i)^2 := by linarith only [sq_nonneg (b*f i-a*g i)]
      _ = _ := by field_simp [ha.ne',hb.ne'] <;> ring
  have hs := (sqSummable_add hf hg).tsum_le_tsum hp ((hf.mul_left (1+b/a)).add (hg.mul_left (1+a/b)))
  rw [((hf.mul_left (1+b/a)).tsum_add (hg.mul_left (1+a/b))),tsum_mul_left,tsum_mul_left] at hs
  change sqSum (fun i => f i+g i) ≤ (1+b/a)*sqSum f+(1+a/b)*sqSum g at hs
  rw [← sqNorm_sq f,← sqNorm_sq g] at hs
  change sqSum (fun i => f i+g i) ≤ (1+b/a)*a^2+(1+a/b)*b^2 at hs
  have hEq : (1+b/a)*a^2+(1+a/b)*b^2 = (a+b)^2 := by field_simp [ha.ne',hb.ne'] <;> ring
  rw [hEq,← sqNorm_sq] at hs
  have hn := sqNorm_nonneg (fun i => f i+g i)
  change sqNorm (fun i => f i+g i) ≤ a+b
  nlinarith

theorem sqSum_reflect {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) (f : ι → ℝ) :
    sqSum (reflect σ f) = sqSum f := by
  let e : ι ≃ ι := ⟨σ,σ,hσ,hσ⟩
  exact e.tsum_eq (fun i => (f i)^2)

theorem sqSummable_reflect {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) {f : ι → ℝ} (hf : SqSummable f) :
    SqSummable (reflect σ f) := by
  exact hf.comp_injective hσ.injective

end ReverseYoung
