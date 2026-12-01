import ReverseYoung.Foundations.Squares
import ReverseYoung.Statements.Geometry

namespace ReverseYoung
open Statement

noncomputable def pairX {ι : Type*} (σ : ι → ι) (B : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if σ i=i then 0 else B i+B (σ i)
noncomputable def pairY {ι : Type*} (σ : ι → ι) (A : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if σ i=i then 0 else |A i-A (σ i)|
noncomputable def pairD {ι : Type*} (σ : ι → ι) (B : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if σ i=i then 0 else B i-B (σ i)
noncomputable def fixedPart {ι : Type*} (σ : ι → ι) (B : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if σ i=i then B i else 0

theorem pairX_summable {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) {B : ι → ℝ}
    (hB : SqSummable B) : SqSummable (pairX σ B) := by
  classical
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (sqSummable_add hB (sqSummable_reflect hσ hB))
  intro i
  by_cases hi : σ i=i <;> simp [pairX,hi,reflect] <;> exact sq_nonneg _

theorem pairY_summable {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) {A : ι → ℝ}
    (hA : SqSummable A) : SqSummable (pairY σ A) := by
  classical
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (sqSummable_sub hA (sqSummable_reflect hσ hA))
  intro i
  by_cases hi : σ i=i <;> simp [pairY,hi,reflect,sq_abs]

theorem pairD_summable {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) {B : ι → ℝ}
    (hB : SqSummable B) : SqSummable (pairD σ B) := by
  classical
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (sqSummable_sub hB (sqSummable_reflect hσ hB))
  intro i
  by_cases hi : σ i=i <;> simp [pairD,hi,reflect]

theorem fixed_summable {ι : Type*} {σ : ι → ι} {B : ι → ℝ} (hB : SqSummable B) : SqSummable (fixedPart σ B) := by
  classical
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ hB
  intro i
  by_cases hi : σ i=i <;> simp [fixedPart,hi] <;> exact sq_nonneg _

theorem fixed_sq_eq {ι : Type*} (σ : ι → ι) (B : ι → ℝ) : sqSum (fixedPart σ B) = fixedSq σ B := by
  classical
  unfold sqSum fixedSq
  congr 1
  funext i
  by_cases hi : σ i=i <;> simp [fixedPart,hi]

theorem imbalance_sq_eq {ι : Type*} (σ : ι → ι) (B : ι → ℝ) : sqSum (pairD σ B) / 2 = imbalanceSq σ B := by
  classical
  unfold sqSum imbalanceSq
  congr 2
  funext i
  by_cases hi : σ i=i <;> simp [pairD,hi]

theorem cancellation_sq_eq {ι : Type*} (σ : ι → ι) (A B : ι → ℝ) :
    sqSum (fun i => pairX σ B i-pairY σ A i)/2 = cancellationSq σ A B := by
  classical
  unfold sqSum cancellationSq
  congr 2
  funext i
  by_cases hi : σ i=i <;> simp [pairX,pairY,hi]

theorem pairX_energy_identity {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) {B : ι → ℝ}
    (hB : SqSummable B) : sqSum (pairX σ B) / 2 + 2*fixedSq σ B + imbalanceSq σ B = 2*sqSum B := by
  classical
  have hx := pairX_summable hσ hB
  have hd := pairD_summable hσ hB
  have hf := fixed_summable (σ := σ) hB
  have hp : ∀ i, (pairX σ B i)^2+(pairD σ B i)^2+4*(fixedPart σ B i)^2 = 2*((B i)^2+(reflect σ B i)^2) := by
    intro i
    by_cases hi : σ i=i <;> simp [pairX,pairD,fixedPart,reflect,hi] <;> ring
  have hh : (∑' i, ((pairX σ B i)^2+(pairD σ B i)^2+4*(fixedPart σ B i)^2)) = ∑' i, 2*((B i)^2+(reflect σ B i)^2) := by simp_rw [hp]
  rw [(hx.add hd).tsum_add (hf.mul_left (4:ℝ)), hx.tsum_add hd, tsum_mul_left, tsum_mul_left,
    hB.tsum_add (sqSummable_reflect hσ hB)] at hh
  change sqSum (pairX σ B)+sqSum (pairD σ B)+4*sqSum (fixedPart σ B) = 2*(sqSum B+sqSum (reflect σ B)) at hh
  rw [sqSum_reflect hσ, fixed_sq_eq] at hh
  have hi := imbalance_sq_eq σ B
  linarith

theorem pairY_energy_bound {ι : Type*} {σ : ι → ι} (hσ : Function.Involutive σ) {A : ι → ℝ}
    (hA : SqSummable A) (ha : Nonnegative A) : sqSum (pairY σ A)/2 ≤ sqSum A := by
  classical
  have hp : ∀ i, (pairY σ A i)^2 ≤ (A i)^2+(reflect σ A i)^2 := by
    intro i
    by_cases hi : σ i=i
    · simp only [pairY,if_pos hi,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · simp only [pairY,if_neg hi,sq_abs,reflect]
      nlinarith [mul_nonneg (ha i) (ha (σ i))]
  have hh := (pairY_summable hσ hA).tsum_le_tsum hp (hA.add (sqSummable_reflect hσ hA))
  rw [hA.tsum_add (sqSummable_reflect hσ hA)] at hh
  change sqSum (pairY σ A) ≤ sqSum A+sqSum (reflect σ A) at hh
  rw [sqSum_reflect hσ] at hh
  linarith

-- Full proposition 2.2, without a finite-support assumption.
theorem energy_compatibility_candidate : energyCompatibility := by
  intro ι _ σ hσ A B lam ha hb hA hB hlam hlam2 hnorm
  simp only [quasiNorm_two_eq_sqNorm] at hnorm ⊢
  let X := pairX σ B
  let Y := pairY σ A
  let E : ι → ℝ := fun i => X i-Y i
  let u := sqNorm X / Real.sqrt 2
  let v := sqNorm Y / Real.sqrt 2
  let w := sqNorm E / Real.sqrt 2
  let z := Real.sqrt (2*fixedSq σ B+imbalanceSq σ B)
  have hAs := square_summable_of_memOne hA
  have hBs := square_summable_of_memOne hB
  have hXs := pairX_summable hσ hBs
  have hYs := pairY_summable hσ hAs
  have hEs : SqSummable E := sqSummable_sub hXs hYs
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hscale (f : ι → ℝ) : (sqNorm f/Real.sqrt 2)^2 = sqSum f/2 := by rw [div_pow,sqNorm_sq,hs2sq]
  have hu : 0 ≤ u := div_nonneg (sqNorm_nonneg _) hs2.le
  have hv : 0 ≤ v := div_nonneg (sqNorm_nonneg _) hs2.le
  have hw : 0 ≤ w := div_nonneg (sqNorm_nonneg _) hs2.le
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hT := sqNorm_nonneg B
  have hf : 0 ≤ fixedSq σ B := by rw [← fixed_sq_eq]; exact sqSum_nonneg _
  have hd : 0 ≤ imbalanceSq σ B := by
    rw [← imbalance_sq_eq]
    exact div_nonneg (sqSum_nonneg _) (by norm_num)
  have hzsq : z^2=2*fixedSq σ B+imbalanceSq σ B := Real.sq_sqrt (by positivity)
  have husq : u^2+z^2=2*(sqNorm B)^2 := by
    dsimp [u]
    rw [hscale,hzsq,sqNorm_sq]
    simpa only [X, add_assoc] using pairX_energy_identity hσ hBs
  have hvle : v ≤ sqNorm A := by
    have hh := pairY_energy_bound hσ hAs ha
    change sqSum Y/2 ≤ sqSum A at hh
    rw [← hscale Y,← sqNorm_sq A] at hh
    have ha0 := sqNorm_nonneg A
    change v^2 ≤ (sqNorm A)^2 at hh
    nlinarith
  have hweq : w=Real.sqrt (cancellationSq σ A B) := by
    have hh : w^2=cancellationSq σ A B := by
      dsimp [w]
      rw [hscale]
      exact cancellation_sq_eq σ A B
    have hn : 0 ≤ cancellationSq σ A B := by rw [← hh]; positivity
    have hh2 := Real.sq_sqrt hn
    have hn2 := Real.sqrt_nonneg (cancellationSq σ A B)
    nlinarith
  have htri := sqNorm_triangle hYs hEs
  have heq : (fun i => Y i+E i)=X := by funext i; dsimp [E]; ring
  rw [heq] at htri
  have htri' : u ≤ v+w := by
    dsimp [u,v,w]
    rw [← add_div]
    exact div_le_div_of_nonneg_right htri hs2.le
  have hfirst : Real.sqrt 2*sqNorm B ≤ u+z := by
    have hsq : (Real.sqrt 2*sqNorm B)^2=2*(sqNorm B)^2 := by rw [mul_pow,hs2sq]
    have hn : 0 ≤ Real.sqrt 2*sqNorm B := mul_nonneg hs2.le hT
    nlinarith [mul_nonneg hu hz]
  rw [← hweq]
  change (Real.sqrt 2-lam)*sqNorm B ≤ z+w
  linarith
end ReverseYoung
