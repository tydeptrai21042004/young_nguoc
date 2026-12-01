import ReverseYoung.Geometry.SharpThreshold
import ReverseYoung.Statements.Convolution

open scoped ENNReal BigOperators
namespace ReverseYoung
open Statement

-- On the nonnegative cone, finite p-energy (p≤1) controls the l1 mass.
theorem memOne_of_small_exponent {ι : Type*} {p : ℝ} {f : ι → ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hf : MemSeq p f) : MemSeq 1 f ∧ quasiNorm 1 f ≤ quasiNorm p f := by
  let S := energy p f
  let M := quasiNorm p f
  have hn : 0 ≤ S := tsum_nonneg (fun i => Real.rpow_nonneg (abs_nonneg (f i)) p)
  have hM : 0 ≤ M := Real.rpow_nonneg hn _
  have hpow : rpowR M p = S := by
    dsimp [M,quasiNorm]
    change rpowR (rpowR S (1/p)) p=S
    rw [← Real.rpow_mul hn, show 1/p*p=1 by field_simp [hp.ne'],Real.rpow_one]
  have hpoint (i : ι) : |f i| ≤ M := by
    have hh := hf.2.le_tsum i (fun j _ => Real.rpow_nonneg (abs_nonneg _) p)
    change rpowR |f i| p ≤ S at hh
    rw [← hpow] at hh
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) hM hp).1 hh
  by_cases hz : M=0
  · have hf0 : f=0 := by
      funext i
      have hh := hpoint i
      rw [hz] at hh
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    subst f
    have hzero : quasiNorm 1 (0 : ι → ℝ) = 0 := by
      simp [quasiNorm, energy, Real.rpow_one]
    refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · simpa only [Pi.zero_apply, abs_zero, Real.rpow_one] using
        (summable_zero : Summable (0 : ι → ℝ))
    · rw [hzero]
      exact quasiNorm_nonneg p (0 : ι → ℝ)
  have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
  have hpoint' (i : ι) : |f i| ≤ rpowR M (1-p)*rpowR |f i| p := by
    by_cases hi : f i=0
    · simp [hi,Real.zero_rpow hp.ne']
    have hpos := abs_pos.mpr hi
    have hmono := Real.rpow_le_rpow (abs_nonneg (f i)) (hpoint i) (sub_nonneg.mpr hp1)
    have hh := mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (abs_nonneg (f i)) p)
    rw [← Real.rpow_add hpos,show 1-p+p=1 by ring,Real.rpow_one] at hh
    exact hh
  have hs : Summable (fun i => |f i|) := Summable.of_nonneg_of_le (fun i => abs_nonneg _) hpoint' (hf.2.mul_left _)
  refine ⟨⟨by norm_num,by simpa only [Real.rpow_one] using hs⟩,?_⟩
  rw [mass_eq_tsum_abs]
  have h := hs.tsum_le_tsum hpoint' (hf.2.mul_left (rpowR M (1-p)))
  rw [tsum_mul_left] at h
  change (∑' i,|f i|) ≤ rpowR M (1-p)*S at h
  rw [← hpow,← Real.rpow_add hMp,show 1-p+p=1 by ring,Real.rpow_one] at h
  exact h

theorem conv_nonnegative {G : Type*} [AddCommGroup G] {F H : G → ℝ}
    (hF : Nonnegative F) (hH : Nonnegative H) : Nonnegative (conv F H) := by
  intro n
  exact tsum_nonneg (fun m => mul_nonneg (hF m) (hH (n-m)))

theorem conv_summand_summable {G : Type*} [AddCommGroup G] {F H : G → ℝ}
    (hF : Nonnegative F) (hH : Nonnegative H) (hFm : MemSeq 1 F) (hHm : MemSeq 1 H) (n : G) :
    Summable (fun m => F m*H (n-m)) := by
  have hs : Summable F := by simpa only [abs_of_nonneg (hF _)] using abs_summable_of_memOne hFm
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (hF m) (hH (n-m))) _ (hs.mul_right (quasiNorm 1 H))
  intro m
  have h := abs_le_mass hHm (n-m)
  rw [abs_of_nonneg (hH (n-m))] at h
  exact mul_le_mul_of_nonneg_left h (hF m)

-- Tonelli is taken in ENNReal before returning to real summation.
theorem conv_mass_candidate {G : Type*} [AddCommGroup G] {F H : G → ℝ}
    (hF : Nonnegative F) (hH : Nonnegative H) (hFm : MemSeq 1 F) (hHm : MemSeq 1 H) :
    MemSeq 1 (conv F H) ∧ quasiNorm 1 (conv F H)=quasiNorm 1 F*quasiNorm 1 H := by
  let F' : G → ℝ≥0∞ := fun i => ENNReal.ofReal (F i)
  let H' : G → ℝ≥0∞ := fun i => ENNReal.ofReal (H i)
  have hFs : Summable F := by
    convert abs_summable_of_memOne hFm using 1
    funext i; rw [abs_of_nonneg (hF i)]
  have hHs : Summable H := by
    convert abs_summable_of_memOne hHm using 1
    funext i; rw [abs_of_nonneg (hH i)]
  have hconv := conv_nonnegative hF hH
  have hrow (n : G) : ENNReal.ofReal (conv F H n) = ∑' m,F' m*H' (n-m) := by
    unfold conv
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hF m) (hH (n-m))) (conv_summand_summable hF hH hFm hHm n)]
    congr 1
    funext m
    exact ENNReal.ofReal_mul (hF m)
  have hmass : (∑' n,ENNReal.ofReal (conv F H n)) = ENNReal.ofReal (quasiNorm 1 F*quasiNorm 1 H) := by
    simp_rw [hrow]
    rw [ENNReal.tsum_comm]
    have hcol (m : G) : (∑' n,F' m*H' (n-m))=F' m*(∑' n,H' n) := by
      rw [ENNReal.tsum_mul_left]
      let e : G ≃ G :=
        { toFun := fun n => n - m
          invFun := fun n => n + m
          left_inv := by
            intro n
            exact sub_add_cancel n m
          right_inv := by
            intro n
            exact add_sub_cancel_right n m }
      congr 1
      exact e.tsum_eq H'
    simp_rw [hcol]
    rw [ENNReal.tsum_mul_right]
    dsimp [F',H']
    rw [← ENNReal.ofReal_tsum_of_nonneg hF hFs,← ENNReal.ofReal_tsum_of_nonneg hH hHs,
      ← ENNReal.ofReal_mul (tsum_nonneg hF),mass_eq_tsum_abs,mass_eq_tsum_abs]
    simp_rw [abs_of_nonneg (hF _),abs_of_nonneg (hH _)]
  have hsum : Summable (fun n => conv F H n) := by
    have ht : (∑' n,ENNReal.ofReal (conv F H n)) ≠ ⊤ := by rw [hmass]; exact ENNReal.ofReal_ne_top
    have hh := ENNReal.summable_toReal ht
    simpa only [ENNReal.toReal_ofReal (hconv _)] using hh
  have hm : MemSeq 1 (conv F H) := by
    refine ⟨by norm_num,?_⟩
    convert hsum using 1
    funext n
    rw [Real.rpow_one,abs_of_nonneg (hconv n)]
  refine ⟨hm,?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hconv hsum] at hmass
  have h := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_ofReal (tsum_nonneg hconv),
    ENNReal.toReal_ofReal (mul_nonneg (quasiNorm_nonneg 1 F) (quasiNorm_nonneg 1 H))] at h
  rw [mass_eq_tsum_abs]
  simpa only [abs_of_nonneg (hconv _)] using h

theorem ordinary_mass_candidate : ordinaryMass := by
  intro d p q r h F G hFG
  rcases hFG with ⟨hF,hG,hFn,hGn,hF0,hG0⟩
  have h1 := memOne_of_small_exponent h.hp h.hp1 hF
  have h2 := memOne_of_small_exponent h.hq h.hq1 hG
  have hh := conv_mass_candidate hFn hGn h1.1 h2.1
  refine ⟨hh.1,hh.2,?_⟩
  rw [hh.2]
  exact mul_le_mul h1.2 h2.2 (quasiNorm_nonneg 1 G) (quasiNorm_nonneg p F)
end ReverseYoung
