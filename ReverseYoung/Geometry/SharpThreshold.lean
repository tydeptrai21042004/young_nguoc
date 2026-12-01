import ReverseYoung.Geometry.Remainder
import ReverseYoung.Convolution.Basic

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

-- An exact finite-support evaluation lemma, used only for concrete witnesses.
theorem energy_finite_support {ι : Type*} (r : ℝ) (hr : 0 < r) (f : ι → ℝ) (s : Finset ι)
    (hs : ∀ i, i ∉ s → f i=0) :
    MemSeq r f ∧ energy r f = ∑ i ∈ s, rpowR |f i| r := by
  classical
  have hz : ∀ i, i ∉ s → rpowR |f i| r=0 := by
    intro i hi
    simp [hs i hi,Real.zero_rpow hr.ne']
  have hh : HasSum (fun i : ι => rpowR |f i| r)
      (∑ i ∈ s, rpowR |f i| r) :=
    hasSum_sum_of_ne_finset_zero hz
  exact ⟨⟨hr, hh.summable⟩, hh.tsum_eq⟩

theorem extendedEnergy_eq_of_mem {ι : Type*} {r : ℝ} {f : ι → ℝ} (h : MemSeq r f) :
    extendedEnergy r f = ENNReal.ofReal (energy r f) := by
  exact (ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (abs_nonneg (f i)) r) h.2).symm

noncomputable def thresholdA : ℤ → ℝ := fun i => 2*delta (1:ℤ) i
noncomputable def thresholdB : ℤ → ℝ := fun i => delta (-1:ℤ) i+delta (1:ℤ) i

theorem threshold_energyA (r : ℝ) (hr : 0 < r) : MemSeq r thresholdA ∧ energy r thresholdA = rpowR 2 r := by
  classical
  have h := energy_finite_support r hr thresholdA ({1} : Finset ℤ) (by
    intro i hi
    simp [thresholdA,delta,show i ≠ 1 from by simpa using hi])
  simpa [thresholdA,delta] using h

theorem threshold_energyB (r : ℝ) (hr : 0 < r) : MemSeq r thresholdB ∧ energy r thresholdB = 2 := by
  classical
  have h := energy_finite_support r hr thresholdB ({-1,1} : Finset ℤ) (by
    intro i hi
    have h1 : i ≠ -1 := by intro he; apply hi; simp [he]
    have h2 : i ≠ 1 := by intro he; apply hi; simp [he]
    simp [thresholdB,delta,h1,h2])
  norm_num [thresholdB,delta,Real.one_rpow] at h
  exact h

theorem threshold_coupled : coupled Neg.neg thresholdA thresholdB=thresholdA := by
  funext i
  by_cases hp : i=1
  · subst i; norm_num [coupled,evenPart,oddPart,thresholdA,thresholdB,delta]
  by_cases hm : i = -1
  · subst i; norm_num [coupled,evenPart,oddPart,thresholdA,thresholdB,delta]
  have hn1 : -i ≠ 1 := by omega
  have hnm1 : -i ≠ -1 := by omega
  simp [coupled,evenPart,oddPart,thresholdA,thresholdB,delta,hp,hm,hn1,hnm1]

theorem sharp_threshold_candidate : sharpThreshold := by
  intro r k hr hr1 hk
  have hA : Nonnegative thresholdA := by intro i; unfold thresholdA delta; split <;> positivity
  have hB : Nonnegative thresholdB := by intro i; unfold thresholdB delta; split <;> split <;> positivity
  have hBn : thresholdB ≠ 0 := by
    intro h
    have hh := congrFun h (1:ℤ)
    norm_num [thresholdB,delta] at hh
  have hA1 := threshold_energyA 1 (by norm_num)
  have hB1 := threshold_energyB 1 (by norm_num)
  have hA2 := threshold_energyA 2 (by norm_num)
  have hB2 := threshold_energyB 2 (by norm_num)
  have hNa : quasiNorm 2 thresholdA=2 := by
    unfold quasiNorm
    rw [hA2.2,Real.rpow_two]
    norm_num [← Real.sqrt_eq_rpow]
  have hNb : quasiNorm 2 thresholdB=Real.sqrt 2 := by
    unfold quasiNorm
    rw [hB2.2]
    norm_num [← Real.sqrt_eq_rpow]
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  refine ⟨thresholdA,thresholdB,hA,hB,hA1.1,hB1.1,hBn,?_,?_⟩
  · rw [hNa,hNb]; nlinarith
  have hM : massBound thresholdA thresholdB=2 := by
    unfold massBound quasiNorm
    rw [hA1.2,hB1.2]
    norm_num [Real.rpow_one]
  rw [threshold_coupled,extendedEnergy_eq_of_mem (threshold_energyA r hr).1,
    extendedEnergy_eq_of_mem (threshold_energyB r hr).1,(threshold_energyA r hr).2,(threshold_energyB r hr).2,hNb,hM,hs2]
  have hc : rpowR 2 (r-1)*2=rpowR 2 r := by
    calc
      _ = rpowR 2 (r-1)*rpowR 2 1 := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show r-1+1=r by ring]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),hc,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (by norm_num) _) (by positivity)]
  have hp : 0 < k*2/rpowR 2 (2-r) := by positivity
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg (by norm_num) _)).2 (by linarith)
end ReverseYoung
