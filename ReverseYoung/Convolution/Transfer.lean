import ReverseYoung.Convolution.ReverseYoungProof

open scoped ENNReal BigOperators
namespace ReverseYoung
open Statement

-- Convert a bound on r-energy to the equivalent bound on the extended norm.
theorem extended_norm_bound_candidate {ι : Type*} (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (U : ι → ℝ) :
    ENNReal.ofReal c ≤ extendedNorm r U ↔ ENNReal.ofReal (Real.rpow c r) ≤ extendedEnergy r U := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hc hr.le]
  unfold extendedNorm
  have he : (extendedEnergy r U ^ (1/r)) ^ r = extendedEnergy r U := by
    rw [← ENNReal.rpow_mul, show 1/r*r=1 by field_simp [hr.ne'], ENNReal.rpow_one]
  exact (ENNReal.rpow_le_rpow_iff hr).symm.trans (by rw [he])

theorem extended_norm_strict_candidate {ι : Type*} (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (U : ι → ℝ) :
    ENNReal.ofReal c < extendedNorm r U ↔ ENNReal.ofReal (Real.rpow c r) < extendedEnergy r U := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hc hr.le]
  unfold extendedNorm
  have he : (extendedEnergy r U ^ (1/r)) ^ r = extendedEnergy r U := by
    rw [← ENNReal.rpow_mul, show 1/r*r=1 by field_simp [hr.ne'], ENNReal.rpow_one]
  exact (ENNReal.rpow_lt_rpow_iff hr).symm.trans (by rw [he])

theorem lower_constant_power_candidate (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    Real.rpow (Real.rpow 2 (1-1/r)*c) r = Real.rpow 2 (r-1)*Real.rpow c r := by
  rw [Real.mul_rpow (by positivity) hc, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 2
  field_simp [hr.ne']
  <;> ring

theorem transfer_candidate : transfer := by
  intro d p q r lam L CB h F G A B hFG hAn hBn hA hB hlam hlam2 hL hCB hnorm hmass hBnorm
  dsimp only
  let P := quasiNorm p F*quasiNorm q G
  have hP : 0 < P := mul_pos (norm_positive_candidate hFG.1 hFG.2.2.2.2.1) (norm_positive_candidate hFG.2.1 hFG.2.2.2.2.2)
  have hCBP : 0 < CB*P := mul_pos hCB hP
  have hB0 : B ≠ 0 := by
    intro he
    subst B
    have hz : extendedNorm r (0 : Lattice d → ℝ)=0 := by
      simp [extendedNorm,extendedEnergy,Real.zero_rpow h.hr.ne', ENNReal.zero_rpow_of_pos (by positivity : 0 < 1/r)]
    rw [hz] at hBnorm
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hCBP)) hBnorm
  have hmain := abstract_remainder_candidate (Lattice d) Neg.neg (fun x => neg_neg x) A B r lam
    hAn hBn hA hB hB0 h.hr h.hr1 hlam hlam2 hnorm
  have hM := massBound_pos (A:=A) hB hB0
  have hk := positive_kappa_candidate r lam h.hr h.hr1 hlam hlam2
  have hpow := Real.rpow_le_rpow hM.le hmass (by linarith [h.hr1] : 0 ≤ 2-r)
  have hden : 0 < Real.rpow (massBound A B) (2-r) := Real.rpow_pos_of_pos hM _
  have hden' : 0 < Real.rpow (L*P) (2-r) := Real.rpow_pos_of_pos (mul_pos hL hP) _
  have hcompare : kappa r lam / Real.rpow L (2-r) * (quasiNorm 2 B)^2 / Real.rpow P (2-r) ≤
      kappa r lam*(quasiNorm 2 B)^2 / Real.rpow (massBound A B) (2-r) := by
    calc
      _ = kappa r lam*(quasiNorm 2 B)^2 / Real.rpow (L*P) (2-r) := by
        rw [Real.mul_rpow hL.le hP.le]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden hpow
  have hfirst := (add_le_add_left (ENNReal.ofReal_le_ofReal hcompare) _).trans hmain
  refine ⟨hfirst,?_⟩
  have hbE := (extended_norm_bound_candidate r (CB*P) h.hr hCBP.le B).1 hBnorm
  apply (extended_norm_bound_candidate r (Real.rpow 2 (1-1/r)*CB*P) h.hr (by positivity)).2
  rw [show Real.rpow 2 (1-1/r)*CB*P=Real.rpow 2 (1-1/r)*(CB*P) by ring,
    lower_constant_power_candidate r (CB*P) h.hr hCBP.le, ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul_left' hbE _).trans ((le_add_of_nonneg_right bot_le).trans hfirst)

-- A reusable strict bound from the original positive remainder.
theorem strict_remainder_norm_candidate {ι : Type*} (r P R : ℝ) (hr : 0 < r) (hP : 0 < P) (hR : 0 < R)
    (B U : ι → ℝ) (hB : ENNReal.ofReal P ≤ extendedNorm r B)
    (hU : ENNReal.ofReal (Real.rpow 2 (r-1))*extendedEnergy r B+ENNReal.ofReal R ≤ extendedEnergy r U) :
    ENNReal.ofReal (Real.rpow 2 (1-1/r)*P) < extendedNorm r U := by
  have hbE := (extended_norm_bound_candidate r P hr hP.le B).1 hB
  apply (extended_norm_strict_candidate r _ hr (by positivity) U).2
  rw [lower_constant_power_candidate r P hr hP.le]
  have hle : ENNReal.ofReal (Real.rpow 2 (r-1)*Real.rpow P r) ≤
      ENNReal.ofReal (Real.rpow 2 (r-1))*extendedEnergy r B := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left' hbE _
  have hs : ENNReal.ofReal (Real.rpow 2 (r-1)*Real.rpow P r) <
      ENNReal.ofReal (Real.rpow 2 (r-1)*Real.rpow P r)+ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add (by positivity) hR.le]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (by linarith)
  exact hs.trans_le ((add_le_add_right hle _).trans hU)
end ReverseYoung
