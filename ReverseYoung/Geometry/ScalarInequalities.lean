import ReverseYoung.Statements.Geometry

namespace ReverseYoung
open Statement

-- The coefficient comparison at X=1, Y=0 proves sharpness of the scalar constant.
theorem scalar_sharp_candidate : scalarSharp := by
  intro r c hr hr1 h
  have hw := h 1 0 (by norm_num)
  have hpow : Real.rpow 2 (1-r) = 2 * Real.rpow 2 (-r) := by
    rw [show 1-r = 1 + (-r) by ring, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  simp [scalarLHS] at hw
  unfold cCoeff
  linarith

theorem coeff_a_pos (r : ℝ) (hr : r < 1) : 0 < aCoeff r := by
  unfold aCoeff
  have hh : Real.rpow 2 (r-1) < Real.rpow 2 0 := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    linarith
  rw [Real.rpow_zero] at hh
  linarith

theorem coeff_c_pos (r : ℝ) (hr : r < 1) : 0 < cCoeff r := by
  unfold cCoeff
  have hh : Real.rpow 2 0 < Real.rpow 2 (1-r) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    linarith
  rw [Real.rpow_zero] at hh
  linarith

theorem coeff_d_pos (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : 0 < dCoeff r := by
  unfold dCoeff
  positivity

theorem positive_kappa_candidate : positiveKappa := by
  intro r lam hr hr1 hlam hlam2
  have ha := coeff_a_pos r hr1
  have hc := coeff_c_pos r hr1
  have hd := coeff_d_pos r hr hr1
  have hnum : 0 < (Real.sqrt 2-lam)^2 := by
    have : 0 < Real.sqrt 2-lam := sub_pos.mpr hlam2
    positivity
  have hmax : 0 < max (2/aCoeff r) (1/dCoeff r) :=
    lt_of_lt_of_le (by positivity : 0 < 2/aCoeff r) (le_max_left _ _)
  have hden : 0 < max (2/aCoeff r) (1/dCoeff r) + 1/cCoeff r := by positivity
  exact div_pos hnum hden

-- Concavity chord on [0,1], the analytic heart of Lemma 2.1(i).
theorem normalized_chord_candidate (r z : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.rpow 2 r ≤ Real.rpow (2-z) r + (Real.rpow 2 r-1) * Real.rpow z r := by
  have hconc := Real.concaveOn_rpow hr.le hr1.le
  have hweight : 0 ≤ 1-z := sub_nonneg.mpr hz1
  have hsum : 1-z+z = 1 := by ring
  have h1 := hconc.2 (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (1:ℝ) ∈ Set.Ici 0 by norm_num) hweight hz hsum
  have h2 := hconc.2 (show (0:ℝ) ∈ Set.Ici 0 by norm_num) (show (1:ℝ) ∈ Set.Ici 0 by norm_num) hweight hz hsum
  simp only [smul_eq_mul, Real.rpow_one, Real.one_rpow, mul_one, mul_zero, zero_add] at h1 h2
  rw [show (1-z)*2+z = 2-z by ring] at h1
  have hzpow : z ≤ Real.rpow z r := by
    simpa [Real.zero_rpow hr.ne', Real.one_rpow] using h2
  have hcoeff : 0 ≤ Real.rpow 2 r-1 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr.le
    rw [Real.rpow_zero] at hh
    linarith
  have hm := mul_nonneg hcoeff (sub_nonneg.mpr hzpow)
  nlinarith
end ReverseYoung
