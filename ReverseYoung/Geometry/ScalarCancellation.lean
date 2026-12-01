import ReverseYoung.Geometry.ScalarInequalities

namespace ReverseYoung
open Statement

theorem scalar_cancellation_candidate : scalarCancellation := by
  intro r X Y hr hr1 hX
  have hp : 0 < Real.rpow 2 r := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : Real.rpow 2 (-r) * Real.rpow 2 r = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), neg_add_cancel, Real.rpow_zero]
  have hc : Real.rpow 2 r * cCoeff r = 2 - Real.rpow 2 r := by
    unfold cCoeff
    rw [mul_sub, ← Real.rpow_add (by norm_num : (0:ℝ)<2), show r+(1-r)=1 by ring, Real.rpow_one, mul_one]
  have htwo : Real.rpow 2 r ≤ 2 := by
    calc
      Real.rpow 2 r ≤ Real.rpow 2 1 := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1.le
      _ = 2 := Real.rpow_one _
  let w := |Y|
  have hw : 0 ≤ w := abs_nonneg _
  have hs : Real.rpow |X+Y| r + Real.rpow |X-Y| r = Real.rpow (X+w) r + Real.rpow |X-w| r := by
    rcases le_total 0 Y with hy | hy
    · dsimp [w]
      rw [abs_of_nonneg hy, abs_of_nonneg (add_nonneg hX hy)]
    · have hxy : 0 ≤ X-Y := sub_nonneg.mpr (hy.trans hX)
      dsimp [w]
      rw [abs_of_nonpos hy, abs_of_nonneg hxy]
      rw [show X + -Y = X-Y by ring, show X - -Y = X+Y by ring]
      ring
  have hscaled : Real.rpow 2 r * Real.rpow X r + (2-Real.rpow 2 r)*Real.rpow |X-w| r ≤
      Real.rpow (X+w) r + Real.rpow |X-w| r := by
    by_cases hle : w ≤ X
    · by_cases hzero : X = 0
      · have hw0 : w = 0 := le_antisymm (hle.trans_eq hzero) hw
        simp [hzero, hw0, Real.zero_rpow hr.ne']
      · have hx : 0 < X := lt_of_le_of_ne hX (Ne.symm hzero)
        let z := (X-w)/X
        have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hle) hX
        have hz1 : z ≤ 1 := (div_le_iff₀ hx).2 (by linarith)
        have hch := normalized_chord_candidate r z hr hr1 hz hz1
        have he1 : X*(2-z) = X+w := by dsimp [z]; field_simp [hzero] <;> ring
        have he2 : X*z = X-w := by dsimp [z]; field_simp [hzero] <;> ring
        have hp1 : Real.rpow (X+w) r = Real.rpow X r * Real.rpow (2-z) r := by
          rw [← he1, Real.mul_rpow hX (by linarith : 0 ≤ 2-z)]
        have hp2 : Real.rpow |X-w| r = Real.rpow X r * Real.rpow z r := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle), ← he2, Real.mul_rpow hX hz]
        have hh := mul_le_mul_of_nonneg_left hch (Real.rpow_nonneg hX r)
        rw [hp1, hp2]
        calc
          _ = Real.rpow X r * (Real.rpow 2 r + (2-Real.rpow 2 r)*Real.rpow z r) := by ring
          _ ≤ Real.rpow X r * (Real.rpow (2-z) r + Real.rpow z r) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX r)
            linarith only [hch]
          _ = _ := by ring
    · have htw : 2*X ≤ X+w := by linarith
      have hmono := Real.rpow_le_rpow (by positivity : 0 ≤ 2*X) htw hr.le
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX] at hmono
      have hpowone : 1 ≤ Real.rpow 2 r := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hr.le
        simpa using h
      have hnon := Real.rpow_nonneg (abs_nonneg (X-w)) r
      have hprod := mul_nonneg (sub_nonneg.mpr hpowone) hnon
      nlinarith only [hmono, hprod]
  unfold scalarLHS scalarRHS
  rw [hs]
  have hh := mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-r))
  have hcc : Real.rpow 2 (-r) * (2-Real.rpow 2 r) = cCoeff r := by
    calc
      _ = Real.rpow 2 (-r) * (Real.rpow 2 r * cCoeff r) := by rw [hc]
      _ = cCoeff r := by rw [← mul_assoc, hmul, one_mul]
  calc
    Real.rpow X r + cCoeff r * Real.rpow |X - |Y|| r =
        Real.rpow 2 (-r) * (Real.rpow 2 r * Real.rpow X r + (2-Real.rpow 2 r)*Real.rpow |X-w| r) := by
          change Real.rpow X r + cCoeff r * Real.rpow |X-w| r = _
          rw [mul_add, ← mul_assoc, hmul, one_mul, ← mul_assoc, hcc]
    _ ≤ _ := hh
end ReverseYoung
