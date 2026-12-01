import ReverseYoung.Geometry.ScalarInequalities

namespace ReverseYoung

-- Weighted two-variable Cauchy-Schwarz in an algebraic form.
theorem weighted_cauchy_candidate (u v K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    (u+v)^2 ≤ (K+1/c)*(u^2/K+c*v^2) := by
  have hKc : 0 < K*c := mul_pos hK hc
  apply (mul_le_mul_iff_left₀ hKc).mp
  calc
    _ ≤ (u+v)^2*(K*c)+(u-K*c*v)^2 := by linarith only [sq_nonneg (u-K*c*v)]
    _ = _ := by field_simp [hK.ne',hc.ne'] <;> ring

-- The final energy comparison, once orbit summation and compatibility are available.
-- This isolates the scalar algebra from the countable-series proof obligations.
theorem remainder_assembly_candidate (r lam T E W : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hlam : lam < Real.sqrt 2)
    (hW : 0 < W)
    (henergy : (Real.sqrt 2-lam)^2*T^2 ≤
      (max (2/aCoeff r) (1/dCoeff r)+1/cCoeff r)*E)
    (hscale : E ≤ W) : kappa r lam*T^2 ≤ W := by
  have ha := coeff_a_pos r hr1
  have hc := coeff_c_pos r hr1
  have hd := coeff_d_pos r hr hr1
  have hmax : 0 < max (2/aCoeff r) (1/dCoeff r) :=
    lt_of_lt_of_le (by positivity : 0 < 2/aCoeff r) (le_max_left _ _)
  have hden : 0 < max (2/aCoeff r) (1/dCoeff r)+1/cCoeff r := by positivity
  unfold kappa
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  calc
    _ ≤ (max (2/aCoeff r) (1/dCoeff r)+1/cCoeff r)*E := henergy
    _ ≤ (max (2/aCoeff r) (1/dCoeff r)+1/cCoeff r)*W :=
      mul_le_mul_of_nonneg_left hscale hden.le
    _ = W*(max (2/aCoeff r) (1/dCoeff r)+1/cCoeff r) := mul_comm _ _
end ReverseYoung
