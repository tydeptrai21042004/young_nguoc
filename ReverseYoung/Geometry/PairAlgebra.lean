import ReverseYoung.Foundations.Involution

namespace ReverseYoung

/-- Pairwise algebra underlying the energy compatibility proposition. -/
theorem pair_parallelogram (a b : ℝ) :
    (a + b)^2 + (a - b)^2 = 2 * (a^2 + b^2) := by
  ring

theorem nonnegative_pair_difference (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b)^2 ≤ a^2 + b^2 := by
  nlinarith [mul_nonneg ha hb]

/-- Local two-point sharpness witness, before the infinite sum / rpow proof. -/
theorem threshold_pair_witness :
    ((1 : ℝ) + 1 + (2 - 0)) / 2 = 2 ∧
    ((1 : ℝ) + 1 - (2 - 0)) / 2 = 0 ∧
    (2 : ℝ)^2 + 0^2 = 2 * (1^2 + 1^2) := by
  norm_num

end ReverseYoung
