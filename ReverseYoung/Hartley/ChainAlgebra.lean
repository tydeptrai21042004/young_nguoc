import Mathlib

namespace ReverseYoung

/-- Local algebra of the chain in Proposition 4.2. The summable tail
    representation and identification with Hartley convolution remain open. -/
theorem chain_local (u v w : ℝ) :
    (u - v) + (v - w) + (v + w) - (u + v) = 0 ∧
    ((u - v) - (v - w) + (v + w) + (u + v)) / 2 = u + w := by
  constructor <;> ring

theorem chain_recurrence (xp x yprev y : ℝ) :
    xp + x + y - yprev = 0 ↔ (yprev - xp) - (y - x) = 2 * x := by
  constructor <;> intro h <;> linarith

end ReverseYoung
