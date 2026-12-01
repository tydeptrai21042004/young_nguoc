import ReverseYoung.Hartley.ChainAlgebra
import ReverseYoung.Statements.Hartley

open Filter
namespace ReverseYoung
open Statement

-- Exact recurrence-level parametrization; the global identification with convolution
-- still requires evaluation of the delta convolution and reindexing of series.
theorem chain_recurrence_iff_candidate (x y : ℕ → ℝ) (hx : Nonnegative x) (hy : Nonnegative y)
    (hxsum : Summable x) (hysum : Summable y) :
    (∀ j, x j + x (j+1) + y (j+1) - y j = 0) ↔ ∃ s, ChainParam x y s := by
  constructor
  · intro h
    let s : ℕ → ℝ := fun j => (x j+y j)/2
    have hsum : Summable s := by
      dsimp [s]
      exact (hxsum.add hysum).div_const 2
    have hxs : ∀ j, x j = s j - s (j+1) := by
      intro j
      dsimp [s]
      linarith [h j]
    have hys : ∀ j, y j = s j + s (j+1) := by
      intro j
      dsimp [s]
      linarith [h j]
    refine ⟨s, ?_, ?_, hsum, hsum.tendsto_atTop_zero, hxs, hys⟩
    · intro j
      dsimp [s]
      linarith [hx j, hy j]
    · apply antitone_nat_of_succ_le
      intro j
      linarith [hxs j, hx j]
  · rintro ⟨s, hs, hmono, hsum, hlim, hxs, hys⟩ j
    rw [hxs j, hxs (j+1), hys j, hys (j+1)]
    ring

theorem chain_pair_output_candidate (x y s : ℕ → ℝ)
    (hxs : ∀ j, x j = s j - s (j+1)) (hys : ∀ j, y j = s j + s (j+1)) (j : ℕ) :
    (x j - x (j+1) + y (j+1) + y j)/2 = s j + s (j+2) ∧
    x j + y (j+1) = s j + s (j+2) := by
  rw [hxs j, hxs (j+1), hys j, hys (j+1)]
  constructor <;> ring

theorem sharp_geometric_ratio_candidate : (Real.sqrt 2 - 1)^2 + 2*(Real.sqrt 2-1) = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith

theorem sharp_geometric_merge_candidate (j : ℕ) :
    (Real.sqrt 2-1)^j - (Real.sqrt 2-1)^(j+1) =
    (Real.sqrt 2-1)^(j+1) + (Real.sqrt 2-1)^(j+2) := by
  let t := Real.sqrt 2-1
  have ht : t^2 + 2*t = 1 := sharp_geometric_ratio_candidate
  change t^j - t^(j+1) = t^(j+1) + t^(j+2)
  rw [pow_succ t (j+1), pow_succ t j]
  linear_combination -(t^j) * ht
end ReverseYoung
