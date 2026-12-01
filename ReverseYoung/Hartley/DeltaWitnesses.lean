import ReverseYoung.Statements.Hartley

namespace ReverseYoung
open Statement

theorem conv_delta_left_candidate {G : Type*} [AddCommGroup G] (k n : G) (f : G → ℝ) :
    conv (delta k) f n = f (n-k) := by
  classical
  unfold conv
  rw [tsum_eq_single k]
  · simp [delta]
  · intro m hm
    simp [delta, hm]

theorem hartley_delta_candidate (k n : ℤ) (G : ℤ → ℝ) :
    hartley (delta k) G n =
      (G (-(n-k)) + G (-(-n-k)) + G (n-k) - G (-n-k))/2 := by
  simp only [hartley, coupled, evenPart, oddPart, conv_delta_left_candidate, rev]
  ring

theorem four_point_candidate : fourPoint := by
  intro t ht
  funext n
  rw [hartley_delta_candidate]
  by_cases h4 : n = -4
  · subst n
    norm_num [fourInput, fourOutput, delta] <;> ring
  by_cases h2 : n = -2
  · subst n
    norm_num [fourInput, fourOutput, delta] <;> ring
  by_cases h0 : n = 0
  · subst n
    norm_num [fourInput, fourOutput, delta] <;> ring
  by_cases hp2 : n = 2
  · subst n
    norm_num [fourInput, fourOutput, delta] <;> ring
  by_cases hp4 : n = 4
  · subst n
    norm_num [fourInput, fourOutput, delta] <;> ring
  have hn1 : -1 + -n ≠ -3 := by omega
  have hn2 : -1 + -n ≠ 1 := by omega
  have hn3 : -1 + -n ≠ 3 := by omega
  have hn4 : -1 + n ≠ -3 := by omega
  have hn5 : -1 + n ≠ 1 := by omega
  have hn6 : -1 + n ≠ 3 := by omega
  have hn7 : n + 1 ≠ -3 := by omega
  have hn8 : n + 1 ≠ -1 := by omega
  have hn9 : n + 1 ≠ 3 := by omega
  have hn10 : -n + 1 ≠ -3 := by omega
  have hn11 : -n + 1 ≠ -1 := by omega
  have hn12 : -n + 1 ≠ 3 := by omega
  simp (disch := omega) [fourInput, fourOutput, delta] <;>
    simp [h4, h2, h0, hp2, hp4, hn1, hn2, hn3, hn4, hn5, hn6,
      hn7, hn8, hn9, hn10, hn11, hn12]

-- The actual local formulas behind Proposition 4.2, for every j≥0.
theorem chain_delta_local_candidate (G : ℤ → ℝ) (x y : ℕ → ℝ) (h : OddData G x y) (j : ℕ) :
    2 * hartley (delta (-1 : ℤ)) G (2*((j:ℤ)+1)) = x j + x (j+1) + y (j+1) - y j ∧
    2 * hartley (delta (-1 : ℤ)) G (-2*((j:ℤ)+1)) = x j - x (j+1) + y (j+1) + y j := by
  rcases h with ⟨hx, hy, hz⟩
  constructor
  · rw [hartley_delta_candidate]
    rw [show -(2*((j:ℤ)+1)-(-1)) = -(2*((j+1:ℕ):ℤ)+1) by push_cast; ring,
      show -(-(2*((j:ℤ)+1))-(-1)) = 2*(j:ℤ)+1 by ring,
      show 2*((j:ℤ)+1)-(-1) = 2*((j+1:ℕ):ℤ)+1 by push_cast; ring,
      show -(2*((j:ℤ)+1))-(-1) = -(2*(j:ℤ)+1) by ring]
    rw [hy (j+1), hx j, hx (j+1), hy j]
    ring
  · rw [hartley_delta_candidate]
    rw [show -(-2*((j:ℤ)+1)-(-1)) = 2*(j:ℤ)+1 by ring,
      show -(-(-2*((j:ℤ)+1))-(-1)) = -(2*((j+1:ℕ):ℤ)+1) by push_cast; ring,
      show -2*((j:ℤ)+1)-(-1) = -(2*(j:ℤ)+1) by ring,
      show -(-2*((j:ℤ)+1))-(-1) = 2*((j+1:ℕ):ℤ)+1 by push_cast; ring]
    rw [hx j, hy (j+1), hy j, hx (j+1)]
    ring
end ReverseYoung
