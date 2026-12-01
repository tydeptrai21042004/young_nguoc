import ReverseYoung.Hartley.ChainRecurrence
import ReverseYoung.Hartley.DeltaWitnesses

namespace ReverseYoung
open Statement

theorem odd_data_summable_candidate (G : ℤ → ℝ) (x y : ℕ → ℝ)
    (h : OddData G x y) (hG : MemSeq 1 G) (hx : Nonnegative x) (hy : Nonnegative y) :
    Summable x ∧ Summable y := by
  have hsum : Summable (fun n : ℤ => |G n|) := by
    simpa only [Real.rpow_one] using hG.2
  have hinj1 : Function.Injective (fun j : ℕ => 2*(j:ℤ)+1) := by
    intro i j hij
    change 2*(i:ℤ)+1 = 2*(j:ℤ)+1 at hij
    have hcast : (i:ℤ) = (j:ℤ) := by omega
    exact_mod_cast hcast
  have hinj2 : Function.Injective (fun j : ℕ => -(2*(j:ℤ)+1)) := by
    intro i j hij
    change -(2*(i:ℤ)+1) = -(2*(j:ℤ)+1) at hij
    have hcast : (i:ℤ) = (j:ℤ) := by omega
    exact_mod_cast hcast
  constructor
  · have hs := hsum.comp_injective hinj1
    convert hs using 1
    funext j
    change x j = |G (2*(j:ℤ)+1)|
    rw [h.1 j, abs_of_nonneg (hx j)]
  · have hs := hsum.comp_injective hinj2
    convert hs using 1
    funext j
    change y j = |G (-(2*(j:ℤ)+1))|
    rw [h.2.1 j, abs_of_nonneg (hy j)]

theorem chain_iff_candidate : chainIff := by
  intro G x y h hx hy hG
  have hs := odd_data_summable_candidate G x y h hG hx hy
  rw [← chain_recurrence_iff_candidate x y hx hy hs.1 hs.2]
  constructor
  · intro hzero j
    have hloc := (chain_delta_local_candidate G x y h j).1
    rw [hzero j] at hloc
    linarith
  · intro hrec j
    have hloc := (chain_delta_local_candidate G x y h j).1
    rw [hrec j] at hloc
    linarith

theorem chain_output_candidate : chainOutput := by
  intro G x y s h hG hs
  dsimp only
  rcases hs with ⟨hpos, hmono, hsum, hlim, hxs, hys⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hartley_delta_candidate]
    have h0 : G (-1) = y 0 := by simpa using h.2.1 0
    have h1 : G 1 = x 0 := by simpa using h.1 0
    norm_num only [zero_sub, neg_neg, neg_zero]
    rw [h0, h1, hys 0]
    ring
  · intro j
    have hl := (chain_delta_local_candidate G x y h j).2
    have hm := (chain_pair_output_candidate x y s hxs hys j).1
    linarith
  · intro j
    have hl := (chain_delta_local_candidate G x y h j).1
    rw [hxs j, hxs (j+1), hys j, hys (j+1)] at hl
    linarith
  · intro n
    rw [hartley_delta_candidate]
    rw [show -((2*n+1)-(-1)) = 2*(-n-1) by ring,
      show -(-(2*n+1)-(-1)) = 2*n by ring,
      show (2*n+1)-(-1) = 2*(n+1) by ring,
      show -(2*n+1)-(-1) = 2*(-n) by ring]
    simp only [h.2.2]
    ring
end ReverseYoung
