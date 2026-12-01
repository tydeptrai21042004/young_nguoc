import ReverseYoung.Hartley.Deficit
import ReverseYoung.Geometry.SharpThreshold

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

-- Exact integer enumerations, including all zero coordinates outside the support.
noncomputable def oddEvenEquiv : (ℕ ⊕ (ℕ ⊕ ℤ)) ≃ ℤ := by
  let f : (ℕ ⊕ (ℕ ⊕ ℤ)) → ℤ := Sum.elim (fun j => 2*(j:ℤ)+1)
    (Sum.elim (fun j => -(2*(j:ℤ)+1)) (fun n => 2*n))
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    rcases a with a|a <;> rcases b with b|b
    · simp only [f,Sum.elim_inl] at h; congr 1; omega
    · rcases b with b|b <;> simp only [f,Sum.elim_inl,Sum.elim_inr] at h <;> omega
    · rcases a with a|a <;> simp only [f,Sum.elim_inl,Sum.elim_inr] at h <;> omega
    · rcases a with a|a <;> rcases b with b|b <;> simp only [f,Sum.elim_inl,Sum.elim_inr] at h
      · congr 2; omega
      · omega
      · omega
      · congr 2; omega
  · intro n
    by_cases he : n%2=0
    · refine ⟨Sum.inr (Sum.inr (n/2)),?_⟩
      dsimp [f]; omega
    by_cases hn : 0≤n
    · refine ⟨Sum.inl ((n-1)/2).toNat,?_⟩
      dsimp [f]; omega
    · refine ⟨Sum.inr (Sum.inl ((-n-1)/2).toNat),?_⟩
      dsimp [f]; omega

noncomputable def evenOddEquiv : (Unit ⊕ (ℕ ⊕ (ℕ ⊕ ℤ))) ≃ ℤ := by
  let f : (Unit ⊕ (ℕ ⊕ (ℕ ⊕ ℤ))) → ℤ := Sum.elim (fun _ => 0)
    (Sum.elim (fun j => 2*((j:ℤ)+1)) (Sum.elim (fun j => -2*((j:ℤ)+1)) (fun n => 2*n+1)))
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    rcases a with a|a <;> rcases b with b|b
    · congr 1; exact Subsingleton.elim _ _
    · rcases b with b|b
      · dsimp [f] at h; omega
      · rcases b with b|b <;> dsimp [f] at h <;> omega
    · rcases a with a|a
      · dsimp [f] at h; omega
      · rcases a with a|a <;> dsimp [f] at h <;> omega
    · rcases a with a|a <;> rcases b with b|b
      · dsimp [f] at h; congr 2; omega
      · rcases b with b|b <;> dsimp [f] at h <;> omega
      · rcases a with a|a <;> dsimp [f] at h <;> omega
      · rcases a with a|a <;> rcases b with b|b <;> dsimp [f] at h
        · congr 3; omega
        · omega
        · omega
        · congr 3; omega
  · intro n
    by_cases ho : n%2≠0
    · refine ⟨Sum.inr (Sum.inr (Sum.inr ((n-1)/2))),?_⟩
      dsimp [f]; omega
    by_cases h0 : n=0
    · exact ⟨Sum.inl (),h0.symm⟩
    by_cases hp : 0<n
    · refine ⟨Sum.inr (Sum.inl (n/2-1).toNat),?_⟩
      dsimp [f]; omega
    · refine ⟨Sum.inr (Sum.inr (Sum.inl ((-n)/2-1).toNat)),?_⟩
      dsimp [f]; omega

theorem odd_energy_decomposition (q : ℝ) (G : ℤ → ℝ) (x y : ℕ → ℝ) (h : OddData G x y)
    (hG : MemSeq q G) (hx : Nonnegative x) (hy : Nonnegative y) :
    Summable (fun j => Real.rpow (x j) q) ∧ Summable (fun j => Real.rpow (y j) q) ∧
    energy q G=(∑' j,Real.rpow (x j) q)+(∑' j,Real.rpow (y j) q) := by
  let f : (ℕ ⊕ (ℕ ⊕ ℤ)) → ℝ := fun k => Real.rpow |G (oddEvenEquiv k)| q
  have hf := hG.2.comp_injective oddEvenEquiv.injective
  change Summable f at hf
  have h1 : (f ∘ Sum.inl)=fun j => Real.rpow (x j) q := by
    funext j; change Real.rpow |G (2*(j:ℤ)+1)| q=Real.rpow (x j) q
    rw [h.1 j,abs_of_nonneg (hx j)]
  have h2 : ((f ∘ Sum.inr) ∘ Sum.inl)=fun j => Real.rpow (y j) q := by
    funext j; change Real.rpow |G (-(2*(j:ℤ)+1))| q=Real.rpow (y j) q
    rw [h.2.1 j,abs_of_nonneg (hy j)]
  have h3 : ((f ∘ Sum.inr) ∘ Sum.inr)=(0:ℤ → ℝ) := by
    funext n; change Real.rpow |G (2*n)| q=0
    simp [h.2.2 n,Real.zero_rpow hG.1.ne']
  have hs1 := hf.comp_injective Sum.inl_injective
  have hsr := hf.comp_injective Sum.inr_injective
  have hs2 := hsr.comp_injective Sum.inl_injective
  have hs3 := hsr.comp_injective Sum.inr_injective
  rw [h1] at hs1
  rw [h2] at hs2
  refine ⟨hs1,hs2,?_⟩
  have he : (∑' k,f k)=energy q G := oddEvenEquiv.tsum_eq (fun n => Real.rpow |G n| q)
  rw [← he]
  have hsum := Summable.tsum_sum (show Summable (f ∘ Sum.inl) from by rw [h1]; exact hs1) hsr
  have hsum' := Summable.tsum_sum (show Summable ((f ∘ Sum.inr) ∘ Sum.inl) from by rw [h2]; exact hs2) hs3
  rw [hsum,hsum',h1,h2,h3]
  simp

theorem even_energy_decomposition (q : ℝ) (hq : 0<q) (U : ℤ → ℝ) (a : ℝ) (v : ℕ → ℝ)
    (ha : 0≤a) (hv : Nonnegative v) (h0 : U 0=a)
    (hp : ∀ j : ℕ, U (2*((j:ℤ)+1))=0) (hm : ∀ j : ℕ, U (-2*((j:ℤ)+1))=v j)
    (ho : ∀ n : ℤ, U (2*n+1)=0) (hs : Summable (fun j => Real.rpow (v j) q)) :
    MemSeq q U ∧ energy q U=Real.rpow a q+(∑' j,Real.rpow (v j) q) := by
  let f : (Unit ⊕ (ℕ ⊕ (ℕ ⊕ ℤ))) → ℝ := fun k => Real.rpow |U (evenOddEquiv k)| q
  have h1 : (f ∘ Sum.inl)=fun _ : Unit => Real.rpow a q := by
    funext u; change Real.rpow |U 0| q=Real.rpow a q; rw [h0,abs_of_nonneg ha]
  have h2 : ((f ∘ Sum.inr) ∘ Sum.inl)=(0:ℕ → ℝ) := by
    funext j; change Real.rpow |U (2*((j:ℤ)+1))| q=0; simp [hp j,Real.zero_rpow hq.ne']
  have h3 : (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)=fun j => Real.rpow (v j) q := by
    funext j; change Real.rpow |U (-2*((j:ℤ)+1))| q=Real.rpow (v j) q; rw [hm j,abs_of_nonneg (hv j)]
  have h4 : (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)=(0:ℤ → ℝ) := by
    funext n; change Real.rpow |U (2*n+1)| q=0; simp [ho n,Real.zero_rpow hq.ne']
  have hs1 : Summable (f ∘ Sum.inl) := summable_of_finite _
  have hs2 : Summable ((f ∘ Sum.inr) ∘ Sum.inl) := by rw [h2]; exact summable_zero
  have hs3 : Summable (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) := by rw [h3]; exact hs
  have hs4 : Summable (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) := by rw [h4]; exact summable_zero
  have hsr2 := hs3.sum hs4
  have hsr := hs2.sum hsr2
  have hf := hs1.sum hsr
  have hu : Summable (fun n : ℤ => Real.rpow |U n| q) := by
    convert hf.comp_injective evenOddEquiv.symm.injective using 1
    funext n; simp [f,Function.comp_def]
  refine ⟨⟨hq,hu⟩,?_⟩
  rw [← evenOddEquiv.tsum_eq (fun n => Real.rpow |U n| q)]
  change (∑' k,f k)=_
  rw [hs1.tsum_sum hsr,hs2.tsum_sum hsr2,hs3.tsum_sum hs4,h1,h2,h3,h4]
  simp

-- Full infinite-series deficit theorem, including the summability of the output.
theorem chain_deficit_candidate : chainDeficit := by
  intro q G x y s hq hq1 h hG hGq hs
  dsimp only
  have hx : Nonnegative x := fun j => by rw [hs.2.2.2.2.1 j]; exact sub_nonneg.mpr (hs.2.1 (Nat.le_succ j))
  have hy : Nonnegative y := fun j => by rw [hs.2.2.2.2.2 j]; exact add_nonneg (hs.1 j) (hs.1 (j+1))
  have hE := odd_energy_decomposition q G x y h hGq hx hy
  let X := fun j => Real.rpow (x j) q
  let Y := fun j => Real.rpow (y (j+1)) q
  let V := fun j => Real.rpow (x j+y (j+1)) q
  have hXs : Summable X := hE.1
  have hYs : Summable Y := hE.2.1.comp_injective Nat.succ_injective
  have hc : 0 ≤ 2-Real.rpow 2 q := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hq1.le
    rw [Real.rpow_one] at h; linarith
  have hlocal (j : ℕ) := local_deficit_candidate q (x j) (y (j+1)) hq hq1 (hx j) (hy (j+1))
  have hVle (j : ℕ) : V j ≤ X j+Y j := by
    have hh := hlocal j
    have hn : 0≤min (X j) (Y j) := le_min (Real.rpow_nonneg (hx j) _) (Real.rpow_nonneg (hy (j+1)) _)
    have hp := mul_nonneg hc hn
    dsimp [deficitTerm] at hh
    dsimp [X,Y,V] at hp ⊢
    linarith
  have hVs : Summable V := Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (add_nonneg (hx j) (hy (j+1))) _) hVle (hXs.add hYs)
  have hOut := chain_output_candidate G x y s h hG hs
  have hmerge (j : ℕ) : x j+y (j+1)=s j+s (j+2) := (chain_pair_output_candidate x y s hs.2.2.2.2.1 hs.2.2.2.2.2 j).2
  have ho := even_energy_decomposition q hq (hartley (delta (-1:ℤ)) G) (y 0) (fun j=>x j+y (j+1)) (hy 0)
    (fun j=>add_nonneg (hx j) (hy (j+1))) (by rw [hOut.1,hs.2.2.2.2.2 0]) hOut.2.2.1
    (fun j=>by rw [hOut.2.1 j,hmerge j]) hOut.2.2.2 hVs
  have hYsum : (∑' j,Real.rpow (y j) q)=Real.rpow (y 0) q+(∑' j,Y j) := by
    simpa [Y] using hE.2.1.tsum_eq_zero_add
  have hid : energy q G-energy q (hartley (delta (-1:ℤ)) G)=(∑' j,deficitTerm q (x j) (y (j+1))) := by
    rw [hE.2.2,ho.2,hYsum]
    change (∑' j,X j)+(Real.rpow (y 0) q+∑' j,Y j)-(Real.rpow (y 0) q+∑' j,V j)=∑' j,(X j+Y j-V j)
    rw [(hXs.add hYs).tsum_sub hVs,hXs.tsum_add hYs]
    ring
  refine ⟨ho.1,hid,?_⟩
  let m := fun j=>min (X j) (Y j)
  have hms : Summable m := Summable.of_nonneg_of_le (fun j=>le_min (Real.rpow_nonneg (hx j) _) (Real.rpow_nonneg (hy (j+1)) _)) (fun j=>min_le_left _ _) hXs
  have hds : Summable (fun j=>deficitTerm q (x j) (y (j+1))) := (hXs.add hYs).sub hVs
  have hh := (hms.mul_left (2-Real.rpow 2 q)).tsum_le_tsum hlocal hds
  rw [tsum_mul_left] at hh
  rw [hid]
  exact hh
end ReverseYoung
