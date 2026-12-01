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
    · cases a; cases b; rfl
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
    Summable (fun j => rpowR (x j) q) ∧ Summable (fun j => rpowR (y j) q) ∧
    energy q G=(∑' j,rpowR (x j) q)+(∑' j,rpowR (y j) q) := by
  let f : (ℕ ⊕ (ℕ ⊕ ℤ)) → ℝ := fun k => rpowR |G (oddEvenEquiv k)| q
  have hf := hG.2.comp_injective oddEvenEquiv.injective
  change Summable f at hf
  have h1 : (f ∘ Sum.inl)=fun j => rpowR (x j) q := by
    funext j; change rpowR |G (2*(j:ℤ)+1)| q=rpowR (x j) q
    rw [h.1 j,abs_of_nonneg (hx j)]
  have h2 : ((f ∘ Sum.inr) ∘ Sum.inl)=fun j => rpowR (y j) q := by
    funext j; change rpowR |G (-(2*(j:ℤ)+1))| q=rpowR (y j) q
    rw [h.2.1 j,abs_of_nonneg (hy j)]
  have h3 : ((f ∘ Sum.inr) ∘ Sum.inr)=(0:ℤ → ℝ) := by
    funext n; change rpowR |G (2*n)| q=0
    simp [h.2.2 n,Real.zero_rpow hG.1.ne']
  have hs1 := hf.comp_injective Sum.inl_injective
  have hsr := hf.comp_injective Sum.inr_injective
  have hs2 := hsr.comp_injective Sum.inl_injective
  have hs3 := hsr.comp_injective Sum.inr_injective
  rw [h1] at hs1
  rw [h2] at hs2
  refine ⟨hs1,hs2,?_⟩
  have he : (∑' k,f k)=energy q G := oddEvenEquiv.tsum_eq (fun n => rpowR |G n| q)
  rw [← he]
  have hsum := Summable.tsum_sum (show Summable (f ∘ Sum.inl) from by rw [h1]; exact hs1) hsr
  have hsum' := Summable.tsum_sum (show Summable ((f ∘ Sum.inr) ∘ Sum.inl) from by rw [h2]; exact hs2) hs3
  have hleft : (∑' j : ℕ, (f ∘ Sum.inl) j) = ∑' j : ℕ, rpowR (x j) q :=
    congrArg (fun g : ℕ → ℝ => ∑' j, g j) h1
  have hright : (∑' j : ℕ, ((f ∘ Sum.inr) ∘ Sum.inl) j) = ∑' j : ℕ, rpowR (y j) q :=
    congrArg (fun g : ℕ → ℝ => ∑' j, g j) h2
  have hzero : (∑' n : ℤ, ((f ∘ Sum.inr) ∘ Sum.inr) n) = 0 := by
    calc
      _ = ∑' n : ℤ, (0 : ℤ → ℝ) n := congrArg (fun g : ℤ → ℝ => ∑' n, g n) h3
      _ = 0 := by simp
  calc
    (∑' k, f k) = (∑' j : ℕ, (f ∘ Sum.inl) j) + (∑' k : ℕ ⊕ ℤ, (f ∘ Sum.inr) k) := hsum
    _ = (∑' j : ℕ, (f ∘ Sum.inl) j) +
        ((∑' j : ℕ, ((f ∘ Sum.inr) ∘ Sum.inl) j) + (∑' n : ℤ, ((f ∘ Sum.inr) ∘ Sum.inr) n)) :=
      congrArg (fun z : ℝ => (∑' j : ℕ, (f ∘ Sum.inl) j) + z) hsum'
    _ = _ := by rw [hleft, hright, hzero, add_zero]

set_option maxHeartbeats 1000000 in
theorem even_energy_decomposition (q : ℝ) (hq : 0<q) (U : ℤ → ℝ) (a : ℝ) (v : ℕ → ℝ)
    (ha : 0≤a) (hv : Nonnegative v) (h0 : U 0=a)
    (hp : ∀ j : ℕ, U (2*((j:ℤ)+1))=0) (hm : ∀ j : ℕ, U (-2*((j:ℤ)+1))=v j)
    (ho : ∀ n : ℤ, U (2*n+1)=0) (hs : Summable (fun j => rpowR (v j) q)) :
    MemSeq q U ∧ energy q U=rpowR a q+(∑' j,rpowR (v j) q) := by
  let f : (Unit ⊕ (ℕ ⊕ (ℕ ⊕ ℤ))) → ℝ := fun k => rpowR |U (evenOddEquiv k)| q
  have h1 : (f ∘ Sum.inl)=fun _ : Unit => rpowR a q := by
    funext u; change rpowR |U 0| q=rpowR a q; rw [h0,abs_of_nonneg ha]
  have h2 : ((f ∘ Sum.inr) ∘ Sum.inl)=(0:ℕ → ℝ) := by
    funext j; change rpowR |U (2*((j:ℤ)+1))| q=0; simp [hp j,Real.zero_rpow hq.ne']
  have h3 : (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)=fun j => rpowR (v j) q := by
    funext j; change rpowR |U (-2*((j:ℤ)+1))| q=rpowR (v j) q; rw [hm j,abs_of_nonneg (hv j)]
  have h4 : (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)=(0:ℤ → ℝ) := by
    funext n; change rpowR |U (2*n+1)| q=0; simp [ho n,Real.zero_rpow hq.ne']
  have hunit : HasSum (f ∘ Sum.inl)
      (∑ u ∈ (Finset.univ : Finset Unit), (f ∘ Sum.inl) u) := by
    apply hasSum_sum_of_ne_finset_zero
    intro u hu
    exact (hu (Finset.mem_univ u)).elim
  have hs1 : Summable (f ∘ Sum.inl) := hunit.summable
  have hs2 : Summable ((f ∘ Sum.inr) ∘ Sum.inl) := by rw [h2]; exact summable_zero
  have hs3 : Summable (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) := by rw [h3]; exact hs
  have hs4 : Summable (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) := by rw [h4]; exact summable_zero
  have hsr2 : Summable ((f ∘ Sum.inr) ∘ Sum.inr) := Summable.sum ((f ∘ Sum.inr) ∘ Sum.inr) hs3 hs4
  have hsr : Summable (f ∘ Sum.inr) := Summable.sum (f ∘ Sum.inr) hs2 hsr2
  have hf : Summable f := Summable.sum f hs1 hsr
  have hu : Summable (fun n : ℤ => rpowR |U n| q) := by
    convert hf.comp_injective evenOddEquiv.symm.injective using 1
    funext n; simp [f,Function.comp_def]
  refine ⟨⟨hq,hu⟩,?_⟩
  have he : (∑' k, f k) = energy q U :=
    evenOddEquiv.tsum_eq (fun n => rpowR |U n| q)
  rw [← he]
  have haSum : (∑' u : Unit, (f ∘ Sum.inl) u) = rpowR a q := by
    calc
      _ = ∑' _u : Unit, rpowR a q := congrArg (fun g : Unit → ℝ => ∑' u, g u) h1
      _ = _ := by simp [tsum_fintype]
  have hpSum : (∑' j : ℕ, ((f ∘ Sum.inr) ∘ Sum.inl) j) = 0 := by
    calc
      _ = ∑' j : ℕ, (0 : ℕ → ℝ) j := congrArg (fun g : ℕ → ℝ => ∑' j, g j) h2
      _ = 0 := by simp
  have hmSum : (∑' j : ℕ, (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) j) = ∑' j, rpowR (v j) q :=
    congrArg (fun g : ℕ → ℝ => ∑' j, g j) h3
  have hoSum : (∑' n : ℤ, (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) n) = 0 := by
    calc
      _ = ∑' n : ℤ, (0 : ℤ → ℝ) n := congrArg (fun g : ℤ → ℝ => ∑' n, g n) h4
      _ = 0 := by simp
  have hsum3 : (∑' k : ℕ ⊕ ℤ, ((f ∘ Sum.inr) ∘ Sum.inr) k) = ∑' j, rpowR (v j) q := by
    calc
      _ = (∑' j : ℕ, (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) j) +
          (∑' n : ℤ, (((f ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) n) := hs3.tsum_sum hs4
      _ = _ := by rw [hmSum, hoSum, add_zero]
  have hsum2 : (∑' k : ℕ ⊕ (ℕ ⊕ ℤ), (f ∘ Sum.inr) k) = ∑' j, rpowR (v j) q := by
    calc
      _ = (∑' j : ℕ, ((f ∘ Sum.inr) ∘ Sum.inl) j) +
          (∑' k : ℕ ⊕ ℤ, ((f ∘ Sum.inr) ∘ Sum.inr) k) := hs2.tsum_sum hsr2
      _ = _ := by rw [hpSum, hsum3, zero_add]
  calc
    (∑' k, f k) = (∑' u : Unit, (f ∘ Sum.inl) u) +
        (∑' k : ℕ ⊕ (ℕ ⊕ ℤ), (f ∘ Sum.inr) k) := hs1.tsum_sum hsr
    _ = _ := by rw [haSum, hsum2]

-- Full infinite-series deficit theorem, including the summability of the output.
set_option maxHeartbeats 1000000 in
theorem chain_deficit_candidate : chainDeficit := by
  intro q G x y s hq hq1 h hG hGq hs
  dsimp only
  have hx : Nonnegative x := fun j => by rw [hs.2.2.2.2.1 j]; exact sub_nonneg.mpr (hs.2.1 (Nat.le_succ j))
  have hy : Nonnegative y := fun j => by rw [hs.2.2.2.2.2 j]; exact add_nonneg (hs.1 j) (hs.1 (j+1))
  have hE := odd_energy_decomposition q G x y h hGq hx hy
  let X := fun j => rpowR (x j) q
  let Y := fun j => rpowR (y (j+1)) q
  let V := fun j => rpowR (x j+y (j+1)) q
  have hXs : Summable X := hE.1
  have hYs : Summable Y := hE.2.1.comp_injective Nat.succ_injective
  have hc : 0 ≤ 2-rpowR 2 q := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hq1.le
    rw [Real.rpow_one] at h; linarith
  have hlocal (j : ℕ) := local_deficit_candidate q (x j) (y (j+1)) hq hq1 (hx j) (hy (j+1))
  have hVle (j : ℕ) : V j ≤ X j+Y j := by
    have hh := hlocal j
    have hn : 0 ≤ min (X j) (Y j) := le_min (Real.rpow_nonneg (hx j) _) (Real.rpow_nonneg (hy (j+1)) _)
    have hp := mul_nonneg hc hn
    dsimp [deficitTerm] at hh
    dsimp [X,Y,V] at hp ⊢
    linarith
  have hVs : Summable V := Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (add_nonneg (hx j) (hy (j+1))) _) hVle (hXs.add hYs)
  have hOut := chain_output_candidate G x y s h hG hs
  have hmerge (j : ℕ) : x j+y (j+1)=s j+s (j+2) := (chain_pair_output_candidate x y s hs.2.2.2.2.1 hs.2.2.2.2.2 j).2
  have ho := even_energy_decomposition q hq (hartley (delta (-1:ℤ)) G) (y 0) (fun j=>x j+y (j+1)) (hy 0)
    (fun j=>add_nonneg (hx j) (hy (j+1))) (by rw [hOut.1,hs.2.2.2.2.2 0]) hOut.2.2.1
    (fun j => by
      change hartley (delta (-1:ℤ)) G (-2*((j:ℤ)+1)) = x j+y (j+1)
      rw [hOut.2.1 j]
      exact (hmerge j).symm) hOut.2.2.2 hVs
  have hYsum : (∑' j,rpowR (y j) q)=rpowR (y 0) q+(∑' j,Y j) := by
    simpa [Y] using hE.2.1.tsum_eq_zero_add
  have hid : energy q G-energy q (hartley (delta (-1:ℤ)) G)=(∑' j,deficitTerm q (x j) (y (j+1))) := by
    rw [hE.2.2,ho.2,hYsum]
    change (∑' j,X j)+(rpowR (y 0) q+∑' j,Y j)-(rpowR (y 0) q+∑' j,V j)=∑' j,(X j+Y j-V j)
    rw [(hXs.add hYs).tsum_sub hVs,hXs.tsum_add hYs]
    ring
  refine ⟨ho.1,hid,?_⟩
  let m := fun j=>min (X j) (Y j)
  have hms : Summable m := Summable.of_nonneg_of_le (fun j=>le_min (Real.rpow_nonneg (hx j) _) (Real.rpow_nonneg (hy (j+1)) _)) (fun j=>min_le_left _ _) hXs
  have hds : Summable (fun j=>deficitTerm q (x j) (y (j+1))) := (hXs.add hYs).sub hVs
  have hh := (hms.mul_left (2-rpowR 2 q)).tsum_le_tsum hlocal hds
  rw [tsum_mul_left] at hh
  rw [hid]
  exact hh
end ReverseYoung
