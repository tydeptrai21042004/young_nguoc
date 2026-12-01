import ReverseYoung.Hartley.WeightedWitness

open scoped BigOperators ENNReal
open Filter
namespace ReverseYoung
open Statement

-- A single exceptional boundary value followed by a geometric tail.
noncomputable def boundaryS (a t : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => a*t^j
noncomputable def boundaryX (a t : ℝ) (j : ℕ) : ℝ := boundaryS a t j-boundaryS a t (j+1)
noncomputable def boundaryY (a t : ℝ) (j : ℕ) : ℝ := boundaryS a t j+boundaryS a t (j+1)

theorem prepend_summable_candidate (f : ℕ → ℝ) (hf : Summable (fun j : ℕ => f (j+1))) :
    Summable f ∧ (∑' j,f j)=f 0+(∑' j,f (j+1)) := by
  have h : Summable f := (summable_nat_add_iff (f := f) 1).2 hf
  exact ⟨h,h.tsum_eq_zero_add⟩

theorem boundary_chain_candidate (a t : ℝ) (ha : 0<a) (ha1 : a≤1) (ht : 0<t) (ht1 : t<1) :
    ChainParam (boundaryX a t) (boundaryY a t) (boundaryS a t) := by
  have hs : Nonnegative (boundaryS a t) := by
    intro j; cases j <;> simp [boundaryS] <;> positivity
  have hmono : Antitone (boundaryS a t) := by
    apply antitone_nat_of_succ_le
    intro j
    cases j with
    | zero => simpa [boundaryS] using ha1
    | succ j =>
      change a * t^(j+1) ≤ a * t^j
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg ha.le (pow_nonneg ht.le j)) ht1.le
  have hsumtail : Summable (fun j : ℕ => boundaryS a t (j+1)) := by
    simpa only [boundaryS] using (summable_geometric_of_lt_one ht.le ht1).mul_left a
  have hsum : Summable (boundaryS a t) :=
    (prepend_summable_candidate (boundaryS a t) hsumtail).1
  exact ⟨hs,hmono,hsum,hsum.tendsto_atTop_zero,fun j => rfl,fun j => rfl⟩

theorem boundary_input_candidate (p a t : ℝ) (hp : 0<p) (ha : 0<a) (ha1 : a≤1) (ht : 0<t) (ht1 : t<1) :
    let G := oddSequence (boundaryX a t) (boundaryY a t)
    MemSeq p G ∧ energy p G=rpowR (1-a) p+rpowR (1+a) p+
      rpowR a p*(rpowR (1-t) p+rpowR (1+t) p)/(1-rpowR t p) := by
  dsimp only
  let x := boundaryX a t
  let y := boundaryY a t
  have hc := boundary_chain_candidate a t ha ha1 ht ht1
  have hx : Nonnegative x := fun j => sub_nonneg.mpr (hc.2.1 (Nat.le_succ j))
  have hy : Nonnegative y := fun j => add_nonneg (hc.1 j) (hc.1 (j+1))
  have hxt (j : ℕ) : x (j+1)=a*(1-t)*t^j := by simp [x,boundaryX,boundaryS,pow_succ] <;> ring
  have hyt (j : ℕ) : y (j+1)=a*(1+t)*t^j := by simp [y,boundaryY,boundaryS,pow_succ] <;> ring
  have hxs := geometric_power_sum_candidate p t (a*(1-t)) hp ht ht1 (mul_nonneg ha.le (sub_nonneg.mpr ht1.le))
  have hys := geometric_power_sum_candidate p t (a*(1+t)) hp ht ht1 (mul_nonneg ha.le (by linarith))
  have hxsum := prepend_summable_candidate (fun j => rpowR (x j) p) (by simpa only [hxt] using hxs.1)
  have hysum := prepend_summable_candidate (fun j => rpowR (y j) p) (by simpa only [hyt] using hys.1)
  have hm := odd_sequence_mem_candidate p hp x y hx hy hxsum.1 hysum.1
  have he := odd_energy_decomposition p (oddSequence x y) x y (odd_sequence_data_candidate x y) hm hx hy
  refine ⟨hm,?_⟩
  rw [he.2.2,hxsum.2,hysum.2]
  simp_rw [hxt,hyt]
  rw [hxs.2,hys.2,Real.mul_rpow ha.le (sub_nonneg.mpr ht1.le),Real.mul_rpow ha.le (by linarith : 0≤1+t)]
  simp [x,y,boundaryX,boundaryY,boundaryS] <;> ring

theorem boundary_output_candidate (p a t : ℝ) (hp : 0<p) (ha : 0<a) (ha1 : a≤1) (ht : 0<t) (ht1 : t<1) :
    let G := oddSequence (boundaryX a t) (boundaryY a t)
    let U := hartley (delta (-1:ℤ)) G
    MemSeq p U ∧ energy p U=rpowR (1+a) p+rpowR (1+a*t) p+
      rpowR a p*rpowR (1+t^2) p/(1-rpowR t p) := by
  dsimp only
  let x := boundaryX a t
  let y := boundaryY a t
  let G := oddSequence x y
  let U := hartley (delta (-1:ℤ)) G
  have hc := boundary_chain_candidate a t ha ha1 ht ht1
  have hm := (boundary_input_candidate 1 a t (by norm_num) ha ha1 ht ht1).1
  have ho := chain_output_candidate G x y (boundaryS a t) (odd_sequence_data_candidate x y) hm hc
  let v : ℕ → ℝ := fun j => boundaryS a t j+boundaryS a t (j+2)
  have hv : Nonnegative v := fun j => add_nonneg (hc.1 j) (hc.1 (j+2))
  have hvt (j : ℕ) : v (j+1)=a*(1+t^2)*t^j := by
    simp only [v,boundaryS]; rw [pow_add]; ring
  have hs := geometric_power_sum_candidate p t (a*(1+t^2)) hp ht ht1 (by positivity)
  have hsum := prepend_summable_candidate (fun j => rpowR (v j) p) (by simpa only [hvt] using hs.1)
  have hzero : U 0=1+a := by simpa [boundaryS] using ho.1
  have he := even_energy_decomposition p hp U (1+a) v (by positivity) hv hzero ho.2.2.1 ho.2.1 ho.2.2.2 hsum.1
  refine ⟨he.1,?_⟩
  rw [he.2,hsum.2]
  simp_rw [hvt]
  rw [hs.2,Real.mul_rpow ha.le (by positivity : 0≤1+t^2)]
  simp [v,boundaryS] <;> ring

theorem boundary_bound_candidate : boundaryBounds := by
  intro h p q r a t hh he ha ha1 ht ht1
  let F := delta (-1:ℤ)
  let x := boundaryX a t
  let y := boundaryY a t
  let G := oddSequence x y
  have hc := boundary_chain_candidate a t ha ha1 ht ht1
  have hx : Nonnegative x := fun j => sub_nonneg.mpr (hc.2.1 (Nat.le_succ j))
  have hy : Nonnegative y := fun j => add_nonneg (hc.1 j) (hc.1 (j+1))
  have hD := delta_eligible_candidate (-1:ℤ) p q he.hp he.hq
  have hGin := boundary_input_candidate q a t he.hq ha ha1 ht ht1
  have hGout := boundary_output_candidate r a t he.hr ha ha1 ht ht1
  have hGn : Nonnegative G := by
    intro n
    dsimp [G,oddSequence]
    rcases oddEvenEquiv.symm n with j|j
    · exact hx j
    · rcases j with j|j
      · exact hy j
      · exact le_rfl
  have hG0 : G≠0 := by
    intro hz
    have hv := (odd_sequence_data_candidate x y).2.1 0
    change G (-1)=y 0 at hv
    rw [hz] at hv
    simp [y,boundaryY,boundaryS] at hv
    linarith
  have hFG : Eligible p q F G := ⟨hD.1,hGin.1,hD.2.2.1,hGn,hD.2.2.2.2.1,hG0⟩
  have hb := weighted_optimal_witness_candidate h p q r hh he F G hFG
  rw [finite_quotient_candidate hartley p q r F G hFG hGout.1] at hb
  have hFn : quasiNorm p F=1 := by
    have hz := (delta_mem_candidate (-1:ℤ) p he.hp).2
    rw [extendedNorm_of_mem_candidate hD.1] at hz
    exact ENNReal.ofReal_eq_one.mp hz
  rw [hFn,one_mul] at hb
  unfold quasiNorm at hb
  rw [hGout.2,hGin.2] at hb
  exact hb
end ReverseYoung
