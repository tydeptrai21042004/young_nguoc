import ReverseYoung.Hartley.ChainSeries
import ReverseYoung.Convolution.Optimality

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

-- Define the integer sequence on the disjoint odd-positive, odd-negative,
-- and even coordinates. The even coordinates are exactly zero.
noncomputable def oddSequence (x y : ℕ → ℝ) : ℤ → ℝ :=
  fun n => Sum.elim x (Sum.elim y (fun _ : ℤ => 0)) (oddEvenEquiv.symm n)

theorem odd_sequence_data_candidate (x y : ℕ → ℝ) : OddData (oddSequence x y) x y := by
  refine ⟨?_,?_,?_⟩
  · intro j
    change oddSequence x y (oddEvenEquiv (Sum.inl j))=x j
    simp [oddSequence]
  · intro j
    change oddSequence x y (oddEvenEquiv (Sum.inr (Sum.inl j)))=y j
    simp [oddSequence]
  · intro n
    change oddSequence x y (oddEvenEquiv (Sum.inr (Sum.inr n)))=0
    simp [oddSequence]

theorem odd_sequence_mem_candidate (p : ℝ) (hp : 0 < p) (x y : ℕ → ℝ)
    (hx : Nonnegative x) (hy : Nonnegative y)
    (hxs : Summable (fun j => Real.rpow (x j) p)) (hys : Summable (fun j => Real.rpow (y j) p)) :
    MemSeq p (oddSequence x y) := by
  let f : (ℕ ⊕ (ℕ ⊕ ℤ)) → ℝ := fun k => Real.rpow |Sum.elim x (Sum.elim y (fun _ : ℤ => 0)) k| p
  have h1 : Summable (f ∘ Sum.inl) := by simpa [f,Function.comp_def,abs_of_nonneg (hx _)] using hxs
  have h2 : Summable ((f ∘ Sum.inr) ∘ Sum.inl) := by simpa [f,Function.comp_def,abs_of_nonneg (hy _)] using hys
  have h3 : Summable ((f ∘ Sum.inr) ∘ Sum.inr) := by simp [f,Function.comp_def,Real.zero_rpow hp.ne']
  have hf := h1.sum (h2.sum h3)
  refine ⟨hp,?_⟩
  exact hf.comp_injective oddEvenEquiv.symm.injective

theorem geometric_power_sum_candidate (p t c : ℝ) (hp : 0 < p) (ht : 0 < t) (ht1 : t < 1) (hc : 0 ≤ c) :
    Summable (fun j : ℕ => Real.rpow (c*t^j) p) ∧
    (∑' j : ℕ, Real.rpow (c*t^j) p) = Real.rpow c p/(1-Real.rpow t p) := by
  have htp : 0 < Real.rpow t p := Real.rpow_pos_of_pos ht _
  have htq : Real.rpow t p < 1 := Real.rpow_lt_one ht.le ht1 hp
  have heq (j : ℕ) : Real.rpow (c*t^j) p = Real.rpow c p*(Real.rpow t p)^j := by
    rw [Real.mul_rpow hc (pow_nonneg ht.le _)]
    congr 1
    rw [← Real.rpow_natCast_mul ht.le j p,← Real.rpow_mul_natCast ht.le p j]
    congr 1
    ring
  simp_rw [heq]
  refine ⟨(summable_geometric_of_lt_one htp.le htq).mul_left _,?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one htp.le htq,div_eq_mul_inv]

-- A geometric sequence gives a globally admissible cancellation chain.
theorem geometric_chain_candidate (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ChainParam (fun j => (1-t)*t^j) (fun j => (1+t)*t^j) (fun j => t^j) := by
  have hs := summable_geometric_of_lt_one ht.le ht1
  refine ⟨fun j => pow_nonneg ht.le j,?_,hs,hs.tendsto_atTop_zero,?_,?_⟩
  · apply antitone_nat_of_succ_le
    intro j
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ht.le j) ht1.le
  · intro j; rw [pow_succ]; ring
  · intro j; rw [pow_succ]; ring

theorem geometric_input_candidate (p t : ℝ) (hp : 0 < p) (ht : 0 < t) (ht1 : t < 1) :
    let x : ℕ → ℝ := fun j => (1-t)*t^j
    let y : ℕ → ℝ := fun j => (1+t)*t^j
    let G := oddSequence x y
    MemSeq p G ∧ energy p G=(Real.rpow (1-t) p+Real.rpow (1+t) p)/(1-Real.rpow t p) := by
  dsimp only
  let x : ℕ → ℝ := fun j => (1-t)*t^j
  let y : ℕ → ℝ := fun j => (1+t)*t^j
  have hx : Nonnegative x := fun j => mul_nonneg (sub_nonneg.mpr ht1.le) (pow_nonneg ht.le j)
  have hy : Nonnegative y := fun j => mul_nonneg (by linarith) (pow_nonneg ht.le j)
  have hxs := geometric_power_sum_candidate p t (1-t) hp ht ht1 (sub_nonneg.mpr ht1.le)
  have hys := geometric_power_sum_candidate p t (1+t) hp ht ht1 (by linarith)
  have hm := odd_sequence_mem_candidate p hp x y hx hy hxs.1 hys.1
  have he := odd_energy_decomposition p (oddSequence x y) x y (odd_sequence_data_candidate x y) hm hx hy
  change MemSeq p (oddSequence x y) ∧ energy p (oddSequence x y)=_
  refine ⟨hm,?_⟩
  rw [he.2.2,hxs.2,hys.2,add_div]

theorem geometric_output_candidate (p t : ℝ) (hp : 0 < p) (ht : 0 < t) (ht1 : t < 1) :
    let x : ℕ → ℝ := fun j => (1-t)*t^j
    let y : ℕ → ℝ := fun j => (1+t)*t^j
    let G := oddSequence x y
    let U := hartley (delta (-1:ℤ)) G
    MemSeq p U ∧ energy p U=Real.rpow (1+t) p+Real.rpow (1+t^2) p/(1-Real.rpow t p) := by
  dsimp only
  let x : ℕ → ℝ := fun j => (1-t)*t^j
  let y : ℕ → ℝ := fun j => (1+t)*t^j
  let G := oddSequence x y
  let U := hartley (delta (-1:ℤ)) G
  have hp1 := (geometric_input_candidate 1 t (by norm_num) ht ht1).1
  have hc := geometric_chain_candidate t ht ht1
  have ho := chain_output_candidate G x y (fun j => t^j) (odd_sequence_data_candidate x y) hp1 hc
  have hs := geometric_power_sum_candidate p t (1+t^2) hp ht ht1 (by positivity)
  have hmerge (j : ℕ) : U (-2*((j:ℤ)+1))=(1+t^2)*t^j := by
    change hartley (delta (-1:ℤ)) G (-2*((j:ℤ)+1))=_
    rw [ho.2.1 j,pow_add]; ring
  have hzero : U 0=1+t := by simpa using ho.1
  have he := even_energy_decomposition p hp U (1+t) (fun j => (1+t^2)*t^j) (by positivity)
    (fun j => by positivity) hzero ho.2.2.1 hmerge ho.2.2.2 hs.1
  change MemSeq p U ∧ energy p U=_
  exact ⟨he.1,he.2.trans (congrArg (fun z => Real.rpow (1+t) p+z) hs.2)⟩

theorem chain_deficit_sharp_candidate : chainDeficitSharp := by
  intro q c hq hq1 hbound
  let t := Real.sqrt 2-1
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hsqrt := Real.sqrt_nonneg (2:ℝ)
  have ht : 0 < t := by dsimp [t]; nlinarith
  have ht1 : t < 1 := by dsimp [t]; nlinarith
  let x : ℕ → ℝ := fun j => (1-t)*t^j
  let y : ℕ → ℝ := fun j => (1+t)*t^j
  let G := oddSequence x y
  have hG1 := (geometric_input_candidate 1 t (by norm_num) ht ht1).1
  have hGq := (geometric_input_candidate q t hq ht ht1).1
  have hc := geometric_chain_candidate t ht ht1
  have hdata := odd_sequence_data_candidate x y
  have hxy (j : ℕ) : x j=y (j+1) := by
    dsimp [x,y]
    have hh : t^2+2*t=1 := sharp_geometric_ratio_candidate
    rw [pow_succ]
    linear_combination -(t^j)*hh
  have hseries := chain_deficit_candidate q G x y (fun j => t^j) hq hq1 hdata hG1 hGq hc
  have hineq := hbound G x y (fun j => t^j) hdata hG1 hGq hc
  have hxs := (geometric_power_sum_candidate q t (1-t) hq ht ht1 (sub_nonneg.mpr ht1.le)).1
  have hsumpos : 0 < ∑' j : ℕ, Real.rpow (x j) q := by
    have hp : 0 < Real.rpow (x 0) q := Real.rpow_pos_of_pos (by dsimp [x]; simpa using sub_pos.mpr ht1) _
    exact hp.trans_le (hxs.le_tsum 0 (fun j _ => Real.rpow_nonneg (by dsimp [x]; positivity) _))
  have hmin (j : ℕ) : min (Real.rpow (x j) q) (Real.rpow (y (j+1)) q)=Real.rpow (x j) q := by rw [← hxy j,min_self]
  have hdef (j : ℕ) : deficitTerm q (x j) (y (j+1))=(2-Real.rpow 2 q)*Real.rpow (x j) q := by
    rw [← hxy j]
    exact deficit_equal_candidate q (x j) (by dsimp [x]; positivity)
  simp_rw [hmin] at hineq
  rw [hseries.2.1] at hineq
  simp_rw [hdef] at hineq
  rw [tsum_mul_left] at hineq
  exact (mul_le_mul_right₀ hsumpos).1 hineq
end ReverseYoung
