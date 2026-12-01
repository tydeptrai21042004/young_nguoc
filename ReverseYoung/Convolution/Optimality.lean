import ReverseYoung.Convolution.Transfer

open scoped ENNReal BigOperators
namespace ReverseYoung
open Statement

theorem delta_mem_candidate {ι : Type*} (k : ι) (p : ℝ) (hp : 0 < p) :
    MemSeq p (delta k) ∧ extendedNorm p (delta k)=1 := by
  classical
  obtain ⟨hm,he⟩ := energy_finite_support p hp (delta k) {k} (by intro i hi; simp [delta,show i≠k from by simpa using hi])
  refine ⟨hm,?_⟩
  unfold extendedNorm
  rw [extendedEnergy_eq_of_mem hm,he]
  simp [delta,Real.one_rpow]

theorem delta_eligible_candidate {ι : Type*} (k : ι) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Eligible p q (delta k) (delta k) := by
  classical
  have hn : Nonnegative (delta k) := by intro i; unfold delta; split <;> norm_num
  have hz : delta k ≠ 0 := by intro h; have hh := congrFun h k; simp [delta] at hh
  exact ⟨(delta_mem_candidate k p hp).1,(delta_mem_candidate k q hq).1,hn,hn,hz,hz⟩

theorem optimal_lower_candidate {ι : Type*} (T : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p q r : ℝ) (c : ℝ≥0∞) (h : ∀ F G, Eligible p q F G → c ≤ quotient T p q r F G) :
    c ≤ optimal T p q r := by
  apply le_sInf
  rintro v ⟨F,G,hFG,rfl⟩
  exact h F G hFG

theorem optimal_upper_candidate {ι : Type*} (T : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p q r : ℝ) (F G : ι → ℝ) (h : Eligible p q F G) :
    optimal T p q r ≤ quotient T p q r F G := by
  apply sInf_le
  exact ⟨F,G,h,rfl⟩

theorem eligible_denominator_candidate {ι : Type*} {p q : ℝ} {F G : ι → ℝ} (h : Eligible p q F G) :
    extendedNorm p F*extendedNorm q G ≠ 0 ∧ extendedNorm p F*extendedNorm q G ≠ ⊤ := by
  have hp := norm_positive_candidate h.1 h.2.2.2.2.1
  have hq := norm_positive_candidate h.2.1 h.2.2.2.2.2
  rw [extendedNorm_of_mem_candidate h.1,extendedNorm_of_mem_candidate h.2.1,← ENNReal.ofReal_mul hp.le]
  exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos hp hq)).ne',ENNReal.ofReal_ne_top⟩

theorem quotient_ge_one_candidate {ι : Type*} (T : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p q r : ℝ) (F G : ι → ℝ) (h : Eligible p q F G)
    (hbound : extendedNorm p F*extendedNorm q G ≤ extendedNorm r (T F G)) :
    1 ≤ quotient T p q r F G := by
  obtain ⟨h0,ht⟩ := eligible_denominator_candidate h
  unfold quotient
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)]
  simpa using hbound

theorem ordinary_optimal_candidate : ordinaryOptimal := by
  intro d p q r h
  apply le_antisymm
  · have hu := optimal_upper_candidate (conv (G := Lattice d)) p q r (delta 0) (delta 0) (delta_eligible_candidate (0:Lattice d) p q h.hp h.hq)
    have hc : conv (delta (0:Lattice d)) (delta 0)=delta 0 := by
      funext n; rw [conv_delta_left_candidate,sub_zero]
    unfold quotient at hu
    rw [hc,(delta_mem_candidate (0:Lattice d) p h.hp).2,(delta_mem_candidate (0:Lattice d) q h.hq).2,(delta_mem_candidate (0:Lattice d) r h.hr).2] at hu
    simpa using hu
  · apply optimal_lower_candidate
    intro F G hFG
    exact quotient_ge_one_candidate conv p q r F G hFG (reverse_young_candidate d p q r h F G hFG)

-- Concavity works on the complete countable lattice; no truncation of the output.
theorem convex_mix_energy_candidate {G : Type*} [AddCommGroup G] (r α : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (B : G → ℝ) (hB : Nonnegative B) :
    extendedEnergy r B ≤ extendedEnergy r (fun n => (1-α)*B n+α*B (-n)) := by
  have hc := Real.concaveOn_rpow hr.le hr1
  have hpoint (n : G) : ENNReal.ofReal (1-α)*ENNReal.ofReal (rpowR |B n| r) +
      ENNReal.ofReal α*ENNReal.ofReal (rpowR |B (-n)| r) ≤
      ENNReal.ofReal (rpowR |(1-α)*B n+α*B (-n)| r) := by
    have hh := hc.2 (show B n ∈ Set.Ici 0 from hB n) (show B (-n) ∈ Set.Ici 0 from hB (-n))
      (sub_nonneg.mpr hα1) hα (by ring : 1-α+α=1)
    simp only [smul_eq_mul] at hh
    have hmix : 0 ≤ (1-α)*B n+α*B (-n) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (hB n)) (mul_nonneg hα (hB (-n)))
    rw [abs_of_nonneg (hB n),abs_of_nonneg (hB (-n)),abs_of_nonneg hmix,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1),← ENNReal.ofReal_mul hα,
      ← ENNReal.ofReal_add
        (mul_nonneg (sub_nonneg.mpr hα1) (Real.rpow_nonneg (hB n) r))
        (mul_nonneg hα (Real.rpow_nonneg (hB (-n)) r))]
    exact ENNReal.ofReal_le_ofReal hh
  have hs := ENNReal.tsum_le_tsum hpoint
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left] at hs
  let e : G ≃ G := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  rw [show (∑' n:G, ENNReal.ofReal (rpowR |B (-n)| r))=extendedEnergy r B from e.tsum_eq (fun n => ENNReal.ofReal (rpowR |B n| r)),
    show (∑' n:G, ENNReal.ofReal (rpowR |B n| r))=extendedEnergy r B from rfl,
    ← add_mul,← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα,show 1-α+α=1 by ring,ENNReal.ofReal_one,one_mul] at hs
  exact hs

theorem convex_mixing_candidate : convexMixing := by
  intro d p q r α h hα hα1
  apply le_antisymm
  · have hu := optimal_upper_candidate (mix (G := Lattice d) α) p q r (delta 0) (delta 0) (delta_eligible_candidate (0:Lattice d) p q h.hp h.hq)
    have hc : mix α (delta (0:Lattice d)) (delta 0)=delta 0 := by
      classical
      funext n
      simp only [mix,conv_delta_left_candidate,sub_zero]
      by_cases hn : n=0
      · simp [hn,delta]
      · have hneg : -n ≠ 0 := by simpa using hn
        simp [delta,hn,hneg]
    unfold quotient at hu
    rw [hc,(delta_mem_candidate (0:Lattice d) p h.hp).2,(delta_mem_candidate (0:Lattice d) q h.hq).2,(delta_mem_candidate (0:Lattice d) r h.hr).2] at hu
    simpa using hu
  · apply optimal_lower_candidate
    intro F G hFG
    apply quotient_ge_one_candidate _ p q r F G hFG
    have he := convex_mix_energy_candidate r α h.hr h.hr1 hα hα1 (conv F G) (conv_nonnegative hFG.2.2.1 hFG.2.2.2.1)
    exact (reverse_young_candidate d p q r h F G hFG).trans (ENNReal.rpow_le_rpow he (one_div_nonneg.mpr h.hr.le))

-- The actual two-point example, checked at all integer coordinates.
theorem reflection_example_output_candidate :
    mix (3/2) (delta (0:ℤ)) reflectionExampleInput = (fun n => (4/3:ℝ)*delta (-1:ℤ) n) := by
  funext n
  simp only [mix,conv_delta_left_candidate,sub_zero]
  by_cases hp : n=1
  · subst n; norm_num [reflectionExampleInput,delta]
  by_cases hm : n = -1
  · subst n; norm_num [reflectionExampleInput,delta]
  have hnp : -n ≠ 1 := by omega
  have hnm : -n ≠ -1 := by omega
  simp [reflectionExampleInput,delta,hp,hm,hnp,hnm]
theorem reflection_example_candidate : reflectionExample := by
  refine ⟨reflection_example_output_candidate,?_⟩
  unfold mConst
  norm_num only [show (1:ℝ)+2⁻¹=3/2 by norm_num,show (1:ℝ)-2⁻¹=1/2 by norm_num,show (1:ℝ)/(3/5)=5/3 by norm_num]
  have hf : rpowR (1/2:ℝ) (3/5)=rpowR (3/2:ℝ) (3/5)*rpowR 3 (-3/5) := by
    rw [show (-3/5:ℝ)= -(3/5) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤3) (3/5),← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num : (0:ℝ)≤3/2) (by norm_num : (0:ℝ)≤3) (3/5)]
    norm_num
  rw [hf,show rpowR (3/2:ℝ) (3/5)+rpowR (3/2:ℝ) (3/5)*rpowR 3 (-3/5)=rpowR (3/2:ℝ) (3/5)*(1+rpowR 3 (-3/5)) by ring,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
  norm_num [Real.rpow_one] <;> ring
end ReverseYoung
