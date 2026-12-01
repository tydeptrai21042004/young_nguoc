import ReverseYoung.Hartley.GeometricWitness

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

-- Scaling of the energy is valid even for a divergent r-series.
theorem extended_energy_scale_candidate {ι : Type*} (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c) (F : ι → ℝ) :
    extendedEnergy p (fun n => c*F n)=ENNReal.ofReal (rpowR c p)*extendedEnergy p F := by
  unfold extendedEnergy
  simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg hc p)]
  rw [ENNReal.tsum_mul_left]

theorem extended_norm_scale_candidate {ι : Type*} (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c) (F : ι → ℝ) :
    extendedNorm p (fun n => c*F n)=ENNReal.ofReal c*extendedNorm p F := by
  unfold extendedNorm
  rw [extended_energy_scale_candidate p c hp hc,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc p) (by positivity),
    ← Real.rpow_mul hc,show p*(1/p)=1 by field_simp [hp.ne'],Real.rpow_one]

theorem weighted_norm_factor_candidate (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (F : ℤ → ℝ) :
    weightedNorm h p F=ENNReal.ofReal (rpowR h (1/p))*extendedNorm p F := by
  unfold weightedNorm extendedNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg hh.le (by positivity)]

theorem weighted_mem_candidate (h p : ℝ) (hh : 0 < h) (F : ℤ → ℝ) (hF : MemSeq p F) : MemWeighted h p F :=
  ⟨hh,hF.1,hF.2.mul_left h⟩

theorem weighted_quotient_candidate (h p q r : ℝ) (hh : 0 < h) (he : Interior p q r)
    (F G : ℤ → ℝ) (hFG : Eligible p q F G) :
    weightedNorm h r (hartleyH h F G)/(weightedNorm h p F*weightedNorm h q G)=quotient hartley p q r F G := by
  have hs : rpowR h (1/r)*h=rpowR h (1/p)*rpowR h (1/q) := by
    calc
      _ = rpowR h (1/r)*rpowR h 1 := by rw [Real.rpow_one]
      _ = rpowR h (1/r+1) := by rw [Real.rpow_add hh]
      _ = rpowR h (1/p+1/q) := by rw [he.relation]; congr 1; ring
      _ = _ := Real.rpow_add hh _ _
  have hp := Real.rpow_pos_of_pos hh (1/p)
  have hq := Real.rpow_pos_of_pos hh (1/q)
  let K := ENNReal.ofReal (rpowR h (1/p)*rpowR h (1/q))
  have hk0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hp hq)).ne'
  have hkt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [weighted_norm_factor_candidate h r hh he.hr,weighted_norm_factor_candidate h p hh he.hp,
    weighted_norm_factor_candidate h q hh he.hq]
  unfold hartleyH
  rw [extended_norm_scale_candidate r h he.hr hh.le]
  have hleft : ENNReal.ofReal (rpowR h (1/r))*(ENNReal.ofReal h*extendedNorm r (hartley F G))=
      K*extendedNorm r (hartley F G) := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),hs]
  have hright : (ENNReal.ofReal (rpowR h (1/p))*extendedNorm p F)*(ENNReal.ofReal (rpowR h (1/q))*extendedNorm q G)=
      K*(extendedNorm p F*extendedNorm q G) := by
    dsimp [K]; rw [ENNReal.ofReal_mul hp.le]; ac_rfl
  rw [hleft,hright]
  unfold quotient
  rw [ENNReal.mul_div_mul_left _ _ hk0 hkt]

theorem weighted_optimal_witness_candidate (h p q r : ℝ) (hh : 0 < h) (he : Interior p q r)
    (F G : ℤ → ℝ) (hFG : Eligible p q F G) : weightedOptimal h p q r ≤ quotient hartley p q r F G := by
  rw [← weighted_quotient_candidate h p q r hh he F G hFG]
  apply sInf_le
  exact ⟨F,G,weighted_mem_candidate h p hh F hFG.1,weighted_mem_candidate h q hh G hFG.2.1,
    hFG.2.2.1,hFG.2.2.2.1,hFG.2.2.2.2.1,hFG.2.2.2.2.2,rfl⟩

theorem finite_quotient_candidate {ι : Type*} (T : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (p q r : ℝ)
    (F G : ι → ℝ) (hFG : Eligible p q F G) (hT : MemSeq r (T F G)) :
    quotient T p q r F G=ENNReal.ofReal (quasiNorm r (T F G)/(quasiNorm p F*quasiNorm q G)) := by
  have hp := norm_positive_candidate hFG.1 hFG.2.2.2.2.1
  have hq := norm_positive_candidate hFG.2.1 hFG.2.2.2.2.2
  unfold quotient
  rw [extendedNorm_of_mem_candidate hT,extendedNorm_of_mem_candidate hFG.1,extendedNorm_of_mem_candidate hFG.2.1,
    ← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_div_of_pos (mul_pos hp hq)]

theorem four_input_energy_candidate (p t : ℝ) (hp : 0 < p) (ht : 0 < t) :
    MemSeq p (fourInput t) ∧ energy p (fourInput t)=2*rpowR t p+1+rpowR (1+2*t) p := by
  classical
  have h := energy_finite_support p hp (fourInput t) ({-3,-1,1,3}:Finset ℤ) (by
    intro n hn
    have h1 : n ≠ -3 := by intro he; apply hn; simp [he]
    have h2 : n ≠ -1 := by intro he; apply hn; simp [he]
    have h3 : n ≠ 1 := by intro he; apply hn; simp [he]
    have h4 : n ≠ 3 := by intro he; apply hn; simp [he]
    simp [fourInput,delta,h1,h2,h3,h4])
  refine ⟨h.1,?_⟩
  rw [h.2]
  norm_num [fourInput,delta,Real.one_rpow,abs_of_nonneg ht.le,abs_of_nonneg (show 0≤1+2*t by linarith)] <;> ring

theorem four_output_energy_candidate (p t : ℝ) (hp : 0 < p) (ht : 0 < t) :
    MemSeq p (fourOutput t) ∧ energy p (fourOutput t)=rpowR t p+rpowR (1+t) p+rpowR (1+2*t) p := by
  classical
  have h := energy_finite_support p hp (fourOutput t) ({-4,-2,0}:Finset ℤ) (by
    intro n hn
    have h1 : n ≠ -4 := by intro he; apply hn; simp [he]
    have h2 : n ≠ -2 := by intro he; apply hn; simp [he]
    have h3 : n ≠ 0 := by intro he; apply hn; simp [he]
    simp [fourOutput,delta,h1,h2,h3])
  refine ⟨h.1,?_⟩
  rw [h.2]
  norm_num [fourOutput,delta,abs_of_nonneg ht.le,abs_of_nonneg (show 0≤1+t by linarith),abs_of_nonneg (show 0≤1+2*t by linarith)] <;> ring

theorem four_bound_candidate : fourBound := by
  intro h p q r t hh he ht
  let F := delta (-1:ℤ)
  let G := fourInput t
  have hF := delta_eligible_candidate (-1:ℤ) p q he.hp he.hq
  have hGin := four_input_energy_candidate q t he.hq ht
  have hGn : Nonnegative G := by
    have hd (k n : ℤ) : 0 ≤ delta k n := by
      classical
      unfold delta
      split <;> norm_num
    have ht2 : 0 ≤ 1+2*t := by linarith
    intro n
    change 0 ≤ t*delta (-3:ℤ) n+(1+2*t)*delta (-1:ℤ) n+delta (1:ℤ) n+t*delta (3:ℤ) n
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg ht.le (hd _ _))
      (mul_nonneg ht2 (hd _ _))) (hd _ _)) (mul_nonneg ht.le (hd _ _))
  have hG0 : G ≠ 0 := by
    intro hz; have hv := congrFun hz (1:ℤ); norm_num [G,fourInput,delta] at hv
  have hFG : Eligible p q F G := ⟨hF.1,hGin.1,hF.2.2.1,hGn,hF.2.2.2.2.1,hG0⟩
  have ho := four_output_energy_candidate r t he.hr ht
  have hOut : hartley F G = fourOutput t := four_point_candidate t ht
  have hT : MemSeq r (hartley F G) := hOut.symm ▸ ho.1
  have hb := weighted_optimal_witness_candidate h p q r hh he F G hFG
  rw [finite_quotient_candidate hartley p q r F G hFG hT] at hb
  have hFn : quasiNorm p F=1 := by
    have hz := (delta_mem_candidate (-1:ℤ) p he.hp).2
    rw [extendedNorm_of_mem_candidate hF.1] at hz
    exact (ENNReal.ofReal_eq_one.mp hz)
  rw [hFn,one_mul,hOut] at hb
  unfold quasiNorm at hb
  rw [ho.2,hGin.2] at hb
  exact hb

theorem geometric_bound_candidate : geometricBounds := by
  intro h p q r t hh he ht ht1
  let F := delta (-1:ℤ)
  let x : ℕ → ℝ := fun j => (1-t)*t^j
  let y : ℕ → ℝ := fun j => (1+t)*t^j
  let G := oddSequence x y
  have hF := delta_eligible_candidate (-1:ℤ) p q he.hp he.hq
  have hGin := geometric_input_candidate q t he.hq ht ht1
  have hGout := geometric_output_candidate r t he.hr ht ht1
  have hGn : Nonnegative G := by
    intro n
    dsimp [G,oddSequence]
    rcases oddEvenEquiv.symm n with j|j
    · change 0 ≤ (1-t)*t^j
      exact mul_nonneg (sub_nonneg.mpr ht1.le) (pow_nonneg ht.le j)
    · rcases j with j|j
      · change 0 ≤ (1+t)*t^j
        exact mul_nonneg (by linarith) (pow_nonneg ht.le j)
      · exact le_rfl
  have hG0 : G ≠ 0 := by
    intro hz
    have hh0 := (odd_sequence_data_candidate x y).2.1 0
    change G (-1)=y 0 at hh0
    rw [hz] at hh0
    simp [y] at hh0
    linarith
  have hFG : Eligible p q F G := ⟨hF.1,hGin.1,hF.2.2.1,hGn,hF.2.2.2.2.1,hG0⟩
  have hb := weighted_optimal_witness_candidate h p q r hh he F G hFG
  rw [finite_quotient_candidate hartley p q r F G hFG hGout.1] at hb
  have hFn : quasiNorm p F=1 := by
    have hz := (delta_mem_candidate (-1:ℤ) p he.hp).2
    rw [extendedNorm_of_mem_candidate hF.1] at hz
    exact ENNReal.ofReal_eq_one.mp hz
  rw [hFn,one_mul] at hb
  unfold quasiNorm at hb
  rw [hGout.2,hGin.2] at hb
  exact hb
end ReverseYoung
