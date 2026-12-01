import ReverseYoung.Hartley.Scaling

open scoped ENNReal
namespace ReverseYoung
open Statement

-- Strict endpoint value: the two positive coefficients t and 1 are merged.
theorem four_endpoint_lt_candidate (q t : ℝ) (hq : 0<q) (hq1 : q<1) (ht : 0<t) : fourQ q q t<1 := by
  have hstrict : Real.rpow (1+t) q < 1+Real.rpow t q := by
    have hh := local_deficit_candidate q 1 t hq hq1 (by norm_num) ht.le
    have hc : 0<2-Real.rpow 2 q := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hq1
      rw [Real.rpow_one] at h
      linarith
    have hp : 0<min (Real.rpow 1 q) (Real.rpow t q) := lt_min (by simp) (Real.rpow_pos_of_pos ht _)
    have hpos := mul_pos hc hp
    unfold deficitTerm at hh
    rw [Real.one_rpow] at hh
    linarith
  let A := Real.rpow t q+Real.rpow (1+t) q+Real.rpow (1+2*t) q
  let B := 2*Real.rpow t q+1+Real.rpow (1+2*t) q
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hab : A<B := by dsimp [A,B]; linarith
  unfold fourQ
  exact (div_lt_one (Real.rpow_pos_of_pos hB _)).2 (Real.rpow_lt_rpow hA.le hab (by positivity))

theorem four_quotient_continuous_candidate (q t : ℝ) (hq : 0<q) (ht : 0<t) :
    ContinuousAt (fun r : ℝ => fourQ q r t) q := by
  have ht1 : 0<1+t := by linarith
  have ht2 : 0<1+2*t := by linarith
  have h1 : Continuous (fun r : ℝ => Real.rpow t r) := Real.continuous_const_rpow ht.ne'
  have h2 : Continuous (fun r : ℝ => Real.rpow (1+t) r) := Real.continuous_const_rpow ht1.ne'
  have h3 : Continuous (fun r : ℝ => Real.rpow (1+2*t) r) := Real.continuous_const_rpow ht2.ne'
  have hA := ((h1.add h2).add h3).continuousAt (x := q)
  have hB : ContinuousAt (fun r : ℝ => 1/r) q := continuousAt_const.div continuousAt_id hq.ne'
  have hpos : 0<Real.rpow t q+Real.rpow (1+t) q+Real.rpow (1+2*t) q := by positivity
  have hn : ContinuousAt (fun r : ℝ => Real.rpow (Real.rpow t r+Real.rpow (1+t) r+Real.rpow (1+2*t) r) (1/r)) q :=
    hA.rpow hB (Or.inl hpos.ne')
  have hd : 0<Real.rpow (2*Real.rpow t q+1+Real.rpow (1+2*t) q) (1/q) := by positivity
  exact hn.div continuousAt_const hd.ne'

-- Parameterize admissible r by p and use continuity at p=1.
theorem near_endpoint_candidate : nearEndpoint := by
  intro q t hq hq1 ht
  let R : ℝ → ℝ := fun p => 1/(1/p+1/q-1)
  have hR1 : R 1=q := by dsimp [R]; field_simp [hq.ne'] <;> ring
  have hc1 : ContinuousAt (fun p : ℝ => 1/p) 1 := continuousAt_const.div continuousAt_id (by norm_num)
  have hc2 : ContinuousAt (fun p : ℝ => 1/p+1/q-1) 1 := (hc1.add continuousAt_const).sub continuousAt_const
  have hd : 1/(1:ℝ)+1/q-1≠0 := by simpa using (one_div_ne_zero hq.ne')
  have hcR : ContinuousAt R 1 := continuousAt_const.div hc2 hd
  have hcQ := four_quotient_continuous_candidate q t hq ht
  have hf : ContinuousAt (fun p : ℝ => fourQ q (R p) t) 1 := by
    have hcQ' : ContinuousAt (fun r : ℝ => fourQ q r t) (R 1) := by simpa only [hR1] using hcQ
    exact hcQ'.comp hcR
  have hlt := four_endpoint_lt_candidate q t hq hq1 ht
  let e := 1-fourQ q q t
  have he : 0<e := sub_pos.mpr hlt
  obtain ⟨eps,heps,hclose⟩ := Metric.continuousAt_iff.mp hf e he
  refine ⟨eps,heps,?_⟩
  intro h p r hh hp hepr
  have hdist : dist p 1<eps := by rw [Real.dist_eq,abs_of_nonpos (by linarith [hepr.hp1])]; linarith
  have hnear := hclose hdist
  change dist (fourQ q (R p) t) (fourQ q (R 1) t)<e at hnear
  rw [hR1,Real.dist_eq] at hnear
  have hRp : R p=r := by
    unfold R
    rw [hepr.relation,show 1+1/r-1=1/r by ring]
    field_simp [hepr.hr.ne']
  rw [hRp] at hnear
  have hhQ : fourQ q r t<1 := by
    have h := le_abs_self (fourQ q r t-fourQ q q t)
    dsimp [e] at hnear
    linarith
  have hb := four_bound_candidate h p q r hh hepr t ht
  have hn : ENNReal.ofReal (fourQ q r t)<(1:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).2 hhQ
  exact hb.trans_lt hn
end ReverseYoung
