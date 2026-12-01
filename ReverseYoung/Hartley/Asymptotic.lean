import ReverseYoung.Hartley.MainRemainder

open Filter Set
open scoped Topology
namespace ReverseYoung
open Statement

-- Multiplying both energies by 1-t^q removes their common singularity.
noncomputable def geoNumer (t q : ℝ) : ℝ :=
  rpowR (1+t) q * (1-rpowR t q) + rpowR (1+t^2) q
noncomputable def geoDenom (t q : ℝ) : ℝ :=
  (rpowR (1-t) q + rpowR (1+t) q)/2
noncomputable def geoLog (t q : ℝ) : ℝ := Real.log (geoNumer t q) - Real.log (geoDenom t q)
noncomputable def geoLogSlope (t : ℝ) : ℝ :=
  Real.log (1+t^2)-Real.log t-(Real.log (1-t)+Real.log (1+t))/2

theorem geo_log_derivative_v5 (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    HasDerivAt (geoLog t) (geoLogSlope t) 0 := by
  have hp : 0<1+t := by linarith
  have hm : 0<1-t := by linarith
  have hs : 0<1+t^2 := by positivity
  have h1 : HasDerivAt (fun q : ℝ => rpowR (1+t) q) (Real.log (1+t)) 0 := by
    simpa only [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow hp 0).hasDerivAt
  have h2 : HasDerivAt (fun q : ℝ => rpowR t q) (Real.log t) 0 := by
    simpa only [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow ht 0).hasDerivAt
  have h3 : HasDerivAt (fun q : ℝ => rpowR (1+t^2) q) (Real.log (1+t^2)) 0 := by
    simpa only [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow hs 0).hasDerivAt
  have h4 : HasDerivAt (fun q : ℝ => rpowR (1-t) q) (Real.log (1-t)) 0 := by
    simpa only [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow hm 0).hasDerivAt
  have hN : HasDerivAt (geoNumer t) (Real.log (1+t^2)-Real.log t) 0 := by
    convert (h1.mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub h2)).add h3 using 1 <;>
      simp [geoNumer,Real.rpow_zero] <;> ring
  have hD : HasDerivAt (geoDenom t) ((Real.log (1-t)+Real.log (1+t))/2) 0 := by
    convert (h4.add h1).div_const 2 using 1 <;> simp [geoDenom,Real.rpow_zero]
  have hN0 : geoNumer t 0=1 := by simp [geoNumer,Real.rpow_zero]
  have hD0 : geoDenom t 0=1 := by norm_num [geoDenom,Real.rpow_zero]
  convert (hN.log (by rw [hN0]; norm_num)).sub (hD.log (by rw [hD0]; norm_num)) using 1 <;>
    simp [geoLog,geoLogSlope,hN0,hD0]

theorem geo_exp_slope_v5 (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    Real.exp (geoLogSlope t)/2 = (1+t^2)/(2*t*Real.sqrt (1-t^2)) := by
  have hm : 0<1-t := by linarith
  have hp : 0<1+t := by linarith
  have hs : 0<1+t^2 := by positivity
  have ht2 : 0<1-t^2 := by nlinarith
  have hlog : Real.log (1-t)+Real.log (1+t) = Real.log (1-t^2) := by
    rw [← Real.log_mul hm.ne' hp.ne',show (1-t)*(1+t)=1-t^2 by ring]
  have hhalf : Real.exp (Real.log (1-t^2)/2) = Real.sqrt (1-t^2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht2]
    congr 1; ring
  unfold geoLogSlope
  rw [hlog,Real.exp_sub,Real.exp_sub,Real.exp_log hs,Real.exp_log ht,hhalf]
  field_simp [ht.ne', (Real.sqrt_pos.2 ht2).ne'] <;> ring

theorem geo_ratio_log_v5 (t q : ℝ) (ht : 0<t) (ht1 : t<1) (hq : 0<q) :
    geoQ q q t / rpowR 2 (1-1/q) = Real.exp (geoLog t q/q)/2 := by
  have hm : 0<1-t := by linarith
  have hp : 0<1+t := by linarith
  have hs : 0<1+t^2 := by positivity
  have htr : rpowR t q < 1 := by
    have h := Real.rpow_lt_rpow ht.le ht1 hq
    simpa using h
  let k := 1-rpowR t q
  have hk : 0<k := by dsimp [k]; linarith
  have hN : 0<geoNumer t q := by unfold geoNumer; exact add_pos (mul_pos (Real.rpow_pos_of_pos hp _) hk) (Real.rpow_pos_of_pos hs _)
  have hD : 0 < geoDenom t q := by
    unfold geoDenom
    exact div_pos (add_pos (Real.rpow_pos_of_pos hm q) (Real.rpow_pos_of_pos hp q)) (by norm_num)
  have he1 : rpowR (1+t) q + rpowR (1+t^2) q / k = geoNumer t q / k := by
    unfold geoNumer; change _ = (rpowR (1+t) q*k+rpowR (1+t^2) q)/k
    field_simp [hk.ne'] <;> ring
  have he2 : (rpowR (1-t) q + rpowR (1+t) q)/k = (2*geoDenom t q)/k := by unfold geoDenom; ring
  have hpow : rpowR 2 (1-1/q) = 2 / rpowR 2 (1/q) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  unfold geoQ
  change rpowR (rpowR (1+t) q + rpowR (1+t^2) q / k) (1/q) /
    rpowR ((rpowR (1-t) q+rpowR (1+t) q)/k) (1/q) / rpowR 2 (1-1/q) = _
  rw [he1,he2,Real.div_rpow hN.le hk.le,Real.div_rpow (by positivity : 0≤2*geoDenom t q) hk.le,
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) hD.le,hpow]
  have hE : Real.exp (geoLog t q / q) = rpowR (geoNumer t q) (1/q) / rpowR (geoDenom t q) (1/q) := by
    unfold geoLog
    rw [sub_div,Real.exp_sub,Real.rpow_def_of_pos hN,Real.rpow_def_of_pos hD]
    congr 1 <;> congr 1 <;> ring
  rw [hE]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hk (1/q)),ne_of_gt (Real.rpow_pos_of_pos hD (1/q)),
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (1/q))] <;> ring

theorem small_q_limit_candidate : smallQLimit := by
  intro t ht ht1
  have h0 : geoLog t 0=0 := by norm_num [geoLog,geoNumer,geoDenom,Real.rpow_zero,Real.log_one]
  have hs := (geo_log_derivative_v5 t ht ht1).tendsto_slope_zero_right
  have hlim : Tendsto (fun q : ℝ => geoLog t q/q) (nhdsWithin 0 (Ioi 0)) (𝓝 (geoLogSlope t)) := by
    simpa [h0,smul_eq_mul,div_eq_mul_inv,mul_comm] using hs
  have hExp : Tendsto (fun q : ℝ => Real.exp (geoLog t q/q)/2) (nhdsWithin 0 (Ioi 0))
      (𝓝 (Real.exp (geoLogSlope t)/2)) := (Real.continuous_exp.continuousAt.tendsto.comp hlim).div_const 2
  rw [geo_exp_slope_v5 t ht ht1] at hExp
  apply hExp.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with q hq
  exact (geo_ratio_log_v5 t q ht ht1 hq).symm
end ReverseYoung
