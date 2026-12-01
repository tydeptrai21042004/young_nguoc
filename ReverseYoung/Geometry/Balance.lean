import ReverseYoung.Geometry.ScalarInequalities

open Set
namespace ReverseYoung
open Statement

-- Jensen's inequality for the negative exponent r-2 is replaced here by
-- the tangent inequality for a convex real power at x=1.
theorem balance_curvature_candidate (r t : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (ht : -1 < t) (ht1 : t < 1) :
    2 ≤ Real.rpow (1+t) (r-2) + Real.rpow (1-t) (r-2) := by
  have hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ => Real.rpow x (r-2)) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (f' := fun x => (r-2)*Real.rpow x (r-3))
      (f'' := fun x => (r-2)*((r-3)*Real.rpow x (r-4)))
    · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
    · intro x hx
      rw [interior_Ioi] at hx
      have h := Real.hasDerivAt_rpow_const (x := x) (p := r-2) (Or.inl (ne_of_gt hx))
      convert h.hasDerivWithinAt using 1 <;> ring
    · intro x hx
      rw [interior_Ioi] at hx
      have h := (Real.hasDerivAt_rpow_const (x := x) (p := r-3) (Or.inl (ne_of_gt hx))).const_mul (r-2)
      convert h.hasDerivWithinAt using 1 <;> ring
    · intro x hx
      rw [interior_Ioi] at hx
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hx.le _))
  have h := hconv.2 (show 1+t ∈ Ioi (0:ℝ) by dsimp; linarith)
    (show 1-t ∈ Ioi (0:ℝ) by dsimp; linarith)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*(1+t)+(1/2)*(1-t)=1 by ring, Real.one_rpow] at h
  linarith

-- Concavity of the corrected symmetric power on [-1,1]. The proof
-- uses its second derivative and does not differentiate at the endpoints.
theorem balance_normalized_candidate (r t : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (ht : -1 ≤ t) (ht1 : t ≤ 1) :
    Real.rpow (1+t) r + Real.rpow (1-t) r + r*(1-r)*t^2 ≤ 2 := by
  let f : ℝ → ℝ := fun x => Real.rpow (1+x) r + Real.rpow (1-x) r + r*(1-r)*x^2
  let f' : ℝ → ℝ := fun x => r*Real.rpow (1+x) (r-1) - r*Real.rpow (1-x) (r-1) + 2*r*(1-r)*x
  let f'' : ℝ → ℝ := fun x => r*(r-1)*(Real.rpow (1+x) (r-2)+Real.rpow (1-x) (r-2)) + 2*r*(1-r)
  have hconc : ConcaveOn ℝ (Icc (-1) 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (-1:ℝ) 1) (f' := f') (f'' := f'')
    · dsimp [f]
      exact (((continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr hr.le)).add
        ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr hr.le))).add (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hp : 1+x ≠ 0 := by have := hx.1; linarith
      have hm : 1-x ≠ 0 := by have := hx.2; linarith
      have h1 := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).rpow_const (Or.inl hp : 1+x ≠ 0 ∨ 1 ≤ r)
      have h2 := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (Or.inl hm : 1-x ≠ 0 ∨ 1 ≤ r)
      have h3 := ((hasDerivAt_id x).pow 2).const_mul (r*(1-r))
      convert ((h1.add h2).add h3).hasDerivWithinAt using 1 <;> dsimp [f,f'] <;> ring
    · intro x hx
      rw [interior_Icc] at hx
      have hp : 1+x ≠ 0 := by have := hx.1; linarith
      have hm : 1-x ≠ 0 := by have := hx.2; linarith
      have h1 := (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).rpow_const (Or.inl hp : 1+x ≠ 0 ∨ 1 ≤ r-1)).const_mul r
      have h2 := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (Or.inl hm : 1-x ≠ 0 ∨ 1 ≤ r-1)).const_mul r
      have h3 := (hasDerivAt_id x).const_mul (2*r*(1-r))
      convert ((h1.sub h2).add h3).hasDerivWithinAt using 1 <;> dsimp [f',f''] <;> ring
    · intro x hx
      rw [interior_Icc] at hx
      have hc := balance_curvature_candidate r x hr hr1 hx.1 hx.2
      have hn : r*(r-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
      dsimp [f'']
      nlinarith [mul_nonneg (neg_nonneg.mpr hn) (sub_nonneg.mpr hc)]
  have htneg : -t ∈ Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  have htmem : t ∈ Icc (-1:ℝ) 1 := ⟨ht, ht1⟩
  have h := hconc.2 htmem htneg (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*t+(1/2)*(-t)=0 by ring] at h
  dsimp [f] at h
  rw [show 1 + -t = 1-t by ring, show 1 - -t = 1+t by ring] at h
  norm_num [Real.one_rpow] at h
  linarith

-- Rescale the normalized inequality, including a+b=0.
theorem scalar_balance_candidate : scalarBalance := by
  intro r a b hr hr1 ha hb
  by_cases hz : a+b = 0
  · have ha0 : a=0 := by linarith
    have hb0 : b=0 := by linarith
    simp [ha0,hb0,Real.zero_rpow hr.ne']
  let S := a+b
  let t := (a-b)/S
  have hS : 0 < S := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
  have ht : -1 ≤ t := (le_div_iff₀ hS).2 (by dsimp [S]; linarith)
  have ht1 : t ≤ 1 := (div_le_iff₀ hS).2 (by dsimp [S]; linarith)
  have h := balance_normalized_candidate r t hr hr1 ht ht1
  have h1 : S*(1+t) = 2*a := by dsimp [S,t]; field_simp [hz] <;> ring
  have h2 : S*(1-t) = 2*b := by dsimp [S,t]; field_simp [hz] <;> ring
  have hpow1 : Real.rpow S r * Real.rpow (1+t) r = Real.rpow 2 r * Real.rpow a r := by
    rw [← Real.mul_rpow hS.le (by linarith), h1, Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha]
  have hpow2 : Real.rpow S r * Real.rpow (1-t) r = Real.rpow 2 r * Real.rpow b r := by
    rw [← Real.mul_rpow hS.le (by linarith), h2, Real.mul_rpow (by norm_num : (0:ℝ)≤2) hb]
  have hpow3 : Real.rpow S r * t^2 = (a-b)^2 / Real.rpow S (2-r) := by
    have hh : Real.rpow S r * Real.rpow S (2-r) = S^2 := by
      rw [← Real.rpow_add hS, show r+(2-r)=2 by ring, Real.rpow_two]
    have hp := Real.rpow_pos_of_pos hS (2-r)
    apply (eq_div_iff hp.ne').2
    dsimp [t]
    rw [div_pow]
    calc
      _ = (Real.rpow S r * Real.rpow S (2-r)) * (a-b)^2 / S^2 := by ring
      _ = _ := by rw [hh]; field_simp [hS.ne']
  have hp := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hS.le r)
  have hc : Real.rpow 2 r = 2 * Real.rpow 2 (r-1) := by
    rw [show r=1+(r-1) by ring, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  change Real.rpow 2 (r-1) * (Real.rpow a r+Real.rpow b r) + dCoeff r*(a-b)^2/Real.rpow S (2-r) ≤ Real.rpow S r
  unfold dCoeff
  calc
    _ = (Real.rpow S r * (Real.rpow (1+t) r + Real.rpow (1-t) r + r*(1-r)*t^2))/2 := by
      rw [mul_add, mul_add, hpow1, hpow2, hc]
      rw [show Real.rpow S r * (r*(1-r)*t^2) = r*(1-r)*(Real.rpow S r*t^2) by ring, hpow3]
      ring
    _ ≤ _ := by linarith only [hp]
end ReverseYoung
