import ReverseYoung.Convolution.Optimality

namespace ReverseYoung
open Statement Set

-- A derivative-free proof: on [0,1] the pair energy is concave,
-- even, and decreasing. The product comparison follows from a chord.
theorem phi_even_candidate (s v : ℝ) : pairPhi s (-v) = pairPhi s v := by
  unfold pairPhi
  rw [show 1 + -v = 1-v by ring, show 1 - -v = 1+v by ring]
  ring

theorem phi_abs_candidate (s v : ℝ) : pairPhi s |v| = pairPhi s v := by
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, phi_even_candidate]

theorem phi_chord_candidate (s x y a b : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*pairPhi s x+b*pairPhi s y ≤ pairPhi s (a*x+b*y) := by
  have hc := Real.concaveOn_rpow hs.le hs1.le
  have hp := hc.2 (show 1+x ∈ Ici (0:ℝ) from by simp only [mem_Ici]; linarith [hx.1])
    (show 1+y ∈ Ici (0:ℝ) from by simp only [mem_Ici]; linarith [hy.1]) ha hb hab
  have hm := hc.2 (show 1-x ∈ Ici (0:ℝ) from by simp only [mem_Ici]; linarith [hx.2])
    (show 1-y ∈ Ici (0:ℝ) from by simp only [mem_Ici]; linarith [hy.2]) ha hb hab
  simp only [smul_eq_mul] at hp hm
  rw [show a*(1+x)+b*(1+y)=1+(a*x+b*y) by linarith [show a*(1+x)+b*(1+y)=a+b+(a*x+b*y) by ring]] at hp
  rw [show a*(1-x)+b*(1-y)=1-(a*x+b*y) by linarith [show a*(1-x)+b*(1-y)=a+b-(a*x+b*y) by ring]] at hm
  unfold pairPhi
  rw [abs_of_nonneg (by linarith [hx.1] : 0≤1+x),abs_of_nonneg (by linarith [hx.2] : 0≤1-x),
    abs_of_nonneg (by linarith [hy.1] : 0≤1+y),abs_of_nonneg (by linarith [hy.2] : 0≤1-y)]
  have hz1 : 0 ≤ 1+(a*x+b*y) := by nlinarith [mul_nonneg ha (show 0≤1+x by linarith [hx.1]),mul_nonneg hb (show 0≤1+y by linarith [hy.1])]
  have hz2 : 0 ≤ 1-(a*x+b*y) := by nlinarith [mul_nonneg ha (show 0≤1-x by linarith [hx.2]),mul_nonneg hb (show 0≤1-y by linarith [hy.2])]
  rw [abs_of_nonneg hz1,abs_of_nonneg hz2]
  linarith

theorem phi_decreasing_candidate (s x y : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : pairPhi s y ≤ pairPhi s x := by
  by_cases hz : y=0
  · have hx0 : x = 0 := by linarith
    rw [hz, hx0]
  have hypos : 0<y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hz)
  let a := (1+x/y)/2
  let b := (1-x/y)/2
  have hrat : x/y ≤ 1 := (div_le_iff₀ hypos).2 (by simpa using hxy)
  have hr0 : 0≤x/y := div_nonneg hx hypos.le
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hcomb : a*y+b*(-y)=x := by dsimp [a,b]; field_simp [hz] <;> ring
  have hh := phi_chord_candidate s y (-y) a b hs hs1 ⟨by linarith,hy⟩ ⟨by linarith,by linarith⟩ ha hb hab
  rw [phi_even_candidate,hcomb,← add_mul,hab,one_mul] at hh
  exact hh

theorem phi_increasing_candidate (s x y : ℝ) (hs : 0 < s) (hx : 1≤x) (hxy : x≤y) :
    pairPhi s x ≤ pairPhi s y := by
  unfold pairPhi
  rw [abs_of_nonneg (by linarith : 0≤1+x),abs_of_nonneg (by linarith : 0≤1+y),
      abs_of_nonpos (by linarith : 1-x≤0),abs_of_nonpos (by linarith : 1-y≤0)]
  exact add_le_add (Real.rpow_le_rpow (by linarith) (by linarith) hs.le)
    (Real.rpow_le_rpow (by linarith) (by linarith) hs.le)

theorem phi_one_candidate (s : ℝ) (hs : 0<s) : pairPhi s 1 = rpowR 2 s := by
  norm_num [pairPhi,Real.zero_rpow hs.ne']

theorem phi_positive_candidate (s v : ℝ) (hv : 0≤v) : 0<pairPhi s v := by
  unfold pairPhi
  rw [abs_of_nonneg (by linarith : 0≤1+v)]
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_nonneg (abs_nonneg _) _)

-- For w,c in [0,1], concavity and monotonicity yield
-- phi(c*w) + phi(1) <= phi(c) + phi(w).
theorem phi_product_chord_candidate (s c w : ℝ) (hs : 0<s) (hs1 : s<1)
    (hc : 0≤c) (hc1 : c<1) (hw : 0≤w) (hw1 : w≤1) :
    pairPhi s (c*w)+pairPhi s 1 ≤ pairPhi s c+pairPhi s w := by
  have hcw : c*w≤w := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hc1.le)]
  have hcw0 : 0≤c*w := mul_nonneg hc hw
  have hd : 0<1-c*w := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hw1)]
  let a := (1-w)/(1-c*w)
  let b := (w-c*w)/(1-c*w)
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hw1) hd.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hcw) hd.le
  have hab : a+b=1 := by
    change (1-w)/(1-c*w) + (w-c*w)/(1-c*w) = 1
    rw [← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have h1 : a*(c*w)+b*1=w := by
    change ((1-w)/(1-c*w))*(c*w) + ((w-c*w)/(1-c*w))*1 = w
    simp only [div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have h2 : b*(c*w)+a*1=c*w+1-w := by
    change ((w-c*w)/(1-c*w))*(c*w) + ((1-w)/(1-c*w))*1 = c*w+1-w
    simp only [div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have hA := phi_chord_candidate s (c*w) 1 a b hs hs1 ⟨by linarith, hcw.trans hw1⟩ (by norm_num) ha hb hab
  have hB := phi_chord_candidate s (c*w) 1 b a hs hs1 ⟨by linarith, hcw.trans hw1⟩ (by norm_num) hb ha (by linarith)
  rw [h1] at hA
  rw [h2] at hB
  have hmono := phi_decreasing_candidate s c (c*w+1-w) hs hs1 hc
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (sub_nonneg.mpr hw1)]) (by linarith)
  have hsum := add_le_add hA (hB.trans hmono)
  linarith [show a*pairPhi s (c*w)+b*pairPhi s 1+(b*pairPhi s (c*w)+a*pairPhi s 1)=pairPhi s (c*w)+pairPhi s 1 by calc
    _ = (a+b)*pairPhi s (c*w)+(a+b)*pairPhi s 1 := by ring
    _ = _ := by rw [hab]; ring]

theorem phi_minimum_candidate (s rho z : ℝ) (hs : 0<s) (hs1 : s<1) (hrho : 1<rho)
    (hz : 0≤z) (hz1 : z≤1) :
    pairPhi s 1 * pairPhi s z ≤ pairPhi s (rho*z)*pairPhi s rho⁻¹ := by
  have hr : 0<rho := by linarith
  have hc : 0<rho⁻¹ := inv_pos.mpr hr
  have hc1 : rho⁻¹<1 := (inv_lt_one₀ hr).2 hrho
  by_cases h : rho*z≤1
  · let w := rho*z
    have hw : 0≤w := mul_nonneg hr.le hz
    have hz' : rho⁻¹*w=z := by dsimp [w]; field_simp [hr.ne']
    have hch := phi_product_chord_candidate s rho⁻¹ w hs hs1 hc.le hc1 hw h
    rw [hz'] at hch
    have hmono := phi_decreasing_candidate s rho⁻¹ 1 hs hs1 hc.le hc1.le (by norm_num)
    have hmono' := phi_decreasing_candidate s w 1 hs hs1 hw h (by norm_num)
    have hpos := phi_positive_candidate s 1 (by norm_num)
    have hmul := mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hmono')
    have hlin := mul_le_mul_of_nonneg_left hch hpos.le
    change pairPhi s 1*pairPhi s z ≤ pairPhi s w*pairPhi s rho⁻¹
    nlinarith
  · have hz' : rho⁻¹≤z := by
      rw [← one_div, div_le_iff₀ hr]; nlinarith
    exact mul_le_mul (phi_increasing_candidate s 1 (rho*z) hs (by norm_num) (by linarith))
      (phi_decreasing_candidate s rho⁻¹ z hs hs1 hc.le hz' hz1)
      (phi_positive_candidate s z hz).le (phi_positive_candidate s (rho*z) (mul_nonneg hr.le hz)).le

-- Exact reduction of the matrix quotient to the dimensionless pair energy.
theorem pair_ratio_power_candidate (s α a b : ℝ) (hs : 0<s) (ha : 0≤a) (hb : 0≤b) (ht : 0<a+b) :
    rpowR (pairRatio s α a b) s = pairPhi s (|1-2*α| * (|a-b|/(a+b))) / pairPhi s (|a-b|/(a+b)) := by
  let t := (a+b)/2
  let v := (a-b)/(a+b)
  have ht' : 0<t := by dsimp [t]; linarith
  have h1 : a=t*(1+v) := by dsimp [t,v]; field_simp [ht.ne'] <;> ring
  have h2 : b=t*(1-v) := by dsimp [t,v]; field_simp [ht.ne'] <;> ring
  have h3 : (1-α)*a+α*b=t*(1+(1-2*α)*v) := by rw [h1,h2]; ring
  have h4 : α*a+(1-α)*b=t*(1-(1-2*α)*v) := by rw [h1,h2]; ring
  have hden : 0<rpowR a s+rpowR b s := by
    rcases lt_or_eq_of_le ha with hh|hh
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hh _) (Real.rpow_nonneg hb _)
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg ha _) (Real.rpow_pos_of_pos (by linarith) _)
  unfold pairRatio
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),← Real.rpow_mul hden.le,
    show 1/s*s=1 by field_simp [hs.ne'],Real.rpow_one,Real.rpow_one,h3,h4]
  have hA : rpowR a s+rpowR b s=rpowR t s*pairPhi s v := by
    rw [← abs_of_nonneg ha,← abs_of_nonneg hb,h1,h2]
    simp only [abs_mul,abs_of_pos ht',Real.mul_rpow ht'.le (abs_nonneg _),pairPhi]
    ring
  rw [hA]
  simp only [abs_mul,abs_of_pos ht',Real.mul_rpow ht'.le (abs_nonneg _)]
  rw [← mul_add,show rpowR |1+(1-2*α)*v| s+rpowR |1-(1-2*α)*v| s=pairPhi s ((1-2*α)*v) by rfl]
  rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht' s).ne']
  rw [← phi_abs_candidate s ((1-2*α)*v),← phi_abs_candidate s v,abs_mul]
  simp [v,abs_div,abs_of_pos ht]

theorem mConst_power_candidate (s rho : ℝ) (hs : 0<s) (hr : 1<rho) :
    rpowR (mConst s rho) s=pairPhi s 1/pairPhi s rho⁻¹ := by
  have hρ : 0<rho := by linarith
  have h0 : 0≤rho⁻¹ := (inv_pos.mpr hρ).le
  have h1 : rho⁻¹≤1 := ((inv_lt_one₀ hρ).2 hr).le
  have hden : 0<rpowR (1+rho⁻¹) s+rpowR (1-rho⁻¹) s :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  unfold mConst
  rw [Real.div_rpow (by norm_num) (by positivity),← Real.rpow_mul hden.le,show 1/s*s=1 by field_simp [hs.ne'],Real.rpow_one,phi_one_candidate s hs]
  unfold pairPhi
  rw [abs_of_nonneg (by linarith : 0≤1+rho⁻¹),abs_of_nonneg (by linarith : 0≤1-rho⁻¹)]

theorem pair_optimal_candidate : pairOptimal := by
  intro s α hs hs1 hr
  let rho := |1-2*α|
  have hρ : 0<rho := by dsimp [rho]; linarith
  have hc : 0<rho⁻¹ := inv_pos.mpr hρ
  have hc1 : rho⁻¹<1 := (inv_lt_one₀ hρ).2 hr
  have hm : 0 ≤ mConst s rho := by
    unfold mConst
    exact div_nonneg (by norm_num) (Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1+rho⁻¹) s)
        (Real.rpow_nonneg (by linarith : 0 ≤ 1-rho⁻¹) s)) _)
  have hratio (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0<a+b) : 0≤pairRatio s α a b := by
    unfold pairRatio
    exact div_nonneg
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) _)
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) _)
  have hl (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0<a+b) : mConst s rho≤pairRatio s α a b := by
    apply (Real.rpow_le_rpow_iff hm (hratio a b ha hb ht) hs).1
    rw [mConst_power_candidate s rho hs hr,pair_ratio_power_candidate s α a b hs ha hb ht]
    let z := |a-b|/(a+b)
    have hz : 0≤z := div_nonneg (abs_nonneg _) ht.le
    have hz1 : z≤1 := (div_le_iff₀ ht).2 (abs_le.mpr ⟨by linarith,by linarith⟩)
    change pairPhi s 1/pairPhi s rho⁻¹ ≤ pairPhi s (rho*z)/pairPhi s z
    exact (div_le_div_iff₀ (phi_positive_candidate s rho⁻¹ hc.le) (phi_positive_candidate s z hz)).2 (phi_minimum_candidate s rho z hs hs1 hr hz hz1)
  have he (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0<a+b) (hz : |a-b|/(a+b)=rho⁻¹) : pairRatio s α a b=mConst s rho := by
    apply le_antisymm _ (hl a b ha hb ht)
    apply (Real.rpow_le_rpow_iff (hratio a b ha hb ht) hm hs).1
    rw [pair_ratio_power_candidate s α a b hs ha hb ht,mConst_power_candidate s rho hs hr]
    change pairPhi s (rho*(|a-b|/(a+b)))/pairPhi s (|a-b|/(a+b))≤_
    rw [hz,mul_inv_cancel₀ hρ.ne']
  have hw₁ : 0 ≤ 1+rho⁻¹ := by linarith
  have hw₂ : 0 ≤ 1-rho⁻¹ := by linarith
  have hwsum : 0 < (1+rho⁻¹)+(1-rho⁻¹) := by linarith
  refine ⟨hl, he, 1+rho⁻¹, 1-rho⁻¹, hw₁, hw₂, hwsum, ?_⟩
  apply he _ _ hw₁ hw₂ hwsum
  rw [show 1+rho⁻¹-(1-rho⁻¹)=2*rho⁻¹ by ring,
    abs_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hc.le),
    show (1+rho⁻¹)+(1-rho⁻¹)=2 by ring]
  <;> ring
end ReverseYoung
