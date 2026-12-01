import ReverseYoung.Geometry.Balance

open Filter Set
open scoped Topology
namespace ReverseYoung
open Statement

noncomputable def balanceN (r t : ℝ) : ℝ :=
  1 - (rpowR (1+t) r + rpowR (1-t) r)/2
noncomputable def balanceD (r t : ℝ) : ℝ :=
  (r/2)*(rpowR (1-t) (r-1)-rpowR (1+t) (r-1))

theorem balance_derivative_v5 (r t : ℝ) (ht : -1 < t) (ht' : t < 1) :
    HasDerivAt (balanceN r) (balanceD r t) t := by
  have hp : 1+t ≠ 0 := by linarith
  have hm : 1-t ≠ 0 := by linarith
  have h1 := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).rpow_const
    (Or.inl hp : 1+t ≠ 0 ∨ 1 ≤ r)
  have h2 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).rpow_const
    (Or.inl hm : 1-t ≠ 0 ∨ 1 ≤ r)
  convert (hasDerivAt_const t (1:ℝ)).sub ((h1.add h2).div_const 2) using 1 <;>
    dsimp [balanceN,balanceD] <;> ring

theorem balance_D_derivative_v5 (r : ℝ) : HasDerivAt (balanceD r) (r*(1-r)) 0 := by
  have h1 := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))).rpow_const
    (Or.inl (by norm_num) : (1:ℝ)-0 ≠ 0 ∨ 1 ≤ r-1)
  have h2 := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).rpow_const
    (Or.inl (by norm_num) : (1:ℝ)+0 ≠ 0 ∨ 1 ≤ r-1)
  convert (h1.sub h2).const_mul (r/2) using 1 <;> simp [balanceD,Real.one_rpow] <;> ring

theorem balance_second_order_candidate : balanceSecondOrder := by
  intro r hr hr1
  let L := nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ)
  have hN0 : balanceN r 0=0 := by simp [balanceN,Real.one_rpow]
  have hD0 : balanceD r 0=0 := by simp [balanceD,Real.one_rpow]
  have hI : ∀ᶠ x : ℝ in L, x ∈ Ioo (-1:ℝ) 1 :=
    (nhdsWithin_le_nhds : L ≤ 𝓝 (0:ℝ)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hnz : ∀ᶠ x : ℝ in L, x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ))] with x hx
    simpa using hx
  have hd : ∀ᶠ x : ℝ in L, HasDerivAt (balanceN r) (balanceD r x) x := by
    filter_upwards [hI] with x hx
    exact balance_derivative_v5 r x hx.1 hx.2
  have hsq : ∀ᶠ x : ℝ in L, HasDerivAt (fun x : ℝ => x^2) (2*x) x :=
    Filter.Eventually.of_forall (fun x => by
      convert (hasDerivAt_id x).pow 2 using 1 <;> simp only [id_eq] <;> ring)
  have hsqnz : ∀ᶠ x : ℝ in L, 2*x ≠ 0 := hnz.mono (fun x hx => mul_ne_zero (by norm_num) hx)
  have hNlim : Tendsto (balanceN r) L (𝓝 0) := by
    rw [← hN0]
    exact (balance_derivative_v5 r 0 (by norm_num) (by norm_num)).continuousAt.continuousWithinAt
  have hsqlim : Tendsto (fun x : ℝ => x^2) L (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x^2) 0 := (continuous_id.pow 2).continuousAt
    have h : Tendsto (fun x : ℝ => x^2) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)^2)) := hc
    have h' := h.mono_left (show L ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using h'
  have hDlim : Tendsto (fun x : ℝ => balanceD r x / x) L (𝓝 (r*(1-r))) := by
    have hs := (balance_D_derivative_v5 r).tendsto_slope_zero
    simpa [L,hD0,smul_eq_mul,div_eq_mul_inv,mul_comm] using hs
  have hdiv : Tendsto (fun x : ℝ => balanceD r x / (2*x)) L (𝓝 (dCoeff r)) := by
    have hs := hDlim.div_const 2
    convert hs using 1 <;> first | (funext x; ring) | rfl
  have hlim := HasDerivAt.lhopital_zero_nhdsNE hd hsq hsqnz hNlim hsqlim hdiv
  apply hlim.congr'
  filter_upwards [hI] with x hx
  have hp : 0 ≤ 1+x := by linarith [hx.1]
  have hm : 0 ≤ 1-x := by linarith [hx.2]
  have hc : rpowR 2 (r-1) / rpowR 2 r = (1:ℝ)/2 := by
    rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2),show r-1-r = -1 by ring,Real.rpow_neg_one] <;> norm_num
  unfold balanceQuot balanceN
  rw [Real.div_rpow hp (by norm_num : (0:ℝ)≤2),Real.div_rpow hm (by norm_num : (0:ℝ)≤2)]
  have hE : rpowR 2 (r-1) * (rpowR (1+x) r / rpowR 2 r + rpowR (1-x) r / rpowR 2 r) =
      (rpowR 2 (r-1)/rpowR 2 r)*(rpowR (1+x) r+rpowR (1-x) r) := by ring
  rw [hE,hc]
  ring
end ReverseYoung
