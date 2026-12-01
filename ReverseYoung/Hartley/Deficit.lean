import ReverseYoung.Hartley.CancellationChain

open Set
namespace ReverseYoung
open Statement

-- Monotonicity of ((1+t)^q-1)/t^q on the positive half-line.
theorem deficit_ratio_monotone_candidate (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    MonotoneOn (fun t : ℝ => (rpowR (1+t) q-1)/rpowR t q) (Ioi 0) := by
  let f : ℝ → ℝ := fun t => (rpowR (1+t) q-1)/rpowR t q
  let d : ℝ → ℝ := fun t => q*rpowR t (q-1)*(1-rpowR (1+t) (q-1))/(rpowR t q)^2
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (f' := d)
  · exact (((continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr hq.le)).sub continuousOn_const).div
      (continuousOn_id.rpow_const (fun _ _ => Or.inr hq.le)) (fun t ht => (Real.rpow_pos_of_pos ht q).ne')
  · intro t ht
    rw [interior_Ioi] at ht
    change 0 < t at ht
    have ht1 : 0 < 1+t := by linarith
    have h1 : HasDerivAt (fun x : ℝ => rpowR (1+x) q-1)
        (q*rpowR (1+t) (q-1)) t := by
      have hraw := (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).rpow_const
        (Or.inl ht1.ne' : 1+t ≠ 0 ∨ 1 ≤ q)).sub (hasDerivAt_const t (1:ℝ))
      simpa only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, one_mul, sub_zero] using hraw
    have h2 := Real.hasDerivAt_rpow_const (x := t) (p := q) (Or.inl ht.ne')
    have h := h1.div h2 (Real.rpow_pos_of_pos ht q).ne'
    have hp1 : rpowR (1+t) q = (1+t)*rpowR (1+t) (q-1) := by
      calc
        rpowR (1+t) q = rpowR (1+t) (1+(q-1)) := by congr 1 <;> ring
        _ = _ := by rw [Real.rpow_add ht1, Real.rpow_one]
    have hp2 : rpowR t q = t*rpowR t (q-1) := by
      calc
        rpowR t q = rpowR t (1+(q-1)) := by congr 1 <;> ring
        _ = _ := by rw [Real.rpow_add ht, Real.rpow_one]
    have hnum : q*rpowR (1+t) (q-1)*rpowR t q -
        (rpowR (1+t) q-1)*(q*rpowR t (q-1)) =
        q*rpowR t (q-1)*(1-rpowR (1+t) (q-1)) := by
      rw [hp1,hp2]
      ring
    have hd : HasDerivAt f (d t) t := by
      change HasDerivAt (fun x : ℝ => (rpowR (1+x) q-1)/rpowR x q)
        (q*rpowR t (q-1)*(1-rpowR (1+t) (q-1))/(rpowR t q)^2) t
      rw [← hnum]
      exact h
    exact hd.hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    change 0 < t at ht
    have hp : rpowR (1+t) (q-1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    dsimp [d]
    exact div_nonneg (mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg ht.le _)) (sub_nonneg.mpr hp)) (sq_nonneg _)

theorem local_deficit_ordered_candidate (q a b : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (2-rpowR 2 q)*rpowR a q ≤ deficitTerm q a b := by
  by_cases hz : a=0
  · subst a
    simp [deficitTerm, Real.zero_rpow hq.ne']
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have hb : 0 < b := ha'.trans_le hab
  let t := a/b
  have ht : 0 < t := div_pos ha' hb
  have ht1 : t ≤ 1 := (div_le_iff₀ hb).2 (by linarith)
  have h := deficit_ratio_monotone_candidate q hq hq1 (show t ∈ Ioi 0 from ht) (show (1:ℝ) ∈ Ioi 0 by norm_num) ht1
  norm_num [Real.one_rpow] at h
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos ht q)).1 h
  have hp : b*t = a := by dsimp [t]; field_simp [hb.ne']
  have h1 : rpowR b q * rpowR t q = rpowR a q := by
    rw [← Real.mul_rpow hb.le ht.le, hp]
  have h2 : rpowR b q * rpowR (1+t) q = rpowR (a+b) q := by
    rw [← Real.mul_rpow hb.le (by linarith), show b*(1+t)=a+b by linarith only [hp]]
  have h3 := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hb.le q)
  calc
    _ = 2*rpowR a q - rpowR 2 q*rpowR a q := by ring
    _ ≤ deficitTerm q a b := by
      unfold deficitTerm
      calc
        _ = rpowR a q - (rpowR 2 q-1)*rpowR a q := by ring
        _ ≤ rpowR a q + rpowR b q - rpowR (a+b) q := by
          have hh' : rpowR b q * (rpowR (1+t) q-1) ≤ rpowR b q * ((rpowR 2 q-1)*rpowR t q) := h3
          rw [mul_sub, h2, show rpowR b q*((rpowR 2 q-1)*rpowR t q)=(rpowR 2 q-1)*(rpowR b q*rpowR t q) by ring, h1] at hh'
          linarith

theorem local_deficit_candidate : localDeficit := by
  intro q a b hq hq1 ha hb
  rcases le_total a b with hab | hba
  · rw [min_eq_left (Real.rpow_le_rpow ha hab hq.le)]
    exact local_deficit_ordered_candidate q a b hq hq1 ha hab
  · rw [min_eq_right (Real.rpow_le_rpow hb hba hq.le)]
    simpa [deficitTerm, add_comm] using local_deficit_ordered_candidate q b a hq hq1 hb hba

-- Exact equality at the local sharpness witness.
theorem deficit_equal_candidate (q a : ℝ) (ha : 0 ≤ a) :
    deficitTerm q a a = (2-rpowR 2 q)*rpowR a q := by
  unfold deficitTerm
  rw [show a+a=2*a by ring, Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha]
  ring

theorem small_q_minimum_candidate : smallQMinimum := by
  intro t ht ht1
  let v := Real.sqrt (1-t^2)
  have hpos : 0 < 1-t^2 := by nlinarith
  have hv : 0 < v := Real.sqrt_pos.2 hpos
  have hvs : v^2 = 1-t^2 := Real.sq_sqrt hpos.le
  have htwo : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hthree : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hd : 0 < 2*t*v := by positivity
  have hN : 0 < 1+t^2 := by positivity
  have hid : (1+t^2)^2 - (Real.sqrt 2*(2*t*v))^2 = (1-3*t^2)^2 := by
    calc
      _ = (1+t^2)^2 - (Real.sqrt 2)^2*4*t^2*v^2 := by ring
      _ = _ := by rw [htwo,hvs]; ring
  have hle : Real.sqrt 2*(2*t*v) ≤ 1+t^2 := by
    have hnon : 0 ≤ Real.sqrt 2*(2*t*v) := by positivity
    nlinarith [sq_nonneg (1-3*t^2)]
  change Real.sqrt 2 ≤ (1+t^2)/(2*t*v) ∧ ((1+t^2)/(2*t*v) = Real.sqrt 2 ↔ t=1/Real.sqrt 3)
  refine ⟨(le_div_iff₀ hd).2 hle, ?_⟩
  rw [div_eq_iff hd.ne']
  constructor
  · intro he
    have hz : 1-3*t^2=0 := by rw [he] at hid; nlinarith
    apply (eq_div_iff hs3.ne').2
    have hmul : (t*Real.sqrt 3)^2=1 := by rw [mul_pow,hthree]; nlinarith
    nlinarith [mul_pos ht hs3]
  · intro he
    have hm : t*Real.sqrt 3=1 := (eq_div_iff hs3.ne').1 he
    have hs : (t*Real.sqrt 3)^2=1 := by rw [hm]; norm_num
    rw [mul_pow,hthree] at hs
    have hz : 1-3*t^2=0 := by nlinarith
    rw [hz] at hid
    have hp : 0 < Real.sqrt 2*(2*t*v) := by positivity
    nlinarith
end ReverseYoung
