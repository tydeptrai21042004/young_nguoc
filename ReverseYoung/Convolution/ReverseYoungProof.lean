import ReverseYoung.Convolution.Mass
import ReverseYoung.Hartley.DeltaWitnesses

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

-- Basic finite energy bridge; no finiteness is assumed for the output.
theorem energy_nonnegative {ι : Type*} (p : ℝ) (F : ι → ℝ) : 0 ≤ energy p F :=
  tsum_nonneg (fun i => Real.rpow_nonneg (abs_nonneg (F i)) p)

theorem energy_positive {ι : Type*} {p : ℝ} {F : ι → ℝ} (hF : MemSeq p F) (h0 : F ≠ 0) :
    0 < energy p F := by
  by_contra! hn
  apply h0
  funext i
  have hi := hF.2.le_tsum i (fun j _ => Real.rpow_nonneg (abs_nonneg (F j)) p)
  by_contra hne
  have hp := Real.rpow_pos_of_pos (abs_pos.mpr (show F i ≠ 0 from hne)) p
  exact (not_lt_of_ge (hi.trans hn)) hp

theorem extendedNorm_of_mem_candidate {ι : Type*} {p : ℝ} {F : ι → ℝ} (hF : MemSeq p F) :
    extendedNorm p F = ENNReal.ofReal (quasiNorm p F) := by
  unfold extendedNorm quasiNorm
  rw [extendedEnergy_eq_of_mem hF, ENNReal.ofReal_rpow_of_nonneg (energy_nonnegative p F) (one_div_nonneg.mpr hF.1.le)]

theorem norm_positive_candidate {ι : Type*} {p : ℝ} {F : ι → ℝ} (hF : MemSeq p F) (h0 : F ≠ 0) :
    0 < quasiNorm p F := Real.rpow_pos_of_pos (energy_positive hF h0) _

theorem norm_pow_candidate {ι : Type*} {p : ℝ} {F : ι → ℝ} (hp : 0 < p) :
    rpowR (quasiNorm p F) p = energy p F := by
  unfold quasiNorm
  rw [← Real.rpow_mul (energy_nonnegative p F), show 1 / p * p = 1 by field_simp [hp.ne'], Real.rpow_one]

theorem admissible_weights_candidate {p q r : ℝ} (h : Admissible p q r) :
    0 ≤ 1-r/p ∧ 0 ≤ 1-r/q ∧ r+(1-r/p)+(1-r/q)=1 := by
  have hrel := congrArg (fun x : ℝ => r*x) h.relation
  have hrp : r/p+r/q=r+1 := by
    calc
      _ = r*(1/p+1/q) := by ring
      _ = r*(1+1/r) := hrel
      _ = r+1 := by field_simp [h.hr.ne']
  have hp : 1 ≤ 1/p := (le_div_iff₀ h.hp).2 (by linarith [h.hp1])
  have hq : 1 ≤ 1/q := (le_div_iff₀ h.hq).2 (by linarith [h.hq1])
  have hp' := mul_le_mul_of_nonneg_left hp h.hr.le
  have hq' := mul_le_mul_of_nonneg_left hq h.hr.le
  rw [mul_one, show r*(1/p)=r/p by ring] at hp'
  rw [mul_one, show r*(1/q)=r/q by ring] at hq'
  exact ⟨by linarith, by linarith, by linarith⟩

-- A pointwise weighted AM–GM estimate after normalizing a convolution row.
-- A, B are the p/q power masses and C is the row's convolution value.
theorem reverse_young_term_candidate (p q r a b A B C : ℝ)
    (h : Admissible p q r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    rpowR a p * rpowR b q /
      (rpowR C r * rpowR A (1-r/p) * rpowR B (1-r/q)) ≤
    r*(a*b/C)+(1-r/p)*(rpowR a p/A)+(1-r/q)*(rpowR b q/B) := by
  obtain ⟨hu,hv,hw⟩ := admissible_weights_candidate h
  have hR : 0 ≤ r*(a*b/C)+(1-r/p)*(rpowR a p/A)+(1-r/q)*(rpowR b q/B) :=
    add_nonneg (add_nonneg (mul_nonneg h.hr.le (div_nonneg (mul_nonneg ha hb) hC.le))
      (mul_nonneg hu (div_nonneg (Real.rpow_nonneg ha p) hA.le)))
      (mul_nonneg hv (div_nonneg (Real.rpow_nonneg hb q) hB.le))
  rcases ha.eq_or_lt with ha0 | ha'
  · simpa [← ha0, Real.zero_rpow h.hp.ne'] using hR
  rcases hb.eq_or_lt with hb0 | hb'
  · simpa [← hb0, Real.zero_rpow h.hq.ne'] using hR
  have ham := Real.geom_mean_le_arith_mean3_weighted h.hr.le hu hv
    (div_nonneg (mul_nonneg ha hb) hC.le)
    (div_nonneg (Real.rpow_nonneg ha p) hA.le)
    (div_nonneg (Real.rpow_nonneg hb q) hB.le) hw
  change rpowR (a*b/C) r * rpowR (rpowR a p/A) (1-r/p) *
    rpowR (rpowR b q/B) (1-r/q) ≤ _ at ham
  rw [Real.div_rpow (mul_nonneg ha hb) hC.le r, Real.mul_rpow ha hb,
    Real.div_rpow (Real.rpow_nonneg ha p) hA.le (1-r/p), Real.div_rpow (Real.rpow_nonneg hb q) hB.le (1-r/q),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb] at ham
  have hpa : p*(1-r/p)=p-r := by field_simp [h.hp.ne'] <;> ring
  have hqb : q*(1-r/q)=q-r := by field_simp [h.hq.ne'] <;> ring
  rw [hpa,hqb] at ham
  have hap : rpowR a r * rpowR a (p-r)=rpowR a p := by
    rw [← Real.rpow_add ha', show r+(p-r)=p by ring]
  have hbp : rpowR b r * rpowR b (q-r)=rpowR b q := by
    rw [← Real.rpow_add hb', show r+(q-r)=q by ring]
  calc
    _ = (rpowR a r * rpowR b r / rpowR C r) *
      (rpowR a (p-r)/rpowR A (1-r/p)) * (rpowR b (q-r)/rpowR B (1-r/q)) := by
        rw [← hap, ← hbp]; ring
    _ ≤ _ := ham

-- Sum the normalized estimate over a whole row. Zero rows are treated separately.
theorem reverse_young_row_candidate {G : Type*} [AddCommGroup G] (p q r : ℝ)
    (h : Admissible p q r) (F H : G → ℝ) (hF : MemSeq p F) (hH : MemSeq q H)
    (hFn : Nonnegative F) (hHn : Nonnegative H) (hF0 : F ≠ 0) (hH0 : H ≠ 0) (n : G) :
    conv (fun m => rpowR (F m) p) (fun m => rpowR (H m) q) n ≤
      rpowR (conv F H n) r * rpowR (energy p F) (1-r/p) * rpowR (energy q H) (1-r/q) := by
  let a : G → ℝ := fun m => rpowR (F m) p
  let b : G → ℝ := fun m => rpowR (H m) q
  let A := energy p F
  let B := energy q H
  let C := conv F H n
  have hA : 0 < A := energy_positive hF hF0
  have hB : 0 < B := energy_positive hH hH0
  have hFm := (memOne_of_small_exponent h.hp h.hp1 hF).1
  have hHm := (memOne_of_small_exponent h.hq h.hq1 hH).1
  have ha : Summable a := by simpa only [a, abs_of_nonneg (hFn _)] using hF.2
  have hb : Summable b := by simpa only [b, abs_of_nonneg (hHn _)] using hH.2
  have han : Nonnegative a := fun m => Real.rpow_nonneg (hFn m) _
  have hbn : Nonnegative b := fun m => Real.rpow_nonneg (hHn m) _
  have ha1 : MemSeq 1 a := ⟨by norm_num, by simpa only [Real.rpow_one, abs_of_nonneg (han _)] using ha⟩
  have hb1 : MemSeq 1 b := ⟨by norm_num, by simpa only [Real.rpow_one, abs_of_nonneg (hbn _)] using hb⟩
  have hs := conv_summand_summable hFn hHn hFm hHm n
  have hs' := conv_summand_summable han hbn ha1 hb1 n
  have hCn : 0 ≤ C := conv_nonnegative hFn hHn n
  change conv a b n ≤ rpowR C r * rpowR A (1-r/p) * rpowR B (1-r/q)
  by_cases hz : C = 0
  · have hpoint (m : G) : F m * H (n-m) = 0 := by
      have hh := hs.le_tsum m (fun j _ => mul_nonneg (hFn j) (hHn (n-j)))
      change F m * H (n-m) ≤ C at hh
      exact le_antisymm (hh.trans_eq hz) (mul_nonneg (hFn m) (hHn (n-m)))
    have hzero : ∀ m, a m * b (n-m) = 0 := by
      intro m
      rcases mul_eq_zero.mp (hpoint m) with hm | hm <;>
        simp [a,b,hm,Real.zero_rpow h.hp.ne',Real.zero_rpow h.hq.ne']
    unfold conv
    simp_rw [hzero]
    simp [hz, Real.zero_rpow h.hr.ne']
  have hC : 0 < C := lt_of_le_of_ne hCn (Ne.symm hz)
  let D := rpowR C r * rpowR A (1-r/p) * rpowR B (1-r/q)
  have hD : 0 < D := by dsimp [D]; positivity
  let u : G → ℝ := fun m => F m*H (n-m)/C
  let v : G → ℝ := fun m => a m/A
  let w : G → ℝ := fun m => b (n-m)/B
  let e : G ≃ G :=
    { toFun := fun m => n - m
      invFun := fun m => n - m
      left_inv := fun m => sub_sub_cancel n m
      right_inv := fun m => sub_sub_cancel n m }
  have hbr : Summable (fun m => b (n-m)) := hb.comp_injective e.injective
  have hu := hs.div_const C
  have hv := ha.div_const A
  have hw := hbr.div_const B
  have hsumu : (∑' m, u m)=1 := by dsimp [u]; rw [tsum_div_const]; change C/C=1; exact div_self hC.ne'
  have hsuma : (∑' m, a m)=A := by simp [a,A,energy,abs_of_nonneg (hFn _)]
  have hsumb : (∑' m, b m)=B := by simp [b,B,energy,abs_of_nonneg (hHn _)]
  have hsumv : (∑' m, v m)=1 := by dsimp [v]; rw [tsum_div_const,hsuma,div_self hA.ne']
  have hsumw : (∑' m, w m)=1 := by
    dsimp [w]; rw [tsum_div_const,show (∑' m,b (n-m))=∑' m,b m from e.tsum_eq b,hsumb,div_self hB.ne']
  have hbound (m : G) : a m*b (n-m)/D ≤ r*u m+(1-r/p)*v m+(1-r/q)*w m :=
    reverse_young_term_candidate p q r (F m) (H (n-m)) A B C h (hFn m) (hHn (n-m)) hA hB hC
  have hsum := (hs'.div_const D).tsum_le_tsum hbound (((hu.mul_left r).add (hv.mul_left (1-r/p))).add (hw.mul_left (1-r/q)))
  change tsum (fun m : G => a m * b (n - m) / D) ≤
    tsum (fun m : G => r * u m + (1 - r / p) * v m + (1 - r / q) * w m) at hsum
  rw [tsum_div_const, ((hu.mul_left r).add (hv.mul_left (1-r/p))).tsum_add (hw.mul_left (1-r/q)),
    (hu.mul_left r).tsum_add (hv.mul_left (1-r/p)),tsum_mul_left,tsum_mul_left,tsum_mul_left,hsumu,hsumv,hsumw] at hsum
  have hweights := (admissible_weights_candidate h).2.2
  simp only [mul_one] at hsum
  rw [hweights] at hsum
  exact ((div_le_iff₀ hD).1 hsum).trans_eq (one_mul D)

-- Tonelli supplies the total mass of the powered inputs; taking an extended
-- rth root makes the result valid also when the output r-energy diverges.
theorem reverse_young_group_candidate {G : Type*} [AddCommGroup G] (p q r : ℝ)
    (h : Admissible p q r) (F H : G → ℝ) (hFG : Eligible p q F H) :
    extendedNorm p F * extendedNorm q H ≤ extendedNorm r (conv F H) := by
  rcases hFG with ⟨hF,hH,hFn,hHn,hF0,hH0⟩
  let a : G → ℝ := fun m => rpowR (F m) p
  let b : G → ℝ := fun m => rpowR (H m) q
  let A := energy p F
  let B := energy q H
  let K := rpowR A (1-r/p)*rpowR B (1-r/q)
  have hA := energy_positive hF hF0
  have hB := energy_positive hH hH0
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have ha : Summable a := by simpa only [a,abs_of_nonneg (hFn _)] using hF.2
  have hb : Summable b := by simpa only [b,abs_of_nonneg (hHn _)] using hH.2
  have han : Nonnegative a := fun m => Real.rpow_nonneg (hFn m) _
  have hbn : Nonnegative b := fun m => Real.rpow_nonneg (hHn m) _
  have ha1 : MemSeq 1 a := ⟨by norm_num,by simpa only [Real.rpow_one,abs_of_nonneg (han _)] using ha⟩
  have hb1 : MemSeq 1 b := ⟨by norm_num,by simpa only [Real.rpow_one,abs_of_nonneg (hbn _)] using hb⟩
  have hma : quasiNorm 1 a=A := by simp [mass_eq_tsum_abs,a,A,energy,abs_of_nonneg (han _),abs_of_nonneg (hFn _)]
  have hmb : quasiNorm 1 b=B := by simp [mass_eq_tsum_abs,b,B,energy,abs_of_nonneg (hbn _),abs_of_nonneg (hHn _)]
  obtain ⟨hm,hmass⟩ := conv_mass_candidate han hbn ha1 hb1
  have hmass' : (∑' n,ENNReal.ofReal (conv a b n))=ENNReal.ofReal (A*B) := by
    rw [← hma,← hmb,← hmass,mass_eq_tsum_abs,ENNReal.ofReal_tsum_of_nonneg (fun _=>abs_nonneg _) (abs_summable_of_memOne hm)]
    simp only [abs_of_nonneg (conv_nonnegative han hbn _)]
  have hpoint (n : G) : ENNReal.ofReal (conv a b n) ≤
      ENNReal.ofReal K * ENNReal.ofReal (rpowR |conv F H n| r) := by
    rw [← ENNReal.ofReal_mul hK.le,abs_of_nonneg (conv_nonnegative hFn hHn n)]
    apply ENNReal.ofReal_le_ofReal
    have hh := reverse_young_row_candidate p q r h F H hF hH hFn hHn hF0 hH0 n
    change conv a b n ≤ rpowR (conv F H n) r * rpowR A (1-r/p)*rpowR B (1-r/q) at hh
    simpa [K,mul_assoc,mul_left_comm,mul_comm] using hh
  have htotal := ENNReal.tsum_le_tsum hpoint
  rw [hmass',ENNReal.tsum_mul_left] at htotal
  change ENNReal.ofReal (A*B) ≤ ENNReal.ofReal K * extendedEnergy r (conv F H) at htotal
  have hid : K*(rpowR A (r/p)*rpowR B (r/q))=A*B := by
    have h1 : rpowR A (1-r/p)*rpowR A (r/p)=A := by
      rw [← Real.rpow_add hA,show 1-r/p+r/p=1 by ring,Real.rpow_one]
    have h2 : rpowR B (1-r/q)*rpowR B (r/q)=B := by
      rw [← Real.rpow_add hB,show 1-r/q+r/q=1 by ring,Real.rpow_one]
    dsimp [K]; calc
      _ = (rpowR A (1-r/p)*rpowR A (r/p))*(rpowR B (1-r/q)*rpowR B (r/q)) := by ring
      _ = _ := by rw [h1,h2]
  rw [← hid,ENNReal.ofReal_mul hK.le] at htotal
  have hE : ENNReal.ofReal (rpowR A (r/p)*rpowR B (r/q)) ≤ extendedEnergy r (conv F H) :=
    (ENNReal.mul_le_mul_left (by positivity : ENNReal.ofReal K ≠ 0) ENNReal.ofReal_ne_top).1 htotal
  apply (ENNReal.rpow_le_rpow_iff h.hr).1
  rw [ENNReal.mul_rpow_of_nonneg _ _ h.hr.le]
  unfold extendedNorm
  rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    show 1/p*r=r/p by ring,show 1/q*r=r/q by ring,show 1/r*r=1 by field_simp [h.hr.ne'],ENNReal.rpow_one,
    extendedEnergy_eq_of_mem hF,extendedEnergy_eq_of_mem hH,
    ENNReal.ofReal_rpow_of_nonneg (energy_nonnegative p F) (div_nonneg h.hr.le h.hp.le),
    ENNReal.ofReal_rpow_of_nonneg (energy_nonnegative q H) (div_nonneg h.hr.le h.hq.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
  exact hE

theorem reverse_young_candidate : reverseYoung := by
  intro d p q r h F H hFG
  exact reverse_young_group_candidate p q r h F H hFG

end ReverseYoung
