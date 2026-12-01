import ReverseYoung.Geometry.ScalarCancellation

namespace ReverseYoung
open Statement

-- Strict concavity of the chord, at interior points only.
theorem normalized_chord_strict_candidate (r z : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hz : 0 < z) (hz1 : z < 1) :
    Real.rpow 2 r < Real.rpow (2-z) r+(Real.rpow 2 r-1)*Real.rpow z r := by
  have hconc := Real.strictConcaveOn_rpow hr hr1
  have h1 := hconc.2 (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (2:ℝ)≠1) (sub_pos.mpr hz1) hz (by ring : 1-z+z=1)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at h1
  rw [show (1-z)*2+z=2-z by ring] at h1
  have hzpow : z ≤ Real.rpow z r := Real.self_le_rpow_of_le_one hz.le hz1.le hr1.le
  have hc : 0 ≤ Real.rpow 2 r-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le)
  have hm := mul_nonneg hc (sub_nonneg.mpr hzpow)
  nlinarith only [h1,hm]

theorem scalar_pair_abs_candidate (r X Y : ℝ) (hX : 0 ≤ X) :
    Real.rpow |X+Y| r+Real.rpow |X-Y| r=Real.rpow (X+|Y|) r+Real.rpow |X-|Y|| r := by
  rcases le_total 0 Y with hy|hy
  · rw [abs_of_nonneg hy,abs_of_nonneg (add_nonneg hX hy)]
  · have hx : 0 ≤ X-Y := sub_nonneg.mpr (hy.trans hX)
    rw [abs_of_nonpos hy,abs_of_nonneg hx,show X+ -Y=X-Y by ring,show X- -Y=X+Y by ring]
    ring

theorem scalar_eq_scaled_candidate (r X Y : ℝ) (hr : 0 < r) (hX : 0 ≤ X) :
    scalarLHS r X Y=scalarRHS r X Y ↔
      Real.rpow (X+|Y|) r+(Real.rpow 2 r-1)*Real.rpow |X-|Y|| r=Real.rpow 2 r*Real.rpow X r := by
  have htwo : 0 < Real.rpow 2 r := by positivity
  have hmul : Real.rpow 2 r*Real.rpow 2 (-r)=1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero]
  have hc : Real.rpow 2 r*cCoeff r=2-Real.rpow 2 r := by
    unfold cCoeff
    rw [mul_sub,← Real.rpow_add (by norm_num : (0:ℝ)<2),show r+(1-r)=1 by ring,Real.rpow_one,mul_one]
  unfold scalarLHS scalarRHS
  rw [scalar_pair_abs_candidate r X Y hX]
  constructor
  · intro h
    have hh := congrArg (fun x : ℝ => Real.rpow 2 r*x) h
    change Real.rpow 2 r*(Real.rpow 2 (-r)*(Real.rpow (X+|Y|) r+Real.rpow |X-|Y|| r)) =
      Real.rpow 2 r*(Real.rpow X r+cCoeff r*Real.rpow |X-|Y|| r) at hh
    rw [← mul_assoc,hmul,one_mul,mul_add,← mul_assoc,hc] at hh
    linarith
  · intro h
    apply (mul_left_cancel₀ htwo.ne')
    rw [← mul_assoc,hmul,one_mul,mul_add,← mul_assoc,hc]
    linarith

theorem scalar_equality_candidate : scalarEquality := by
  intro r X Y hr hr1 hX
  rw [scalar_eq_scaled_candidate r X Y hr hX.le]
  let w := |Y|
  have hw : 0 ≤ w := abs_nonneg _
  have hc : 0 < Real.rpow 2 r-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  change Real.rpow (X+w) r+(Real.rpow 2 r-1)*Real.rpow |X-w| r=Real.rpow 2 r*Real.rpow X r ↔ Y=0 ∨ w=X
  constructor
  · intro h
    by_cases h0 : Y=0
    · exact Or.inl h0
    right
    by_contra hne
    have hwpos : 0 < w := abs_pos.mpr h0
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · let z := (X-w)/X
      have hz : 0 < z := div_pos (sub_pos.mpr hlt) hX
      have hz1 : z < 1 := (div_lt_iff₀ hX).2 (by linarith)
      have hs := normalized_chord_strict_candidate r z hr hr1 hz hz1
      have h1 : X*(2-z)=X+w := by dsimp [z]; field_simp [hX.ne']; ring
      have h2 : X*z=X-w := by dsimp [z]; field_simp [hX.ne']; ring
      rw [← h1,Real.mul_rpow hX.le (by linarith : 0 ≤ 2-z),abs_of_nonneg (sub_nonneg.mpr hlt.le),← h2,Real.mul_rpow hX.le hz.le] at h
      have hh := mul_lt_mul_of_pos_left hs (Real.rpow_pos_of_pos hX r)
      nlinarith only [h,hh]
    · have hstrict := Real.rpow_lt_rpow (by positivity : 0 ≤ 2*X) (show 2*X<X+w by linarith) hr
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX.le] at hstrict
      have hn := mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg (X-w)) r)
      linarith
  · rintro (h0|h0)
    · simp [w,h0,abs_of_nonneg hX.le] <;> ring
    · rw [h0,sub_self,abs_zero,Real.zero_rpow hr.ne',mul_zero,add_zero,show X+X=2*X by ring,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX.le]
end ReverseYoung
