import ReverseYoung.Hartley.Autocorrelation

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

theorem rev_norm_v5 {G : Type*} [AddCommGroup G] (s : ℝ) (f : G → ℝ) :
    quasiNorm s (rev f) = quasiNorm s f := by
  unfold quasiNorm energy rev
  let e : G ≃ G := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  rw [show (∑' i : G, rpowR |f (-i)| s) = ∑' i : G, rpowR |f i| s from
    e.tsum_eq (fun i => rpowR |f i| s)]

theorem rev_eligible_v5 {p q : ℝ} {F G : ℤ → ℝ} (hFG : Eligible p q F G) :
    Eligible p q F (rev G) := by
  refine ⟨hFG.1,mem_rev_candidate q G hFG.2.1,hFG.2.2.1,fun n => hFG.2.2.2.1 (-n),hFG.2.2.2.2.1,?_⟩
  intro hz
  apply hFG.2.2.2.2.2
  funext n
  have h := congrFun hz (-n)
  simpa [rev] using h

theorem hartley_normalized_remainder_v5 (p q r : ℝ) (he : Interior p q r)
    (F G : ℤ → ℝ) (hFG : Eligible p q F G) :
    let B := conv F (rev G)
    let P := quasiNorm p F*quasiNorm q G
    ENNReal.ofReal (rpowR 2 (r-1))*extendedEnergy r B +
      ENNReal.ofReal (kappa r 1*(quasiNorm 2 B)^2/rpowR P (2-r)) ≤ extendedEnergy r (hartley F G) ∧
    ENNReal.ofReal (rpowR 2 (1-1/r)*P) < extendedNorm r (hartley F G) := by
  dsimp only
  let A := conv F G
  let B := conv F (rev G)
  let P := quasiNorm p F*quasiNorm q G
  have hP : 0<P := mul_pos (norm_positive_candidate hFG.1 hFG.2.2.2.2.1) (norm_positive_candidate hFG.2.1 hFG.2.2.2.2.2)
  have hF := memOne_of_small_exponent he.hp he.hp1.le hFG.1
  have hG := memOne_of_small_exponent he.hq he.hq1.le hFG.2.1
  have hGr := mem_rev_candidate 1 G hG.1
  have hRG := rev_eligible_v5 hFG
  have hAn : Nonnegative A := conv_nonnegative hFG.2.2.1 hFG.2.2.2.1
  have hBn : Nonnegative B := conv_nonnegative hRG.2.2.1 hRG.2.2.2.1
  have hAm := conv_mass_candidate hFG.2.2.1 hFG.2.2.2.1 hF.1 hG.1
  have hBm := conv_mass_candidate hRG.2.2.1 hRG.2.2.2.1 hF.1 hGr
  have hmassA : quasiNorm 1 A = quasiNorm 1 F * quasiNorm 1 G := hAm.2
  have hmassB : quasiNorm 1 B = quasiNorm 1 F * quasiNorm 1 G := by
    rw [show quasiNorm 1 B = quasiNorm 1 F * quasiNorm 1 (rev G) from hBm.2,rev_norm_v5]
  have hM : massBound A B ≤ P := by
    unfold massBound
    rw [hmassA,hmassB,max_self]
    exact mul_le_mul hF.2 hG.2 (quasiNorm_nonneg 1 G) (quasiNorm_nonneg p F)
  have hB0 : B ≠ 0 := by
    intro hz
    have hp := mul_pos (norm_positive_candidate hF.1 hFG.2.2.2.2.1)
      (norm_positive_candidate hG.1 hFG.2.2.2.2.2)
    have hzero : quasiNorm 1 (0 : ℤ → ℝ) = 0 := by
      rw [mass_eq_tsum_abs]
      simp
    rw [hz, hzero] at hmassB
    exact hp.ne' hmassB.symm
  have hBeq : quasiNorm 2 A = quasiNorm 2 B := (autocorrelation_candidate F G hF.1 hG.1).2.2
  have hsqrt : 1 < Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hmain := abstract_remainder_candidate ℤ Neg.neg (fun n => neg_neg n) A B r 1
    hAn hBn hAm.1 hBm.1 hB0 he.hr he.hr1 (by norm_num) hsqrt (by rw [hBeq,one_mul])
  have hMp := massBound_pos (A:=A) hBm.1 hB0
  have hK := positive_kappa_candidate r 1 he.hr he.hr1 (by norm_num) hsqrt
  have hpow := Real.rpow_le_rpow hMp.le hM (by linarith [he.hr1] : 0 ≤ 2-r)
  have hcompare : kappa r 1*(quasiNorm 2 B)^2/rpowR P (2-r) ≤
      kappa r 1*(quasiNorm 2 B)^2/rpowR (massBound A B) (2-r) :=
    div_le_div_of_nonneg_left (mul_nonneg hK.le (sq_nonneg (quasiNorm 2 B)))
      (Real.rpow_pos_of_pos hMp _) hpow
  have hfirst := (add_le_add_left (ENNReal.ofReal_le_ofReal hcompare) _).trans hmain
  have hBnorm : ENNReal.ofReal P ≤ extendedNorm r B := by
    have hh := reverse_young_group_candidate p q r he.admissible F (rev G) hRG
    rw [extendedNorm_of_mem_candidate hRG.1,extendedNorm_of_mem_candidate hRG.2.1,rev_norm_v5,
        ← ENNReal.ofReal_mul (quasiNorm_nonneg p F)] at hh
    exact hh
  have hR : 0 < kappa r 1*(quasiNorm 2 B)^2/rpowR P (2-r) :=
    div_pos (mul_pos hK (pow_pos (norm_positive_candidate (memTwo_of_memOne_candidate hBm.1) hB0) 2))
      (Real.rpow_pos_of_pos hP _)
  exact ⟨hfirst,strict_remainder_norm_candidate r P _ he.hr hP hR B (hartley F G) hBnorm hfirst⟩

theorem hartley_remainder_candidate : hartleyRemainder := by
  intro h p q r hh he f g hf hg hfn hgn hf0 hg0
  let F := scale h p f
  let G := scale h q g
  have hp := Real.rpow_pos_of_pos hh (1/p)
  have hq := Real.rpow_pos_of_pos hh (1/q)
  have hF : MemSeq p F := mem_scale_candidate p _ f hp.le (weighted_mem_inverse_candidate h p f hf)
  have hG : MemSeq q G := mem_scale_candidate q _ g hq.le (weighted_mem_inverse_candidate h q g hg)
  have hF0 : F ≠ 0 := by
    intro hz; apply hf0; funext n
    have hx := congrFun hz n
    change rpowR h (1/p)*f n=0 at hx
    exact (mul_eq_zero.mp hx).resolve_left hp.ne'
  have hG0 : G ≠ 0 := by
    intro hz; apply hg0; funext n
    have hx := congrFun hz n
    change rpowR h (1/q)*g n=0 at hx
    exact (mul_eq_zero.mp hx).resolve_left hq.ne'
  have hFG : Eligible p q F G := ⟨hF,hG,fun n => mul_nonneg hp.le (hfn n),fun n => mul_nonneg hq.le (hgn n),hF0,hG0⟩
  have hmain := hartley_normalized_remainder_v5 p q r he F G hFG
  obtain ⟨_,_,hnf,hng,hnu⟩ := hartley_scaling_candidate h p q r hh he f g hf hg
  refine ⟨hmain.1,?_⟩
  rw [hnf,hng,hnu,extendedNorm_of_mem_candidate hF,extendedNorm_of_mem_candidate hG,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (1-1/r)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (1-1/r)) (quasiNorm_nonneg p F))]
  simpa [mul_assoc] using hmain.2

theorem hartley_delta_zero_v5 : hartley (delta (0:ℤ)) (delta 0) = delta 0 := by
  classical
  funext n
  rw [hartley_delta_candidate]
  by_cases hn : n=0
  · simp [hn,delta]
  · have hneg : -n ≠ 0 := by omega
    simp [delta,hn,hneg]

theorem global_hartley_bounds_candidate : globalHartleyBounds := by
  intro h p q r hh he
  refine ⟨?_,?_⟩
  · unfold weightedOptimal
    apply le_sInf
    rintro v ⟨F,G,hF,hG,hFn,hGn,hF0,hG0,rfl⟩
    have hFG : Eligible p q F G := ⟨weighted_mem_inverse_candidate h p F hF,weighted_mem_inverse_candidate h q G hG,hFn,hGn,hF0,hG0⟩
    rw [weighted_quotient_candidate h p q r hh he F G hFG]
    obtain ⟨hz,ht⟩ := eligible_denominator_candidate hFG
    unfold quotient
    rw [ENNReal.le_div_iff_mul_le (Or.inl hz) (Or.inl ht)]
    rw [extendedNorm_of_mem_candidate hFG.1,extendedNorm_of_mem_candidate hFG.2.1,
      ← ENNReal.ofReal_mul (quasiNorm_nonneg p F),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (1-1/r))]
    simpa [mul_assoc] using (hartley_normalized_remainder_v5 p q r he F G hFG).2.le
  · have hu := weighted_optimal_witness_candidate h p q r hh he (delta 0) (delta 0)
      (delta_eligible_candidate (0:ℤ) p q he.hp he.hq)
    unfold quotient at hu
    rw [hartley_delta_zero_v5,(delta_mem_candidate (0:ℤ) p he.hp).2,
      (delta_mem_candidate (0:ℤ) q he.hq).2,(delta_mem_candidate (0:ℤ) r he.hr).2] at hu
    simpa using hu
end ReverseYoung
