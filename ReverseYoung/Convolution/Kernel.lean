import ReverseYoung.Convolution.NonconvexMixing

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

theorem memTwo_of_memOne_candidate {ι : Type*} {f : ι → ℝ} (hf : MemSeq 1 f) : MemSeq 2 f := by
  refine ⟨by norm_num,?_⟩
  simpa only [Real.rpow_two,sq_abs] using square_summable_of_memOne hf

theorem memOne_square_candidate {ι : Type*} {f : ι → ℝ} (hf : MemSeq 1 f) : MemSeq 1 (fun i => (f i)^2) := by
  refine ⟨by norm_num,?_⟩
  have hsq : ∀ i : ι, |(f i)^2| = (f i)^2 :=
    fun i => abs_of_nonneg (sq_nonneg (f i))
  simp only [Real.rpow_one, hsq]
  exact square_summable_of_memOne hf

theorem mass_square_candidate {ι : Type*} (f : ι → ℝ) : quasiNorm 1 (fun i => (f i)^2) = sqSum f := by
  rw [mass_eq_tsum_abs]
  unfold sqSum
  congr 1
  funext i
  exact abs_of_nonneg (sq_nonneg (f i))

-- Weighted variance: E[X^2] - E[X]^2 >= 0. All rows are absolutely
-- summable because nu and B have finite mass, and B is bounded.
theorem kernel_row_square_candidate {G : Type*} [AddCommGroup G] (nu B : G → ℝ)
    (hn : Nonnegative nu) (hb : Nonnegative B) (hnm : MemSeq 1 nu) (hbm : MemSeq 1 B)
    (hm : quasiNorm 1 nu=1) (k : G) :
    (conv nu B k)^2 ≤ conv nu (fun i => (B i)^2) k := by
  let a := conv nu B k
  have hν : Summable nu := by
    convert abs_summable_of_memOne hnm using 1
    funext i; rw [abs_of_nonneg (hn i)]
  have hνsum : (∑' i,nu i)=1 := by
    rw [mass_eq_tsum_abs] at hm
    simpa only [abs_of_nonneg (hn _)] using hm
  have h1 := conv_summand_summable hn hb hnm hbm k
  have h2 := conv_summand_summable hn (fun i => sq_nonneg (B i)) hnm (memOne_square_candidate hbm) k
  let v : G → ℝ := fun i => nu i*(B (k-i))^2-2*a*(nu i*B (k-i))+a^2*nu i
  have hv : Summable v := (h2.sub (h1.mul_left (2*a))).add (hν.mul_left (a^2))
  have hvn (i : G) : 0≤v i := by
    have he : v i=nu i*(B (k-i)-a)^2 := by dsimp [v]; ring
    rw [he]; exact mul_nonneg (hn i) (sq_nonneg _)
  have hsum : 0≤∑' i,v i := tsum_nonneg hvn
  dsimp [v] at hsum
  rw [((h2.sub (h1.mul_left (2*a))).tsum_add (hν.mul_left (a^2))),
    h2.tsum_sub (h1.mul_left (2*a)),tsum_mul_left,tsum_mul_left,hνsum] at hsum
  change 0≤conv nu (fun i => (B i)^2) k-2*a*a+a^2*1 at hsum
  change a^2≤_
  nlinarith

theorem kernel_contraction_candidate {G : Type*} [AddCommGroup G] (nu B : G → ℝ)
    (hn : Nonnegative nu) (hb : Nonnegative B) (hnm : MemSeq 1 nu) (hbm : MemSeq 1 B)
    (hm : quasiNorm 1 nu=1) : quasiNorm 2 (conv nu B) ≤ quasiNorm 2 B := by
  have hA := conv_mass_candidate hn hb hnm hbm
  have hS := conv_mass_candidate hn (fun i => sq_nonneg (B i)) hnm (memOne_square_candidate hbm)
  have hs : Summable (conv nu (fun i => (B i)^2)) := by
    convert abs_summable_of_memOne hS.1 using 1
    funext i
    rw [abs_of_nonneg (conv_nonnegative hn (fun i => sq_nonneg (B i)) i)]
  have hh := (square_summable_of_memOne hA.1).tsum_le_tsum
    (kernel_row_square_candidate nu B hn hb hnm hbm hm) hs
  have hmass := hS.2
  rw [hm,one_mul,mass_square_candidate,mass_eq_tsum_abs] at hmass
  simp_rw [abs_of_nonneg (conv_nonnegative hn (fun i => sq_nonneg (B i)) _)] at hmass
  rw [hmass] at hh
  rw [quasiNorm_two_eq_sqNorm,quasiNorm_two_eq_sqNorm]
  exact Real.sqrt_le_sqrt hh

theorem kernel_remainder_candidate : kernelRemainder := by
  intro d p q r he nu F G hFG hn hnm hmass
  dsimp only
  let B := conv F G
  let A := conv nu B
  let P := quasiNorm p F*quasiNorm q G
  have hP : 0<P := mul_pos (norm_positive_candidate hFG.1 hFG.2.2.2.2.1) (norm_positive_candidate hFG.2.1 hFG.2.2.2.2.2)
  have hBm := ordinary_mass_candidate d p q r he.admissible F G hFG
  have hBn : Nonnegative B := conv_nonnegative hFG.2.2.1 hFG.2.2.2.1
  have hAn : Nonnegative A := conv_nonnegative hn hBn
  have hAm := conv_mass_candidate hn hBn hnm hBm.1
  have hmassA : quasiNorm 1 A=quasiNorm 1 B := by rw [hAm.2,hmass,one_mul]
  have hM : massBound A B≤1*P := by
    unfold massBound
    rw [hmassA,max_self,one_mul]
    exact hBm.2.2
  have hcontr := kernel_contraction_candidate nu B hn hBn hnm hBm.1 hmass
  have hBnorm : ENNReal.ofReal P≤extendedNorm r B := by
    have hh := reverse_young_candidate d p q r he.admissible F G hFG
    rw [extendedNorm_of_mem_candidate hFG.1,extendedNorm_of_mem_candidate hFG.2.1,← ENNReal.ofReal_mul (quasiNorm_nonneg p F)] at hh
    exact hh
  have hB0 : B≠0 := by
    intro hz
    have hp : 0<quasiNorm 1 F*quasiNorm 1 G := mul_pos
      (norm_positive_candidate (memOne_of_small_exponent he.hp he.hp1.le hFG.1).1 hFG.2.2.2.2.1)
      (norm_positive_candidate (memOne_of_small_exponent he.hq he.hq1.le hFG.2.1).1 hFG.2.2.2.2.2)
    have hh := hBm.2.1
    change quasiNorm 1 B=quasiNorm 1 F*quasiNorm 1 G at hh
    have hzero : quasiNorm 1 (0 : Lattice d → ℝ) = 0 := by
      rw [mass_eq_tsum_abs]
      simp
    rw [hz, hzero] at hh
    exact hp.ne' hh.symm
  have hsqrt : 1<Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have htr := transfer_candidate d p q r 1 1 1 he F G A B hFG hAn hBn hAm.1 hBm.1
    (by norm_num) hsqrt (by norm_num) (by norm_num) (by simpa using hcontr) hM (by simpa using hBnorm)
  simp only [Real.one_rpow,div_one,one_mul] at htr
  have hK := positive_kappa_candidate r 1 he.hr he.hr1 (by norm_num) hsqrt
  have hR : 0<kappa r 1*(quasiNorm 2 B)^2/rpowR P (2-r) := by
    have h2 := norm_positive_candidate (memTwo_of_memOne_candidate hBm.1) hB0
    exact div_pos (mul_pos hK (pow_pos h2 2)) (Real.rpow_pos_of_pos hP _)
  exact ⟨htr.1,strict_remainder_norm_candidate r P _ he.hr hP hR B (coupled Neg.neg A B) hBnorm htr.1⟩
end ReverseYoung
