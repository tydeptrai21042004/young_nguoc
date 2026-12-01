import ReverseYoung.Geometry.Compatibility
import ReverseYoung.Geometry.Balance
import ReverseYoung.Geometry.ScalarCancellation
import ReverseYoung.Geometry.Assembly

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

theorem pair_sum_le_mass {ι : Type*} {B : ι → ℝ} (hB : MemSeq 1 B) (hb : Nonnegative B)
    {i j : ι} (hij : i ≠ j) : B i+B j ≤ quasiNorm 1 B := by
  classical
  rw [mass_eq_tsum_abs]
  have h := (abs_summable_of_memOne hB).sum_le_tsum ({i,j} : Finset ι) (fun k _ => abs_nonneg (B k))
  simpa [Finset.sum_pair hij,abs_of_nonneg (hb i),abs_of_nonneg (hb j)] using h

theorem power_scale_candidate (r M t : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hM : 0 < M) (ht : 0 ≤ t) (htM : t ≤ M) : t^2/rpowR M (2-r) ≤ rpowR t r := by
  have hMp := Real.rpow_pos_of_pos hM (2-r)
  apply (div_le_iff₀ hMp).2
  by_cases hzero : t=0
  · simp [hzero,Real.zero_rpow hr.ne']
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
  have hmono := Real.rpow_le_rpow ht htM (by linarith : 0 ≤ 2-r)
  have heq : rpowR t r*rpowR t (2-r)=t^2 := by
    rw [← Real.rpow_add ht',show r+(2-r)=2 by ring,Real.rpow_two]
  rw [← heq]
  exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg ht r)

noncomputable def localWeight {ι : Type*} (r : ℝ) (σ : ι → ι) (A B : ι → ℝ) (i : ι) : ℝ :=
  aCoeff r*(fixedPart σ B i)^2 + cCoeff r*(pairX σ B i-pairY σ A i)^2/2 + dCoeff r*(pairD σ B i)^2/2

theorem localWeight_nonneg {ι : Type*} (r : ℝ) (σ : ι → ι) (A B : ι → ℝ)
    (hr : 0 < r) (hr1 : r < 1) (i : ι) : 0 ≤ localWeight r σ A B i := by
  have ha := coeff_a_pos r hr1
  have hc := coeff_c_pos r hr1
  have hd := coeff_d_pos r hr hr1
  unfold localWeight
  positivity

theorem massBound_pos {ι : Type*} {A B : ι → ℝ} (hB : MemSeq 1 B) (hBn : B ≠ 0) : 0 < massBound A B := by
  have hex : ∃ i, B i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hBn (funext h)
  obtain ⟨i,hi⟩ := hex
  have hp := abs_pos.mpr hi
  exact hp.trans_le ((abs_le_mass hB i).trans (le_max_right _ _))

-- Averaging an orbit over its two members avoids making a choice of representatives.
theorem local_remainder_candidate {ι : Type*} (σ : ι → ι) (hσ : Function.Involutive σ)
    (A B : ι → ℝ) (ha : Nonnegative A) (hb : Nonnegative B) (hA : MemSeq 1 A) (hB : MemSeq 1 B)
    (hBn : B ≠ 0) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (i : ι) :
    rpowR 2 (r-1)*(rpowR |B i| r+rpowR |B (σ i)| r)/2 +
      localWeight r σ A B i/rpowR (massBound A B) (2-r) ≤
      (rpowR |coupled σ A B i| r+rpowR |coupled σ A B (σ i)| r)/2 := by
  classical
  let M := massBound A B
  let S := rpowR M (2-r)
  have hM := massBound_pos (A := A) hB hBn
  have hS : 0 < S := Real.rpow_pos_of_pos hM (2-r)
  have haC := coeff_a_pos r hr1
  have hcC := coeff_c_pos r hr1
  have hdC := coeff_d_pos r hr hr1
  by_cases hi : σ i=i
  · have hbM : B i ≤ M := by
      have h := abs_le_mass hB i
      rw [abs_of_nonneg (hb i)] at h
      exact h.trans (le_max_right _ _)
    have hs := power_scale_candidate r M (B i) hr hr1 hM (hb i) hbM
    have hs' := mul_le_mul_of_nonneg_left hs haC.le
    rw [hi,coupled_fixed A B hi]
    simp only [localWeight,fixedPart,pairX,pairY,pairD,if_pos hi,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,add_zero,abs_of_nonneg (hb i)]
    change rpowR 2 (r-1)*(rpowR (B i) r+rpowR (B i) r)/2 + aCoeff r*(B i)^2/S ≤ _
    unfold aCoeff at hs' ⊢
    rw [← mul_div_assoc] at hs' 
    linarith only [hs']
  · let X := B i+B (σ i)
    let Y := A i-A (σ i)
    have hX : 0 ≤ X := add_nonneg (hb i) (hb (σ i))
    have hXM : X ≤ M := (pair_sum_le_mass hB hb (Ne.symm hi)).trans (le_max_right _ _)
    have hAM (j : ι) : A j ≤ M := by
      have h := abs_le_mass hA j
      rw [abs_of_nonneg (ha j)] at h
      exact h.trans (le_max_left _ _)
    have hYM : |Y| ≤ M := by
      dsimp [Y]
      exact abs_le.mpr ⟨by linarith [hAM (σ i),ha i],by linarith [hAM i,ha (σ i)]⟩
    have hEM : abs (X - abs Y) ≤ M := abs_le.mpr ⟨by linarith [abs_nonneg Y],by linarith [abs_nonneg Y]⟩
    have hc := scalar_cancellation_candidate r X Y hr hr1 hX
    unfold scalarLHS scalarRHS at hc
    have hb' := scalar_balance_candidate r (B i) (B (σ i)) hr hr1 (hb i) (hb (σ i))
    change rpowR 2 (r-1)*(rpowR (B i) r+rpowR (B (σ i)) r)+dCoeff r*(B i-B (σ i))^2/rpowR X (2-r) ≤ rpowR X r at hb'
    have he := power_scale_candidate r M (abs (X - abs Y)) hr hr1 hM (abs_nonneg _) hEM
    have hce := mul_le_mul_of_nonneg_left he hcC.le
    rw [sq_abs] at hce
    have hd : dCoeff r*(B i-B (σ i))^2/S ≤ dCoeff r*(B i-B (σ i))^2/rpowR X (2-r) := by
      by_cases hz : X=0
      · have hz' : B i-B (σ i)=0 := by dsimp [X] at hz; linarith [hb i,hb (σ i)]
        simp [hz']
      have hx' : 0 < X := lt_of_le_of_ne hX (Ne.symm hz)
      have hxp := Real.rpow_pos_of_pos hx' (2-r)
      have hmono := Real.rpow_le_rpow hX hXM (by linarith : 0 ≤ 2-r)
      exact div_le_div_of_nonneg_left (by positivity) hxp hmono
    have hpair := coupled_pair hσ A B i
    have hp (z : ℝ) : rpowR |z/2| r = rpowR 2 (-r)*rpowR |z| r := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Real.div_rpow (abs_nonneg _) (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      ring
    rw [hpair.1,hpair.2,hp,hp]
    simp only [localWeight,fixedPart,pairX,pairY,pairD,if_neg hi,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,abs_of_nonneg (hb i),abs_of_nonneg (hb (σ i))]
    change rpowR 2 (r-1)*(rpowR (B i) r+rpowR (B (σ i)) r)/2 +
      (cCoeff r*(X-|Y|)^2/2+dCoeff r*(B i-B (σ i))^2/2)/S ≤
      (rpowR 2 (-r)*rpowR |X+Y| r+rpowR 2 (-r)*rpowR |X-Y| r)/2
    rw [← mul_div_assoc] at hce
    rw [add_div]
    -- Collect the terms with the common positive scale denominator.
    calc
      _ = (rpowR 2 (r-1)*(rpowR (B i) r+rpowR (B (σ i)) r)+
          cCoeff r*(X-|Y|)^2/S+dCoeff r*(B i-B (σ i))^2/S)/2 := by ring
      _ ≤ _ := by nlinarith only [hc,hb',hce,hd]

theorem localWeight_summable {ι : Type*} (σ : ι → ι) (hσ : Function.Involutive σ)
    (A B : ι → ℝ) (hA : SqSummable A) (hB : SqSummable B) (r : ℝ) : Summable (localWeight r σ A B) := by
  have hf := fixed_summable (σ := σ) hB
  have hd := pairD_summable hσ hB
  have he := sqSummable_sub (pairX_summable hσ hB) (pairY_summable hσ hA)
  exact ((hf.mul_left (aCoeff r)).add ((he.mul_left (cCoeff r)).div_const 2)).add ((hd.mul_left (dCoeff r)).div_const 2)

theorem localWeight_sum {ι : Type*} (σ : ι → ι) (hσ : Function.Involutive σ)
    (A B : ι → ℝ) (hA : SqSummable A) (hB : SqSummable B) (r : ℝ) :
    (∑' i, localWeight r σ A B i) = aCoeff r*fixedSq σ B+cCoeff r*cancellationSq σ A B+dCoeff r*imbalanceSq σ B := by
  have hf := fixed_summable (σ := σ) hB
  have hd := pairD_summable hσ hB
  have he := sqSummable_sub (pairX_summable hσ hB) (pairY_summable hσ hA)
  unfold localWeight
  rw [((hf.mul_left (aCoeff r)).add ((he.mul_left (cCoeff r)).div_const 2)).tsum_add ((hd.mul_left (dCoeff r)).div_const 2),
    (hf.mul_left (aCoeff r)).tsum_add ((he.mul_left (cCoeff r)).div_const 2),tsum_mul_left,tsum_div_const,tsum_mul_left,tsum_div_const,tsum_mul_left]
  change aCoeff r*sqSum (fixedPart σ B)+cCoeff r*sqSum (fun i => pairX σ B i-pairY σ A i)/2+dCoeff r*sqSum (pairD σ B)/2 = _
  rw [fixed_sq_eq, mul_div_assoc,cancellation_sq_eq,mul_div_assoc,imbalance_sq_eq]

-- Direct summation in ENNReal retains divergent r-energies.
theorem orbit_remainder_sum_candidate {ι : Type*} (σ : ι → ι) (hσ : Function.Involutive σ)
    (A B : ι → ℝ) (ha : Nonnegative A) (hb : Nonnegative B) (hA : MemSeq 1 A) (hB : MemSeq 1 B)
    (hBn : B ≠ 0) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (rpowR 2 (r-1))*extendedEnergy r B +
      ENNReal.ofReal ((aCoeff r*fixedSq σ B+cCoeff r*cancellationSq σ A B+dCoeff r*imbalanceSq σ B)/rpowR (massBound A B) (2-r)) ≤
      extendedEnergy r (coupled σ A B) := by
  let S := rpowR (massBound A B) (2-r)
  let c := rpowR 2 (r-1)
  let W := localWeight r σ A B
  let b : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (rpowR |B i| r)
  let u : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (rpowR |coupled σ A B i| r)
  let e : ι ≃ ι := ⟨σ,σ,hσ,hσ⟩
  have hS : 0 < S := Real.rpow_pos_of_pos (massBound_pos (A := A) hB hBn) _
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hW (i : ι) : 0 ≤ W i := localWeight_nonneg r σ A B hr hr1 i
  have hp : ∀ i, ENNReal.ofReal (c/2)*(b i+b (σ i))+ENNReal.ofReal (W i/S) ≤ ENNReal.ofReal (1/2)*(u i+u (σ i)) := by
    intro i
    have h := ENNReal.ofReal_le_ofReal (local_remainder_candidate σ hσ A B ha hb hA hB hBn r hr hr1 i)
    change ENNReal.ofReal (c*(rpowR |B i| r+rpowR |B (σ i)| r)/2+W i/S) ≤ ENNReal.ofReal ((rpowR |coupled σ A B i| r+rpowR |coupled σ A B (σ i)| r)/2) at h
    rw [show c*(rpowR |B i| r+rpowR |B (σ i)| r)/2=(c/2)*(rpowR |B i| r+rpowR |B (σ i)| r) by ring,
      show (rpowR |coupled σ A B i| r+rpowR |coupled σ A B (σ i)| r)/2=(1/2)*(rpowR |coupled σ A B i| r+rpowR |coupled σ A B (σ i)| r) by ring] at h
    rw [ENNReal.ofReal_add (by positivity) (div_nonneg (hW i) hS.le),ENNReal.ofReal_mul (by positivity : 0 ≤ c/2),
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)] at h
    exact h
  have h := ENNReal.tsum_le_tsum hp
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_add] at h
  change ENNReal.ofReal (c/2)*((∑' i,b i)+(∑' i,b (e i))) + (∑' i,ENNReal.ofReal (W i/S)) ≤ ENNReal.ofReal (1/2)*((∑' i,u i)+(∑' i,u (e i))) at h
  rw [e.tsum_eq b,e.tsum_eq u,← mul_two,← mul_two] at h
  have hhalf : ENNReal.ofReal (1/2:ℝ)*2=1 := by
    calc
      ENNReal.ofReal (1/2:ℝ)*2 = ENNReal.ofReal ((1/2:ℝ)*2) := by
        rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      _ = 1 := by norm_num
  have hc2 : ENNReal.ofReal (c/2)*2=ENNReal.ofReal c := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by positivity : 0 ≤ c/2)]
    congr 1 <;> ring
  rw [mul_comm (∑' i,b i) (2:ℝ≥0∞),← mul_assoc,hc2] at h
  rw [mul_comm (∑' i,u i) (2:ℝ≥0∞),← mul_assoc,hhalf,one_mul] at h
  have hsum := localWeight_summable σ hσ A B (square_summable_of_memOne hA) (square_summable_of_memOne hB) r
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (hW i) hS.le) (hsum.div_const S),tsum_div_const,
    localWeight_sum σ hσ A B (square_summable_of_memOne hA) (square_summable_of_memOne hB) r] at h
  exact h

-- Theorem 2.3. All auxiliary quantities are the actual sequence sums.
theorem abstract_remainder_candidate : abstractRemainder := by
  intro ι _ σ hσ A B r lam ha hb hA hB hBn hr hr1 hlam hlam2 hnorm
  have h := orbit_remainder_sum_candidate σ hσ A B ha hb hA hB hBn r hr hr1
  have he := energy_compatibility_candidate ι σ hσ A B lam ha hb hA hB hlam hlam2 hnorm
  let b := Real.sqrt (fixedSq σ B)
  let d := Real.sqrt (imbalanceSq σ B)
  let e := Real.sqrt (cancellationSq σ A B)
  let u := Real.sqrt (2*fixedSq σ B+imbalanceSq σ B)
  let K := max (2/aCoeff r) (1/dCoeff r)
  let W := aCoeff r*fixedSq σ B+cCoeff r*cancellationSq σ A B+dCoeff r*imbalanceSq σ B
  have haC := coeff_a_pos r hr1
  have hcC := coeff_c_pos r hr1
  have hdC := coeff_d_pos r hr hr1
  have hK : 0 < K := lt_of_lt_of_le (by positivity : 0 < 2/aCoeff r) (le_max_left _ _)
  have hf : 0 ≤ fixedSq σ B := by rw [← fixed_sq_eq]; exact sqSum_nonneg _
  have hd : 0 ≤ imbalanceSq σ B := by
    rw [← imbalance_sq_eq]
    exact div_nonneg (sqSum_nonneg _) (by norm_num)
  have he0 : 0 ≤ cancellationSq σ A B := by
    rw [← cancellation_sq_eq]
    exact div_nonneg (sqSum_nonneg _) (by norm_num)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hev : 0 ≤ e := Real.sqrt_nonneg _
  have hu2 : u^2=2*fixedSq σ B+imbalanceSq σ B := Real.sq_sqrt (by positivity)
  have he2 : e^2=cancellationSq σ A B := Real.sq_sqrt he0
  have hT : 0 ≤ quasiNorm 2 B := by rw [quasiNorm_two_eq_sqNorm]; exact sqNorm_nonneg _
  have hleft : 0 ≤ (Real.sqrt 2-lam)*quasiNorm 2 B := mul_nonneg (sub_nonneg.mpr hlam2.le) hT
  have hsq : (Real.sqrt 2-lam)^2*(quasiNorm 2 B)^2 ≤ (u+e)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hleft he 2
  have hK1 : 2/aCoeff r ≤ K := le_max_left _ _
  have hK2 : 1/dCoeff r ≤ K := le_max_right _ _
  have hK1' := (div_le_iff₀ haC).1 hK1
  have hK2' := (div_le_iff₀ hdC).1 hK2
  have hbound : u^2/K+cCoeff r*e^2 ≤ W := by
    rw [hu2,he2]
    have h1 := mul_le_mul_of_nonneg_right hK1' hf
    have h2 := mul_le_mul_of_nonneg_right hK2' hd
    have h3 : (2*fixedSq σ B+imbalanceSq σ B)/K ≤ aCoeff r*fixedSq σ B+dCoeff r*imbalanceSq σ B := by
      apply (div_le_iff₀ hK).2
      nlinarith only [h1,h2]
    dsimp [W]
    linarith only [h3]
  have hcs := weighted_cauchy_candidate u e K (cCoeff r) hK hcC
  have hden : 0 < K+1/cCoeff r := by positivity
  have htotal := hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hbound hden.le))
  have hk : kappa r lam*(quasiNorm 2 B)^2 ≤ W := by
    unfold kappa
    change (Real.sqrt 2-lam)^2/(K+1/cCoeff r)*(quasiNorm 2 B)^2 ≤ W
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    simpa only [mul_comm W (K+1/cCoeff r)] using htotal
  have hS := Real.rpow_pos_of_pos (massBound_pos (A := A) hB hBn) (2-r)
  have hsmall := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hk hS.le)
  exact (add_le_add_left hsmall _).trans h
end ReverseYoung
