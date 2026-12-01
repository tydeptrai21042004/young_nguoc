import ReverseYoung.Convolution.PairOptimal

open scoped ENNReal BigOperators
namespace ReverseYoung
open Statement

theorem mConst_positive_candidate (s rho : ℝ) (hs : 0 < s) (hr : 1 < rho) : 0 < mConst s rho := by
  have hc : 0 < rho⁻¹ := inv_pos.mpr (by linarith)
  have hc1 : rho⁻¹ < 1 := (inv_lt_one₀ (by linarith : 0 < rho)).2 hr
  unfold mConst
  exact div_pos (by norm_num) (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)) _)

theorem mConst_lt_one_candidate (s rho : ℝ) (hs : 0 < s) (hs1 : s < 1) (hr : 1 < rho) : mConst s rho < 1 := by
  have hc : 0 < rho⁻¹ := inv_pos.mpr (by linarith)
  have hc1 : rho⁻¹ < 1 := (inv_lt_one₀ (by linarith : 0 < rho)).2 hr
  let a := (1+rho⁻¹)/2
  let b := (1-rho⁻¹)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hconc := Real.strictConcaveOn_rpow hs hs1
  have h1 := hconc.2 (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (0:ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (2:ℝ)≠0) ha hb hab
  have h2 := hconc.2 (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (0:ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (2:ℝ)≠0) hb ha (by linarith)
  simp only [smul_eq_mul,Real.zero_rpow hs.ne',mul_zero,add_zero] at h1 h2
  have h3 : a*2=1+rho⁻¹ := by dsimp [a]; ring
  have h4 : b*2=1-rho⁻¹ := by dsimp [b]; ring
  rw [h3] at h1
  rw [h4] at h2
  have hsum : rpowR 2 s < rpowR (1+rho⁻¹) s+rpowR (1-rho⁻¹) s := by
    linarith [show a*rpowR 2 s+b*rpowR 2 s=rpowR 2 s by rw [← add_mul,hab,one_mul]]
  have h := Real.rpow_lt_rpow (by positivity : 0≤rpowR 2 s) hsum (by positivity : 0 < 1/s)
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),show s*(1/s)=1 by field_simp [hs.ne'],Real.rpow_one] at h
  unfold mConst
  exact (div_lt_one (by linarith : 0 < rpowR (rpowR (1+rho⁻¹) s+rpowR (1-rho⁻¹) s) (1/s))).2 h

-- Pair inequality in energy form, including the zero pair.
theorem mixing_pair_energy_candidate (s α a b : ℝ) (hs : 0 < s) (hs1 : s < 1) (hr : 1 < |1-2*α|)
    (ha : 0≤a) (hb : 0≤b) :
    rpowR (mConst s |1-2*α|) s*(rpowR a s+rpowR b s) ≤
      rpowR |(1-α)*a+α*b| s+rpowR |α*a+(1-α)*b| s := by
  by_cases hz : a+b=0
  · have hza : a=0 := by linarith
    have hzb : b=0 := by linarith
    simp [hza,hzb,Real.zero_rpow hs.ne']
  have ht : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
  have hden : 0 < rpowR a s+rpowR b s := by
    rcases lt_or_eq_of_le ha with h|h
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _) (Real.rpow_nonneg hb _)
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg ha _) (Real.rpow_pos_of_pos (by linarith) _)
  have h := (pair_optimal_candidate s α hs hs1 hr).1 a b ha hb ht
  have hp := Real.rpow_le_rpow (mConst_positive_candidate s _ hs hr).le h hs.le
  unfold pairRatio at hp
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),← Real.rpow_mul hden.le,
    show 1/s*s=1 by field_simp [hs.ne'],Real.rpow_one,Real.rpow_one] at hp
  exact (le_div_iff₀ hden).1 hp

-- Sum the pair inequalities over the entire group; each orbit is counted
-- twice, including fixed points. No finite-support condition is needed.
theorem mixing_energy_candidate {G : Type*} [AddCommGroup G] (s α : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hr : 1 < |1-2*α|) (B : G → ℝ) (hB : Nonnegative B) :
    ENNReal.ofReal (rpowR (mConst s |1-2*α|) s)*extendedEnergy s B ≤
      extendedEnergy s (fun n => (1-α)*B n+α*B (-n)) := by
  let c := ENNReal.ofReal (rpowR (mConst s |1-2*α|) s)
  let b : G → ℝ≥0∞ := fun n => ENNReal.ofReal (rpowR |B n| s)
  let u : G → ℝ≥0∞ := fun n => ENNReal.ofReal (rpowR |(1-α)*B n+α*B (-n)| s)
  have hp (n : G) : c*(b n+b (-n))≤u n+u (-n) := by
    have hh := ENNReal.ofReal_le_ofReal (mixing_pair_energy_candidate s α (B n) (B (-n)) hs hs1 hr (hB n) (hB (-n)))
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mConst_positive_candidate s _ hs hr).le _),
      ENNReal.ofReal_add (Real.rpow_nonneg (hB n) _) (Real.rpow_nonneg (hB (-n)) _),
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)] at hh
    change ENNReal.ofReal (rpowR (mConst s |1-2*α|) s) *
      (ENNReal.ofReal (rpowR |B n| s) + ENNReal.ofReal (rpowR |B (-n)| s)) ≤
      ENNReal.ofReal (rpowR |(1-α)*B n+α*B (-n)| s) +
        ENNReal.ofReal (rpowR |(1-α)*B (-n)+α*B (-(-n))| s)
    rw [neg_neg,abs_of_nonneg (hB n),abs_of_nonneg (hB (-n)),
      show (1-α)*B (-n)+α*B n = α*B n+(1-α)*B (-n) by ring]
    exact hh
  have hh := ENNReal.tsum_le_tsum hp
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_add] at hh
  let e : G ≃ G := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  change c*((∑' n,b n)+(∑' n,b (e n)))≤(∑' n,u n)+(∑' n,u (e n)) at hh
  rw [show (∑' n,b (e n))=∑' n,b n from e.tsum_eq b,
    show (∑' n,u (e n))=∑' n,u n from e.tsum_eq u] at hh
  have hcancel : (2:ℝ≥0∞)*(c*(∑' n,b n)) ≤ 2*(∑' n,u n) := by
    simpa only [two_mul,mul_add] using hh
  exact (ENNReal.mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).1 hcancel

theorem mixing_norm_candidate {G : Type*} [AddCommGroup G] (s α : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hr : 1 < |1-2*α|) (B : G → ℝ) (hB : Nonnegative B) :
    ENNReal.ofReal (mConst s |1-2*α|)*extendedNorm s B ≤
      extendedNorm s (fun n => (1-α)*B n+α*B (-n)) := by
  have hh := mixing_energy_candidate s α hs hs1 hr B hB
  apply (ENNReal.rpow_le_rpow_iff hs).1
  unfold extendedNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,ENNReal.ofReal_rpow_of_nonneg (mConst_positive_candidate s _ hs hr).le hs.le,
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,show 1/s*s=1 by field_simp [hs.ne'],ENNReal.rpow_one,ENNReal.rpow_one]
  exact hh

theorem mixing_lower_candidate (d : ℕ) (p q r α : ℝ) (h : Admissible p q r) (hr1 : r < 1) (hr : 1 < |1-2*α|) :
    ENNReal.ofReal (mConst r |1-2*α|) ≤ optimal (mix (G := Lattice d) α) p q r := by
  apply optimal_lower_candidate
  intro F G hFG
  obtain ⟨h0,ht⟩ := eligible_denominator_candidate hFG
  unfold quotient
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)]
  exact (mul_le_mul_left' (reverse_young_candidate d p q r h F G hFG) _).trans
    (mixing_norm_candidate r α h.hr hr1 hr (conv F G) (conv_nonnegative hFG.2.2.1 hFG.2.2.2.1))

-- The witness is supported at two distinct reflected lattice points.
noncomputable def mixingWitness {G : Type*} (n : G) [Neg G] (rho : ℝ) : G → ℝ :=
  fun k => (1+rho⁻¹)*delta n k+(1-rho⁻¹)*delta (-n) k

theorem mixing_witness_energy_candidate {G : Type*} [Neg G] (n : G) (hn : n≠-n) (s rho : ℝ)
    (hs : 0 < s) (hr : 1 < rho) :
    MemSeq s (mixingWitness n rho) ∧ energy s (mixingWitness n rho)=rpowR (1+rho⁻¹) s+rpowR (1-rho⁻¹) s := by
  classical
  have hc : 0 < rho⁻¹ := inv_pos.mpr (by linarith)
  have hc1 : rho⁻¹ < 1 := (inv_lt_one₀ (by linarith : 0 < rho)).2 hr
  have hh := energy_finite_support s hs (mixingWitness n rho) ({n,-n}:Finset G) (by
    intro k hk
    have h1 : k≠n := by intro h; apply hk; simp [h]
    have h2 : k≠-n := by intro h; apply hk; simp [h]
    simp [mixingWitness,delta,h1,h2])
  refine ⟨hh.1,?_⟩
  rw [hh.2]
  simp [mixingWitness,delta,hn,Ne.symm hn,abs_of_nonneg (by linarith : 0≤1+rho⁻¹),abs_of_nonneg (by linarith : 0≤1-rho⁻¹)]

theorem conv_delta_right_candidate {G : Type*} [AddCommGroup G] (k n : G) (F : G → ℝ) : conv F (delta k) n=F (n-k) := by
  classical
  unfold conv
  rw [tsum_eq_single (n-k)]
  · simp [delta,show n-(n-k)=k by abel]
  · intro i hi
    have hh : n-i≠k := by
      intro h
      apply hi
      calc
        i=n-(n-i) := by abel
        _=n-k := by rw [h]
    simp [delta,hh]

theorem mixing_witness_output_candidate {G : Type*} [AddCommGroup G] (n : G) (hn : n≠-n) (α : ℝ)
    (hr : 1 < |1-2*α|) :
    let W := mixingWitness n |1-2*α|
    let k := if 0≤1-2*α then n else -n
    mix α (delta 0) W = (fun i => 2*delta k i) ∧ mix α W (delta 0)=(fun i => 2*delta k i) := by
  classical
  dsimp only
  have hzero : 1-2*α ≠ 0 := by
    intro hz
    norm_num [hz] at hr
  have hside : (1-2*α)/|1-2*α| = if 0≤1-2*α then 1 else -1 := by
    split_ifs with h
    · rw [abs_of_nonneg h,div_self hzero]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      field_simp [hzero] <;> ring
  have hleft : (1-α)*(1+|1-2*α|⁻¹)+α*(1-|1-2*α|⁻¹)=1+(1-2*α)/|1-2*α| := by ring
  have hright : (1-α)*(1-|1-2*α|⁻¹)+α*(1+|1-2*α|⁻¹)=1-(1-2*α)/|1-2*α| := by ring
  have hW : mix α (delta 0) (mixingWitness n |1-2*α|)=fun i => 2*delta (if 0≤1-2*α then n else -n) i := by
    funext i
    simp only [mix,conv_delta_left_candidate,sub_zero]
    have hWn : mixingWitness n |1-2*α| n = 1+|1-2*α|⁻¹ := by
      simp [mixingWitness, delta, hn, Ne.symm hn]
    have hWneg : mixingWitness n |1-2*α| (-n) = 1-|1-2*α|⁻¹ := by
      simp [mixingWitness, delta, hn, Ne.symm hn]
    by_cases hi : i=n
    · subst i
      simp only [hWn, hWneg]
      rw [hleft, hside]
      by_cases hs : 0≤1-2*α <;> simp [hs, delta, hn, Ne.symm hn] <;> norm_num
    · by_cases hj : i=-n
      · subst i
        simp only [neg_neg, hWn, hWneg]
        rw [hright, hside]
        by_cases hs : 0≤1-2*α <;> simp [hs, delta, hn, Ne.symm hn] <;> norm_num
      · have hni : -i≠n := by intro h; apply hj; simpa using congrArg Neg.neg h
        have hnj : -i≠-n := by intro h; apply hi; simpa using congrArg Neg.neg h
        simp [mixingWitness,delta,hi,hj,hni,hnj] <;>
          split_ifs <;> simp [hi,hj]
  refine ⟨hW,?_⟩
  have he : mix α (mixingWitness n |1-2*α|) (delta 0)=mix α (delta 0) (mixingWitness n |1-2*α|) := by
    funext i; simp [mix,conv_delta_right_candidate,conv_delta_left_candidate]
  exact he.trans hW

theorem mixing_upper_candidate (d : ℕ) (hd : 0 < d) (p q r α : ℝ) (h : Admissible p q r) (hr : 1 < |1-2*α|) :
    optimal (mix (G := Lattice d) α) p q r ≤ ENNReal.ofReal (mConst p |1-2*α|) ∧
    optimal (mix (G := Lattice d) α) p q r ≤ ENNReal.ofReal (mConst q |1-2*α|) := by
  classical
  let n : Lattice d := fun _ => 1
  have hn : n≠-n := by
    intro he
    have hh := congrFun he (⟨0,hd⟩ : Fin d)
    norm_num [n] at hh
  let rho := |1-2*α|
  let W := mixingWitness n rho
  let k := if 0≤1-2*α then n else -n
  have hWn : Nonnegative W := by
    have hc : 0 < rho⁻¹ := inv_pos.mpr (by dsimp [rho]; linarith)
    have hc1 : rho⁻¹ < 1 := (inv_lt_one₀ (by dsimp [rho]; linarith)).2 hr
    have hplus : 0 ≤ 1+rho⁻¹ := by linarith
    have hminus : 0 ≤ 1-rho⁻¹ := by linarith
    have hdelta (k i : Lattice d) : 0 ≤ delta k i := by
      unfold delta
      split <;> norm_num
    intro i
    change 0 ≤ (1+rho⁻¹)*delta n i+(1-rho⁻¹)*delta (-n) i
    exact add_nonneg (mul_nonneg hplus (hdelta _ _)) (mul_nonneg hminus (hdelta _ _))
  have hW0 : W≠0 := by
    intro hz
    have he := congrFun hz n
    have hc : 0 < rho⁻¹ := inv_pos.mpr (by dsimp [rho]; linarith)
    simp [W,mixingWitness,delta,hn] at he
    linarith
  have hWp := mixing_witness_energy_candidate n hn p rho h.hp hr
  have hWq := mixing_witness_energy_candidate n hn q rho h.hq hr
  have hout := mixing_witness_output_candidate n hn α hr
  have hD := delta_eligible_candidate (0:Lattice d) p q h.hp h.hq
  have hK := delta_mem_candidate k r h.hr
  have hnout : extendedNorm r (fun i : Lattice d => 2*delta k i)=2 := by
    have hh := energy_finite_support r h.hr (fun i : Lattice d => 2*delta k i) {k} (by intro i hi; simp [delta,show i≠k from by simpa using hi])
    have hE : energy r (fun i : Lattice d => 2*delta k i)=rpowR 2 r := by simpa [delta] using hh.2
    rw [extendedNorm_of_mem_candidate hh.1]
    unfold quasiNorm
    rw [hE,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),show r*(1/r)=1 by field_simp [h.hr.ne'],Real.rpow_one]
    norm_num
  have hF : Eligible p q W (delta 0) := ⟨hWp.1,hD.2.1,hWn,hD.2.2.2.1,hW0,hD.2.2.2.2.2⟩
  have hG : Eligible p q (delta 0) W := ⟨hD.1,hWq.1,hD.2.2.1,hWn,hD.2.2.2.2.1,hW0⟩
  have heP := optimal_upper_candidate (mix α) p q r W (delta 0) hF
  have heQ := optimal_upper_candidate (mix α) p q r (delta 0) W hG
  unfold quotient at heP heQ
  rw [hout.2,hnout,(delta_mem_candidate (0:Lattice d) q h.hq).2,mul_one,extendedNorm_of_mem_candidate hWp.1] at heP
  rw [hout.1,hnout,(delta_mem_candidate (0:Lattice d) p h.hp).2,one_mul,extendedNorm_of_mem_candidate hWq.1] at heQ
  unfold quasiNorm at heP heQ
  rw [hWp.2] at heP
  rw [hWq.2] at heQ
  have hp : 0 < rpowR (rpowR (1+rho⁻¹) p+rpowR (1-rho⁻¹) p) (1/p) := by
    have hc : 0 < rho⁻¹ := inv_pos.mpr (by dsimp [rho]; linarith)
    have hc1 : rho⁻¹ < 1 := (inv_lt_one₀ (by dsimp [rho]; linarith)).2 hr
    exact Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)) _
  have hq : 0 < rpowR (rpowR (1+rho⁻¹) q+rpowR (1-rho⁻¹) q) (1/q) := by
    have hc : 0 < rho⁻¹ := inv_pos.mpr (by dsimp [rho]; linarith)
    have hc1 : rho⁻¹ < 1 := (inv_lt_one₀ (by dsimp [rho]; linarith)).2 hr
    exact Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)) _
  unfold mConst
  rw [ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_div_of_pos hq]
  exact ⟨by simpa using heP,by simpa using heQ⟩

theorem interior_mixing_candidate : interiorMixing := by
  intro d hd p q r α h hr
  have hl := mixing_lower_candidate d p q r α h.admissible h.hr1 hr
  have hu := mixing_upper_candidate d hd p q r α h.admissible hr
  refine ⟨hl,?_,?_⟩
  · rcases le_total (mConst p |1-2*α|) (mConst q |1-2*α|) with hle|hle
    · rw [min_eq_left hle]; exact hu.1
    · rw [min_eq_right hle]; exact hu.2
  · have hlt := mConst_lt_one_candidate p _ h.hp h.hp1 hr
    have hn : 0 ≤ min (mConst p |1-2*α|) (mConst q |1-2*α|) :=
      le_min (mConst_positive_candidate p _ h.hp hr).le (mConst_positive_candidate q _ h.hq hr).le
    have hh : ENNReal.ofReal (min (mConst p |1-2*α|) (mConst q |1-2*α|)) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).2 ((min_le_left _ _).trans_lt hlt)
    simpa using hh

theorem endpoint_mixing_candidate : endpointMixing := by
  intro d hd s α hs hs1 hr
  have ha : Admissible 1 s s := ⟨by norm_num,by norm_num,hs,hs1.le,hs,hs1.le,by ring⟩
  have hb : Admissible s 1 s := ⟨hs,hs1.le,by norm_num,by norm_num,hs,hs1.le,by ring⟩
  exact ⟨le_antisymm (mixing_upper_candidate d hd 1 s s α ha hr).2 (mixing_lower_candidate d 1 s s α ha hs1 hr),
    le_antisymm (mixing_upper_candidate d hd s 1 s α hb hr).1 (mixing_lower_candidate d s 1 s α hb hs1 hr)⟩
end ReverseYoung
