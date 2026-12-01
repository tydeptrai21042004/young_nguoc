import ReverseYoung.Hartley.Scaling
import ReverseYoung.Convolution.Kernel

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

-- Absolute convergence of every row is provided by Scaling.lean.
-- Here we also control the full double series, before exchanging sums.
theorem abs_mem_one_v5 {G : Type*} (f : G → ℝ) (hf : MemSeq 1 f) :
    MemSeq 1 (fun i => |f i|) := by
  refine ⟨by norm_num, ?_⟩
  simpa only [Real.rpow_one, abs_abs] using abs_summable_of_memOne hf

theorem signed_conv_mem_v5 {G : Type*} [AddCommGroup G] (f g : G → ℝ)
    (hf : MemSeq 1 f) (hg : MemSeq 1 g) : MemSeq 1 (conv f g) := by
  have h := (conv_mass_candidate (F := fun i => |f i|) (H := fun i => |g i|)
    (fun i => abs_nonneg _) (fun i => abs_nonneg _) (abs_mem_one_v5 f hf) (abs_mem_one_v5 g hg)).1
  refine ⟨by norm_num, ?_⟩
  simp only [Real.rpow_one]
  have hs : Summable (conv (fun i => |f i|) (fun i => |g i|)) := by
    convert abs_summable_of_memOne h using 1
    funext n
    exact (abs_of_nonneg (conv_nonnegative (fun i => abs_nonneg (f i)) (fun i => abs_nonneg (g i)) n)).symm
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ hs
  intro n
  unfold conv
  have hrow : Summable (fun i : G => |f i| * |g (n-i)|) :=
    conv_summand_summable (F := fun i => |f i|) (H := fun i => |g i|)
      (fun i => abs_nonneg (f i)) (fun i => abs_nonneg (g i))
      (abs_mem_one_v5 f hf) (abs_mem_one_v5 g hg) n
  have hnorm : Summable (fun i : G => ‖f i * g (n-i)‖) := by
    simpa only [Real.norm_eq_abs, abs_mul] using hrow
  simpa only [Real.norm_eq_abs, abs_mul] using
    (norm_tsum_le_tsum_norm (f := fun i : G => f i * g (n-i)) hnorm)

theorem abs_product_summable_v5 {G : Type*} (f g : G → ℝ)
    (hf : MemSeq 1 f) (hg : MemSeq 1 g) : Summable (fun ij : G × G => |f ij.1| * |g ij.2|) := by
  let F : G → ℝ≥0∞ := fun i => ENNReal.ofReal |f i|
  let H : G → ℝ≥0∞ := fun i => ENNReal.ofReal |g i|
  have hsum : (∑' ij : G × G, F ij.1 * H ij.2) = (∑' i, F i) * (∑' j, H j) := by
    calc
      (∑' ij : G × G, F ij.1 * H ij.2) = ∑' i : G, ∑' j : G, F i * H j :=
        ENNReal.tsum_prod (f := fun i j : G => F i * H j)
      _ = ∑' i : G, F i * (∑' j : G, H j) := by
        congr 1
        funext i
        exact ENNReal.tsum_mul_left
      _ = (∑' i : G, F i) * (∑' j : G, H j) := ENNReal.tsum_mul_right
  have hfinite : (∑' ij : G × G, F ij.1 * H ij.2) ≠ ⊤ := by
    rw [hsum]
    dsimp [F,H]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg (f i)) (abs_summable_of_memOne hf),
        ← ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg (g i)) (abs_summable_of_memOne hg),
        ← ENNReal.ofReal_mul (tsum_nonneg (fun i => abs_nonneg (f i)))]
    exact ENNReal.ofReal_ne_top
  have hs := ENNReal.summable_toReal hfinite
  simpa only [F,H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)] using hs

theorem conv_comm_v5 {G : Type*} [AddCommGroup G] (f g : G → ℝ) : conv f g = conv g f := by
  funext n
  let e : G ≃ G := ⟨fun i => n-i, fun i => n-i,
    fun i => sub_sub_cancel n i, fun i => sub_sub_cancel n i⟩
  unfold conv
  calc
    (∑' i, f i * g (n-i)) = ∑' i, g (n-i) * f i := by
      congr 1; funext i; ring
    _ = ∑' i, g i * f (n-i) := by
      simpa only [e, Equiv.coe_fn_mk, sub_sub_cancel] using e.tsum_eq (fun i => g i * f (n-i))

theorem rev_conv_v5 {G : Type*} [AddCommGroup G] (f g : G → ℝ) :
    rev (conv f g) = conv (rev f) (rev g) := by
  funext n
  let e : G ≃ G := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  unfold rev conv
  calc
    (∑' i, f i * g (-n-i)) = ∑' i, f (-i) * g (-n-(-i)) := (e.tsum_eq (fun i => f i * g (-n-i))).symm
    _ = ∑' i, f (-i) * g (-(n-i)) := by
      congr 1; funext i; congr 1; abel

theorem rev_rev_v5 {G : Type*} [AddCommGroup G] (f : G → ℝ) : rev (rev f) = f := by
  funext n; simp [rev]

theorem conv_assoc_v5 {G : Type*} [AddCommGroup G] (f g h : G → ℝ)
    (hf : MemSeq 1 f) (hg : MemSeq 1 g) (hh : MemSeq 1 h) :
    conv (conv f g) h = conv f (conv g h) := by
  funext n
  let e : G × G ≃ G × G :=
    { toFun := fun ij => (ij.2, ij.1 - ij.2)
      invFun := fun ij => (ij.1 + ij.2, ij.1)
      left_inv := by
        rintro ⟨j, i⟩
        change (i + (j - i), i) = (j, i)
        rw [add_comm i (j - i), sub_add_cancel]
      right_inv := by
        rintro ⟨i, j⟩
        change (i, i + j - i) = (i, j)
        rw [add_comm i j, add_sub_cancel_right] }
  let D : G × G → ℝ := fun ij => f ij.2 * g (ij.1-ij.2) * h (n-ij.1)
  have hdom := ((abs_product_summable_v5 f g hf hg).comp_injective e.injective).mul_right (quasiNorm 1 h)
  have hs : Summable D := by
    apply Summable.of_norm_bounded hdom
    intro ij
    dsimp [D,e]
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_mass hh _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hswap : (∑' j, ∑' i, f i*g (j-i)*h (n-j)) = ∑' i, ∑' j, f i*g (j-i)*h (n-j) := by
    exact (Summable.tsum_comm (f := fun j i => f i*g (j-i)*h (n-j)) hs).symm
  calc
    conv (conv f g) h n = ∑' j, ∑' i, f i*g (j-i)*h (n-j) := by
      unfold conv
      simp_rw [tsum_mul_right]
    _ = ∑' i, ∑' j, f i*g (j-i)*h (n-j) := hswap
    _ = ∑' i, f i * conv g h (n-i) := by
      congr 1; funext i
      let tr : G ≃ G := ⟨fun j => j+i, fun j => j-i,
        fun j => add_sub_cancel_right j i, fun j => sub_add_cancel j i⟩
      calc
        (∑' j, f i*g (j-i)*h (n-j)) = ∑' j, f i*g ((j+i)-i)*h (n-(j+i)) := (tr.tsum_eq _).symm
        _ = ∑' j, f i*(g j*h ((n-i)-j)) := by
          congr 1; funext j
          rw [show j+i-i=j by abel, show n-(j+i)=n-i-j by abel]
          ring
        _ = _ := by rw [tsum_mul_left]; rfl
    _ = conv f (conv g h) n := rfl

theorem conv_autocorr_zero_v5 (f : ℤ → ℝ) : conv f (rev f) 0 = sqSum f := by
  unfold conv rev sqSum
  simp only [zero_sub,neg_neg,pow_two]

theorem autocorrelation_candidate : autocorrelation := by
  intro F G hF hG
  dsimp only
  have hFr := mem_rev_candidate 1 F hF
  have hGr := mem_rev_candidate 1 G hG
  have hA := signed_conv_mem_v5 F G hF hG
  have hB := signed_conv_mem_v5 F (rev G) hF hGr
  have reorder (X Y : ℤ → ℝ) (hX : MemSeq 1 X) (hY : MemSeq 1 Y) :
      conv (conv F X) (conv (rev F) Y) = conv (conv F (rev F)) (conv X Y) := by
    rw [conv_assoc_v5 F X (conv (rev F) Y) hF hX (signed_conv_mem_v5 _ _ hFr hY),
      ← conv_assoc_v5 X (rev F) Y hX hFr hY,conv_comm_v5 X (rev F),
      conv_assoc_v5 (rev F) X Y hFr hX hY,
      ← conv_assoc_v5 F (rev F) (conv X Y) hF hFr (signed_conv_mem_v5 _ _ hX hY)]
  have ha : conv (conv F G) (rev (conv F G)) = conv (conv F (rev F)) (conv G (rev G)) := by
    rw [rev_conv_v5]
    exact reorder G (rev G) hG hGr
  have hb : conv (conv F (rev G)) (rev (conv F (rev G))) = conv (conv F G) (rev (conv F G)) := by
    rw [rev_conv_v5 F (rev G),rev_rev_v5,reorder (rev G) G hGr hG,conv_comm_v5 (rev G) G,← ha]
  refine ⟨ha,hb,?_⟩
  have hz := congrFun hb (0:ℤ)
  rw [conv_autocorr_zero_v5,conv_autocorr_zero_v5] at hz
  rw [quasiNorm_two_eq_sqNorm,quasiNorm_two_eq_sqNorm]
  exact congrArg Real.sqrt hz.symm
end ReverseYoung
