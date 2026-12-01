import ReverseYoung.Hartley.BoundaryWitness

open scoped BigOperators ENNReal
namespace ReverseYoung
open Statement

theorem weighted_mem_inverse_candidate (h p : ℝ) (f : ℤ → ℝ) (hf : MemWeighted h p f) : MemSeq p f := by
  refine ⟨hf.2.1,?_⟩
  have hs := hf.2.2.mul_left h⁻¹
  convert hs using 1
  funext n
  rw [← mul_assoc,inv_mul_cancel₀ hf.1.ne',one_mul]

theorem mem_rev_candidate {G : Type*} [AddCommGroup G] (p : ℝ) (f : G → ℝ) (hf : MemSeq p f) : MemSeq p (rev f) := by
  refine ⟨hf.1,?_⟩
  exact hf.2.comp_injective (show Function.Injective (Neg.neg : G → G) from neg_injective)

theorem mem_scale_candidate {G : Type*} (p c : ℝ) (f : G → ℝ) (hc : 0≤c) (hf : MemSeq p f) :
    MemSeq p (fun n => c*f n) := by
  refine ⟨hf.1,?_⟩
  convert hf.2.mul_left (Real.rpow c p) using 1
  funext n
  rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]

-- Signed summability is needed for the literal four-term Hartley formula.
theorem signed_conv_row_candidate {G : Type*} [AddCommGroup G] (F H : G → ℝ) (hF : MemSeq 1 F) (hH : MemSeq 1 H) (n : G) :
    Summable (fun m => F m*H (n-m)) := by
  apply Summable.of_norm_bounded ((abs_summable_of_memOne hF).mul_right (quasiNorm 1 H))
  intro m
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_mass hH (n-m)) (abs_nonneg _)

theorem hartley_direct_candidate (h : ℝ) (f g : ℤ → ℝ) (hf : MemSeq 1 f) (hg : MemSeq 1 g) :
    hartleyDirect h f g=hartleyH h f g := by
  funext n
  have h1 := signed_conv_row_candidate f g hf hg n
  have h2 := signed_conv_row_candidate f (rev g) hf (mem_rev_candidate 1 g hg) n
  have h3 := signed_conv_row_candidate f (rev g) hf (mem_rev_candidate 1 g hg) (-n)
  have h4 := signed_conv_row_candidate f g hf hg (-n)
  let a : ℤ → ℝ := fun m => f m*g (n-m)
  let b : ℤ → ℝ := fun m => f m*rev g (n-m)
  let c : ℤ → ℝ := fun m => f m*rev g (-n-m)
  let d : ℤ → ℝ := fun m => f m*g (-n-m)
  have he (m : ℤ) : f m*(g (n-m)+g (m-n)+g (n+m)-g (-(n+m)))=a m+b m+c m-d m := by
    simp only [a,b,c,d,rev,show -(n-m)=m-n by ring,show -(-n-m)=n+m by ring,show -n-m= -(n+m) by ring]
    ring
  unfold hartleyDirect
  simp_rw [he]
  rw [((h1.add h2).add h3).tsum_sub h4,(h1.add h2).tsum_add h3,h1.tsum_add h2]
  change h/2*(conv f g n+conv f (rev g) n+conv f (rev g) (-n)-conv f g (-n))=hartleyH h f g n
  unfold hartleyH hartley coupled evenPart oddPart
  ring

theorem conv_scale_candidate {G : Type*} [AddCommGroup G] (a b : ℝ) (f g : G → ℝ) :
    conv (fun m => a*f m) (fun m => b*g m)=fun n => (a*b)*conv f g n := by
  funext n
  unfold conv
  simp_rw [show ∀ m : G, a*f m*(b*g (n-m))=(a*b)*(f m*g (n-m)) by intro m; ring]
  rw [tsum_mul_left]

theorem hartley_scale_candidate (a b : ℝ) (f g : ℤ → ℝ) :
    hartley (fun m => a*f m) (fun m => b*g m)=fun n => (a*b)*hartley f g n := by
  have hr : rev (fun m => b*g m)=(fun m => b*rev g m) := rfl
  funext n
  unfold hartley coupled evenPart oddPart
  rw [hr,conv_scale_candidate,conv_scale_candidate]
  ring

theorem scale_norm_candidate (h p : ℝ) (hh : 0<h) (hp : 0<p) (f : ℤ → ℝ) :
    weightedNorm h p f=extendedNorm p (scale h p f) := by
  rw [weighted_norm_factor_candidate h p hh hp]
  exact (extended_norm_scale_candidate p (Real.rpow h (1/p)) hp (by positivity) f).symm

theorem scale_hartley_candidate (h p q r : ℝ) (hh : 0<h) (he : Interior p q r) (f g : ℤ → ℝ) :
    scale h r (hartleyH h f g)=hartley (scale h p f) (scale h q g) := by
  have hc : Real.rpow h (1/r)*h=Real.rpow h (1/p)*Real.rpow h (1/q) := by
    calc
      _ = Real.rpow h (1/r)*Real.rpow h 1 := by rw [Real.rpow_one]
      _ = Real.rpow h (1/r+1) := (Real.rpow_add hh _ _).symm
      _ = Real.rpow h (1/p+1/q) := by rw [he.relation]; congr 1; ring
      _ = _ := Real.rpow_add hh _ _
  unfold scale
  rw [hartley_scale_candidate]
  funext n
  unfold hartleyH
  rw [← mul_assoc,hc]

theorem hartley_scaling_candidate : hartleyScaling := by
  intro h p q r hh he f g hf hg
  have hfm := weighted_mem_inverse_candidate h p f hf
  have hgm := weighted_mem_inverse_candidate h q g hg
  have hfl := (memOne_of_small_exponent he.hp he.hp1.le hfm).1
  have hgl := (memOne_of_small_exponent he.hq he.hq1.le hgm).1
  have hs := scale_hartley_candidate h p q r hh he f g
  refine ⟨hartley_direct_candidate h f g hfl hgl,hs,scale_norm_candidate h p hh he.hp f,scale_norm_candidate h q hh he.hq g,?_⟩
  rw [← hs]
  exact scale_norm_candidate h r hh he.hr (hartleyH h f g)
end ReverseYoung
