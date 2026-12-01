import Mathlib

open scoped BigOperators ENNReal

-- Use the same real-exponent power operation as Mathlib rewrite lemmas.
notation "rpowR" => (HPow.hPow : ℝ → ℝ → ℝ)

namespace ReverseYoung

/-- Real power energy, meaningful as a finite sum when summability holds. -/
noncomputable def energy {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : ℝ :=
  ∑' x, rpowR |f x| r

/-- Extended energy: divergent nonnegative sums are represented by infinity. -/
noncomputable def extendedEnergy {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (rpowR |f x| r)

def MemSeq {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : Prop :=
  0 < r ∧ Summable (fun x => rpowR |f x| r)

/-- Only use as a finite quasi-norm under a MemSeq hypothesis. -/
noncomputable def quasiNorm {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : ℝ :=
  rpowR (energy r f) (1 / r)

theorem quasiNorm_nonneg {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : 0 ≤ quasiNorm r f := by
  unfold quasiNorm energy
  exact Real.rpow_nonneg (tsum_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (f x)) r)) _

end ReverseYoung
