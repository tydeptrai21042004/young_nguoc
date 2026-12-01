import Mathlib

open scoped BigOperators ENNReal

namespace ReverseYoung

/-- Real power energy, meaningful as a finite sum when summability holds. -/
noncomputable def energy {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : ℝ :=
  ∑' x, Real.rpow |f x| r

/-- Extended energy: divergent nonnegative sums are represented by infinity. -/
noncomputable def extendedEnergy {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (Real.rpow |f x| r)

def MemSeq {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : Prop :=
  0 < r ∧ Summable (fun x => Real.rpow |f x| r)

/-- Only use as a finite quasi-norm under a MemSeq hypothesis. -/
noncomputable def quasiNorm {Ω : Type*} (r : ℝ) (f : Ω → ℝ) : ℝ :=
  Real.rpow (energy r f) (1 / r)

end ReverseYoung
