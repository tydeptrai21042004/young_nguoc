import ReverseYoung.Foundations.Extended

open scoped BigOperators ENNReal
namespace ReverseYoung
abbrev Lattice (d : ℕ) := Fin d → ℤ

noncomputable def conv {G : Type*} [AddCommGroup G] (F H : G → ℝ) : G → ℝ :=
  fun n => ∑' m, F m * H (n - m)

def rev {G : Type*} [Neg G] (F : G → ℝ) : G → ℝ := fun n => F (-n)

noncomputable def mix {G : Type*} [AddCommGroup G] (α : ℝ) (F H : G → ℝ) : G → ℝ :=
  fun n => (1 - α) * conv F H n + α * conv F H (-n)

noncomputable def kernelOp {G : Type*} [AddCommGroup G] (ν F H : G → ℝ) : G → ℝ :=
  coupled Neg.neg (conv ν (conv F H)) (conv F H)

noncomputable def hartley (F G : ℤ → ℝ) : ℤ → ℝ :=
  coupled Neg.neg (conv F G) (conv F (rev G))

-- Coordinates n represent the lattice point n*h. This avoids dependent real subtypes.
noncomputable def hartleyH (h : ℝ) (F G : ℤ → ℝ) : ℤ → ℝ := fun n => h * hartley F G n
noncomputable def hartleyDirect (h : ℝ) (F G : ℤ → ℝ) : ℤ → ℝ := fun n =>
  (h / 2) * ∑' m, F m * (G (n - m) + G (m - n) + G (n + m) - G (-(n + m)))

def MemWeighted (h s : ℝ) (f : ℤ → ℝ) : Prop :=
  0 < h ∧ 0 < s ∧ Summable (fun n => h * Real.rpow |f n| s)
noncomputable def weightedNorm (h s : ℝ) (f : ℤ → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal h * extendedEnergy s f) ^ (1 / s)
noncomputable def delta {ι : Type*} (k : ι) : ι → ℝ := by
  classical
  exact fun i => if i = k then 1 else 0

-- Infimum in ENNReal handles infinite output norms without replacing infinity by zero.
def Eligible {ι : Type*} (p q : ℝ) (F G : ι → ℝ) : Prop :=
  MemSeq p F ∧ MemSeq q G ∧ Nonnegative F ∧ Nonnegative G ∧ F ≠ 0 ∧ G ≠ 0
noncomputable def quotient {ι : Type*} (T : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p q r : ℝ) (F G : ι → ℝ) : ℝ≥0∞ :=
  extendedNorm r (T F G) / (extendedNorm p F * extendedNorm q G)
noncomputable def optimal {ι : Type*} (T : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p q r : ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ F G, Eligible p q F G ∧ v = quotient T p q r F G}
noncomputable def weightedOptimal (h p q r : ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ F G : ℤ → ℝ, MemWeighted h p F ∧ MemWeighted h q G ∧
    Nonnegative F ∧ Nonnegative G ∧ F ≠ 0 ∧ G ≠ 0 ∧
    v = weightedNorm h r (hartleyH h F G) / (weightedNorm h p F * weightedNorm h q G)}
noncomputable def mConst (s rho : ℝ) : ℝ :=
  2 / Real.rpow (Real.rpow (1 + rho⁻¹) s + Real.rpow (1 - rho⁻¹) s) (1 / s)

noncomputable def pairPhi (s v : ℝ) : ℝ := Real.rpow |1 + v| s + Real.rpow |1 - v| s
noncomputable def pairRatio (s α a b : ℝ) : ℝ :=
  Real.rpow (Real.rpow |(1-α)*a+α*b| s + Real.rpow |α*a+(1-α)*b| s) (1/s) /
    Real.rpow (Real.rpow a s + Real.rpow b s) (1/s)
end ReverseYoung
