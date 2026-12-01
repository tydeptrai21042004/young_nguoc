import ReverseYoung.Convolution.Basic

open scoped BigOperators ENNReal
namespace ReverseYoung.Statement
open ReverseYoung

def reverseYoung : Prop := ∀ (d : ℕ) (p q r : ℝ), Admissible p q r →
  ∀ F G : Lattice d → ℝ, Eligible p q F G →
    extendedNorm p F * extendedNorm q G ≤ extendedNorm r (conv F G)

def ordinaryMass : Prop := ∀ (d : ℕ) (p q r : ℝ), Admissible p q r →
  ∀ F G : Lattice d → ℝ, Eligible p q F G → MemSeq 1 (conv F G) ∧
    quasiNorm 1 (conv F G) = quasiNorm 1 F * quasiNorm 1 G ∧
    quasiNorm 1 (conv F G) ≤ quasiNorm p F * quasiNorm q G

-- Pointwise version of the transfer principle: bilinearity is not used by its proof.
def transfer : Prop := ∀ (d : ℕ) (p q r lam L CB : ℝ), Interior p q r →
  ∀ F G A B : Lattice d → ℝ, Eligible p q F G →
  Nonnegative A → Nonnegative B → MemSeq 1 A → MemSeq 1 B →
  0 ≤ lam → lam < Real.sqrt 2 → 0 < L → 0 < CB →
  quasiNorm 2 A ≤ lam * quasiNorm 2 B →
  massBound A B ≤ L * (quasiNorm p F * quasiNorm q G) →
  ENNReal.ofReal (CB * (quasiNorm p F * quasiNorm q G)) ≤ extendedNorm r B →
  let P := quasiNorm p F * quasiNorm q G
  let U := coupled Neg.neg A B
  ENNReal.ofReal (Real.rpow 2 (r-1)) * extendedEnergy r B +
    ENNReal.ofReal (kappa r lam / Real.rpow L (2-r) * (quasiNorm 2 B)^2 / Real.rpow P (2-r))
      ≤ extendedEnergy r U ∧ ENNReal.ofReal (Real.rpow 2 (1-1/r) * CB * P) ≤ extendedNorm r U

def pairOptimal : Prop := ∀ s α : ℝ, 0 < s → s < 1 → 1 < |1-2*α| →
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b → mConst s |1-2*α| ≤ pairRatio s α a b) ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b → |a-b|/(a+b) = |1-2*α|⁻¹ →
    pairRatio s α a b = mConst s |1-2*α|) ∧
  (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ pairRatio s α a b = mConst s |1-2*α|)

def convexMixing : Prop := ∀ d : ℕ, ∀ p q r α : ℝ, Admissible p q r → 0 ≤ α → α ≤ 1 →
  optimal (mix (G := Lattice d) α) p q r = 1

def interiorMixing : Prop := ∀ d : ℕ, 0 < d → ∀ p q r α : ℝ, Interior p q r → 1 < |1-2*α| →
  let C := optimal (mix (G := Lattice d) α) p q r
  ENNReal.ofReal (mConst r |1-2*α|) ≤ C ∧
    C ≤ ENNReal.ofReal (min (mConst p |1-2*α|) (mConst q |1-2*α|)) ∧
    ENNReal.ofReal (min (mConst p |1-2*α|) (mConst q |1-2*α|)) < 1

def endpointMixing : Prop := ∀ d : ℕ, 0 < d → ∀ s α : ℝ, 0 < s → s < 1 → 1 < |1-2*α| →
  optimal (mix (G := Lattice d) α) 1 s s = ENNReal.ofReal (mConst s |1-2*α|) ∧
  optimal (mix (G := Lattice d) α) s 1 s = ENNReal.ofReal (mConst s |1-2*α|)

def kernelRemainder : Prop := ∀ d : ℕ, ∀ p q r : ℝ, Interior p q r →
  ∀ ν F G : Lattice d → ℝ, Eligible p q F G → Nonnegative ν → MemSeq 1 ν → quasiNorm 1 ν = 1 →
  let P := quasiNorm p F * quasiNorm q G
  ENNReal.ofReal (Real.rpow 2 (r-1)) * extendedEnergy r (conv F G) +
    ENNReal.ofReal (kappa r 1 * (quasiNorm 2 (conv F G))^2 / Real.rpow P (2-r)) ≤
      extendedEnergy r (kernelOp ν F G) ∧
  ENNReal.ofReal (Real.rpow 2 (1-1/r) * P) < extendedNorm r (kernelOp ν F G)
def ordinaryOptimal : Prop := ∀ d : ℕ, ∀ p q r : ℝ, Admissible p q r →
  optimal (conv (G := Lattice d)) p q r = 1

noncomputable def reflectionExampleInput : ℤ → ℝ := fun n => delta (1:ℤ) n + (1/3:ℝ)*delta (-1:ℤ) n

def reflectionExample : Prop :=
  mix (3/2) (delta (0:ℤ)) reflectionExampleInput = (fun n => (4/3:ℝ)*delta (-1:ℤ) n) ∧
  mConst (3/5) 2 = (4/3) / Real.rpow (1 + Real.rpow 3 (-3/5)) (5/3)
end ReverseYoung.Statement
