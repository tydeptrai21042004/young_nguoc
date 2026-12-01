import ReverseYoung.Foundations.Extended

open scoped BigOperators ENNReal Topology
open Filter Set
namespace ReverseYoung.Statement
open ReverseYoung

noncomputable def scalarLHS (r X Y : ℝ) : ℝ :=
  Real.rpow 2 (-r) * (Real.rpow |X+Y| r + Real.rpow |X-Y| r)
noncomputable def scalarRHS (r X Y : ℝ) : ℝ :=
  Real.rpow X r + cCoeff r * Real.rpow |X - |Y|| r

def scalarCancellation : Prop := ∀ r X Y : ℝ, 0 < r → r < 1 → 0 ≤ X →
  scalarRHS r X Y ≤ scalarLHS r X Y

def scalarEquality : Prop := ∀ r X Y : ℝ, 0 < r → r < 1 → 0 < X →
  (scalarLHS r X Y = scalarRHS r X Y ↔ Y = 0 ∨ |Y| = X)

def scalarSharp : Prop := ∀ r c : ℝ, 0 < r → r < 1 →
  (∀ X Y : ℝ, 0 ≤ X → Real.rpow X r + c * Real.rpow |X - |Y|| r ≤ scalarLHS r X Y) → c ≤ cCoeff r

def scalarBalance : Prop := ∀ r a b : ℝ, 0 < r → r < 1 → 0 ≤ a → 0 ≤ b →
  Real.rpow 2 (r-1) * (Real.rpow a r + Real.rpow b r) +
    dCoeff r * (a-b)^2 / Real.rpow (a+b) (2-r) ≤ Real.rpow (a+b) r

-- Scale a+b to 1; this is the second-order normalized coefficient.
noncomputable def balanceQuot (r t : ℝ) : ℝ :=
  (1 - Real.rpow 2 (r-1) * (Real.rpow ((1+t)/2) r + Real.rpow ((1-t)/2) r)) / t^2

def balanceSecondOrder : Prop := ∀ r : ℝ, 0 < r → r < 1 →
  Tendsto (balanceQuot r) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 (dCoeff r))

def energyCompatibility : Prop := ∀ (ι : Type) [Countable ι] (σ : ι → ι),
  Function.Involutive σ → ∀ (A B : ι → ℝ) (lam : ℝ),
  Nonnegative A → Nonnegative B → MemSeq 1 A → MemSeq 1 B → 0 ≤ lam → lam < Real.sqrt 2 →
  quasiNorm 2 A ≤ lam * quasiNorm 2 B →
  (Real.sqrt 2 - lam) * quasiNorm 2 B ≤
    Real.sqrt (2 * fixedSq σ B + imbalanceSq σ B) + Real.sqrt (cancellationSq σ A B)

-- The ENNReal formulation includes infinite r-energy on either side.
def abstractRemainder : Prop := ∀ (ι : Type) [Countable ι] (σ : ι → ι),
  Function.Involutive σ → ∀ (A B : ι → ℝ) (r lam : ℝ),
  Nonnegative A → Nonnegative B → MemSeq 1 A → MemSeq 1 B → B ≠ 0 →
  0 < r → r < 1 → 0 ≤ lam → lam < Real.sqrt 2 →
  quasiNorm 2 A ≤ lam * quasiNorm 2 B →
  ENNReal.ofReal (Real.rpow 2 (r-1)) * extendedEnergy r B +
    ENNReal.ofReal (kappa r lam * (quasiNorm 2 B)^2 / Real.rpow (massBound A B) (2-r))
      ≤ extendedEnergy r (coupled σ A B)

def positiveKappa : Prop := ∀ r lam : ℝ, 0 < r → r < 1 → 0 ≤ lam → lam < Real.sqrt 2 → 0 < kappa r lam

-- Universal threshold failure, with a concrete integer-lattice witness.
def sharpThreshold : Prop := ∀ r k : ℝ, 0 < r → r < 1 → 0 < k →
  ∃ A B : ℤ → ℝ, Nonnegative A ∧ Nonnegative B ∧ MemSeq 1 A ∧ MemSeq 1 B ∧ B ≠ 0 ∧
    quasiNorm 2 A = Real.sqrt 2 * quasiNorm 2 B ∧
    extendedEnergy r (coupled Neg.neg A B) <
      ENNReal.ofReal (Real.rpow 2 (r-1)) * extendedEnergy r B +
      ENNReal.ofReal (k * (quasiNorm 2 B)^2 / Real.rpow (massBound A B) (2-r))
end ReverseYoung.Statement
