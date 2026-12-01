import ReverseYoung.Statements.Convolution

open scoped BigOperators ENNReal Topology
open Filter Set
namespace ReverseYoung.Statement
open ReverseYoung

noncomputable def scale (h p : ℝ) (f : ℤ → ℝ) : ℤ → ℝ := fun n => Real.rpow h (1/p) * f n

def hartleyScaling : Prop := ∀ h p q r : ℝ, 0 < h → Interior p q r → ∀ f g : ℤ → ℝ,
  MemWeighted h p f → MemWeighted h q g →
  hartleyDirect h f g = hartleyH h f g ∧
  scale h r (hartleyH h f g) = hartley (scale h p f) (scale h q g) ∧
  weightedNorm h p f = extendedNorm p (scale h p f) ∧
  weightedNorm h q g = extendedNorm q (scale h q g) ∧
  weightedNorm h r (hartleyH h f g) = extendedNorm r (hartley (scale h p f) (scale h q g))

def autocorrelation : Prop := ∀ F G : ℤ → ℝ, MemSeq 1 F → MemSeq 1 G →
  let A := conv F G
  let B := conv F (rev G)
  conv A (rev A) = conv (conv F (rev F)) (conv G (rev G)) ∧
  conv B (rev B) = conv A (rev A) ∧ quasiNorm 2 A = quasiNorm 2 B

def hartleyRemainder : Prop := ∀ h p q r : ℝ, 0 < h → Interior p q r →
  ∀ f g : ℤ → ℝ, MemWeighted h p f → MemWeighted h q g → Nonnegative f → Nonnegative g → f ≠ 0 → g ≠ 0 →
  let F := scale h p f
  let G := scale h q g
  let B := conv F (rev G)
  let P := quasiNorm p F * quasiNorm q G
  ENNReal.ofReal (Real.rpow 2 (r-1)) * extendedEnergy r B +
    ENNReal.ofReal (kappa r 1 * (quasiNorm 2 B)^2 / Real.rpow P (2-r)) ≤
      extendedEnergy r (hartley F G) ∧
  ENNReal.ofReal (Real.rpow 2 (1-1/r)) * weightedNorm h p f * weightedNorm h q g < weightedNorm h r (hartleyH h f g)

def globalHartleyBounds : Prop := ∀ h p q r : ℝ, 0 < h → Interior p q r →
  ENNReal.ofReal (Real.rpow 2 (1-1/r)) ≤ weightedOptimal h p q r ∧ weightedOptimal h p q r ≤ 1

noncomputable def fourInput (t : ℝ) : ℤ → ℝ :=
  fun n => t * delta (-3 : ℤ) n + (1+2*t) * delta (-1 : ℤ) n + delta (1 : ℤ) n + t * delta (3 : ℤ) n
noncomputable def fourOutput (t : ℝ) : ℤ → ℝ :=
  fun n => t * delta (-4 : ℤ) n + (1+t) * delta (-2 : ℤ) n + (1+2*t) * delta (0 : ℤ) n
noncomputable def fourQ (q r t : ℝ) : ℝ :=
  Real.rpow (Real.rpow t r + Real.rpow (1+t) r + Real.rpow (1+2*t) r) (1/r) /
  Real.rpow (2 * Real.rpow t q + 1 + Real.rpow (1+2*t) q) (1/q)

def fourPoint : Prop := ∀ t : ℝ, 0 < t → hartley (delta (-1 : ℤ)) (fourInput t) = fourOutput t

def fourBound : Prop := ∀ h p q r t : ℝ, 0 < h → Interior p q r → 0 < t →
  weightedOptimal h p q r ≤ ENNReal.ofReal (fourQ q r t)

def nearEndpoint : Prop := ∀ q t : ℝ, 0 < q → q < 1 → 0 < t → ∃ eps : ℝ, 0 < eps ∧
  ∀ h p r : ℝ, 0 < h → 1-eps < p → Interior p q r → weightedOptimal h p q r < 1

-- This encodes the support condition without a potentially ambiguous infinite sum of deltas.
def OddData (G : ℤ → ℝ) (x y : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, G (2*(j:ℤ)+1) = x j) ∧
  (∀ j : ℕ, G (-(2*(j:ℤ)+1)) = y j) ∧ (∀ n : ℤ, G (2*n) = 0)

def ChainParam (x y s : ℕ → ℝ) : Prop :=
  Nonnegative s ∧ Antitone s ∧ Summable s ∧ Tendsto s atTop (𝓝 0) ∧
    (∀ j, x j = s j - s (j+1)) ∧ (∀ j, y j = s j + s (j+1))

def chainIff : Prop := ∀ (G : ℤ → ℝ) (x y : ℕ → ℝ), OddData G x y →
  Nonnegative x → Nonnegative y → MemSeq 1 G →
  ((∀ j : ℕ, hartley (delta (-1 : ℤ)) G (2*((j:ℤ)+1)) = 0) ↔ ∃ s, ChainParam x y s)

def chainOutput : Prop := ∀ (G : ℤ → ℝ) (x y s : ℕ → ℝ), OddData G x y → MemSeq 1 G → ChainParam x y s →
  let U := hartley (delta (-1 : ℤ)) G
  U 0 = s 0 + s 1 ∧
  (∀ j : ℕ, U (-2*((j:ℤ)+1)) = s j + s (j+2)) ∧
  (∀ j : ℕ, U (2*((j:ℤ)+1)) = 0) ∧ (∀ n : ℤ, U (2*n+1) = 0)

noncomputable def deficitTerm (q a b : ℝ) : ℝ := Real.rpow a q + Real.rpow b q - Real.rpow (a+b) q

def localDeficit : Prop := ∀ q a b : ℝ, 0 < q → q < 1 → 0 ≤ a → 0 ≤ b →
  (2-Real.rpow 2 q) * min (Real.rpow a q) (Real.rpow b q) ≤ deficitTerm q a b

def chainDeficit : Prop := ∀ (q : ℝ) (G : ℤ → ℝ) (x y s : ℕ → ℝ), 0 < q → q < 1 →
  OddData G x y → MemSeq 1 G → MemSeq q G → ChainParam x y s →
  let U := hartley (delta (-1 : ℤ)) G
  MemSeq q U ∧ energy q G - energy q U = (∑' j : ℕ, deficitTerm q (x j) (y (j+1))) ∧
  (2-Real.rpow 2 q) * (∑' j : ℕ, min (Real.rpow (x j) q) (Real.rpow (y (j+1)) q)) ≤ energy q G - energy q U

def chainDeficitSharp : Prop := ∀ q c : ℝ, 0 < q → q < 1 →
  (∀ (G : ℤ → ℝ) (x y s : ℕ → ℝ), OddData G x y → MemSeq 1 G → MemSeq q G → ChainParam x y s →
    c * (∑' j : ℕ, min (Real.rpow (x j) q) (Real.rpow (y (j+1)) q)) ≤ energy q G - energy q (hartley (delta (-1 : ℤ)) G)) →
  c ≤ 2-Real.rpow 2 q

noncomputable def geoQ (q r t : ℝ) : ℝ :=
  Real.rpow (Real.rpow (1+t) r + Real.rpow (1+t^2) r / (1-Real.rpow t r)) (1/r) /
  Real.rpow ((Real.rpow (1-t) q + Real.rpow (1+t) q) / (1-Real.rpow t q)) (1/q)
noncomputable def bcQ (q r a t : ℝ) : ℝ :=
  Real.rpow (Real.rpow (1+a) r + Real.rpow (1+a*t) r + Real.rpow a r * Real.rpow (1+t^2) r / (1-Real.rpow t r)) (1/r) /
  Real.rpow (Real.rpow (1-a) q + Real.rpow (1+a) q + Real.rpow a q * (Real.rpow (1-t) q + Real.rpow (1+t) q) / (1-Real.rpow t q)) (1/q)

def geometricBounds : Prop := ∀ h p q r t : ℝ, 0 < h → Interior p q r → 0 < t → t < 1 →
  weightedOptimal h p q r ≤ ENNReal.ofReal (geoQ q r t)

def boundaryBounds : Prop := ∀ h p q r a t : ℝ, 0 < h → Interior p q r → 0 < a → a ≤ 1 → 0 < t → t < 1 →
  weightedOptimal h p q r ≤ ENNReal.ofReal (bcQ q r a t)

def numericalBounds : Prop := fourQ (3/5) (57/98) (1/2) < 1 ∧ geoQ (3/5) (57/98) (1/2) < 1 ∧ bcQ (7/10) (63/97) (2/5) (3/10) < 1

def smallQLimit : Prop := ∀ t : ℝ, 0 < t → t < 1 →
  Tendsto (fun q : ℝ => geoQ q q t / Real.rpow 2 (1-1/q)) (nhdsWithin 0 (Ioi 0))
    (𝓝 ((1+t^2)/(2*t*Real.sqrt (1-t^2))))

def smallQMinimum : Prop := ∀ t : ℝ, 0 < t → t < 1 →
  Real.sqrt 2 ≤ (1+t^2)/(2*t*Real.sqrt (1-t^2)) ∧
  ((1+t^2)/(2*t*Real.sqrt (1-t^2)) = Real.sqrt 2 ↔ t = 1/Real.sqrt 3)
end ReverseYoung.Statement
