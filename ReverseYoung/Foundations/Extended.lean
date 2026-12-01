import ReverseYoung.Foundations.SequenceSpace
import ReverseYoung.Foundations.Involution

open scoped BigOperators ENNReal
namespace ReverseYoung

noncomputable def extendedNorm {ι : Type*} (r : ℝ) (f : ι → ℝ) : ℝ≥0∞ :=
  (extendedEnergy r f) ^ (1 / r)

def Nonnegative {ι : Type*} (f : ι → ℝ) : Prop := ∀ i, 0 ≤ f i

noncomputable def aCoeff (r : ℝ) : ℝ := 1 - Real.rpow 2 (r - 1)
noncomputable def cCoeff (r : ℝ) : ℝ := Real.rpow 2 (1 - r) - 1
noncomputable def dCoeff (r : ℝ) : ℝ := r * (1 - r) / 2
noncomputable def kappa (r lam : ℝ) : ℝ :=
  (Real.sqrt 2 - lam)^2 / (max (2 / aCoeff r) (1 / dCoeff r) + 1 / cCoeff r)

noncomputable def massBound {ι : Type*} (A B : ι → ℝ) : ℝ :=
  max (quasiNorm 1 A) (quasiNorm 1 B)

-- Each nonfixed orbit contributes twice in a sum over all indices.
noncomputable def fixedSq {ι : Type*} (σ : ι → ι) (B : ι → ℝ) : ℝ := by
  classical
  exact ∑' i, if σ i = i then (B i)^2 else 0
noncomputable def imbalanceSq {ι : Type*} (σ : ι → ι) (B : ι → ℝ) : ℝ := by
  classical
  exact (∑' i, if σ i = i then 0 else (B i - B (σ i))^2) / 2
noncomputable def cancellationSq {ι : Type*} (σ : ι → ι) (A B : ι → ℝ) : ℝ := by
  classical
  exact (∑' i, if σ i = i then 0 else (B i + B (σ i) - |A i - A (σ i)|)^2) / 2

structure Interior (p q r : ℝ) : Prop where
  hp : 0 < p
  hp1 : p < 1
  hq : 0 < q
  hq1 : q < 1
  hr : 0 < r
  hr1 : r < 1
  relation : 1 / p + 1 / q = 1 + 1 / r

structure Admissible (p q r : ℝ) : Prop where
  hp : 0 < p
  hp1 : p ≤ 1
  hq : 0 < q
  hq1 : q ≤ 1
  hr : 0 < r
  hr1 : r ≤ 1
  relation : 1 / p + 1 / q = 1 + 1 / r

theorem Interior.admissible {p q r : ℝ} (h : Interior p q r) : Admissible p q r :=
  ⟨h.hp, h.hp1.le, h.hq, h.hq1.le, h.hr, h.hr1.le, h.relation⟩

theorem reflect_involutive {ι : Type*} {σ : ι → ι} (h : Function.Involutive σ) :
    Function.Involutive (reflect σ : (ι → ℝ) → (ι → ℝ)) := by
  intro f
  exact reflect_twice h f

theorem even_idempotent {ι : Type*} {σ : ι → ι} (h : Function.Involutive σ)
    (f : ι → ℝ) : evenPart σ (evenPart σ f) = evenPart σ f := by
  funext i
  simp only [evenPart, h i]
  ring

theorem odd_idempotent {ι : Type*} {σ : ι → ι} (h : Function.Involutive σ)
    (f : ι → ℝ) : oddPart σ (oddPart σ f) = oddPart σ f := by
  funext i
  simp only [oddPart, h i]
  ring

theorem even_odd_zero {ι : Type*} {σ : ι → ι} (h : Function.Involutive σ)
    (f : ι → ℝ) : evenPart σ (oddPart σ f) = 0 := by
  funext i
  simp only [evenPart, oddPart, h i, Pi.zero_apply]
  ring

theorem odd_even_zero {ι : Type*} {σ : ι → ι} (h : Function.Involutive σ)
    (f : ι → ℝ) : oddPart σ (evenPart σ f) = 0 := by
  funext i
  simp only [evenPart, oddPart, h i, Pi.zero_apply]
  ring
end ReverseYoung
