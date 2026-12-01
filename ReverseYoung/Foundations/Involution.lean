import Mathlib

namespace ReverseYoung

def reflect {Ω : Type*} (σ : Ω → Ω) (f : Ω → ℝ) : Ω → ℝ :=
  fun x => f (σ x)

noncomputable def evenPart {Ω : Type*} (σ : Ω → Ω) (f : Ω → ℝ) : Ω → ℝ :=
  fun x => (f x + f (σ x)) / 2

noncomputable def oddPart {Ω : Type*} (σ : Ω → Ω) (f : Ω → ℝ) : Ω → ℝ :=
  fun x => (f x - f (σ x)) / 2

noncomputable def coupled {Ω : Type*} (σ : Ω → Ω) (A B : Ω → ℝ) : Ω → ℝ :=
  fun x => evenPart σ B x + oddPart σ A x

theorem reflect_twice {Ω : Type*} {σ : Ω → Ω} (hσ : Function.Involutive σ)
    (f : Ω → ℝ) : reflect σ (reflect σ f) = f := by
  funext x
  change f (σ (σ x)) = f x
  rw [hσ x]

theorem even_plus_odd {Ω : Type*} (σ : Ω → Ω) (f : Ω → ℝ) (x : Ω) :
    evenPart σ f x + oddPart σ f x = f x := by
  unfold evenPart oddPart
  ring

theorem coupled_pair {Ω : Type*} {σ : Ω → Ω} (hσ : Function.Involutive σ)
    (A B : Ω → ℝ) (x : Ω) :
    coupled σ A B x = (B x + B (σ x) + (A x - A (σ x))) / 2 ∧
    coupled σ A B (σ x) = (B x + B (σ x) - (A x - A (σ x))) / 2 := by
  constructor
  · unfold coupled evenPart oddPart
    ring
  · unfold coupled evenPart oddPart
    rw [hσ x]
    ring

theorem coupled_fixed {Ω : Type*} {σ : Ω → Ω} (A B : Ω → ℝ)
    {x : Ω} (hx : σ x = x) : coupled σ A B x = B x := by
  unfold coupled evenPart oddPart
  rw [hx]
  ring

end ReverseYoung
