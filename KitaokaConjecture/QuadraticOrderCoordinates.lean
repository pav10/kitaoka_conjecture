/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Basic.Real.Basic

/-! # The positive cone in integral coordinates for a quadratic order -/

public section

namespace Formalization

/-- The pair `(p,q)` is positive at both roots `ρ₁, ρ₂`. -/
@[expose] def PosPair (ρ₁ ρ₂ : ℝ) (p q : ℤ) : Prop :=
  0 < (p : ℝ) + q * ρ₁ ∧ 0 < (p : ℝ) + q * ρ₂

/-- Indecomposability in the additive semigroup of positive pairs. -/
@[expose] def IndecPair (ρ₁ ρ₂ : ℝ) (p q : ℤ) : Prop :=
  PosPair ρ₁ ρ₂ p q ∧ ∀ p₁ q₁ p₂ q₂ : ℤ, PosPair ρ₁ ρ₂ p₁ q₁ → PosPair ρ₁ ρ₂ p₂ q₂ →
    ¬ (p = p₁ + p₂ ∧ q = q₁ + q₂)

end Formalization
