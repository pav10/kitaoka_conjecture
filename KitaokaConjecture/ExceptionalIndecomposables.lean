/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.ExceptionalPowers
public import KitaokaConjecture.RationalIntegers
import Mathlib.Tactic.LinearCombination

/-! # Squares and half-squares in the exceptional fields -/

public section

open NumberField

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- In `ℚ(√3)` every even power of `2+√3` is a square, and twice every odd power is a
square since `2(2+√3) = (1+√3)²` [KKOY, Theorem 6.3, proof of the if direction, p. 11]. -/
theorem squareOrHalfSquares_of_rootField_three (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 3) : SquareOrHalfSquares K := by
  intro x hx
  obtain ⟨s,hs,m,rfl⟩ := (indecomp_iff_rootField_three hb hK x).mp hx
  by_cases hm : m % 2 = 0
  · left
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(2+s) ^ (m / 2), ?_⟩
    rw [← pow_mul, show m / 2 * 2 = m by omega]
  · right
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(1+s) * (2+s) ^ (m / 2), ?_⟩
    have he : 2 * (2 + s) = (1 + s) ^ 2 := by linear_combination -hs
    calc
      2 * (2 + s)^m = 2 * (2 + s) * (2 + s)^(m / 2 * 2) := by
        nth_rw 1 [show m = m / 2 * 2 + 1 by omega]
        rw [pow_succ]; ring
      _ = ((1+s) * (2+s)^(m/2))^2 := by rw [he, pow_mul, mul_pow]

/-- The indecomposables of `ℚ(√5)` are squares of units [KKOY, Theorem 6.3, proof of the if direction, p. 11]. -/
theorem indecomp_is_unit_square_of_rootField_five (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 5) {x : 𝓞 K} (hx : Indecomp x) : ∃ u : (𝓞 K)ˣ, x = (u : 𝓞 K)^2 := by
  obtain ⟨s,hs,n,hx'⟩ := (indecomp_iff_rootField_five hb hK x).1 hx
  have hu : IsUnit s := IsUnit.of_mul_eq_one (s - 1) (by linear_combination hs)
  exact ⟨hu.unit^n, by simpa using hx'⟩

theorem squareOrHalfSquares_of_rootField_five (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 5) : SquareOrHalfSquares K := by
  intro x hx
  obtain ⟨u, hu⟩ := indecomp_is_unit_square_of_rootField_five hb hK hx
  exact Or.inl ((isSquare_iff_exists_sq _).mpr ⟨_,hu⟩)

/-- Sufficiency in the square/half-square field classification [KKOY, Theorem 6.3]. -/
theorem squareOrHalfSquares_of_exceptional_field [IsTotallyReal K]
    (hb : QuadraticIntegralBasis.{u})
    (h : Module.finrank ℚ K = 1 ∨ RootField K 3 ∨ RootField K 5) : SquareOrHalfSquares K := by
  rcases h with h | h | h
  · exact squareOrHalfSquares_of_degree_one h
  · exact squareOrHalfSquares_of_rootField_three hb h
  · exact squareOrHalfSquares_of_rootField_five hb h

end Formalization
