/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.OrthogonalSplit
public import KitaokaConjecture.RootFields

/-! # Reductions for universal ternary forms and lattices -/

public section

open NumberField
open Formalization.QuadLattice

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- For a universal ternary lattice with a nonsquare positive unit, the class
index is two and every indecomposable is a square or a half-square. Freeness
is not used [KKOY, proof of Corollary 6.4]. -/
theorem halfSquares_of_nonsquare_positive_unit
    (hb : UnitClassBoundOfUniversalLattice.{u}) (hs : HalfSquaresOfTwoUnitClasses.{u})
    (hU : ¬ PosUnitsSquare K) (hL : ExistsUniversalClassicalTernaryLattice K) :
    (unitSquares K).relIndex (posUnits K) = 2 ∧ SquareOrHalfSquares K := by
  have hidx := (hb K hL).resolve_left (fun h => hU (posUnitsSquare_iff.mpr
    (Subgroup.relIndex_eq_one.mp h)))
  exact ⟨hidx, hs K hidx hL⟩

/-- The split binary data including the representation of the Gram determinant
exist for every universal form [KKOY, §4, hypothesis (L)]. -/
theorem nonempty_splitLattice_of_universal_form (hS : StableRangeFreeness.{u, u})
    (hL : ExistsUniversalClassicalTernaryForm K) : Nonempty (SplitLattice K) := by
  obtain ⟨Q, hpos, hclass, huniv⟩ := hL
  obtain ⟨a,b,d,_,_,_,hbin,_,hrep,c,f₀,f₁,hc⟩ :=
    exists_split_coordinates hS hpos hclass huniv
  let g : BinaryGram (𝓞 K) := ⟨a,b,d⟩
  have hpos' : ∀ v : 𝓞 K × 𝓞 K, v ≠ 0 → Pos (g.Q v) := by
    rintro ⟨x,y⟩ hne
    apply hbin
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  have hu : ∀ α : 𝓞 K, Pos α → g.Represents α := by
    intro α hα
    obtain ⟨X,x,y,h⟩ := hrep α hα
    exact ⟨X,(x,y),h⟩
  exact ⟨{ gram := g, posDef := hpos', c := c, f := (f₀,f₁), det_eq := hc, universal := hu }⟩

/-- Sufficiency in the classification [KKOY, Theorem 1.2], using the actual
real quadratic theorem only after checking the degree condition. -/
theorem exists_universal_form_of_rootField (hCKR : RealQuadraticTernaryClassification.{u})
    (h : RootField K 2 ∨ RootField K 3 ∨ RootField K 5) :
    ExistsUniversalClassicalTernaryForm K := by
  have hd : Module.finrank ℚ K = 2 := by
    rcases h with h | h | h
    · exact rootField_finrank_of_prime Nat.prime_two h
    · exact rootField_finrank_of_prime Nat.prime_three h
    · exact rootField_finrank_of_prime Nat.prime_five h
  exact (hCKR K hd).2 h

end Formalization
