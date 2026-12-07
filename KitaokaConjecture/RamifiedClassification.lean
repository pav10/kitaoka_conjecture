/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TernaryReductions
public import KitaokaConjecture.DyadicValues
public import KitaokaConjecture.RamifiedRigidity

/-! # The ramified, full-signature case of the classification -/

public section

open NumberField
open Formalization.QuadLattice

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- The properties of the binary complement proved in §4 give exactly hypothesis (Dy)
when `2` is ramified and the positive units are squares [KKOY, proof of Theorem 1.2]. -/
theorem dy_of_universal_form (hfree : StableRangeFreeness.{u, u}) (hsig : UnitSignatureIndex.{u})
    (hdesc : UnsquaringNonunits.{u}) (hnorm : NormSuperadditivity.{u})
    (hmon : PositiveUnitClassesMonotone.{u})
    (hU : PosUnitsSquare K) (hform : ExistsUniversalClassicalTernaryForm K)
    (hram : ∃ P : Ideal (𝓞 K), RamifiedAtTwo P) : Dy K := by
  obtain ⟨L⟩ := nonempty_splitLattice_of_universal_form hfree hform
  obtain ⟨P, hP⟩ := hram
  refine ⟨hU, L.doubleSumSq_of_ramification hsig hdesc hnorm hmon hU ⟨P, hP⟩,
    P, hP, ?_⟩
  intro x hx hnu
  by_contra hxP
  exact hnu ((L.units_outside_and_unique_dyadic hsig hdesc hU hP).1 x hx hxP)

/-- If positive units are squares and a universal classical ternary form exists, the two
possibilities for the field correspond to the two possibilities for ramification at 2. -/
theorem rootField_two_or_five_of_full_signatures (hbasis : QuadraticIntegralBasis.{u}) (hfree : StableRangeFreeness.{u, u})
    (hsig : UnitSignatureIndex.{u}) (hdesc : UnsquaringNonunits.{u})
    (hnorm : NormSuperadditivity.{u}) (hmon : PositiveUnitClassesMonotone.{u})
    (hunr : UnramifiedTernaryClassification.{u})
    (hU : PosUnitsSquare K) (hform : ExistsUniversalClassicalTernaryForm K) :
    RootField K 2 ∨ RootField K 5 := by
  by_cases hram : ∃ P : Ideal (𝓞 K), RamifiedAtTwo P
  · exact Or.inl (RamifiedRigidity.rootField_two_of_dy hbasis hnorm hsig
      (dy_of_universal_form hfree hsig hdesc hnorm hmon hU hform hram))
  · exact Or.inr ((hunr K (fun P hP => hram ⟨P, hP⟩)).1 hform)

end Formalization
