/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.RamifiedClassification
public import KitaokaConjecture.HalfSquareClassification
public import KitaokaConjecture.RealQuadraticForms
public import KitaokaConjecture.FieldFiniteness
public import KitaokaConjecture.StableRangeFreeness
public import KitaokaConjecture.PositiveUnitClassesProof
public import KitaokaConjecture.UnitClassBoundProof
public import KitaokaConjecture.UnsquaringProof

/-! # Universal classical ternary forms over totally real fields -/

public section

open NumberField Formalization.QuadLattice

namespace Formalization

universe u
variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- With a nonsquare totally positive unit, even a nonfree universal classical ternary
lattice forces `K = ℚ(√3)` [KKOY, Corollary 6.4]. -/
theorem rootField_three_of_nonsquare_unit (hh : HalfSquaresOfTwoUnitClasses.{u})
    (hU : ¬ PosUnitsSquare K) (hL : ExistsUniversalClassicalTernaryLattice K) : RootField K 3 := by
  have hSq := (halfSquares_of_nonsquare_positive_unit
    unitClassBoundOfUniversalLattice_proof hh hU hL).2
  rcases field_of_squareOrHalfSquares QuadraticBasisProof.quadraticIntegralBasis_proved
    normSuperadditivity_proved unitSignatureIndex_proved hSq with h | h | h
  · exact (hU (posUnitsSquare_of_degree_one h)).elim
  · exact h
  · exact (hU (posUnitsSquare_of_rootField_five
      QuadraticBasisProof.quadraticIntegralBasis_proved h)).elim

variable (hh : HalfSquaresOfTwoUnitClasses.{u}) (hr : UnramifiedTernaryClassification.{u})
  (hq : RealQuadraticTernaryClassification.{u})

include hh hr hq

/-- The only totally real number fields admitting a universal positive definite classical
ternary quadratic form are `ℚ(√2)`, `ℚ(√3)` and `ℚ(√5)` [KKOY, Theorem 1.2]. -/
theorem exists_universal_classical_ternary_form_iff :
    ExistsUniversalClassicalTernaryForm K ↔ RootField K 2 ∨ RootField K 3 ∨ RootField K 5 := by
  constructor
  · intro hL
    by_cases hram : ∃ P : Ideal (𝓞 K), RamifiedAtTwo P
    · by_cases hU : PosUnitsSquare K
      · have hDy := dy_of_universal_form stableRangeFreeness_proved unitSignatureIndex_proved
          unsquaringNonunits_proved normSuperadditivity_proved positiveUnitClassesMonotone_proved
          hU hL hram
        exact Or.inl (RamifiedRigidity.rootField_two_of_dy QuadraticBasisProof.quadraticIntegralBasis_proved
          normSuperadditivity_proved unitSignatureIndex_proved hDy)
      · exact Or.inr (Or.inl (rootField_three_of_nonsquare_unit hh hU hL.lattice))
    · exact Or.inr (Or.inr ((hr K (fun P hP => hram ⟨P, hP⟩)).1 hL))
  · exact exists_universal_form_of_rootField hq

/-- The displayed eleven forms exhaust the isometry classes over *all* totally real
fields, not only the quadratic ones [KKOY, (1.1) and the sentence after Theorem 1.2]. -/
theorem universal_iff_isListedForm (hlist : RealQuadraticIsometryClasses.{u}) (Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) :
    IsUniversalClassicalForm Q ↔ IsListedForm Q :=
  universal_iff_isListedForm_of_field_classification hlist
    (exists_universal_classical_ternary_form_iff hh hr hq).1 Q

/-- Kitaoka's conjecture [KKOY, Conjecture 1.1], in an isomorphism-invariant formulation:
every family of pairwise nonisomorphic totally real number fields admitting universal
classical ternary forms is finite. -/
theorem finite_universal_ternary_fields {ι : Type*} (F : ι → Type u)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    (hforms : ∀ i, ExistsUniversalClassicalTernaryForm (F i))
    (hiso : ∀ i j, Nonempty (F i ≃ₐ[ℚ] F j) → i = j) : Finite ι := by
  classical
  let σ (i : ι) : F i →ₐ[ℚ] ℝ := (Classical.choice (nonempty_realEmbedding (K := F i))).toRatAlgHom
  exact finite_family_of_exceptional_fields F σ
    (fun i => (exists_universal_classical_ternary_form_iff hh hr hq).1 (hforms i)) hiso

end Formalization
