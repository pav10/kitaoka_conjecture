/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.External
public import KitaokaConjecture.ListedForms

/-!
# The classification of universal classical ternary forms over real quadratic fields

The necessity direction of the field classification and the quadratic-field lists in
[CKR, Theorems 3.1, 4.1, 5.1] give the list of forms up to isometry in [KKOY, (1.1)].
-/

public section

open NumberField

namespace Formalization

universe u

/-- [KKOY, (1.1) and the sentence after Theorem 1.2]: over a totally real field `K` for which the
"only if" direction of Theorem 1.2 holds (hypothesis `hmain`), a ternary form is positive definite,
classical and universal iff it is isometric to a form in the list (1.1).  The list itself is the
quadratic-field classification `RealQuadraticIsometryClasses` [CKR, lists (1)–(3), p. 264]. -/
theorem universal_iff_isListedForm_of_field_classification (hCKR : RealQuadraticIsometryClasses.{u})
    {K : Type u} [Field K]
    [NumberField K] [IsTotallyReal K]
    (hmain : QuadLattice.ExistsUniversalClassicalTernaryForm K →
      RootField K 2 ∨ RootField K 3 ∨ RootField K 5)
    (Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) : IsUniversalClassicalForm Q ↔ IsListedForm Q := by
  obtain ⟨h2, h3, h5⟩ := hCKR
  constructor
  · intro hQ
    rcases hmain ⟨Q, hQ⟩ with h | h | h
    · obtain ⟨ι, s, hs⟩ := exists_positiveRootGenerator h
      exact Or.inl ⟨ι, s, hs, (h2 K ι s hs Q).1 hQ⟩
    · obtain ⟨ι, s, hs⟩ := exists_positiveRootGenerator h
      exact Or.inr (Or.inl ⟨ι, s, hs, (h3 K ι s hs Q).1 hQ⟩)
    · obtain ⟨ι, s, hs⟩ := exists_positiveRootGenerator h
      obtain ⟨w, hw⟩ := exists_half_five_add (by simpa using hs.sq_eq)
      exact Or.inr (Or.inr ⟨ι, s, w, hs, hw, (h5 K ι s w hs hw Q).1 hQ⟩)
  · rintro (⟨ι, s, hs, h⟩ | ⟨ι, s, hs, h⟩ | ⟨ι, s, w, hs, hw, h⟩)
    · exact (h2 K ι s hs Q).2 h
    · exact (h3 K ι s hs Q).2 h
    · exact (h5 K ι s w hs hw Q).2 h

end Formalization
