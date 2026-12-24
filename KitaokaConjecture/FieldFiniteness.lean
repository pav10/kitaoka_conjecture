/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.RootFields
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Finiteness up to field isomorphism -/

public section

open NumberField IntermediateField

namespace Formalization

/-- The root-field condition is independent of the presentation of a field. -/
theorem RootField.transport {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    {p : ℕ} (h : RootField K p) (e : K ≃ₐ[ℚ] L) : RootField L p := by
  obtain ⟨t, ht, hgen⟩ := h
  refine ⟨e t, by rw [← map_pow, ht, map_natCast], ?_⟩
  have he := IntermediateField.adjoin_map (F := ℚ) (S := ({t} : Set K)) e.toAlgHom
  rw [hgen, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top, Set.image_singleton] at he
  exact he.symm

/-- Any pairwise nonisomorphic family selected from the three exceptional fields is finite.
The indexing type is arbitrary; no set of all abstract number fields is required. -/
theorem finite_family_of_exceptional_fields {ι : Type*} (K : ι → Type*) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (σ : ∀ i, (K i) →ₐ[ℚ] ℝ)
    (h : ∀ i, RootField (K i) 2 ∨ RootField (K i) 3 ∨ RootField (K i) 5)
    (hiso : ∀ i j, Nonempty (K i ≃ₐ[ℚ] K j) → i = j) : Finite ι := by
  let S := {F : IntermediateField ℚ ℝ | RootField F 2 ∨ RootField F 3 ∨ RootField F 5}
  have : Finite S := finite_exceptional_fields
  let f : ι → S := fun i => ⟨(σ i).fieldRange, by
    rcases h i with hi | hi | hi
    · exact Or.inl (hi.transport (σ i).equivFieldRange)
    · exact Or.inr (Or.inl (hi.transport (σ i).equivFieldRange))
    · exact Or.inr (Or.inr (hi.transport (σ i).equivFieldRange))⟩
  apply Finite.of_injective f
  intro i j hij
  apply hiso i j
  have hr : (σ i).fieldRange = (σ j).fieldRange := congrArg Subtype.val hij
  exact ⟨(σ i).equivFieldRange.trans
    ((IntermediateField.equivOfEq hr).trans (σ j).equivFieldRange.symm)⟩

end Formalization
