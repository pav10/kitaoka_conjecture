/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.NormSuperadditivity
public import KitaokaConjecture.QuadraticIntegralBasis
public import KitaokaConjecture.UnitSignatureIndexProof
public import KitaokaConjecture.SubfieldConsequences
public import KitaokaConjecture.ExceptionalUnits
public import KitaokaConjecture.BiquadraticNorm
public import KitaokaConjecture.ExceptionalIndecomposables

/-! # Classification by square and half-square indecomposables -/

public section

open NumberField IntermediateField

namespace Formalization

universe u
variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- If all indecomposables are units, the degree-four norm obstruction excludes
simultaneous square roots of three and five [KKOY, proof of Theorem 6.3, p. 12]. -/
theorem not_both_radicals_of_indecomp_units (hn : NormSuperadditivity.{u}) (hu : IndecompAreUnits K) :
    ¬ ((∃ t : K, t ^ 2 = 3) ∧ (∃ s : K, s ^ 2 = 5)) := by
  rintro ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
  exact not_sqrt_three_and_sqrt_five_of_norm_criterion
    (fun _ hpos hlt => hpos.indecomp_of_natAbs_norm_lt hn hlt) hu ⟨t, s, ht, hs⟩

/-- If all indecomposables are squares or half-squares, the two real quadratic radicals
`√3` and `√5` cannot coexist in `K` [KKOY, proof of Theorem 6.3]. -/
theorem not_both_radicals_of_halfSquares (hn : NormSuperadditivity.{u}) (hs : UnitSignatureIndex.{u})
    (hSq : SquareOrHalfSquares K) : ¬ ((∃ t : K, t^2 = 3) ∧ ∃ s : K, s^2 = 5) := by
  exact not_both_radicals_of_indecomp_units hn (indecomp_isUnit_of_squareOrHalfSquares hn hs hSq)

/-- Once one of the two radicals has been found, the generated quadratic subfield cannot be
proper: a normalized parameter for a minimal element would give a second, missing radical
[KKOY, last paragraph of the proof of Theorem 6.3, p. 12]. -/
theorem adjoin_radical_eq_top_of_halfSquares (hb : QuadraticIntegralBasis.{u})
    (hn : NormSuperadditivity.{u}) (hs : UnitSignatureIndex.{u}) (hSq : SquareOrHalfSquares K)
    {n : ℕ} (hn35 : n = 3 ∨ n = 5) {t : K} (ht : t ^ 2 = n) :
    IntermediateField.adjoin ℚ ({t} : Set K) = ⊤ := by
  let F : IntermediateField ℚ K := ℚ⟮t⟯
  change F = ⊤
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  by_contra hF
  have htF : t ∈ F := mem_adjoin_simple_self ℚ t
  have hgen : RootField F n := rootField_adjoin_of_sq ht
  have h35 : RootField F 3 ∨ RootField F 5 := by
    rcases hn35 with rfl | rfl
    · exact Or.inl hgen
    · exact Or.inr hgen
  have hin : (∃ s : K, s ∈ F ∧ s^2 = 3) ∨ (∃ s : K, s ∈ F ∧ s^2 = 5) := by
    rcases hn35 with rfl | rfl
    · exact Or.inl ⟨t,htF,by simpa using ht⟩
    · exact Or.inr ⟨t,htF,by simpa using ht⟩
  have hpos : UnitParameter.UnitParameterPositive F := fun _ P hmin =>
    P.pos_u hmin h35 (signed_powers_sqrt_three hb) (signed_powers_sqrt_five hb)
  obtain ⟨x, y, A, _, hA, _, hout, _, hpoly⟩ :=
    UnitParameter.exists_normalized_minimal_element minimal_is_indec shifts_of_minimal
      (indecomp_units_of_halfSquares hn hs) hSq hF h35 (posUnitsSquare_of_rootField_five hb)
      (double_isSquare_of_positive_nonsquare_unit hb) hpos
  have he : y^2 = (A : 𝓞 K) * (1-y) := by linear_combination hpoly
  apply hout
  apply normalized_quadratic_mem_of_not_both_roots F hin (not_both_radicals_of_halfSquares hn hs hSq) hA
  exact_mod_cast congrArg (algebraMap (𝓞 K) K) he

/-- Necessity in the classification of square and half-square indecomposables. -/
theorem field_of_squareOrHalfSquares (hb : QuadraticIntegralBasis.{u}) (hn : NormSuperadditivity.{u})
    (hs : UnitSignatureIndex.{u}) (hSq : SquareOrHalfSquares K) :
    Module.finrank ℚ K = 1 ∨ RootField K 3 ∨ RootField K 5 := by
  by_cases h : Module.finrank ℚ K = 1
  · exact Or.inl h
  right
  rcases contains_radical_of_halfSquares hn hs hSq h with ⟨t,h3⟩ | ⟨t,h5⟩
  · refine Or.inl ⟨t, by simpa using h3, ?_⟩
    exact adjoin_radical_eq_top_of_halfSquares hb hn hs hSq (Or.inl (rfl : 3 = 3)) (by simpa using h3)
  · refine Or.inr ⟨t, by simpa using h5, ?_⟩
    exact adjoin_radical_eq_top_of_halfSquares hb hn hs hSq (Or.inr (rfl : 5 = 5)) (by simpa using h5)

/-- Every indecomposable is a square or a half-square precisely over `ℚ`, `ℚ(√3)`,
and `ℚ(√5)` [KKOY, Theorem 6.3]. -/
theorem squareOrHalfSquares_iff :
    SquareOrHalfSquares K ↔ Module.finrank ℚ K = 1 ∨ RootField K 3 ∨ RootField K 5 :=
  ⟨field_of_squareOrHalfSquares QuadraticBasisProof.quadraticIntegralBasis_proved
      normSuperadditivity_proved unitSignatureIndex_proved,
    squareOrHalfSquares_of_exceptional_field QuadraticBasisProof.quadraticIntegralBasis_proved⟩

end Formalization
