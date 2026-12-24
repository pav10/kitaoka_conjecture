/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.AlgebraicBackground
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Inputs from the literature

These propositions state the literature and background results used as explicit hypotheses
in the formalization of [KKOY]. Interfaces for algebraic results proved in the library are
in `AlgebraicBackground.lean`.

*Sections 2–6.* The lattice classifications and the description of indecomposables in fields
with a universal form lifted from `ℚ(√2)` are used in their stated domains. The numbered [KKK]
locators refer to arXiv:2510.19545v2.

*Sections 7–9 and Theorem 1.3.* Cited literature: Odlyzko's discriminant bound
(`OdlyzkoDiscriminantBound`), the finiteness in each degree
(`FiniteUniversalTernaryLatticeFieldsOfDegree`) and Zimmert's positivity lemma
(`ZimmertPositivity`). Each is stated in the generality of its source, not specialized to the
manuscript's lattices or fields. The other inputs of these sections are proved in the project:
pseudobases of lattices over a Dedekind domain (`Formalization.exists_pseudobasis`), the
Gaussian-mass inequality for primitive sublattices (`Formalization.gaussianMass_le_mul`), the
Stirling remainder bound used in Remark 9.4
(`Formalization.Numerics.stirling_remainder_bounds_of_pos`) and the Poisson summation formula
over `ℤⁿ` (`Formalization.tsum_add_intPoint_eq_tsum_fourier`); Mellin inversion and the contour
shift are taken from Mathlib or proved in the project.

No result is taken from a computer calculation: the table in the proof of [KKOY, Proposition 8.5]
and the numerical inequalities of Section 9, which [KKOY, Remark 9.4] reports as checked by a
script, are proved in Lean.
-/

public section

open NumberField

namespace Formalization

universe u v

/-- If the totally positive units have two square classes and a universal classical
positive definite ternary lattice exists, every indecomposable is a square or a half-square
[KKK, Theorem 3.1(d)]. The lattice need not be free. -/
@[expose] def HalfSquaresOfTwoUnitClasses : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K],
    (unitSquares K).relIndex (posUnits K) = 2 →
      QuadLattice.ExistsUniversalClassicalTernaryLattice K →
    SquareOrHalfSquares K

/-- In the absence of ramification above 2, a totally real number field admits a universal
classical positive definite ternary form exactly when it is `ℚ(√5)` [KKK, Theorem 1.1]. -/
@[expose] def UnramifiedTernaryClassification : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K],
    (∀ P : Ideal (𝓞 K), ¬ RamifiedAtTwo P) →
    (QuadLattice.ExistsUniversalClassicalTernaryForm K ↔ RootField K 5)

/-- [CKR, Theorem 1.1, p. 264]. A real quadratic number field admits a universal classical
positive definite ternary form iff it is `ℚ(√2)`, `ℚ(√3)`, or `ℚ(√5)`. CKR's convention on
p. 263 is that forms are positive classical integral forms: they are on free modules, the
crossed coefficients are divisible by `2`, and universality means representing every totally
positive integer. -/
@[expose] def RealQuadraticTernaryClassification : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K], Module.finrank ℚ K = 2 →
    (QuadLattice.ExistsUniversalClassicalTernaryForm K ↔
      RootField K 2 ∨ RootField K 3 ∨ RootField K 5)

/-- [CKR, lists (1)–(3), p. 264; Theorems 3.1, 4.1, 5.1, pp. 270–272, respectively].
Over `ℚ(√m)` a ternary form is positive definite, classical and universal iff it is integrally
isometric to a listed form: `W, M, J, J′` for `m = 2`, `E, E^ε` for `m = 3`, and `I, S, T, R, R′`
for `m = 5`. The representatives agree with [KKOY, (1.1)]. By the convention on pp. 263–264,
CKR's classical forms are free lattices with integral Gram matrix: the crossed term `+2yz`
in the lists corresponds to symmetric Gram entries `+1`, not `+2`.

The embedding `ι` identifies the abstract field `K` with `ℚ(√m) ⊂ ℝ`, taking `s` to `√m > 0`;
`2 * w = 5 + s` picks the plus coefficient in the `m = 5` list, while `5 - w` is the minus
coefficient. This choice does not restrict positivity to `ι`: it is required at all real
embeddings. Isometry is an invertible `𝓞 K`-linear change of variables. -/
@[expose] def RealQuadraticIsometryClasses : Prop :=
  (∀ (K : Type u) [Field K] [NumberField K] (ι : K →+* ℝ) (s : 𝓞 K),
      IsPositiveRootGenerator 2 ι s →
      ∀ Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K),
        IsUniversalClassicalForm Q ↔ IsIsometricToMember (sqrtTwoForms s) Q) ∧
  (∀ (K : Type u) [Field K] [NumberField K] (ι : K →+* ℝ) (s : 𝓞 K),
      IsPositiveRootGenerator 3 ι s →
      ∀ Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K),
        IsUniversalClassicalForm Q ↔ IsIsometricToMember (sqrtThreeForms s) Q) ∧
  (∀ (K : Type u) [Field K] [NumberField K] (ι : K →+* ℝ) (s w : 𝓞 K),
      IsPositiveRootGenerator 5 ι s → (2 : 𝓞 K) * w = 5 + s →
      ∀ Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K),
        IsUniversalClassicalForm Q ↔ IsIsometricToMember (sqrtFiveForms w) Q)

/-- In a totally real number field containing a square root `s` of 2, if any of the four
forms in (3.1) is universal over that field, its indecomposables are exactly the unit
squares and `2+s` times those squares [KK, Proposition 3.7, p. 9; (3.1), p. 7, arXiv v1].
The root `s` need not generate the field. -/
@[expose] def IndecomposablesOfUniversalSqrtTwoForm : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] (s : 𝓞 K), s ^ 2 = 2 →
    (∃ Q ∈ sqrtTwoForms s, QuadLattice.IsUniversal Q) → ∀ x : 𝓞 K, Indecomp x ↔
      ∃ v : (𝓞 K)ˣ, x = (v : 𝓞 K) ^ 2 ∨ x = (2 + s) * (v : 𝓞 K) ^ 2

section Discriminants

/-- **Odlyzko's lower bound for discriminants** [Od, Theorem 1, inequality (4), p. 210].
Every number field `K` with `r₁` real and `2 r₂` complex embeddings satisfies
`|disc K| ≥ 60.1^{r₁} · 22.2^{2 r₂} · e^{f₁ - 254}`, where `f₁ = f₁(K)` is an explicit
combination with positive coefficients of the values of `Z_j = (-1)^j/j! · (d/ds)^j Z`,
`Z = -ζ_K'/ζ_K`, at real points `σ > 1`; Odlyzko notes that `f₁ > 0` (p. 210: `Z_j(σ) > 0` for
`σ > 1`; p. 211: "we cannot say anything about `f₁` ... except that they are positive").
The bound holds for every number field, with no restriction on the degree. In Odlyzko's
notation `D` is the absolute value of the discriminant (not the root discriminant). We state the
consequence obtained by dropping `e^{f₁} ≥ 1`; here `r₁ = nrRealPlaces K` and
`r₂ = nrComplexPlaces K`. [KKOY, proof of Lemma 9.3] uses it for totally real `K`, where
`r₂ = 0`. -/
@[expose] def OdlyzkoDiscriminantBound : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K],
    (60.1 : ℝ) ^ InfinitePlace.nrRealPlaces K * (22.2 : ℝ) ^ (2 * InfinitePlace.nrComplexPlaces K) *
      Real.exp (-254) ≤ |(discr K : ℝ)|

end Discriminants

section UniversalLatticeFiniteness

/-- **Finiteness in each degree** [KY23, Theorem 3, p. 2 (proved as Theorem 12, p. 6),
arXiv:2110.06260v2]. For each `d ∈ ℕ` there are only finitely many totally real number fields
`K` of degree `d` over which there is a ternary universal `𝓞 K`-lattice.

KY23 (§2, "Convention", p. 3) work with O'Meara's lattices: finitely generated `𝓞 K`-submodules
`L` of a quadratic space `V` with `K L = V`, totally positive definite, with `Q(L) ⊆ 𝓞 K`
(`nL ⊆ 𝓞 K`), neither classical nor free in general; universal means representing every
totally positive integer. These are exactly the abstract lattices of
`QuadLattice.ExistsUniversalTernaryLattice` (embed `L` in `K ⊗ L`). Fields are counted up to
isomorphism: a family of pairwise non-isomorphic such fields of degree `d` is finite. -/
@[expose] def FiniteUniversalTernaryLatticeFieldsOfDegree : Prop :=
  ∀ (d : ℕ) {ι : Type v} (F : ι → Type u) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, IsTotallyReal (F i)], (∀ i, Module.finrank ℚ (F i) = d) →
    (∀ i, QuadLattice.ExistsUniversalTernaryLattice (F i)) →
    (∀ i j, Nonempty (F i ≃ₐ[ℚ] F j) → i = j) → Finite ι

end UniversalLatticeFiniteness

section ZimmertPositivity

open Complex
open scoped ComplexOrder

/-- **Zimmert's positivity lemma** [Zim, Lemma 1, p. 369].

The lemma uses the numerical parameters of [Zim, Satz 1, p. 369]: integers `a > 0` and
`b ≥ 0`, and real numbers `x > 0` and `0 ≤ α < β < γ`. The auxiliary Dirichlet-series
hypotheses on `f` and `g` in Satz 1 are not needed for Lemma 1 (proof on pp. 369–371). With
`R(s) = (s + α) (s + β)⁻¹ (s + 2γ - β)⁻¹ (s + 2γ - α)⁻¹`,
`P(s) = Γ(s/2)^a Γ(s/2 + 1/2 + γ)^{-a} Γ((s + 1)/2)^b Γ(s/2 + 1 + γ)^{-b}` and
`Q(s) = R(s) P(s)`, the lemma states `(2πi)⁻¹ ∫_{2-i∞}^{2+i∞} x^s Q(s) ds ≥ 0`.

Normalization: on the line `s = 2 + it` we have `ds = i dt`, so the left side is
`(2π)⁻¹ ∫_ℝ x^{2+it} Q(2+it) dt`; the inequality `≥ 0` is in `ComplexOrder` (the value is a
nonnegative real number). Zimmert's proof (p. 370) shows that the integral converges absolutely;
only the inequality is recorded here. -/
@[expose] def ZimmertPositivity : Prop :=
  ∀ (a b : ℕ) (α β γ x : ℝ), 0 < a → 0 ≤ α → α < β → β < γ → 0 < x →
    0 ≤ (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((2 : ℂ) + t * I) *
        ((((2 : ℂ) + t * I) + α) / ((((2 : ℂ) + t * I) + β) * (((2 : ℂ) + t * I) + 2 * γ - β) *
          (((2 : ℂ) + t * I) + 2 * γ - α))) *
        ((Complex.Gamma (((2 : ℂ) + t * I) / 2) /
            Complex.Gamma (((2 : ℂ) + t * I) / 2 + 1 / 2 + γ)) ^ a *
          (Complex.Gamma ((((2 : ℂ) + t * I) + 1) / 2) /
            Complex.Gamma (((2 : ℂ) + t * I) / 2 + 1 + γ)) ^ b)

end ZimmertPositivity

end Formalization
