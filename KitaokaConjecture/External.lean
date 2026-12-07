/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.UnitSignature
public import KitaokaConjecture.ListedFormsData
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Inputs from the literature

These propositions state the literature and background results in the manuscript.
The README records which are proved in this project and which remain explicit hypotheses.
The lattice classification and the descriptions of indecomposables and unit signatures
are used in their stated domains; the stable-range and quadratic integral-basis
theorems also apply beyond totally real number fields. Norms and traces of integral
elements agree with the field norm and trace to `ℚ`. The numbered [KKK] locators refer to
arXiv:2510.19545v2. No result is taken from a computer calculation.
-/

public section

open NumberField

namespace Formalization

universe u v

/-- Bass cancellation for stably free modules [Weibel, Chapter I, Theorem 1.3, p. 3].
A stably free module of rank greater than the Krull dimension of a commutative Noetherian
ring is free. The hypothesis `[Nontrivial R]` records Weibel's standing convention `1 ≠ 0`
[Weibel, Chapter I, p. 1]. The isomorphism exhibits stable freeness of rank `n - m`;
`d` is a finite upper bound on the Krull dimension, and `d + m < n` implies `d < n - m`. -/
@[expose] def StableRangeFreeness : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (d m n : ℕ), Ring.KrullDimLE d R → d + m < n →
    Nonempty ((M × (Fin m → R)) ≃ₗ[R] (Fin n → R)) → Module.Free R M

/-- Over a totally real field with a universal classical positive definite ternary lattice,
there are at most two square classes of totally positive units [KKK, Proposition 2.5].
The lattice need not be free. The alternatives 1 and 2 also express finiteness of the index. -/
@[expose] def UnitClassBoundOfUniversalLattice : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K],
    QuadLattice.ExistsUniversalClassicalTernaryLattice K →
    (unitSquares K).relIndex (posUnits K) = 1 ∨ (unitSquares K).relIndex (posUnits K) = 2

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

/-- The degree-normalized norm is superadditive on totally positive algebraic integers,
with equality precisely when their ratio is rational [KY2, Lemma 2.4, p. 6, arXiv:2402.03850v2].
[OMe2, §3.1, p. 125; conventions in §1, p. 121] states the same inequality and equality
criterion for all totally positive elements of the field, not just integers. Its counting norm
on such elements agrees with their positive field norm. The hypothesis below is the integral
statement of [KY2]; [KKOY, Lemma 2.1] uses only the inequality. -/
@[expose] def NormSuperadditivity : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] (a b : 𝓞 K), Pos a → Pos b →
    let g : 𝓞 K → ℝ := fun x => (Algebra.norm ℤ x : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹
    g a + g b ≤ g (a + b) ∧ (g a + g b = g (a + b) ↔
      (a : K) / (b : K) ∈ Set.range (algebraMap ℚ K))

/-- [KKK, Lemma 3.10(a)].
For every totally real number field `K` of degree `d`, the group `sgn(U)` of signatures of
units has index `|U⁺/U²|` in `{±1}^d`; here the index of the image of the signature map
`unitSignature K` equals the relative index of `U²` in `U⁺`.
Qualifications: none; the index `|U⁺/U²|` is `[U⁺ : U²]` (both sides are finite). -/
@[expose] def UnitSignatureIndex : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K],
    (unitSignature K).range.index = (unitSquares K).relIndex (posUnits K)

/-- [KK, §3.2, Lemma 3.5, p. 8, arXiv:2601.15568v1].
Let `K` be a totally real number field with `U⁺ = U²`. Every nonzero nonunit `α ∈ 𝒪_K` can be
written `α = μ β^(2^k)` with `μ` a unit, `β ∈ 𝒪_K` totally positive and not a square, and
`k ≥ 0`. The lemma explicitly specifies `β ∈ 𝒪_K⁺`. If `α` is totally positive and
indecomposable, then `β` is also indecomposable.
The printed statement does not require `μ` to be totally positive. Squares are taken in `𝒪_K`,
and `Indecomp α` already includes total positivity of `α`. -/
@[expose] def UnsquaringNonunits : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K], PosUnitsSquare K →
    ∀ α : 𝓞 K, α ≠ 0 → ¬ IsUnit α →
      ∃ (μ : (𝓞 K)ˣ) (β : 𝓞 K) (k : ℕ),
        Pos β ∧ ¬ IsSquare β ∧ α = (μ : 𝓞 K) * β ^ (2 ^ k) ∧ (Indecomp α → Indecomp β)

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

/-- [KK, §2.2, Lemma 2.2, p. 4, arXiv:2601.15568v1]. In an extension of totally real number
fields the cardinality of `U⁺/U²` does not decrease. The manuscript cites [EMP, Theorem 2.1,
p. 34; notation on p. 33], which compares the 2-ranks of these finite elementary abelian groups.
Taking `2` to each rank gives the cardinality comparison stated directly in [KK]. -/
@[expose] def PositiveUnitClassesMonotone : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyReal E] [Algebra F E],
    ENat.card (↥(posUnits F) ⧸ (unitSquares F).subgroupOf (posUnits F)) ≤
      ENat.card (↥(posUnits E) ⧸ (unitSquares E).subgroupOf (posUnits E))

/-- **Integral basis of a quadratic field**.

Source: [MilneANT, Example 2.41, p. 39]. For a squarefree integer `m ≠ 1` (of either
sign) and a field `K = ℚ(t)` with `t² = m`, the algebraic integers of `K` are exactly the
`ℤ`-combinations of `1, ω`, uniquely, where `ω = t` if `m ≢ 1 (mod 4)` and `ω = (1+t)/2`
if `m ≡ 1 (mod 4)`. -/
@[expose] def QuadraticIntegralBasis : Prop :=
  ∀ (m : ℤ), Squarefree m → m ≠ 1 → ∀ (K : Type u) [Field K] [NumberField K] (t : K),
    t ^ 2 = (m : K) → IntermediateField.adjoin ℚ ({t} : Set K) = ⊤ →
    ∀ x : K, IsIntegral ℤ x ↔
      ∃! pq : ℤ × ℤ, x = (pq.1 : K) + (pq.2 : K) * (if m % 4 = 1 then (1 + t) / 2 else t)

/-- In `ℚ(√2)` the indecomposables are exactly the unit squares and `2+√2` times the unit
squares [KK, Proposition 3.7, arXiv:2601.15568v1], applied using the universal form
over this field from [CKR]. See also the remark after [KK, Lemma 2.1]. The embedding specifies the root. -/
@[expose] def SqrtTwoIndecomposables : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (σ : K →+* ℝ) (s : 𝓞 K),
    IsPositiveRootGenerator 2 σ s → ∀ x : 𝓞 K, Indecomp x ↔
      ∃ v : (𝓞 K)ˣ, x = (v : 𝓞 K) ^ 2 ∨ x = (2 + s) * (v : 𝓞 K) ^ 2

end Formalization
