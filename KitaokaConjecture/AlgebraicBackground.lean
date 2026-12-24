/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.UnitSignature
public import KitaokaConjecture.ListedFormsData
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Interfaces for algebraic results proved in the library

These interfaces are retained so that the auxiliary arguments may be used with a
proof supplied by the caller. Their definitions are not external admissions.
-/

public section

open NumberField

namespace Formalization

universe u v

/-- Bass cancellation for stably free modules [Weibel, Chapter I, Theorem 1.3, p. 3].
The hypothesis `[Nontrivial R]` records the standing convention `1 ≠ 0` (p. 1).
The isomorphism exhibits stable freeness of rank `n - m`, above the dimension bound `d`. -/
@[expose] def StableRangeFreeness : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (d m n : ℕ), Ring.KrullDimLE d R → d + m < n →
    Nonempty ((M × (Fin m → R)) ≃ₗ[R] (Fin n → R)) → Module.Free R M

/-- A universal classical positive definite ternary lattice (not necessarily free)
forces at most two square classes of totally positive units [KKK, Proposition 2.5]. -/
@[expose] def UnitClassBoundOfUniversalLattice : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K],
    QuadLattice.ExistsUniversalClassicalTernaryLattice K →
    (unitSquares K).relIndex (posUnits K) = 1 ∨ (unitSquares K).relIndex (posUnits K) = 2

/-- The degree-normalized norm is superadditive on totally positive algebraic integers,
with equality precisely when their ratio is rational [KY2, Lemma 2.4, p. 6, arXiv v2].
[OMe2, §3.1, p. 125] gives the analogous result for all totally positive field elements. -/
@[expose] def NormSuperadditivity : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] (a b : 𝓞 K), Pos a → Pos b →
    let g : 𝓞 K → ℝ := fun x => (Algebra.norm ℤ x : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹
    g a + g b ≤ g (a + b) ∧ (g a + g b = g (a + b) ↔
      (a : K) / (b : K) ∈ Set.range (algebraMap ℚ K))

/-- The index of the unit signature image in `{±1}^d` is `[U⁺ : U²]`
[KKK, Lemma 3.10(a)]. -/
@[expose] def UnitSignatureIndex : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K],
    (unitSignature K).range.index = (unitSquares K).relIndex (posUnits K)

/-- When `U⁺ = U²`, a nonzero nonunit is a unit times `β^(2^k)` for a totally positive
nonsquare `β`, indecomposable if the original integer is indecomposable
[KK, §3.2, Lemma 3.5, p. 8, arXiv v1]. The unit multiplier need not be totally positive. -/
@[expose] def UnsquaringNonunits : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K], PosUnitsSquare K →
    ∀ α : 𝓞 K, α ≠ 0 → ¬ IsUnit α →
      ∃ (μ : (𝓞 K)ˣ) (β : 𝓞 K) (k : ℕ),
        Pos β ∧ ¬ IsSquare β ∧ α = (μ : 𝓞 K) * β ^ (2 ^ k) ∧ (Indecomp α → Indecomp β)

/-- In an extension of totally real number fields the cardinality of `U⁺/U²` does not decrease
[KK, §2.2, Lemma 2.2, p. 4, arXiv v1]; compare [EMP, Theorem 2.1, p. 34]. -/
@[expose] def PositiveUnitClassesMonotone : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyReal E] [Algebra F E],
    ENat.card (↥(posUnits F) ⧸ (unitSquares F).subgroupOf (posUnits F)) ≤
      ENat.card (↥(posUnits E) ⧸ (unitSquares E).subgroupOf (posUnits E))

/-- Integral basis of `ℚ(t)` with `t² = m`, `m ≠ 1` a squarefree integer of either sign
[MilneANT, Example 2.41, p. 39]. The second basis vector is `(1+t)/2` if `m ≡ 1 mod 4`
and `t` otherwise. -/
@[expose] def QuadraticIntegralBasis : Prop :=
  ∀ (m : ℤ), Squarefree m → m ≠ 1 → ∀ (K : Type u) [Field K] [NumberField K] (t : K),
    t ^ 2 = (m : K) → IntermediateField.adjoin ℚ ({t} : Set K) = ⊤ →
    ∀ x : K, IsIntegral ℤ x ↔
      ∃! pq : ℤ × ℤ, x = (pq.1 : K) + (pq.2 : K) * (if m % 4 = 1 then (1 + t) / 2 else t)

/-- The description of the indecomposables in `ℚ(√2)` obtained by applying
[KK, Proposition 3.7, arXiv v1] using a universal form from [CKR, Theorem 3.1]. -/
@[expose] def SqrtTwoIndecomposables : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (σ : K →+* ℝ) (s : 𝓞 K),
    IsPositiveRootGenerator 2 σ s → ∀ x : 𝓞 K, Indecomp x ↔
      ∃ v : (𝓞 K)ˣ, x = (v : 𝓞 K) ^ 2 ∨ x = (2 + s) * (v : 𝓞 K) ^ 2

end Formalization
