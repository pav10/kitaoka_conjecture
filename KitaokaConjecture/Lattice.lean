/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# Quadratic lattices over the ring of integers

A quadratic lattice over `O = 𝓞 K` (§2 of the manuscript) is a finitely generated torsion-free
`O`-module `L` with a Mathlib `QuadraticForm O L`.  The map `B` of the manuscript is
`B(u,v) = polar Q u v / 2`; it is integral exactly for classical lattices (`IsClassical`).
-/

public section

open NumberField

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace QuadLattice

section Basic

variable {L L' : Type*} [AddCommGroup L] [Module (𝓞 K) L] [AddCommGroup L'] [Module (𝓞 K) L']

/-- The quadratic lattice `(L, Q)` represents `α`. -/
@[expose] def Represents (Q : QuadraticForm (𝓞 K) L) (α : 𝓞 K) : Prop := ∃ v, Q v = α

/-- Positive definite: `Q v` is totally positive for every nonzero `v`. -/
@[expose] def PosDef (Q : QuadraticForm (𝓞 K) L) : Prop := ∀ v, v ≠ 0 → Pos (Q v)

/-- Positive semidefinite: `Q v` is totally positive or zero for every `v`. -/
@[expose] def PosSemidef (Q : QuadraticForm (𝓞 K) L) : Prop := ∀ v, Pos (Q v) ∨ Q v = 0

/-- Classical: `B(u,v) = polar Q u v / 2` is integral. -/
@[expose] def IsClassical (Q : QuadraticForm (𝓞 K) L) : Prop :=
  ∀ u v, (2 : 𝓞 K) ∣ QuadraticMap.polar Q u v

/-- Universal: represents every totally positive integer. -/
@[expose] def IsUniversal (Q : QuadraticForm (𝓞 K) L) : Prop := ∀ α : 𝓞 K, Pos α → Represents Q α

/-- Isometric lattices (Mathlib's equivalence of quadratic forms). -/
@[expose] def Isometric (Q : QuadraticForm (𝓞 K) L) (Q' : QuadraticForm (𝓞 K) L') : Prop :=
  Q.Equivalent Q'

/-- The orthogonal sum `L ⊥ L'`. -/
@[expose] def orthogonalSum (Q : QuadraticForm (𝓞 K) L) (Q' : QuadraticForm (𝓞 K) L') :
    QuadraticForm (𝓞 K) (L × L') := Q.prod Q'

/-- The diagonal form `⟨α₁, …, αₙ⟩`. -/
@[expose] def diagonal {n : ℕ} (α : Fin n → 𝓞 K) : QuadraticForm (𝓞 K) (Fin n → 𝓞 K) :=
  QuadraticMap.weightedSumSquares (𝓞 K) α

/-- The rank-one lattice `⟨1⟩`. -/
@[expose] def unit : QuadraticForm (𝓞 K) (𝓞 K) := QuadraticMap.sq

end Basic

section Predicates

variable (K) in
/-- A universal classical positive definite ternary quadratic lattice (not necessarily free)
over `𝓞 K`: the hypothesis of Corollary 6.4. -/
@[expose] def ExistsUniversalClassicalTernaryLattice : Prop :=
  ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module (𝓞 K) L) (_ : Module.Finite (𝓞 K) L)
    (_ : Module.IsTorsionFree (𝓞 K) L) (Q : QuadraticForm (𝓞 K) L),
    PosDef Q ∧ IsClassical Q ∧ Module.finrank (𝓞 K) L = 3 ∧ IsUniversal Q

variable (K) in
/-- A universal classical positive definite ternary quadratic *form* `Q(x₁,x₂,x₃)` with
coefficients in `𝓞 K` (i.e. a free lattice): the hypothesis of Theorem 1.2. -/
@[expose] def ExistsUniversalClassicalTernaryForm : Prop :=
  ∃ Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K), PosDef Q ∧ IsClassical Q ∧ IsUniversal Q

variable (K) in
/-- A *free* universal classical positive definite ternary lattice over `𝓞 K`: the hypothesis
(L) of §4 (before choosing `M`, `Q₀`, `B`, …). -/
@[expose] def ExistsFreeUniversalClassicalTernaryLattice : Prop :=
  ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module (𝓞 K) L) (_ : Module.Free (𝓞 K) L)
    (_ : Module.Finite (𝓞 K) L) (Q : QuadraticForm (𝓞 K) L),
    PosDef Q ∧ IsClassical Q ∧ Module.finrank (𝓞 K) L = 3 ∧ IsUniversal Q

variable (K) in
/-- A universal positive definite ternary quadratic lattice over `𝓞 K`, which need be neither
classical nor free: the hypothesis of [KKOY, Theorem 1.3]. -/
@[expose] def ExistsUniversalTernaryLattice : Prop :=
  ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module (𝓞 K) L) (_ : Module.Finite (𝓞 K) L)
    (_ : Module.IsTorsionFree (𝓞 K) L) (Q : QuadraticForm (𝓞 K) L),
    PosDef Q ∧ Module.finrank (𝓞 K) L = 3 ∧ IsUniversal Q

end Predicates

end QuadLattice

end Formalization
