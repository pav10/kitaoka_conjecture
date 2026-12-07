/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Lattice
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The eleven explicit forms (1.1): definitions

The explicit universal classical ternary forms displayed in [KKOY, (1.1)], as Mathlib
`QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)` defined by Gram matrices.  The radicals are *fixed*: for
`m ∈ {2, 3, 5}` a *positive root generator* is a pair `(ι, s)` of a real embedding `ι : K →+* ℝ`
and `s ∈ 𝓞 K` with `ι s = √m` and `K = ℚ(s)`; this identifies `K` with `ℚ(√m) ⊂ ℝ`.  For `m = 5`
the element `w = (5+√5)/2` is the coefficient with `2 * w = 5 + s`, and `5 - w = (5-√5)/2`.
Properties of these definitions are in `Formalization.ListedForms`.
-/

public section

open NumberField Polynomial

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The ternary form with Gram matrix `diag(1) ⊕ [[p, q], [q, r]]`:
`x² + p y² + 2q yz + r z²`.  Its off-diagonal Gram entries are in `𝓞 K`, so it is classical. -/
@[expose] def unitBinaryForm (p q r : 𝓞 K) : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K) :=
  Matrix.toQuadraticForm' !![1, 0, 0; 0, p, q; 0, q, r]

/-- `s ∈ 𝓞 K` is the positive square root of `m` seen through the real embedding `ι`
(`ι s = √m`) and generates `K` over `ℚ`; thus `ι` identifies `K` with `ℚ(√m) ⊂ ℝ`. -/
@[expose] def IsPositiveRootGenerator (m : ℕ) (ι : K →+* ℝ) (s : 𝓞 K) : Prop :=
  ι (s : K) = Real.sqrt m ∧ IntermediateField.adjoin ℚ ({(s : K)} : Set K) = ⊤

/-- The four representatives for `ℚ(√2)` in [KKOY, (1.1)] (`s = √2`):
`x²+y²+(2+s)z²`, `x²+(2+s)y²+2yz+(2−s)z²`, `x²+(2+s)y²+2yz+3z²`, `x²+(2−s)y²+2yz+3z²`. -/
@[expose] def sqrtTwoForms (s : 𝓞 K) : Set (QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) :=
  {unitBinaryForm 1 0 (2 + s), unitBinaryForm (2 + s) 1 (2 - s),
    unitBinaryForm (2 + s) 1 3, unitBinaryForm (2 - s) 1 3}

/-- The two representatives for `ℚ(√3)` in [KKOY, (1.1)] (`s = √3`):
`x²+y²+(2+s)z²` and `x²+(2+s)(y²+z²)`. -/
@[expose] def sqrtThreeForms (s : 𝓞 K) : Set (QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) :=
  {unitBinaryForm 1 0 (2 + s), unitBinaryForm (2 + s) 0 (2 + s)}

/-- The five representatives for `ℚ(√5)` in [KKOY, (1.1)], with `w = (5+√5)/2` (so
`5 - w = (5-√5)/2`): `x²+y²+z²`, `x²+y²+2z²`, `x²+y²+wz²`, `x²+2y²+2yz+wz²`,
`x²+2y²+2yz+(5−w)z²`. -/
@[expose] def sqrtFiveForms (w : 𝓞 K) : Set (QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) :=
  {unitBinaryForm 1 0 1, unitBinaryForm 1 0 2, unitBinaryForm 1 0 w, unitBinaryForm 2 1 w,
    unitBinaryForm 2 1 (5 - w)}

/-- `Q` is isometric (an `𝓞 K`-linear change of variables) to a member of `S`. -/
@[expose] def IsIsometricToMember (S : Set (QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)))
    (Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) : Prop :=
  ∃ R ∈ S, QuadLattice.Isometric Q R

/-- `Q` is isometric to a representative from (1.1): for some identification of `K` with `ℚ(√2)`, `ℚ(√3)`
or `ℚ(√5)` by a real embedding `ι` with positive radical `s = √m` (and `2 * w = 5 + s` for `m = 5`),
`Q` is isometric to a listed form. [KKOY, (1.1)]. -/
@[expose] def IsListedForm (Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) : Prop :=
  (∃ (ι : K →+* ℝ) (s : 𝓞 K), IsPositiveRootGenerator 2 ι s ∧
      IsIsometricToMember (sqrtTwoForms s) Q) ∨
  (∃ (ι : K →+* ℝ) (s : 𝓞 K), IsPositiveRootGenerator 3 ι s ∧
      IsIsometricToMember (sqrtThreeForms s) Q) ∨
  (∃ (ι : K →+* ℝ) (s w : 𝓞 K), IsPositiveRootGenerator 5 ι s ∧ (2 : 𝓞 K) * w = 5 + s ∧
      IsIsometricToMember (sqrtFiveForms w) Q)

/-- Positive definite, classical and universal: the notion of a universal classical ternary
form over `𝓞 K` (free lattice) used in [KKOY, Theorem 1.2]. -/
@[expose] def IsUniversalClassicalForm (Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)) : Prop :=
  QuadLattice.PosDef Q ∧ QuadLattice.IsClassical Q ∧ QuadLattice.IsUniversal Q

end Formalization
