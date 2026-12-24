/-
Assembled by AxiomProver.
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Arithmetic of totally positive integers -/

public section

open NumberField

namespace Formalization

variable {K : Type*} [Field K] [NumberField K]

/-- Positivity at every real embedding. -/
@[expose] def TotallyPositive (x : K) : Prop := ∀ σ : K →+* ℝ, 0 < σ x

/-- Strict total comparison [KKOY, §2]: every real embedding sees `a > b`. -/
@[expose] def TotallyGreater (a b : K) : Prop := TotallyPositive (a - b)

/-- Weak total comparison is strict total comparison or equality [KKOY, §2]. -/
@[expose] def TotallyAtLeast (a b : K) : Prop := TotallyGreater a b ∨ a = b

theorem totallyGreater_iff (a b : K) : TotallyGreater a b ↔ ∀ σ : K →+* ℝ, σ b < σ a := by
  simp [TotallyGreater, TotallyPositive, map_sub]

theorem totallyAtLeast_iff (a b : K) : TotallyAtLeast a b ↔ ∀ σ : K →+* ℝ, σ b ≤ σ a := by
  constructor
  · rintro (h | rfl) σ
    · exact ((totallyGreater_iff _ _).mp h σ).le
    · exact le_rfl
  · intro h
    by_cases heq : a = b
    · exact Or.inr heq
    · left
      apply (totallyGreater_iff _ _).mpr
      exact fun σ => lt_of_le_of_ne (h σ) (fun he => heq (σ.injective he.symm))

/-- A totally positive algebraic integer. -/
@[expose] def Pos (x : 𝓞 K) : Prop := TotallyPositive (x : K)

/-- Indecomposability in the additive semigroup of totally positive integers. -/
@[expose] def Indecomp (x : 𝓞 K) : Prop :=
  Pos x ∧ ∀ b c : 𝓞 K, Pos b → Pos c → x ≠ b + c

/-- All totally positive units are squares of units. -/
@[expose] def PosUnitsSquare (K : Type*) [Field K] : Prop :=
  ∀ u : (𝓞 K)ˣ, Pos (u : 𝓞 K) → IsSquare u

/-- The minimal trace condition, without a default value for an empty set. -/
@[expose] def TraceMinimal (S : AddSubgroup K) (x : 𝓞 K) : Prop :=
  Pos x ∧ (x : K) ∉ S ∧ ∀ z : 𝓞 K, Pos z → (z : K) ∉ S →
    Algebra.trace ℤ (𝓞 K) x ≤ Algebra.trace ℤ (𝓞 K) z

/-- The prime ideal contains 2 and is nonzero. -/
@[expose] def Dyadic (P : Ideal (𝓞 K)) : Prop := P.IsPrime ∧ (2 : 𝓞 K) ∈ P

/-- The ramified case in the paper, expressed without choosing a uniformizer. -/
@[expose] def RamifiedAtTwo (P : Ideal (𝓞 K)) : Prop := Dyadic P ∧ (2 : 𝓞 K) ∈ P ^ 2

/-- Twice the given element is a sum of two integral squares. -/
@[expose] def DoubleSumSq (x : 𝓞 K) : Prop := ∃ r s : 𝓞 K, 2 * x = r^2 + s^2

/-- The three arithmetic conditions (Dy) in [KKOY, §5]. -/
@[expose] def Dy (K : Type*) [Field K] : Prop := PosUnitsSquare K ∧
  (∀ x : 𝓞 K, Indecomp x → DoubleSumSq x) ∧
  ∃ P : Ideal (𝓞 K), RamifiedAtTwo P ∧ ∀ x : 𝓞 K, Indecomp x → ¬ IsUnit x → x ∈ P

omit [NumberField K] in
/-- Taking an integral square root in the number field gives a root in the ring
of integers [KKOY, §2]. Applied to `2*a`, this is the half-square criterion as well. -/
theorem isSquare_coe_iff (a : 𝓞 K) : IsSquare (a : K) ↔ IsSquare a := by
  rw [isSquare_iff_exists_sq, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨t, ht⟩
    have hi : IsIntegral ℤ (t ^ 2) := ht ▸ a.isIntegral_coe
    exact ⟨⟨t, IsIntegral.of_pow (by decide : 0 < 2) hi⟩, Subtype.ext ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : K), rfl⟩

/-- The square or half-square property, including degree one. -/
@[expose] def SquareOrHalfSquares (K : Type*) [Field K] : Prop :=
  ∀ x : 𝓞 K, Indecomp x → IsSquare x ∨ IsSquare (2 * x)

/-- Hypothesis (Sq) in [KKOY, §6]: the square or half-square property, excluding `ℚ`. -/
@[expose] def NonrationalHalfSquareField (K : Type*) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K ≠ 1 ∧ SquareOrHalfSquares K

/-- The field is generated over the rationals by a square root of `m`. -/
@[expose] def RootField (K : Type*) [Field K] [CharZero K] (m : ℕ) : Prop :=
  ∃ t : K, t ^ 2 = (m : K) ∧ IntermediateField.adjoin ℚ ({t} : Set K) = ⊤

end Formalization
