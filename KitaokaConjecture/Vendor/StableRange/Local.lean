/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/
module

public import KitaokaConjecture.Vendor.StableRange.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Jacobson.Radical

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.RingTheory.Jacobson.Ideal
import KitaokaConjecture.Vendor.GeneralLinearGroups.QuasiregularIdeal

/-!
# Stable range and canonical Jacobson criteria for local rings

This file treats local semirings in Mathlib's unit-theoretic sense, without a
commutativity assumption. Division semirings are local, and their additive
submonoid of nonunits is zero. For commutative local semirings, the additive
submonoid underlying the maximal ideal is the submonoid of nonunits.
Every local ring has Bass stable range one, and its Jacobson radical consists
exactly of its nonunits. Every proper left ideal lies in this radical.
For an element `r` of a proper left ideal and any `y`, the left multiple `y * r`
is a nonunit, so locality makes `1 - y * r` a unit.
Conversely, a ring is local exactly when its canonical Jacobson radical is a
maximal left ideal, with no separate nontriviality or commutativity assumption.

## Main declarations

* `DivisionSemiring.isLocalRing`: locality without commutativity or additive inverses.
* `IsLocalRing.nonunitsAddSubmonoid_eq_bot`: the nonunits form the zero additive
  submonoid in a division semiring.
* `IsLocalRing.maximalIdeal_toAddSubmonoid`: the additive view of Mathlib's
  maximal ideal in a commutative local semiring.
* `Bass.stableRange_one_of_isLocalRing`: least Bass stable range one for local rings.
* `IsLocalRing.mem_ringJacobson_iff`: the Jacobson radical consists of the nonunits
  in a possibly noncommutative local ring.
* `IsLocalRing.le_ringJacobson`: every proper left ideal lies in the radical.
* `IsLocalRing.isMaximal_ringJacobson`: the canonical radical is a maximal left ideal.
* `IsLocalRing.eq_ringJacobson`: every maximal left ideal is the canonical radical.
* `IsLocalRing.isMaximal_iff_eq_ringJacobson`: classification of all maximal left ideals.
* `IsLocalRing.of_ringJacobson_isMaximal`: locality from maximality of the canonical radical.
* `IsLocalRing.iff_ringJacobson_isMaximal`: the canonical radical criterion for locality.

## Implementation notes

The division-semiring results use only the semiring operations and multiplicative
inverses; the stable-range and Jacobson-radical results require additive inverses.
Mathlib's `IsLocalRing.maximalIdeal` is used only under `CommSemiring`, whereas the
additive submonoid of nonunits also applies to noncommutative semirings. Mathlib's
existing field-locality instance and `IsLocalRing.maximalIdeal_eq_bot` remain available.
The additive-view lemma lets field clients compare the same maximal-ideal object
with the submonoid of nonunits, without comparing instance proofs or constructing
another ideal. This commutative semiring API does not require additive inverses.

The radical classification uses `Ideal R`, hence all left ideals, without a
premise that the ideal is two-sided. The ring assumptions come from `Ring.jacobson`;
no commutativity, finiteness or direct-finiteness hypothesis is added. This extends
Mathlib's commutative classification to possibly noncommutative rings. Under
`CommRing`, the existing `IsLocalRing.ringJacobson_eq_maximalIdeal` identifies the
same radical with Mathlib's maximal ideal. Rewriting by that equality gives
exactly the propositions of `IsLocalRing.maximalIdeal.isMaximal`,
`IsLocalRing.eq_maximalIdeal` and `IsLocalRing.isMaximal_iff`. The proper-left-ideal
bound similarly becomes Mathlib's `IsLocalRing.le_maximalIdeal`. No new ideal or
locality class is introduced.

The interface uses Mathlib's `IsLocalRing` and `Ring.jacobson`, rather than a
separate local-ring class or ideal construction. The existing local unit
support `Bass.isUnit_of_mul_eq_one_right` derives invertibility from a right
inverse without a separate direct-finiteness hypothesis.

For the converse criterion, properness of the radical supplies nontriviality.
Maximality supplies a left inverse modulo the radical, and GeneralLinearGroups'
unconditional quasiregularity theorem turns this into a left inverse in the ring.
The radical is already two-sided, so that inverse also lies outside the radical.
Applying the same argument to it gives both inverse orders before locality is
constructed; no direct-finiteness assumption is needed.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*,
  Exercise I.1.12(v) (the local stable-range-one consequence); the direct
  proof here instead uses Mathlib's `IsLocalRing` API.
* C. A. Weibel, *The K-book*, the local-ring discussion preceding Lemma I.2.2
  and the proof of that lemma (the local ideal is the Jacobson radical).
  The maximal-left-ideal criterion here is a canonical recognition reformulation
  of this background, not the statement of Lemma I.2.2.
* Mathlib, `RingTheory.LocalRing.Basic` (local-ring unit criterion, the additive
  submonoid of nonunits, and the field-locality instance in namespace `Field`,
  generalized here to division semirings), `RingTheory.LocalRing.MaximalIdeal.Defs` and
  `RingTheory.LocalRing.MaximalIdeal.Basic` (the existing maximal ideal and its
  identification with the zero ideal over fields),
  `RingTheory.Ideal.Nonunits` (elements of proper left ideals are nonunits),
  `RingTheory.Jacobson.Radical` and `RingTheory.Jacobson.Ideal` (the canonical
  Jacobson radical, its properness and membership criterion), and
  `Algebra.Group.Units.Opposite` (units in the opposite ring).
* GeneralLinearGroups, `QuasiregularIdeal` (unconditional quasiregularity of the
  canonical Jacobson radical and its characterization by units `1 + x`).
-/

@[expose] public section

open scoped BigOperators

namespace DivisionSemiring

universe u

/-- Every division semiring is local in the unit-theoretic sense, generalizing
Mathlib's field-locality instance in `RingTheory.LocalRing.Basic`. -/
instance (priority := 100) isLocalRing (K : Type u) [DivisionSemiring K] : IsLocalRing K := by
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inr (by simpa only [ha, zero_add] using hab)
  · exact Or.inl (isUnit_iff_ne_zero.mpr ha)

end DivisionSemiring

namespace IsLocalRing

universe u

/-- The additive submonoid of nonunits in a division semiring is zero. -/
@[simp]
theorem nonunitsAddSubmonoid_eq_bot (K : Type u) [DivisionSemiring K] :
    nonunitsAddSubmonoid K = ⊥ := by
  apply AddSubmonoid.ext
  intro x
  change x ∈ nonunits K ↔ x ∈ (⊥ : AddSubmonoid K)
  simpa only [AddSubmonoid.mem_bot, isUnit_iff_ne_zero, not_not] using
    (mem_nonunits_iff (α := K) (a := x))

/-- The additive submonoid underlying the maximal ideal of a commutative local
semiring is the additive submonoid of nonunits. -/
@[simp]
theorem maximalIdeal_toAddSubmonoid (R : Type u) [CommSemiring R] [IsLocalRing R] :
    (maximalIdeal R).toAddSubmonoid = nonunitsAddSubmonoid R := by
  apply AddSubmonoid.ext
  intro x
  rw [Submodule.mem_toAddSubmonoid]
  exact mem_maximalIdeal x

end IsLocalRing

namespace Bass

universe u

variable {R : Type u} [Ring R]

/-- In a noncommutative local ring, an element with a right inverse is a unit.

The proof does not assume direct finiteness. It applies locality to the
idempotent `b * a`; if `1 - b * a` were a unit, then its product with `b`
would force `b = 0`, contradicting `a * b = 1`. -/
theorem isUnit_of_mul_eq_one_right [IsLocalRing R]
    {a b : R} (hab : a * b = 1) : IsUnit a := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (b * a) with hba | hba
  · let c : R := (↑(hba.unit⁻¹) : R) * b
    have hca : c * a = 1 := by
      calc
        c * a = (↑(hba.unit⁻¹) : R) * (b * a) := by
          simp only [c, mul_assoc]
        _ = (↑(hba.unit⁻¹) : R) * (hba.unit : R) := by
          exact congrArg (fun x : R ↦ (↑(hba.unit⁻¹) : R) * x)
            hba.unit_spec.symm
        _ = 1 := Units.inv_mul hba.unit
    have hcb : c = b := by
      calc
        c = c * 1 := by rw [mul_one]
        _ = c * (a * b) := by rw [hab]
        _ = (c * a) * b := (mul_assoc c a b).symm
        _ = b := by rw [hca, one_mul]
    exact ⟨⟨a, b, hab, hcb ▸ hca⟩, rfl⟩
  · have hzero : (1 - b * a) * b = 0 := by
      simp only [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
    have hb0 : b = 0 := hba.mul_right_eq_zero.mp hzero
    rw [hb0, mul_zero] at hab
    exact (zero_ne_one hab).elim

/-- In a local ring, one entry of a right-unimodular pair is a unit. -/
theorem isUnit_first_or_isUnit_second [IsLocalRing R]
    (r0 : R) (r : Fin 1 → R) (hr : IsRightUnimodularCons r0 r) :
    IsUnit r0 ∨ IsUnit (r 0) := by
  obtain ⟨s0, s, hs⟩ := hr
  have hsum : IsUnit (r0 * s0 + r 0 * s 0) := by
    have : r0 * s0 + r 0 * s 0 = 1 := by
      simpa only [Fin.sum_univ_one] using hs
    rw [this]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h0 | h1
  · obtain ⟨u, hu⟩ := h0
    apply Or.inl
    apply isUnit_of_mul_eq_one_right (b := s0 * (↑(u⁻¹) : R))
    calc
      r0 * (s0 * (↑(u⁻¹) : R)) =
          (r0 * s0) * (↑(u⁻¹) : R) := by rw [mul_assoc]
      _ = (u : R) * (↑(u⁻¹) : R) := by rw [← hu]
      _ = 1 := Units.val_inv u
  · obtain ⟨u, hu⟩ := h1
    apply Or.inr
    apply isUnit_of_mul_eq_one_right (b := s 0 * (↑(u⁻¹) : R))
    calc
      r 0 * (s 0 * (↑(u⁻¹) : R)) =
          (r 0 * s 0) * (↑(u⁻¹) : R) := by rw [mul_assoc]
      _ = (u : R) * (↑(u⁻¹) : R) := by rw [← hu]
      _ = 1 := Units.val_inv u

/-- Every local ring satisfies Bass's condition `(S_1)`; compare Weibel,
*The K-book*, Exercise I.1.12(v). -/
theorem stableRangeCondition_one_of_isLocalRing [IsLocalRing R] :
    StableRangeCondition R 1 := by
  intro r0 r hr
  rcases isUnit_first_or_isUnit_second r0 r hr with h0 | h1
  · let a : Rˣ := h0.unit
    refine ⟨fun _ ↦ (↑(a⁻¹) : R) * (r 0 - 1), ?_⟩
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [mul_one]
    have hInv : r0 * (↑(a⁻¹) : R) = 1 := by
      rw [← h0.unit_spec]
      exact Units.val_inv a
    rw [← mul_assoc, hInv, one_mul, sub_sub_cancel]
  · let a : Rˣ := h1.unit
    refine ⟨fun _ ↦ 0, ?_⟩
    refine ⟨fun _ ↦ (↑(a⁻¹) : R), ?_⟩
    rw [Fin.sum_univ_one]
    simp only [mul_zero, sub_zero]
    rw [← h1.unit_spec]
    exact Units.val_inv a

/-- In a nontrivial ring, Bass's condition `(S_0)` is impossible. -/
theorem not_stableRangeCondition_zero [Nontrivial R] :
    ¬ StableRangeCondition R 0 := by
  intro h
  let empty : Fin 0 → R := fun i ↦ Fin.elim0 i
  have hCons : IsRightUnimodularCons (1 : R) empty := by
    refine ⟨1, empty, ?_⟩
    simp [empty]
  obtain ⟨_, w, hw⟩ := h 1 empty hCons
  have h01 : (0 : R) = 1 := by
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hw
  exact zero_ne_one h01

/-- Every local ring has least Bass stable range one; compare Weibel,
*The K-book*, Exercise I.1.12(v), with its source-local convention. -/
theorem stableRange_one_of_isLocalRing [IsLocalRing R] :
    IsStableRange R 1 := by
  refine ⟨stableRangeCondition_one_of_isLocalRing, ?_⟩
  intro n hn
  cases n with
  | zero => exact (not_stableRangeCondition_zero hn).elim
  | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

end Bass

namespace IsLocalRing

universe u

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- The Jacobson radical of a possibly noncommutative local ring consists exactly
of its nonunits; compare Weibel, *The K-book*, the local-ring discussion preceding
Lemma I.2.2 and the proof of that lemma.

Here locality is Mathlib's `IsLocalRing`, which includes nontriviality. Neither
commutativity nor a separate direct-finiteness hypothesis is required. -/
theorem mem_ringJacobson_iff (r : R) :
    r ∈ Ring.jacobson R ↔ ¬ IsUnit r := by
  constructor
  · intro hr
    exact coe_subset_nonunits (Ring.jacobson_lt_top R).ne hr
  · intro hr
    rw [← Ideal.jacobson_bot]
    apply Ideal.mem_jacobson_iff.mpr
    intro y
    -- A unit left multiple would give r a left inverse; use the opposite ring.
    have hneg : ¬ IsUnit ((-y) * r) := by
      intro h
      obtain ⟨u, hu⟩ := h
      have hleft : (↑(u⁻¹) : R) * (-y) * r = 1 := by
        rw [mul_assoc, ← hu]
        exact Units.inv_mul u
      have hright : MulOpposite.op r * MulOpposite.op ((↑(u⁻¹) : R) * (-y)) = 1 := by
        rw [← MulOpposite.op_mul, hleft, MulOpposite.op_one]
      exact hr (Bass.isUnit_of_mul_eq_one_right hright).unop
    -- Locality makes 1 + y * r a unit, supplying the Jacobson membership witness.
    have hsum : IsUnit (y * r + 1) := by
      simpa only [neg_mul, sub_neg_eq_add, add_comm] using
        isUnit_one_sub_self_of_mem_nonunits ((-y) * r) hneg
    obtain ⟨u, hu⟩ := hsum
    refine ⟨(↑(u⁻¹) : R), ?_⟩
    rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one, ← hu]
    exact Units.inv_mul u

/-- Every proper left ideal of a possibly noncommutative local ring is contained
in its Jacobson radical; compare Weibel, *The K-book*, the local-ring discussion
preceding Lemma I.2.2 and the proof of that lemma.

The proof uses Mathlib's criterion that elements of a proper left ideal are
nonunits. Locality includes nontriviality; no two-sidedness premise is needed. -/
theorem le_ringJacobson {I : Ideal R} (hI : I ≠ ⊤) :
    I ≤ Ring.jacobson R :=
  fun r hr ↦ (mem_ringJacobson_iff r).mpr (coe_subset_nonunits hI hr)

/-- The Jacobson radical of a possibly noncommutative local ring is a maximal
left ideal; compare Weibel, *The K-book*, the local-ring discussion preceding
Lemma I.2.2. Locality includes nontriviality. -/
theorem isMaximal_ringJacobson (R : Type u) [Ring R] [IsLocalRing R] :
    (Ring.jacobson R).IsMaximal := by
  apply Ideal.isMaximal_def.mpr
  refine isCoatom_iff_ge_of_le.mpr ⟨(Ring.jacobson_lt_top R).ne, ?_⟩
  intro I hI _
  exact le_ringJacobson hI

/-- Every maximal left ideal of a possibly noncommutative local ring is its
Jacobson radical; compare Weibel, *The K-book*, the local-ring discussion preceding
Lemma I.2.2. The ideal need not be assumed two-sided. -/
theorem eq_ringJacobson {I : Ideal R} (hI : I.IsMaximal) :
    I = Ring.jacobson R := by
  exact hI.eq_of_le (Ring.jacobson_lt_top R).ne (le_ringJacobson hI.ne_top)

/-- A left ideal of a possibly noncommutative local ring is maximal exactly when
it is the Jacobson radical; compare Weibel, *The K-book*, the local-ring discussion
preceding Lemma I.2.2. The quantifier ranges over all left ideals. -/
theorem isMaximal_iff_eq_ringJacobson {I : Ideal R} :
    I.IsMaximal ↔ I = Ring.jacobson R := by
  constructor
  · exact eq_ringJacobson
  · rintro rfl
    exact isMaximal_ringJacobson R

end IsLocalRing

namespace IsLocalRing

universe u

/-- Maximality of the canonical radical gives a left inverse to every element
outside it, using the radical's unconditional quasiregularity. -/
private theorem exists_left_inv_of_notMem_ringJacobson {R : Type u} [Ring R]
    (hJ : (Ring.jacobson R).IsMaximal) {x : R} (hx : x ∉ Ring.jacobson R) :
    ∃ a : R, a * x = 1 := by
  obtain ⟨y, i, hi, hyi⟩ := hJ.exists_inv hx
  have hyx : y * x = 1 - i := eq_sub_iff_add_eq.mpr hyi
  have hunit : IsUnit (y * x) := by
    rw [hyx, sub_eq_add_neg]
    exact (TwoSidedIdeal.isQuasiregular_iff_forall_isUnit_one_add _).mp
      TwoSidedIdeal.ringJacobson_isQuasiregular (-i)
      (Ideal.mem_toTwoSided.mpr ((Ring.jacobson R).neg_mem hi))
  obtain ⟨z, hz⟩ := hunit.exists_left_inv
  exact ⟨z * y, by rw [mul_assoc]; exact hz⟩

/-- A ring whose canonical Jacobson radical is a maximal left ideal is local in
Mathlib's unit-theoretic sense; compare Weibel, *The K-book*, the local-ring
discussion preceding Lemma I.2.2.

Maximality is among all left ideals and includes properness. No separate
nontriviality or commutativity assumption is required. -/
theorem of_ringJacobson_isMaximal {R : Type u} [Ring R]
    (hJ : (Ring.jacobson R).IsMaximal) : IsLocalRing R := by
  let : Nontrivial R :=
    nontrivial_of_ne (0 : R) 1 (Ideal.zero_ne_one_of_proper hJ.ne_top)
  have h1 : (1 : R) ∉ Ring.jacobson R :=
    (Ring.jacobson R).ne_top_iff_one.mp hJ.ne_top
  have hunit : ∀ x : R, x ∉ Ring.jacobson R → IsUnit x := by
    intro x hx
    obtain ⟨a, hax⟩ := exists_left_inv_of_notMem_ringJacobson hJ hx
    have ha : a ∉ Ring.jacobson R := by
      intro ha
      exact h1 (hax ▸ (Ring.jacobson R).mul_mem_right x ha)
    obtain ⟨b, hba⟩ := exists_left_inv_of_notMem_ringJacobson hJ ha
    have hbx : b = x := left_inv_eq_right_inv hba hax
    have hxa : x * a = 1 := by
      rw [← hbx]
      exact hba
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨a, hxa⟩, ⟨a, hax⟩⟩
  apply of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases hx : x ∈ Ring.jacobson R
  · right
    apply hunit
    intro hsub
    exact h1 (by simpa only [sub_add_cancel] using
      (Ring.jacobson R).add_mem hsub hx)
  · exact Or.inl (hunit x hx)

/-- A ring is local exactly when its canonical Jacobson radical is a maximal
left ideal; compare Weibel, *The K-book*, the local-ring discussion preceding
Lemma I.2.2. The criterion uses Mathlib's `IsLocalRing` and ranges over possibly
noncommutative rings. -/
theorem iff_ringJacobson_isMaximal (R : Type u) [Ring R] :
    IsLocalRing R ↔ (Ring.jacobson R).IsMaximal := by
  constructor
  · intro h
    let := h
    exact isMaximal_ringJacobson R
  · exact of_ringJacobson_isMaximal

end IsLocalRing
