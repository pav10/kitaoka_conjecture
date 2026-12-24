/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TraceNorm
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.IndexNSmul

/-! # Unit signatures from Dirichlet’s unit theorem -/

public section

open NumberField
open NumberField.Units (torsion)
namespace Formalization

universe u
variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

private theorem realTorsion_cases (x : torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · have hcoe : orderOf (x.1 : K) = orderOf (x.1 : 𝓞 K) :=
      orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom RingOfIntegers.coe_injective (x.1 : 𝓞 K)
    rw [← orderOf_units, ← hcoe] at hc
    have h := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc
      (IsPrimitiveRoot.orderOf (x.1 : K))
    rw [← IsTotallyReal.finrank] at h
    exact ((Module.finrank_pos (R := ℚ) (M := K)).ne' h).elim
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.inl (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

private theorem realTorsion_card : Nat.card (torsion K) = 2 := by
  classical
  let := Fintype.ofFinite (torsion K)
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact realTorsion_cases x

private theorem squares_torsion_relIndex : (unitSquares K).relIndex (torsion K) = 2 := by
  have h : (unitSquares K).subgroupOf (torsion K) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rcases realTorsion_cases x with h | h
    · exact Subtype.ext h
    · have hp := (mem_posUnits.mp (unitSquares_le_posUnits (show x.val ∈ unitSquares K from hx)))
      obtain ⟨σ⟩ := nonempty_realEmbedding (K := K)
      have := hp σ
      simp [h] at this
      linarith
  rw [Subgroup.relIndex, h, Subgroup.index_bot, realTorsion_card]

/-- Dirichlet's unit theorem computes the index of squares in the full unit group. -/
theorem unitSquares_index : (unitSquares K).index = 2 ^ Module.finrank ℚ K := by
  let T := torsion K
  let q := QuotientGroup.mk' T
  have hmap : (unitSquares K).map q = (powMonoidHom (α := (𝓞 K)ˣ ⧸ T) 2).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨q v, (map_pow q v 2).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective T v
      exact ⟨z ^ 2, ⟨z, rfl⟩, map_pow q z 2⟩
  have hidx : ((unitSquares K) ⊔ T).index = 2 ^ NumberField.Units.rank K := by
    have hm := (unitSquares K).index_map q
    rw [show q.ker = T from QuotientGroup.ker_mk' T,
      q.range_eq_top_of_surjective (QuotientGroup.mk'_surjective T), Subgroup.index_top,
      mul_one, hmap] at hm
    rw [← hm, ← NumberField.Units.finrank_modTorsion K]
    exact AddSubgroup.index_range_nsmul (Additive ((𝓞 K)ˣ ⧸ T)) 2
  have hr : NumberField.Units.rank K + 1 = Module.finrank ℚ K := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  rw [← Subgroup.relIndex_mul_index (show unitSquares K ≤ unitSquares K ⊔ T from le_sup_left),
    Subgroup.relIndex_sup_left, squares_torsion_relIndex, hidx, ← hr, pow_succ, mul_comm]

theorem unitSignatureIndex_proved : UnitSignatureIndex.{u} := by
  classical
  intro K _ _ _
  let f := unitSignature K
  have hc : Nat.card ((K →+* ℝ) → ℤˣ) = 2 ^ Module.finrank ℚ K := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := K →+* ℝ), card_realEmbeddings]
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  have h := Subgroup.relIndex_mul_index (unitSquares_le_posUnits (K := K))
  rw [← ker_unitSignature, Subgroup.index_ker, unitSquares_index] at h
  rw [ker_unitSignature] at h
  change f.range.index = _
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  calc
    f.range.index * Nat.card f.range = _ := f.range.index_mul_card
    _ = _ := hc
    _ = _ := h.symm

end Formalization
