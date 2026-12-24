/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Positivity
public import Mathlib.GroupTheory.Index

/-! # Signatures and positive units -/

public section

open NumberField

namespace Formalization

section Basic

variable {K : Type*} [Field K]

theorem Pos.one : Pos (1 : 𝓞 K) := fun σ => by simp

theorem Pos.two : Pos (2 : 𝓞 K) := by
  intro σ
  have h2 : ((2 : 𝓞 K) : K) = 2 := by norm_cast
  rw [h2, map_ofNat]
  norm_num

theorem pos_sq_of_ne_zero {x : 𝓞 K} (hx : ∀ σ : K →+* ℝ, σ (x : K) ≠ 0) : Pos (x ^ 2) :=
  fun σ => by
    have := pow_pos (abs_pos.mpr (hx σ)) 2
    rw [sq_abs] at this
    simpa using this

theorem Pos.inv_unit {u : (𝓞 K)ˣ} (hu : Pos (u : 𝓞 K)) : Pos ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
  intro σ
  have h : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K)⁻¹ := by
    have := congrArg (fun z : 𝓞 K => (z : K)) (Units.inv_mul u)
    simp only [map_mul, map_one] at this
    have hne : ((u : 𝓞 K) : K) ≠ 0 := by
      intro h0
      have := hu σ
      simp [h0] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [h, map_inv₀]
  exact inv_pos.mpr (hu σ)

theorem Indecomp.pos {x : 𝓞 K} (hx : Indecomp x) : Pos x := hx.1

/-- Multiplication by a totally positive unit preserves indecomposability. -/
theorem Indecomp.unit_mul {x : 𝓞 K} (hx : Indecomp x) {u : (𝓞 K)ˣ} (hu : Pos (u : 𝓞 K)) :
    Indecomp ((u : 𝓞 K) * x) := by
  refine ⟨hu.mul hx.1, fun b c hb hc h => ?_⟩
  apply hx.2 (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b) (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * c)
    (hu.inv_unit.mul hb) (hu.inv_unit.mul hc)
  calc x = ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((u : 𝓞 K) * x) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h, mul_add]

end Basic

section Signature

variable (K : Type*) [Field K]

/-- The sign `±1` of a real number (with `0 ↦ -1`, irrelevant for nonzero arguments). -/
@[expose] noncomputable def signOf (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

variable {K}

theorem signOf_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signOf (a * b) = signOf a * signOf b := by
  unfold signOf
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb'
  · have : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    simp [this, not_lt.mpr ha'.le, not_lt.mpr hb'.le]
  · have : ¬ 0 < a * b := not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le
    simp [this, not_lt.mpr ha'.le, hb']
  · have : ¬ 0 < a * b := not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le
    simp [this, not_lt.mpr hb'.le, ha']
  · simp [mul_pos ha' hb', ha', hb']

theorem pos_mul_of_signOf_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : signOf a = signOf b) :
    0 < a * b := by
  unfold signOf at h
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb'
  · exact mul_pos_of_neg_of_neg ha' hb'
  · simp [not_lt.mpr ha'.le, hb'] at h
  · simp [not_lt.mpr hb'.le, ha'] at h
  · exact mul_pos ha' hb'

theorem embedding_unit_ne_zero (u : (𝓞 K)ˣ) (σ : K →+* ℝ) : σ ((u : 𝓞 K) : K) ≠ 0 := by
  intro h
  have h0 : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    exact_mod_cast Units.mul_inv u
  have h1 := congrArg σ h0
  rw [map_mul, h, zero_mul, map_one] at h1
  exact zero_ne_one h1

variable (K) in
/-- The signature homomorphism `U → {±1}^d` on the unit group. -/
@[expose] noncomputable def unitSignature : (𝓞 K)ˣ →* ((K →+* ℝ) → ℤˣ) where
  toFun u σ := signOf (σ ((u : 𝓞 K) : K))
  map_one' := by
    ext σ
    simp [signOf]
  map_mul' u v := by
    funext σ
    have := signOf_mul (embedding_unit_ne_zero u σ) (embedding_unit_ne_zero v σ)
    simpa using this

variable (K) in
/-- The group `U⁺` of totally positive units. -/
@[expose] def posUnits : Subgroup (𝓞 K)ˣ where
  carrier := {u | Pos (u : 𝓞 K)}
  mul_mem' := fun {_ _} ha hb => by simpa using Pos.mul ha hb
  one_mem' := by simpa using (Pos.one : Pos (1 : 𝓞 K))
  inv_mem' := fun {_} ha => Pos.inv_unit ha

variable (K) in
/-- The group `U²` of squares of units. -/
@[expose] def unitSquares : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range

theorem mem_posUnits {u : (𝓞 K)ˣ} : u ∈ posUnits K ↔ Pos (u : 𝓞 K) := Iff.rfl

/-- Signature of a nonzero field element, before restriction to the integral units [KKOY, §2]. -/
@[expose] noncomputable def fieldSignature (x : Kˣ) : (K →+* ℝ) → ℤˣ :=
  fun σ => signOf (σ (x : K))

theorem unitSignature_eq_fieldSignature (u : (𝓞 K)ˣ) :
    unitSignature K u = fieldSignature (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) := (rfl)

/-- The kernel of the signature homomorphism is the positive unit group. -/
theorem ker_unitSignature : (unitSignature K).ker = posUnits K := by
  ext u
  change unitSignature K u = 1 ↔ Pos (u : 𝓞 K)
  constructor
  · intro h σ
    have he := congrFun h σ
    by_contra hneg
    simp [unitSignature, signOf, hneg] at he
  · intro hu
    funext σ
    simp [unitSignature, signOf, hu σ]

theorem mem_unitSquares {u : (𝓞 K)ˣ} : u ∈ unitSquares K ↔ ∃ v : (𝓞 K)ˣ, v ^ 2 = u := Iff.rfl

theorem unitSquares_le_posUnits : unitSquares K ≤ posUnits K := by
  rintro _ ⟨v, rfl⟩
  exact pos_sq_of_ne_zero (fun σ => embedding_unit_ne_zero v σ)

theorem posUnitsSquare_iff : PosUnitsSquare K ↔ posUnits K ≤ unitSquares K := by
  constructor
  · intro h u hu
    obtain ⟨r, hr⟩ := h u hu
    exact ⟨r, by rw [hr]; simp [sq]⟩
  · intro h u hu
    obtain ⟨v, hv⟩ := h hu
    exact ⟨v, by rw [← hv]; simp [sq]⟩

end Signature

end Formalization
