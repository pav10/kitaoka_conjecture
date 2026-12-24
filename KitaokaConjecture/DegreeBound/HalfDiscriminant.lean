/-
Assembled by AxiomProver.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The integral half-discriminant of a ternary form

The arithmetic step of [KKOY, Lemma 9.1]: integrality of a ternary form on a product of
fractional ideals implies integrality of four times its volume ideal.
-/

public section

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace Formalization

namespace QuadLattice

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The half-discriminant identity: if `2G` has diagonal `2a, 2b, 2c` and off-diagonal entries
`u, v, w`, then `4 det G = 4abc + uvw - au² - bv² - cw²` (proof of [KKOY, Lemma 9.1]). -/
theorem four_mul_det_eq {R : Type*} [CommRing R] (a b c u v w : R) (G : Matrix (Fin 3) (Fin 3) R)
    (hG : (2 : R) • G = !![2 * a, w, v; w, 2 * b, u; v, u, 2 * c]) :
    4 * G.det = 4 * a * b * c + u * v * w - a * u ^ 2 - b * v ^ 2 - c * w ^ 2 := by
  have e : ∀ i j, (2 : R) * G i j = !![2 * a, w, v; w, 2 * b, u; v, u, 2 * c] i j := fun i j => by
    simpa using congrFun (congrFun hG i) j
  have h00 := e 0 0; have h01 := e 0 1; have h02 := e 0 2
  have h10 := e 1 0; have h11 := e 1 1; have h12 := e 1 2
  have h20 := e 2 0; have h21 := e 2 1; have h22 := e 2 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [Matrix.det_fin_three]
  linear_combination (2 * G 1 1 * G 2 2 - G 1 2 * u) * h00 + (2 * a * G 2 2 - G 0 2 * v) * h11 +
    (2 * a * b - G 0 1 * w) * h22 - (2 * G 2 1 * G 0 0 + a * u - u * G 0 0 - w * G 2 0) * h12 -
    (u * G 0 0 - v * w + G 2 0 * w) * h21 -
    (2 * G 1 0 * G 2 2 + c * w - w * G 2 2 - 2 * G 1 2 * G 2 0) * h01 - (w * G 2 2) * h10 -
    (2 * G 2 0 * G 1 1 + b * v - v * G 1 1 - 2 * G 1 0 * G 2 1) * h02 -
    (v * G 1 1 - G 2 1 * w) * h20 + (v * G 2 1) * h10

omit [NumberField K] in
/-- The local step of [KKOY, Lemma 9.1]: if a ternary form `∑ c_j c_k B_{jk}` with symmetric
coefficients takes integral values on `𝔞₁ × 𝔞₂ × 𝔞₃`, then for `α_j ∈ 𝔞_j` the Gram matrix
`(α_j α_k B_{jk})` of the vectors `α_j x_j` has `4 det = 4 (α₁α₂α₃)² det B` integral, by the
half-discriminant identity `four_mul_det_eq`. -/
theorem exists_algebraMap_eq_four_mul_sq_mul_det (B : Matrix (Fin 3) (Fin 3) K)
    (hB : ∀ j k, B j k = B k j) (𝔞 : Fin 3 → FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (hq : ∀ c : Fin 3 → K, (∀ j, c j ∈ 𝔞 j) →
      ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = ∑ j, ∑ k, c j * c k * B j k)
    (α : Fin 3 → K) (hα : ∀ j, α j ∈ 𝔞 j) :
    ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = 4 * (α 0 * α 1 * α 2) ^ 2 * B.det := by
  have hmem : ∀ (e₀ e₁ e₂ : Bool), ∀ j, (![if e₀ then α 0 else 0, if e₁ then α 1 else 0,
      if e₂ then α 2 else 0] : Fin 3 → K) j ∈ 𝔞 j := by
    intro e₀ e₁ e₂ j
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> split_ifs <;> first | exact hα _ | exact FractionalIdeal.zero_mem _
  obtain ⟨za, ha⟩ := hq _ (hmem true false false)
  obtain ⟨zb, hb⟩ := hq _ (hmem false true false)
  obtain ⟨zc, hc⟩ := hq _ (hmem false false true)
  obtain ⟨zu, hu⟩ := hq _ (hmem false true true)
  obtain ⟨zv, hv⟩ := hq _ (hmem true false true)
  obtain ⟨zw, hw⟩ := hq _ (hmem true true false)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add] at ha hb hc hu hv hw
  have h4 := four_mul_det_eq (α 0 ^ 2 * B 0 0) (α 1 ^ 2 * B 1 1) (α 2 ^ 2 * B 2 2)
    (2 * α 1 * α 2 * B 1 2) (2 * α 0 * α 2 * B 0 2) (2 * α 0 * α 1 * B 0 1)
    (Matrix.of fun j k => α j * α k * B j k) (by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [hB 1 0, hB 2 0, hB 2 1, sq] <;> ring)
  have hdet : (Matrix.of fun j k => α j * α k * B j k).det = (α 0 * α 1 * α 2) ^ 2 * B.det := by
    have : (Matrix.of fun j k => α j * α k * B j k) =
        Matrix.diagonal α * B * Matrix.diagonal α := by
      ext j k
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    ring
  refine ⟨4 * za * zb * zc + (zu - zb - zc) * (zv - za - zc) * (zw - za - zb) -
    za * (zu - zb - zc) ^ 2 - zb * (zv - za - zc) ^ 2 - zc * (zw - za - zb) ^ 2, ?_⟩
  rw [show (4 : K) * (α 0 * α 1 * α 2) ^ 2 * B.det =
    4 * (Matrix.of fun j k => α j * α k * B j k).det by rw [hdet]; ring, h4]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ha, hb, hc, hu, hv, hw]
  rw [hB 1 0, hB 2 0, hB 2 1]
  ring

/-- The integrality of `4 𝔳L` in [KKOY, Lemma 9.1]: if a ternary form `∑ c_j c_k B_{jk}` with
symmetric coefficients takes integral values on `𝔞₁ × 𝔞₂ × 𝔞₃`, then the fractional ideal
`4 det(B) (𝔞₁𝔞₂𝔞₃)²` is integral. Instead of localizing at each prime as in the manuscript, we
note that for `α_j, β_j ∈ 𝔞_j` the square of `t = 4 det(B) ∏ α_j β_j` is the product of the two
integers `4 (∏ α_j)² det B` and `4 (∏ β_j)² det B`, so that `t` is integral. -/
theorem spanSingleton_four_mul_det_mul_le_one (B : Matrix (Fin 3) (Fin 3) K)
    (hB : ∀ j k, B j k = B k j) (𝔞 : Fin 3 → FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (hq : ∀ c : Fin 3 → K, (∀ j, c j ∈ 𝔞 j) →
      ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = ∑ j, ∑ k, c j * c k * B j k) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (4 * B.det) *
      (𝔞 0 * 𝔞 1 * 𝔞 2) ^ 2 ≤ 1 := by
  have key : ∀ α β : Fin 3 → K, (∀ j, α j ∈ 𝔞 j) → (∀ j, β j ∈ 𝔞 j) →
      ∃ z : 𝓞 K, algebraMap (𝓞 K) K z =
        4 * B.det * ((α 0 * α 1 * α 2) * (β 0 * β 1 * β 2)) := by
    intro α β hα hβ
    obtain ⟨zα, hzα⟩ := exists_algebraMap_eq_four_mul_sq_mul_det B hB 𝔞 hq α hα
    obtain ⟨zβ, hzβ⟩ := exists_algebraMap_eq_four_mul_sq_mul_det B hB 𝔞 hq β hβ
    have hint : IsIntegral (𝓞 K) (4 * B.det * ((α 0 * α 1 * α 2) * (β 0 * β 1 * β 2))) := by
      refine IsIntegral.of_pow two_pos ?_
      rw [show (4 * B.det * ((α 0 * α 1 * α 2) * (β 0 * β 1 * β 2))) ^ 2 =
        algebraMap (𝓞 K) K (zα * zβ) by rw [map_mul, hzα, hzβ]; ring]
      exact isIntegral_algebraMap
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, pow_two, FractionalIdeal.coe_mul,
    FractionalIdeal.coe_mul, FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_one, ← Submodule.span_eq (𝔞 0 : Submodule (𝓞 K) K),
    ← Submodule.span_eq (𝔞 1 : Submodule (𝓞 K) K), ← Submodule.span_eq (𝔞 2 : Submodule (𝓞 K) K)]
  simp only [Submodule.span_mul_span]
  rw [Submodule.span_le]
  intro z hz
  simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe] at hz
  obtain ⟨_, rfl, _, ⟨_, ⟨_, ⟨a₀, ha₀, a₁, ha₁, rfl⟩, a₂, ha₂, rfl⟩, _,
    ⟨_, ⟨b₀, hb₀, b₁, hb₁, rfl⟩, b₂, hb₂, rfl⟩, rfl⟩, rfl⟩ := hz
  obtain ⟨t, ht⟩ := key ![a₀, a₁, a₂] ![b₀, b₁, b₂] (fun j => by fin_cases j <;> simpa)
    (fun j => by fin_cases j <;> simpa)
  exact Submodule.mem_one.mpr ⟨t, by rw [ht]; simp⟩

end QuadLattice

end Formalization
