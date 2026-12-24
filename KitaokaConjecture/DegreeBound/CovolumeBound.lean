/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.QuadraticMetrized
public import KitaokaConjecture.DegreeBound.HalfDiscriminant
public import KitaokaConjecture.External
import KitaokaConjecture.Analytic.PseudobasisCovolume
import KitaokaConjecture.Analytic.Pseudobasis
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# The normalized covolume of a ternary lattice

[KKOY, Lemma 9.1]: every ternary quadratic lattice `L` (positive definite, not necessarily
classical or free) satisfies `ν(L) ≥ 1/2`. The point is that `4 𝔳L` is integral, by the
integrality of the half-discriminant `4abc + uvw - au² - bv² - cw²` of ternary forms.
-/

public section

noncomputable section

open NumberField TensorProduct

namespace Formalization

namespace QuadLattice

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L] [Module.Finite (𝓞 K) L]
  [Module.IsTorsionFree (𝓞 K) L]

/-- [KKOY, Lemma 9.1] for a given pseudobasis `L = 𝔞₁x₁ ⊕ 𝔞₂x₂ ⊕ 𝔞₃x₃` (indexed by `Fin r`
with `r = 3`). -/
private theorem one_half_le_normalizedCovolume_of_pseudobasis (Q : QuadraticForm (𝓞 K) L)
    (hQ : PosDef Q) {r : ℕ} (hr : r = 3) (hrW : Module.finrank K (K ⊗[𝓞 K] L) = r)
    (x : Module.Basis (Fin r) K (K ⊗[𝓞 K] L))
    (𝔞 : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (h𝔞 : ∀ j, 𝔞 j ≠ 0)
    (hΛ : ∀ v, v ∈ (toMetrized Q hQ).lattice ↔
      ∃ c : Fin r → K, (∀ j, c j ∈ 𝔞 j) ∧ v = ∑ j, c j • x j) :
    1 / 2 ≤ (toMetrized Q hQ).normalizedCovolume := by
  subst hr
  set Λ := toMetrized Q hQ
  set d := Module.finrank ℚ K with hd
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun j k => extendedBilin Q (x j) (x k)
  have hBsymm : ∀ j k, B j k = B k j := fun j k => (extendedBilin_isSymm Q).eq (x j) (x k)
  have hform : ∀ v, extendedForm Q v = extendedBilin Q v v := fun v => by
    rw [extendedBilin_eq_half_polar, QuadraticMap.polar_self]
    ring
  have hq : ∀ c : Fin 3 → K, (∀ j, c j ∈ 𝔞 j) →
      ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = ∑ j, ∑ k, c j * c k * B j k := by
    intro c hc
    have hmem : ∑ j, c j • x j ∈ Λ.lattice := (hΛ _).mpr ⟨c, hc, rfl⟩
    rw [lattice_toMetrized] at hmem
    obtain ⟨l, hl⟩ := hmem
    refine ⟨Q l, ?_⟩
    rw [← extendedForm_one_tmul, ← TensorProduct.mk_apply, hl, hform]
    simp only [B, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  -- The Gram matrix of `x` at the place `w` is `σ_w(B)`.
  have hgram : ∀ w, Λ.gramAt x w = (realEmbedding K w).mapMatrix B := by
    intro w
    ext j k
    rw [MetrizedLattice.gramAt_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 := norm_add_sq_real (Λ.toSpace w (x j)) (Λ.toSpace w (x k))
    rw [← map_add, norm_toSpace_sq, norm_toSpace_sq, norm_toSpace_sq] at h1
    have h2 : extendedForm Q (x j + x k) =
        extendedForm Q (x j) + extendedForm Q (x k) + 2 * B j k := by
      simp only [hform, map_add, LinearMap.add_apply, B, Matrix.of_apply]
      rw [(extendedBilin_isSymm Q).eq (x k) (x j)]
      ring
    rw [h2, map_add, map_add, map_mul, map_ofNat] at h1
    linarith
  have hdetw : ∀ w, (Λ.gramAt x w).det = realEmbedding K w B.det := fun w => by
    rw [hgram, ← RingHom.map_det]
  have hprod : ∏ w, Real.sqrt (Λ.gramAt x w).det =
      Real.sqrt ((|Algebra.norm ℚ B.det| : ℚ) : ℝ) := by
    rw [← Real.sqrt_prod _ fun w _ => Λ.det_gramAt_nonneg x w, ← InfinitePlace.prod_eq_abs_norm]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.mult_isReal ⟨w, IsTotallyReal.isReal w⟩, pow_one, ← abs_realEmbedding,
      ← hdetw, abs_of_nonneg (Λ.det_gramAt_nonneg x w)]
  have hcov := Λ.covolume_eq_of_pseudobasis x 𝔞 h𝔞 hΛ
  rw [hprod] at hcov
  have hdet0 : B.det ≠ 0 := by
    intro h0
    have hpos : 0 < Λ.covolume := ZLattice.covolume_pos Λ.image MeasureTheory.volume
    rw [hcov, h0] at hpos
    simp at hpos
  -- The integrality of `4 𝔳L`.
  have hle := spanSingleton_four_mul_det_mul_le_one B hBsymm 𝔞 hq
  set 𝔳 := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (4 * B.det) *
    (𝔞 0 * 𝔞 1 * 𝔞 2) ^ 2 with h𝔳
  have hne : 𝔳 ≠ 0 := mul_ne_zero
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (by norm_num) hdet0))
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (h𝔞 0) (h𝔞 1)) (h𝔞 2)))
  have hN : 1 ≤ FractionalIdeal.absNorm 𝔳 := by
    obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
    have hIne : I ≠ ⊥ := by
      rintro rfl
      exact hne (by rw [← hI, FractionalIdeal.coeIdeal_bot])
    rw [← hI, FractionalIdeal.absNorm_eq' 1 I (by
      simp [Submonoid.smul_def, FractionalIdeal.coe_coeIdeal, IsLocalization.coeSubmodule])]
    simp only [OneMemClass.coe_one, map_one, abs_one, Int.cast_one, div_one, Nat.one_le_cast]
    exact Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hIne)
  have hN' : FractionalIdeal.absNorm 𝔳 =
      4 ^ d * |Algebra.norm ℚ B.det| * (∏ j, FractionalIdeal.absNorm (𝔞 j)) ^ 2 := by
    rw [h𝔳, map_mul, FractionalIdeal.absNorm_span_singleton, map_pow, map_mul, map_mul,
      Fin.prod_univ_three, map_mul, show (4 : K) = algebraMap ℚ K 4 by simp,
      Algebra.norm_algebraMap, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 4), ← hd]
  -- `ν(L)^{2d} = N(𝔳L) = 4^{-d} N(4𝔳L) ≥ 4^{-d}`.
  set Nj : ℝ := ∏ j, (FractionalIdeal.absNorm (𝔞 j) : ℝ) with hNj
  set n : ℝ := ((|Algebra.norm ℚ B.det| : ℚ) : ℝ) with hn
  set A := Nj * Real.sqrt n with hA
  have hNj0 : 0 ≤ Nj :=
    Finset.prod_nonneg fun j _ => by exact_mod_cast FractionalIdeal.absNorm_nonneg _
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact_mod_cast abs_nonneg _
  have hA0 : 0 ≤ A := mul_nonneg hNj0 (Real.sqrt_nonneg _)
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact Module.finrank_pos.ne'
  have hD0 : 0 < rootDiscriminant K :=
    Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K)) _
  have hA2 : 1 ≤ (4 : ℝ) ^ d * A ^ 2 := by
    have h := hN
    rw [hN'] at h
    have h' : ((1 : ℚ) : ℝ) ≤ ((4 ^ d * |Algebra.norm ℚ B.det| *
        (∏ j, FractionalIdeal.absNorm (𝔞 j)) ^ 2 : ℚ) : ℝ) := by exact_mod_cast h
    rw [Rat.cast_one, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_prod,
      Rat.cast_ofNat] at h'
    rw [hA, mul_pow, Real.sq_sqrt hn0]
    linarith
  have hAge : (1 / 2 : ℝ) ^ d ≤ A := by
    have h4 : (0 : ℝ) < 4 ^ d := by positivity
    have e : ((1 / 2 : ℝ) ^ d) ^ 2 * 4 ^ d = 1 := by
      rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
      norm_num
    have : ((1 / 2 : ℝ) ^ d) ^ 2 ≤ A ^ 2 :=
      le_of_mul_le_mul_right (by linarith) h4
    exact (pow_le_pow_iff_left₀ (by positivity) hA0 two_ne_zero).mp this
  have hcov' : Λ.covolume = A * rootDiscriminant K ^ ((3 : ℝ) * d / 2) := by
    rw [hcov, hA, hd]
    push_cast
    ring
  have hν : Λ.normalizedCovolume = A ^ ((d : ℝ)⁻¹) := by
    rw [MetrizedLattice.normalizedCovolume, hcov', hrW, ← hd,
      Real.mul_rpow hA0 (Real.rpow_nonneg hD0.le _), ← Real.rpow_mul hD0.le, mul_assoc,
      ← Real.rpow_add hD0]
    have he : (3 : ℝ) * d / 2 * (d : ℝ)⁻¹ + -((3 : ℕ) : ℝ) / 2 = 0 := by
      field_simp
      ring
    rw [he, Real.rpow_zero, mul_one]
  rw [hν, ← Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2) hd0]
  exact Real.rpow_le_rpow (by positivity) hAge (by positivity)

/-- [KKOY, Lemma 9.1]: `ν(L) ≥ 1/2` for every ternary quadratic lattice. -/
theorem one_half_le_normalizedCovolume (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (h3 : Module.finrank (𝓞 K) L = 3) :
    1 / 2 ≤ (toMetrized Q hQ).normalizedCovolume := by
  obtain ⟨x, 𝔞, h𝔞, hL⟩ := exists_pseudobasis (𝓞 K) K (K ⊗[𝓞 K] L)
    (toMetrized Q hQ).lattice (toMetrized Q hQ).fg (toMetrized Q hQ).span_lattice
  exact one_half_le_normalizedCovolume_of_pseudobasis Q hQ (by rw [finrank_space Q, h3]) rfl x 𝔞
    h𝔞 hL

end QuadLattice

end Formalization
