/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Relative traces and norms in quadratic towers

For a field extension `K / F` and `y ∈ K \ F` with `y² + k y = u` (`k, u ∈ F`), we compute
the minimal polynomial of `y` over `F`, the trace and norm in `F(y) / F`, and their lifts to
`K / F` and `K / ℚ`.  These are the hand computations used in [KKOY, Lemma 5.3,
Proposition 5.4, Theorem 6.3].
-/

public section

open Polynomial Module IntermediateField

namespace Formalization

section Core

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem quadratic_monic (k u : F) : (X ^ 2 + C k * X - C u : F[X]).Monic := by
  monicity!

theorem quadratic_natDegree (k u : F) : (X ^ 2 + C k * X - C u : F[X]).natDegree = 2 := by
  compute_degree!

theorem aeval_quadratic {y : K} {k u : F}
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    aeval y (X ^ 2 + C k * X - C u : F[X]) = 0 := by
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  rw [h, sub_self]

theorem isIntegral_of_quadratic {y : K} {k u : F}
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) : IsIntegral F y :=
  ⟨_, quadratic_monic k u, by rw [← aeval_def]; exact aeval_quadratic h⟩

/-- If `y ∉ F` and `y² + k y = u` with `k, u ∈ F`, then `T² + kT - u` is the
minimal polynomial of `y` over `F`. -/
theorem minpoly_eq_of_quadratic {y : K} {k u : F}
    (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    minpoly F y = X ^ 2 + C k * X - C u := by
  have hint := isIntegral_of_quadratic h
  have hdvd := minpoly.dvd F y (aeval_quadratic h)
  have hle := natDegree_le_of_dvd hdvd (quadratic_monic k u).ne_zero
  rw [quadratic_natDegree] at hle
  have h1 : (minpoly F y).natDegree ≠ 1 := fun h1 =>
    hy (by simpa using (minpoly.natDegree_eq_one_iff.mp h1))
  have h0 : 0 < (minpoly F y).natDegree := minpoly.natDegree_pos hint
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (quadratic_monic k u) hdvd
    (by rw [quadratic_natDegree]; omega)).symm

variable {y : K} {k u : F}

theorem finrank_adjoin_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) : finrank F F⟮y⟯ = 2 := by
  rw [IntermediateField.adjoin.finrank (isIntegral_of_quadratic h),
    minpoly_eq_of_quadratic hy h, quadratic_natDegree]

/-- Relative trace of the generator of a quadratic extension is `-k`. -/
theorem trace_gen_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    Algebra.trace F F⟮y⟯ (AdjoinSimple.gen F y) = -k := by
  have hint := isIntegral_of_quadratic h
  have := PowerBasis.trace_gen_eq_nextCoeff_minpoly (IntermediateField.adjoin.powerBasis hint)
  change Algebra.trace F F⟮y⟯ (AdjoinSimple.gen F y) = _ at this
  rw [this]
  change -(minpoly F (IntermediateField.AdjoinSimple.gen F y)).nextCoeff = _
  rw [IntermediateField.minpoly_gen, minpoly_eq_of_quadratic hy h, nextCoeff, quadratic_natDegree]
  simp [coeff_C]

/-- The relative norm of `c - y` in `F(y)/F` is the minimal polynomial evaluated at `c`. -/
theorem norm_algebraMap_sub_gen {y : K} (hint : IsIntegral F y) (c : F) :
    Algebra.norm F (algebraMap F F⟮y⟯ c - AdjoinSimple.gen F y) = (minpoly F y).eval c := by
  let pb := IntermediateField.adjoin.powerBasis hint
  rw [Algebra.norm_eq_matrix_det pb.basis]
  have hg : AdjoinSimple.gen F y = pb.gen := rfl
  have hm : minpoly F y = minpoly F pb.gen := by
    rw [← hg, IntermediateField.minpoly_gen]
  rw [hg, hm, ← charpoly_leftMulMatrix pb, Matrix.eval_charpoly, map_sub, AlgHom.commutes]
  congr 1

/-- Relative norm of the generator of a quadratic extension is `-u`. -/
theorem norm_gen_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    Algebra.norm F (AdjoinSimple.gen F y : F⟮y⟯) = -u := by
  have := norm_algebraMap_sub_gen (isIntegral_of_quadratic h) 0
  rw [minpoly_eq_of_quadratic hy h] at this
  simp only [map_zero, zero_sub] at this
  have h2 : Algebra.norm F (-(AdjoinSimple.gen F y : F⟮y⟯)) =
      Algebra.norm F (AdjoinSimple.gen F y : F⟮y⟯) := by
    rw [← neg_one_mul, map_mul]
    have : Algebra.norm F (-1 : F⟮y⟯) = 1 := by
      rw [← map_one (algebraMap F F⟮y⟯), ← map_neg, Algebra.norm_algebraMap,
        finrank_adjoin_of_quadratic hy h]
      simp
    rw [this, one_mul]
  rw [← h2, this]
  simp

/-- Relative trace of `c - y` in `F(y)/F`. -/
theorem trace_sub_gen_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) (c : F) :
    Algebra.trace F F⟮y⟯ (algebraMap F F⟮y⟯ c - AdjoinSimple.gen F y) = 2 * c + k := by
  rw [map_sub, trace_gen_of_quadratic hy h, Algebra.trace_algebraMap,
    finrank_adjoin_of_quadratic hy h]
  simp [two_mul]

/-- Relative norm of `c - y` in `F(y)/F`. -/
theorem norm_sub_gen_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) (c : F) :
    Algebra.norm F (algebraMap F F⟮y⟯ c - AdjoinSimple.gen F y) = c ^ 2 + k * c - u := by
  rw [norm_algebraMap_sub_gen (isIntegral_of_quadratic h), minpoly_eq_of_quadratic hy h]
  simp

variable [FiniteDimensional F K]

theorem finrank_mul_finrank_adjoin_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    2 * finrank F⟮y⟯ K = finrank F K := by
  rw [← finrank_adjoin_of_quadratic hy h]
  exact Module.finrank_mul_finrank F F⟮y⟯ K

omit [FiniteDimensional F K] in
theorem algebraMap_sub_eq_adjoin (c : F) :
    algebraMap F K c - y = algebraMap F⟮y⟯ K (algebraMap F F⟮y⟯ c - AdjoinSimple.gen F y) := by
  simp [IntermediateField.algebraMap_apply]

/-- Trace from `K` to `F` of `c - y`: `[K : F(y)] (2c + k)`. -/
theorem trace_sub_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) (c : F) :
    Algebra.trace F K (algebraMap F K c - y) = finrank F⟮y⟯ K • (2 * c + k) := by
  have : FiniteDimensional F⟮y⟯ K := FiniteDimensional.right F _ K
  rw [algebraMap_sub_eq_adjoin, ← Algebra.trace_trace (S := F⟮y⟯), Algebra.trace_algebraMap,
    map_nsmul, trace_sub_gen_of_quadratic hy h]

/-- Norm from `K` to `F` of `c - y`: `(c² + k c - u)^[K : F(y)]`. -/
theorem norm_sub_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) (c : F) :
    Algebra.norm F (algebraMap F K c - y) = (c ^ 2 + k * c - u) ^ finrank F⟮y⟯ K := by
  have : FiniteDimensional F⟮y⟯ K := FiniteDimensional.right F _ K
  rw [algebraMap_sub_eq_adjoin, ← Algebra.norm_norm (S := F⟮y⟯), Algebra.norm_algebraMap,
    map_pow, norm_sub_gen_of_quadratic hy h]

theorem trace_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    Algebra.trace F K y = finrank F⟮y⟯ K • (-k) := by
  have := trace_sub_of_quadratic hy h 0
  simp only [map_zero, zero_sub, map_neg, mul_zero, zero_add] at this
  rw [neg_eq_iff_eq_neg.mp this, smul_neg]

omit [FiniteDimensional F K] in
/-- Integrality of the norm: a quadratic unit has a unit constant term. -/
theorem isIntegral_unit_of_norm_eq {z : K} {a : F} {d : ℕ} (hd : 0 < d)
    (hz0 : z ≠ 0) (hz : IsIntegral ℤ z) (hz' : IsIntegral ℤ z⁻¹) (hN : Algebra.norm F z = a ^ d) :
    IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹ := by
  refine ⟨IsIntegral.of_pow hd ?_, IsIntegral.of_pow hd ?_⟩
  · rw [← hN]; exact Algebra.isIntegral_norm F hz
  · have h1 : Algebra.norm F z⁻¹ = (a ^ d)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hN, ← map_mul, inv_mul_cancel₀ hz0, map_one]
    rw [inv_pow, ← h1]; exact Algebra.isIntegral_norm F hz'

/-- Trace from `K` to `F` of `η (c - y)`, for `η, c ∈ F`. -/
theorem trace_mul_sub_of_quadratic (hy : y ∉ Set.range (algebraMap F K))
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) (η c : F) :
    Algebra.trace F K (algebraMap F K η * (algebraMap F K c - y)) =
      (finrank F⟮y⟯ K : F) * (η * (2 * c + k)) := by
  rw [← Algebra.smul_def, map_smul, trace_sub_of_quadratic hy h, smul_eq_mul, nsmul_eq_mul]
  ring

omit [FiniteDimensional F K] in
/-- The discriminant of the quadratic relation is a square: `(2y + k)² = k² + 4u`. -/
theorem sq_two_mul_add_of_quadratic
    (h : y ^ 2 + algebraMap F K k * y = algebraMap F K u) :
    (2 * y + algebraMap F K k) ^ 2 = algebraMap F K (k ^ 2 + 4 * u) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  linear_combination 4 * h

end Core

end Formalization
