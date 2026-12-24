/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.LatticeBasics
public import KitaokaConjecture.Analytic.LocalProjection
public import KitaokaConjecture.Analytic.QuadraticMetrized
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.Torus

/-!
# Arithmetic of orthogonal projections in the proof of Lemma 9.2

This module re-exports `Analytic.LocalProjection`, which proves the local quotient norm formulas.
Here we use those formulas for the arithmetic in the proof of [KKOY, Lemma 9.2]:

* a metrized lattice of rank one whose squared norms are the conjugates of elements of `¼ 𝓞`
  has `ν ≥ 1/2` (`MetrizedLattice.one_half_le_normalizedCovolume_of_finrank_eq_one`);
* for a quadratic lattice `L` and `e₀ ∈ L` with `Q(e₀) = 1`: `L ∩ K e₀ = 𝓞 e₀`, so
  `ν(𝓞 e₀) = 1`, and the projection `M` of `L` along `e₀` has values `Q(x) - B(x, e₀)² ∈ ¼ 𝓞`.
-/

public section

noncomputable section

open NumberField TensorProduct

namespace Formalization

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

omit [IsTotallyReal K] in
theorem IsTorusPoint.pos {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) (w : InfinitePlace K) :
    0 < u w :=
  hu.1 w

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W]

omit [IsTotallyReal K] in
/-- The square of an element `x ∈ K` lying in `𝓞` up to a factor `4`: if `4 c a² ∈ 𝓞` and
`4 c b² ∈ 𝓞`, then `4 c a b ∈ 𝓞`, as its square is integral. -/
theorem isIntegral_four_mul_mul {c a b : K} {r s : 𝓞 K} (hr : 4 * c * a ^ 2 = r)
    (hs : 4 * c * b ^ 2 = s) : ∃ t : 𝓞 K, (algebraMap (𝓞 K) K t) = 4 * c * a * b := by
  rw [← IsIntegrallyClosed.isIntegral_iff]
  refine IsIntegral.of_pow two_pos ?_
  have : (4 * c * a * b) ^ 2 = algebraMap (𝓞 K) K (r * s) := by
    rw [map_mul]
    change _ = (r : K) * (s : K)
    rw [← hr, ← hs]
    ring
  rw [this]
  exact isIntegral_algebraMap

omit [FiniteDimensional K W] in
/-- A metrized lattice `Λ` of rank one such that `‖y_w‖² = σ_w(c_y)` with `4 c_y ∈ 𝓞` for every
`y ∈ Λ` has `ν(Λ) ≥ 1/2`: writing `Λ = 𝔞 v`, the fractional ideal `4 c_v 𝔞²` is integral, so
`ν(Λ)^{2d} = N(c_v 𝔞²) ≥ 4^{-d}` (proof of [KKOY, Lemma 9.2]). -/
theorem one_half_le_normalizedCovolume_of_finrank_eq_one (Λ : MetrizedLattice K W)
    (h : Module.finrank K W = 1)
    (hq : ∀ y ∈ Λ.lattice, ∃ c : K, (∃ a : 𝓞 K, 4 * c = algebraMap (𝓞 K) K a) ∧
      ∀ w, ‖Λ.toSpace w y‖ ^ 2 = realEmbedding K w c) :
    1 / 2 ≤ Λ.normalizedCovolume := by
  classical
  -- a nonzero vector `v` of `Λ`, so that `Λ = 𝔞 v`
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ Λ.lattice, v ≠ 0 := by
    by_contra hcon
    have hbot : Submodule.span K (Λ.lattice : Set W) = ⊥ :=
      Submodule.span_eq_bot.2 fun x hx => by_contra fun hx0 => hcon ⟨x, hx, hx0⟩
    rw [Λ.span_lattice] at hbot
    have h2 := congrArg (fun s : Submodule K W => Module.finrank K s) hbot
    simp [h] at h2
  obtain ⟨I, hI0, hI⟩ := Λ.exists_fractionalIdeal_of_finrank_eq_one h hv0
  rw [Λ.normalizedCovolume_eq_of_eq_smul h hv0 I hI]
  obtain ⟨c, -, hc⟩ := hq v hv
  set d := Module.finrank ℚ K
  have hd0 : d ≠ 0 := Module.finrank_pos.ne'
  -- `v_w ≠ 0`, as the `v_w` span `E_w ≠ 0`
  have hvw : ∀ w, Λ.toSpace w v ≠ 0 := by
    intro w hw
    have hall : Set.range (Λ.toSpace w) ⊆ {0} := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 h y
      rw [map_smulₛₗ, hw, smul_zero]
      rfl
    have hbot : Submodule.span ℝ (Set.range (Λ.toSpace w)) = ⊥ :=
      Submodule.span_eq_bot.2 fun x hx => hall hx
    rw [Λ.span_range w] at hbot
    have h1 := Λ.finrank_eq w
    rw [h] at h1
    have h2 := congrArg (fun s : Submodule ℝ (Λ.space w) => Module.finrank ℝ s) hbot
    simp [h1] at h2
  have hcpos : ∀ w, 0 < realEmbedding K w c := fun w => by
    rw [← hc w]
    exact pow_pos (norm_pos_iff.2 (hvw w)) 2
  obtain ⟨w0⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hc0 : c ≠ 0 := fun h0 => by
    have := hcpos w0
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  -- `4 c a² ∈ 𝓞` for `a ∈ 𝔞`, as `a v ∈ Λ`
  have hsq : ∀ a ∈ I, ∃ r : 𝓞 K, 4 * c * a ^ 2 = algebraMap (𝓞 K) K r := by
    intro a ha
    obtain ⟨c', ⟨r, hr⟩, hc'⟩ := hq (a • v) ((hI _).2 ⟨a, ha, rfl⟩)
    refine ⟨r, ?_⟩
    have : c' = a ^ 2 * c := by
      apply (realEmbedding K w0).injective
      rw [← hc' w0, map_mul, map_pow, ← hc w0, map_smulₛₗ, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
    rw [← hr, this]
    ring
  -- the fractional ideal `4 c 𝔞²` is integral and nonzero
  set J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    FractionalIdeal.spanSingleton _ (4 * c) * I * I
  have hJ1 : J ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro x hx b hb
    obtain ⟨a, ha, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hx
    obtain ⟨r, hr⟩ := hsq a ha
    obtain ⟨s, hs⟩ := hsq b hb
    obtain ⟨t, ht⟩ := isIntegral_four_mul_mul hr hs
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨t, by rw [ht]⟩
  have hJ0 : J ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hI0) hI0
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact mul_ne_zero (by norm_num) hc0
  have hJnorm : (1 : ℚ) ≤ FractionalIdeal.absNorm J := by
    obtain ⟨I0, hI0'⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hJ1
    rw [← hI0', FractionalIdeal.coeIdeal_absNorm]
    have hne : I0 ≠ ⊥ := by
      rintro rfl
      apply hJ0
      rw [← hI0']
      simp
    have := Ideal.absNorm_eq_zero_iff.not.2 hne
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  -- `N(4 c 𝔞²) = 4^d N(𝔞)² p(v)²`
  have h4 : Algebra.norm ℚ (4 : K) = 4 ^ d := by
    rw [show (4 : K) = algebraMap ℚ K 4 by simp, Algebra.norm_algebraMap]
  have hJ' : FractionalIdeal.absNorm J =
      4 ^ d * |Algebra.norm ℚ c| * FractionalIdeal.absNorm I ^ 2 := by
    simp only [J, map_mul, FractionalIdeal.absNorm_span_singleton, h4, abs_mul, abs_pow]
    norm_num
    ring
  have hNc : |((Algebra.norm ℚ c : ℚ) : ℝ)| = Λ.prodNorm v ^ 2 := by
    rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, EuclideanStructure.prodNorm,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hm : w.mult = 1 := InfinitePlace.mult_isReal ⟨w, IsTotallyReal.isReal w⟩
    rw [hm, pow_one, ← abs_realEmbedding K w c, abs_of_pos (hcpos w), hc w]
  have hreal : (1 : ℝ) ≤ 4 ^ d * ((FractionalIdeal.absNorm I : ℝ) * Λ.prodNorm v) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((4 ^ d * |Algebra.norm ℚ c| * FractionalIdeal.absNorm I ^ 2 : ℚ) : ℝ) := by
      rw [← hJ']
      exact_mod_cast hJnorm
    push_cast at h1
    rw [hNc] at h1
    linarith
  have hp0 : 0 ≤ Λ.prodNorm v := Finset.prod_nonneg fun w _ => norm_nonneg _
  have hNp0 : 0 ≤ (FractionalIdeal.absNorm I : ℝ) * Λ.prodNorm v :=
    mul_nonneg (by exact_mod_cast FractionalIdeal.absNorm_nonneg I) hp0
  have key : (1 / 2 : ℝ) ^ d ≤ (FractionalIdeal.absNorm I : ℝ) * Λ.prodNorm v := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hNp0 two_ne_zero]
    have h44 : ((1 / 2 : ℝ) ^ d) ^ 2 * 4 ^ d = 1 := by
      rw [pow_right_comm, ← mul_pow]
      norm_num
    have h4pos : (0 : ℝ) < 4 ^ d := by positivity
    nlinarith
  rw [← Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2) hd0]
  exact Real.rpow_le_rpow (by positivity) key (by positivity)

end MetrizedLattice

namespace QuadLattice

variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L] [Module.Finite (𝓞 K) L]
  [Module.IsTorsionFree (𝓞 K) L]

/-- `⟪x_w, y_w⟫ = σ_w(B(x, y))` for the metrized lattice of a quadratic lattice. -/
theorem inner_toSpace (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q) (w : InfinitePlace K)
    (x y : K ⊗[𝓞 K] L) :
    inner ℝ ((toMetrized Q hQ).toSpace w x) ((toMetrized Q hQ).toSpace w y) =
      realEmbedding K w (extendedBilin Q x y) := by
  have h := norm_add_sq_real ((toMetrized Q hQ).toSpace w x) ((toMetrized Q hQ).toSpace w y)
  rw [← map_add, norm_toSpace_sq, norm_toSpace_sq, norm_toSpace_sq] at h
  rw [extendedBilin_eq_half_polar, QuadraticMap.polar, map_div₀, map_sub, map_sub, map_ofNat]
  linarith

theorem norm_toSpace_one_tmul (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q) {v : L} (hv : Q v = 1)
    (w : InfinitePlace K) : ‖(toMetrized Q hQ).toSpace w ((1 : K) ⊗ₜ[𝓞 K] v)‖ = 1 := by
  have h := norm_toSpace_sq Q hQ w ((1 : K) ⊗ₜ[𝓞 K] v)
  rw [extendedForm_one_tmul, hv, map_one, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

omit [IsTotallyReal K] [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
theorem one_tmul_ne_zero (Q : QuadraticForm (𝓞 K) L) {v : L} (hv : Q v = 1) :
    ((1 : K) ⊗ₜ[𝓞 K] v : K ⊗[𝓞 K] L) ≠ 0 := by
  intro h
  have h1 := extendedForm_one_tmul Q v
  rw [h, map_zero, hv, map_one] at h1
  exact zero_ne_one h1

/-- If `Q(e₀) = 1`, then `L ∩ K e₀ = 𝓞 e₀`: if `ξ e₀ ∈ L` then `ξ² = Q(ξ e₀) ∈ 𝓞`, so `ξ ∈ 𝓞`
(proof of [KKOY, Lemma 9.2]). -/
theorem mem_restrict_span_singleton_iff (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q) {v : L}
    (hv : Q v = 1) (y : K ∙ ((1 : K) ⊗ₜ[𝓞 K] v)) :
    y ∈ ((toMetrized Q hQ).restrict (K ∙ ((1 : K) ⊗ₜ[𝓞 K] v))).lattice ↔
      ∃ a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K),
        y = a • (⟨(1 : K) ⊗ₜ[𝓞 K] v, Submodule.mem_span_singleton_self _⟩ :
          K ∙ ((1 : K) ⊗ₜ[𝓞 K] v)) := by
  rw [MetrizedLattice.mem_restrict_lattice, lattice_toMetrized]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨ξ, hξ⟩ := Submodule.mem_span_singleton.1 y.2
    have hsq : ξ ^ 2 = algebraMap (𝓞 K) K (Q x) := by
      have h1 := extendedForm_one_tmul Q x
      rw [show (1 ⊗ₜ[𝓞 K] x : K ⊗[𝓞 K] L) = TensorProduct.mk (𝓞 K) K L 1 x from rfl, hx, ← hξ,
        QuadraticMap.map_smul, extendedForm_one_tmul, hv, map_one, smul_eq_mul, mul_one] at h1
      rw [sq, h1]
    have hint : IsIntegral (𝓞 K) ξ := by
      refine IsIntegral.of_pow two_pos ?_
      rw [hsq]
      exact isIntegral_algebraMap
    refine ⟨ξ, (FractionalIdeal.mem_one_iff _).2 (IsIntegrallyClosed.isIntegral_iff.1 hint), ?_⟩
    ext
    exact hξ.symm
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    refine ⟨r • v, ?_⟩
    rw [TensorProduct.mk_apply, TensorProduct.tmul_smul, Submodule.coe_smul, algebraMap_smul]

/-- `ν(𝓞 e₀) = p(e₀)^{1/d} = 1` if `Q(e₀) = 1`, by (7.1) (proof of [KKOY, Lemma 9.2]). -/
theorem normalizedCovolume_restrict_span_singleton (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    {v : L} (hv : Q v = 1) :
    ((toMetrized Q hQ).restrict (K ∙ ((1 : K) ⊗ₜ[𝓞 K] v))).normalizedCovolume = 1 := by
  have h1 : Module.finrank K (K ∙ ((1 : K) ⊗ₜ[𝓞 K] v)) = 1 :=
    finrank_span_singleton (one_tmul_ne_zero Q hv)
  have hx0 : (⟨(1 : K) ⊗ₜ[𝓞 K] v, Submodule.mem_span_singleton_self _⟩ :
      K ∙ ((1 : K) ⊗ₜ[𝓞 K] v)) ≠ 0 := by
    intro h
    exact one_tmul_ne_zero Q hv (congrArg Subtype.val h)
  rw [MetrizedLattice.normalizedCovolume_eq_of_eq_smul _ h1 hx0 1
    (mem_restrict_span_singleton_iff Q hQ hv), map_one, Rat.cast_one, one_mul,
    MetrizedLattice.restrict_toEuclideanStructure, EuclideanStructure.prodNorm]
  simp only [EuclideanStructure.norm_restrict_toSpace, norm_toSpace_one_tmul Q hQ hv,
    Finset.prod_const_one, Real.one_rpow]

/-- For `x ∈ L` and `Q(e₀) = 1`, the image of `x` in `W / K e₀` has squared norms
`σ_w(Q(x) - B(x, e₀)²)` with `4 (Q(x) - B(x, e₀)²) = 4 Q(x) - (2 B(x, e₀))² ∈ 𝓞`; so
`4 Q(M) ⊂ 𝓞` (proof of [KKOY, Lemma 9.2]). -/
theorem exists_quarter_integral_of_mem_quotient (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    {v : L} (hv : Q v = 1) {y : (K ⊗[𝓞 K] L) ⧸ (K ∙ ((1 : K) ⊗ₜ[𝓞 K] v))}
    (hy : y ∈ ((toMetrized Q hQ).quotient (K ∙ ((1 : K) ⊗ₜ[𝓞 K] v))).lattice) :
    ∃ c : K, (∃ a : 𝓞 K, 4 * c = algebraMap (𝓞 K) K a) ∧
      ∀ w, ‖((toMetrized Q hQ).quotient (K ∙ ((1 : K) ⊗ₜ[𝓞 K] v))).toSpace w y‖ ^ 2 =
        realEmbedding K w c := by
  obtain ⟨z, hz, rfl⟩ := (MetrizedLattice.mem_quotient_lattice _ _ _).1 hy
  rw [lattice_toMetrized] at hz
  obtain ⟨x, rfl⟩ := hz
  refine ⟨algebraMap (𝓞 K) K (Q x) - (algebraMap (𝓞 K) K (QuadraticMap.polar Q v x) / 2) ^ 2,
    ⟨4 * Q x - QuadraticMap.polar Q v x ^ 2, by
      simp only [map_sub, map_mul, map_pow, map_ofNat]; ring⟩,
    fun w => ?_⟩
  rw [MetrizedLattice.quotient_toEuclideanStructure,
    EuclideanStructure.norm_quotient_toSpace_mk_sq _ _ w (norm_toSpace_one_tmul Q hQ hv w),
    TensorProduct.mk_apply, norm_toSpace_sq, inner_toSpace, extendedForm_one_tmul,
    extendedBilin_one_tmul]
  simp only [map_sub, map_div₀, map_pow, map_ofNat]

end QuadLattice

end Formalization
