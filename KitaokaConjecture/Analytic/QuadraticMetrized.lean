/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
public import KitaokaConjecture.LatticeSpace

/-!
# Quadratic lattices as metrized lattices

[KKOY, §7]: a quadratic lattice `(L, Q)` of rank `r` (positive definite, not necessarily
classical or free) is a metrized lattice of rank `r` in its quadratic space `W = L ⊗ K` with the
norms `‖x_w‖ = Q_w(x_w)^{1/2}`, where `Q_w` is the (positive definite) quadratic form on `W_w`
induced by `Q`. We realize `W` as `K ⊗[𝓞 K] L`, with the extension `Q_K = extendedForm Q`
of `Q` (`KitaokaConjecture/LatticeSpace.lean`).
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

omit [IsTotallyReal K] [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
/-- Every vector of `K ⊗[𝓞 K] L` has a nonzero integral multiple of the form `1 ⊗ l`. -/
theorem exists_int_smul_eq_tmul (y : K ⊗[𝓞 K] L) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ l : L, N • y = (1 : K) ⊗ₜ[𝓞 K] l := by
  induction y using TensorProduct.inductionOn with
  | tmul k l =>
    obtain ⟨N, hN0, hN⟩ := exists_integral_multiples ℤ ℚ ({k} : Finset K)
    obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 (hN k (by simp))
    refine ⟨N, hN0, a • l, ?_⟩
    rw [TensorProduct.smul_tmul', ← ha, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add y z hy hz =>
    obtain ⟨M, hM0, l, hl⟩ := hy
    obtain ⟨N, hN0, m, hm⟩ := hz
    refine ⟨M * N, mul_ne_zero hM0 hN0, N • l + M • m, ?_⟩
    rw [smul_add, mul_comm M N, mul_smul, hl, mul_comm N M, mul_smul, hm,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]

omit [NumberField K] [IsTotallyReal K] [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
theorem extendedForm_intSMul (Q : QuadraticForm (𝓞 K) L) (N : ℤ) (y : K ⊗[𝓞 K] L) :
    extendedForm Q (N • y) = (N : K) ^ 2 * extendedForm Q y := by
  rw [← Int.cast_smul_eq_zsmul K, QuadraticMap.map_smul, sq, smul_eq_mul]

omit [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
/-- `Q_K` is totally positive on nonzero vectors [KKOY, §7]. -/
theorem realEmbedding_extendedForm_pos [Module.IsTorsionFree (𝓞 K) L]
    {Q : QuadraticForm (𝓞 K) L} (hQ : PosDef Q)
    (w : InfinitePlace K) {y : K ⊗[𝓞 K] L} (hy : y ≠ 0) :
    0 < realEmbedding K w (extendedForm Q y) := by
  obtain ⟨N, hN0, l, hl⟩ := exists_int_smul_eq_tmul y
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [TensorProduct.tmul_zero, ← Int.cast_smul_eq_zsmul K, smul_eq_zero] at hl
    exact hl.elim (Int.cast_ne_zero.2 hN0) hy
  have h := congrArg (fun z => realEmbedding K w (extendedForm Q z)) hl
  simp only [extendedForm_intSMul, extendedForm_one_tmul, map_mul, map_pow, map_intCast] at h
  have hQl : 0 < realEmbedding K w (algebraMap (𝓞 K) K (Q l)) := hQ l hl0 _
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [← h] at hQl
  exact pos_of_mul_pos_right hQl hN.le

variable (Q : QuadraticForm (𝓞 K) L)

omit [NumberField K] [IsTotallyReal K] [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
theorem extendedBilin_isSymm' : LinearMap.IsSymm (extendedBilin Q) :=
  ⟨fun x y => (extendedBilin_isSymm Q).eq x y⟩

omit [IsTotallyReal K] [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
theorem extendedBilin_self (y : K ⊗[𝓞 K] L) : extendedBilin Q y y = extendedForm Q y := by
  rw [extendedBilin_eq_half_polar, QuadraticMap.polar_self, two_nsmul]
  ring

/-- An orthogonal `K`-basis of `K ⊗[𝓞 K] L` for `Q_K`. -/
def orthogonalBasis (Q : QuadraticForm (𝓞 K) L) :
    Module.Basis (Fin (Module.finrank K (K ⊗[𝓞 K] L))) K (K ⊗[𝓞 K] L) :=
  haveI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  (LinearMap.BilinForm.exists_orthogonal_basis (extendedBilin_isSymm' Q)).choose

omit [IsTotallyReal K] [Module.IsTorsionFree (𝓞 K) L] in
theorem isOrthoᵢ_orthogonalBasis : (extendedBilin Q).IsOrthoᵢ (orthogonalBasis Q) :=
  haveI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  (LinearMap.BilinForm.exists_orthogonal_basis (extendedBilin_isSymm' Q)).choose_spec

omit [IsTotallyReal K] [Module.IsTorsionFree (𝓞 K) L] in
/-- `Q_K(y) = ∑ a_i y_i²` in the orthogonal basis, with `a_i = Q_K(v_i)`. -/
theorem extendedForm_eq_sum (y : K ⊗[𝓞 K] L) :
    extendedForm Q y = ∑ i, extendedForm Q (orthogonalBasis Q i) *
      (orthogonalBasis Q).repr y i ^ 2 := by
  have hB : ∀ i j, i ≠ j →
      extendedBilin Q (orthogonalBasis Q i) (orthogonalBasis Q j) = 0 :=
    fun i j h => isOrthoᵢ_orthogonalBasis Q h
  rw [← extendedBilin_self]
  conv_lhs => rw [← (orthogonalBasis Q).sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by
      simp [hB j i hji]) (by simp), extendedBilin_self]
  ring

/-- The map `x ↦ x_w = (√(σ_w a_i) σ_w(x_i))_i ∈ ℝ^r`. -/
def toEuclidean (w : InfinitePlace K) :
    (K ⊗[𝓞 K] L) →ₛₗ[realEmbedding K w] EuclideanSpace ℝ (Fin (Module.finrank K (K ⊗[𝓞 K] L)))
    where
  toFun y := WithLp.toLp 2 fun i => √(realEmbedding K w (extendedForm Q (orthogonalBasis Q i))) *
    realEmbedding K w ((orthogonalBasis Q).repr y i)
  map_add' y z := by
    ext i
    simp [mul_add]
  map_smul' c y := by
    ext i
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, PiLp.smul_apply]
    ring

omit [Module.IsTorsionFree (𝓞 K) L] in
theorem toEuclidean_apply (w : InfinitePlace K) (y : K ⊗[𝓞 K] L)
    (i : Fin (Module.finrank K (K ⊗[𝓞 K] L))) :
    toEuclidean Q w y i = √(realEmbedding K w (extendedForm Q (orthogonalBasis Q i))) *
      realEmbedding K w ((orthogonalBasis Q).repr y i) := (rfl)

/-- The metrized lattice of a positive definite quadratic lattice: the image of `L` in
`K ⊗[𝓞 K] L` with the norms `‖x_w‖² = σ_w(Q_K(x))` [KKOY, §7]. Here `x_w` is computed in an
orthogonal basis `(v_i)` of `Q_K`, as `(√(σ_w Q_K(v_i)) σ_w(x_i))_i ∈ ℝ^r`. -/
@[expose] def toMetrized (hQ : PosDef Q) : MetrizedLattice K (K ⊗[𝓞 K] L) where
  space _ := EuclideanSpace ℝ (Fin (Module.finrank K (K ⊗[𝓞 K] L)))
  toSpace w := toEuclidean Q w
  span_range w := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun _ ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have ha : 0 < realEmbedding K w (extendedForm Q (orthogonalBasis Q i)) :=
      realEmbedding_extendedForm_pos hQ w ((orthogonalBasis Q).ne_zero i)
    have h : EuclideanSpace.basisFun _ ℝ i =
        (√(realEmbedding K w (extendedForm Q (orthogonalBasis Q i))))⁻¹ •
          toEuclidean Q w (orthogonalBasis Q i) := by
      ext j
      rw [PiLp.smul_apply, toEuclidean_apply, Module.Basis.repr_self, EuclideanSpace.basisFun_apply]
      by_cases hij : j = i
      · subst hij
        simp [inv_mul_cancel₀ (Real.sqrt_pos.2 ha).ne']
      · simp [hij]
    rw [OrthonormalBasis.coe_toBasis, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  finrank_eq w := by simp
  lattice := LinearMap.range (TensorProduct.mk (𝓞 K) K L 1)
  fg := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  span_lattice := by
    rw [eq_top_iff]
    rintro y -
    induction y using TensorProduct.inductionOn with
    | tmul k l =>
      have : k ⊗ₜ[𝓞 K] l = k • ((1 : K) ⊗ₜ[𝓞 K] l) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | add y z hy hz => exact Submodule.add_mem _ hy hz

theorem lattice_toMetrized (hQ : PosDef Q) :
    (toMetrized Q hQ).lattice = LinearMap.range (TensorProduct.mk (𝓞 K) K L 1) := rfl

theorem toSpace_toMetrized (hQ : PosDef Q) (w : InfinitePlace K) (y : K ⊗[𝓞 K] L) :
    (toMetrized Q hQ).toSpace w y = toEuclidean Q w y := rfl

theorem norm_toSpace_sq (hQ : PosDef Q) (w : InfinitePlace K) (x : K ⊗[𝓞 K] L) :
    ‖(toMetrized Q hQ).toSpace w x‖ ^ 2 = realEmbedding K w (extendedForm Q x) := by
  change ‖toEuclidean Q w x‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, extendedForm_eq_sum Q x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : 0 ≤ realEmbedding K w (extendedForm Q (orthogonalBasis Q i)) :=
    (realEmbedding_extendedForm_pos hQ w ((orthogonalBasis Q).ne_zero i)).le
  rw [toEuclidean_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt ha, map_mul, map_pow]

omit [IsTotallyReal K] [Module.Finite (𝓞 K) L] [Module.IsTorsionFree (𝓞 K) L] in
theorem finrank_space (_Q : QuadraticForm (𝓞 K) L) :
    Module.finrank K (K ⊗[𝓞 K] L) = Module.finrank (𝓞 K) L := by
  have : IsLocalizedModule (nonZeroDivisors (𝓞 K)) (TensorProduct.mk (𝓞 K) K L 1) :=
    (isLocalizedModule_iff_isBaseChange _ K _).2 (TensorProduct.isBaseChange (𝓞 K) L K)
  rw [IsLocalization.finrank_eq K (nonZeroDivisors (𝓞 K)) le_rfl,
    IsLocalizedModule.finrank_eq (nonZeroDivisors (𝓞 K)) (TensorProduct.mk (𝓞 K) K L 1) le_rfl]

end QuadLattice

end Formalization
