/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Orthogonal projection at the real places

For the quotient of a Euclidean structure by a subspace, the local norm is that of the
orthogonal projection onto the complement. This gives the squared norm formula for quotienting
by a unit vector, and bounds the local dual norms for a functional induced on the quotient by
its kernel. The corresponding lattice API identifies the underlying restricted, quotient and
dual lattices and gives the product-norm bound used in [KKOY, Lemma 9.2].
-/

public section

noncomputable section

open NumberField

namespace Formalization

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

namespace EuclideanStructure

variable {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)

theorem prodNorm_nonneg (x : W) : 0 ≤ S.prodNorm x :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [NumberField K] in
theorem norm_restrict_toSpace [FiniteDimensional K W] (W' : Submodule K W) (w : InfinitePlace K)
    (x : W') :
    ‖(S.restrict W').toSpace w x‖ = ‖S.toSpace w x‖ := (rfl)

omit [NumberField K] in
/-- The image of `x` in `W/W'` at `w` is the orthogonal projection of `x_w` onto the orthogonal
complement of `W'_w`. -/
theorem norm_quotient_toSpace_mk [FiniteDimensional K W] (W' : Submodule K W)
    (w : InfinitePlace K) (x : W) :
    ‖(S.quotient W').toSpace w (Submodule.Quotient.mk x)‖ =
      ‖(S.subspaceAt W' w)ᗮ.orthogonalProjectionOnto (S.toSpace w x)‖ := (rfl)

omit [NumberField K] in
/-- The `ℝ`-span of the image of the line `K e` at `w` is the line through `e_w`. -/
theorem subspaceAt_span_singleton (e : W) (w : InfinitePlace K) :
    S.subspaceAt (K ∙ e) w = ℝ ∙ S.toSpace w e := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨e, Submodule.mem_span_singleton_self e, rfl⟩

omit [NumberField K] in
/-- If `‖e_w‖ = 1`, the image of `x` in `W/Ke`, identified with the orthogonal complement of
`e_w`, has squared norm `‖x_w‖² - ⟪e_w, x_w⟫²`. -/
theorem norm_quotient_toSpace_mk_sq [FiniteDimensional K W] (e : W) (w : InfinitePlace K)
    (he : ‖S.toSpace w e‖ = 1) (x : W) :
    ‖(S.quotient (K ∙ e)).toSpace w (Submodule.Quotient.mk x)‖ ^ 2 =
      ‖S.toSpace w x‖ ^ 2 - inner ℝ (S.toSpace w e) (S.toSpace w x) ^ 2 := by
  have key : ∀ (U : Submodule ℝ (S.space w)) [U.HasOrthogonalProjection],
      U = ℝ ∙ S.toSpace w e →
      ‖Uᗮ.orthogonalProjectionOnto (S.toSpace w x)‖ ^ 2 =
        ‖S.toSpace w x‖ ^ 2 - inner ℝ (S.toSpace w e) (S.toSpace w x) ^ 2 := by
    intro U _ hU
    have h := Submodule.norm_sq_eq_add_norm_sq_projection (S.toSpace w x) U
    have h1 : ‖U.orthogonalProjectionOnto (S.toSpace w x)‖ =
        |inner ℝ (S.toSpace w e) (S.toSpace w x)| := by
      subst hU
      rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
        Submodule.starProjection_singleton, norm_smul, he]
      simp
    rw [h1, sq_abs] at h
    linarith
  rw [norm_quotient_toSpace_mk]
  exact key _ (S.subspaceAt_span_singleton e w)

section Dual

variable [FiniteDimensional K W]

theorem norm_dual_toSpace (w : InfinitePlace K) (ℓ : Module.Dual K W) :
    ‖S.dual.toSpace w ℓ‖ = ‖S.dualVector w ℓ‖ := (rfl)

theorem inner_dualVector (w : InfinitePlace K) (ℓ : Module.Dual K W) (v : S.space w) :
    inner ℝ (S.dualVector w ℓ) v = S.dualFunctional w ℓ v :=
  InnerProductSpace.toDual_symm_apply

/-- The functional `ℓ_w` vanishes on the image `(ker ℓ)_w` of `ker ℓ`. -/
theorem dualFunctional_eq_zero_of_mem_subspaceAt_ker (w : InfinitePlace K)
    (ℓ : Module.Dual K W) {v : S.space w} (hv : v ∈ S.subspaceAt (LinearMap.ker ℓ) w) :
    S.dualFunctional w ℓ v = 0 := by
  have h : S.subspaceAt (LinearMap.ker ℓ) w ≤ LinearMap.ker (S.dualFunctional w ℓ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    change S.dualFunctional w ℓ (S.toSpace w y) = 0
    rw [S.dualFunctional_toSpace, LinearMap.mem_ker.1 hy, map_zero]
  exact h hv

/-- The functional on `W / ker ℓ` induced by `ℓ` has dual norms at most those of `ℓ` (in fact
equal, as `ℓ` vanishes on `ker ℓ`; proof of [KKOY, Lemma 9.2]). -/
theorem norm_quotient_dualVector_liftQ_le (w : InfinitePlace K) (ℓ : Module.Dual K W) :
    ‖(S.quotient (LinearMap.ker ℓ)).dualVector w ((LinearMap.ker ℓ).liftQ ℓ le_rfl)‖ ≤
      ‖S.dualVector w ℓ‖ := by
  set U := S.subspaceAt (LinearMap.ker ℓ) w
  set S'' := S.quotient (LinearMap.ker ℓ)
  set ℓ'' := (LinearMap.ker ℓ).liftQ ℓ le_rfl
  have hfun : ∀ v : Uᗮ, S''.dualFunctional w ℓ'' v = S.dualFunctional w ℓ v := by
    have h : (S''.dualFunctional w ℓ'' : Uᗮ →ₗ[ℝ] ℝ) = (S.dualFunctional w ℓ).comp Uᗮ.subtype := by
      refine LinearMap.ext_on_range (S''.span_range w) ?_
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H z =>
      rw [S''.dualFunctional_toSpace, Submodule.liftQ_apply]
      change realEmbedding K w (ℓ z) =
        S.dualFunctional w ℓ (Uᗮ.orthogonalProjectionOnto (S.toSpace w z) : S.space w)
      rw [← Submodule.starProjection_apply]
      have hmem : S.toSpace w z - Uᗮ.starProjection (S.toSpace w z) ∈ U := by
        have := Submodule.sub_starProjection_mem_orthogonal (K := Uᗮ) (S.toSpace w z)
        rwa [Submodule.orthogonal_orthogonal] at this
      have h0 := S.dualFunctional_eq_zero_of_mem_subspaceAt_ker w ℓ hmem
      rw [map_sub, S.dualFunctional_toSpace] at h0
      linarith
    intro v
    exact LinearMap.congr_fun h v
  let g : Uᗮ := S''.dualVector w ℓ''
  change ‖g‖ ≤ _
  have h1 : ‖g‖ ^ 2 = inner ℝ (S.dualVector w ℓ) (g : S.space w) := by
    rw [S.inner_dualVector, ← hfun, ← real_inner_self_eq_norm_sq]
    exact S''.inner_dualVector w ℓ'' g
  have h2 := real_inner_le_norm (S.dualVector w ℓ) (g : S.space w)
  rw [← h1, Submodule.norm_coe] at h2
  have hg := norm_nonneg g
  nlinarith [norm_nonneg (S.dualVector w ℓ)]

end Dual

end EuclideanStructure

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W]

theorem restrict_toEuclideanStructure (Λ : MetrizedLattice K W) (W' : Submodule K W) :
    (Λ.restrict W').toEuclideanStructure = Λ.toEuclideanStructure.restrict W' := (rfl)

omit [NumberField K] in
theorem quotient_toEuclideanStructure (Λ : MetrizedLattice K W) (W' : Submodule K W) :
    (Λ.quotient W').toEuclideanStructure = Λ.toEuclideanStructure.quotient W' := (rfl)

theorem dual_toEuclideanStructure (Λ : MetrizedLattice K W) :
    Λ.dual.toEuclideanStructure = Λ.toEuclideanStructure.dual := (rfl)

theorem mem_restrict_lattice (Λ : MetrizedLattice K W) (W' : Submodule K W) (y : W') :
    y ∈ (Λ.restrict W').lattice ↔ (y : W) ∈ Λ.lattice := Iff.rfl

omit [NumberField K] in
theorem mem_quotient_lattice (Λ : MetrizedLattice K W) (W' : Submodule K W) (y : W ⧸ W') :
    y ∈ (Λ.quotient W').lattice ↔ ∃ x ∈ Λ.lattice, Submodule.Quotient.mk x = y := Iff.rfl

theorem mem_dual_lattice (Λ : MetrizedLattice K W) (ℓ : Module.Dual K W) :
    ℓ ∈ Λ.dual.lattice ↔ ∀ x ∈ Λ.lattice, ℓ x ∈ codifferent K := Iff.rfl

/-- The functional on `W / ker ℓ` induced by `ℓ ∈ Λ^∨` lies in `(Λ'')^∨` for `Λ''` the image of
`Λ` in `W / ker ℓ`. -/
theorem liftQ_mem_dual_quotient_lattice (Λ : MetrizedLattice K W) {ℓ : Module.Dual K W}
    (hℓ : ℓ ∈ Λ.dual.lattice) :
    (LinearMap.ker ℓ).liftQ ℓ le_rfl ∈ (Λ.quotient (LinearMap.ker ℓ)).dual.lattice := by
  rw [mem_dual_lattice]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Λ.mem_quotient_lattice _ y).1 hy
  rw [Submodule.liftQ_apply]
  exact (Λ.mem_dual_lattice ℓ).1 hℓ x hx

/-- `p(ℓ'') ≤ p(ℓ)` for the functional `ℓ''` on `W / ker ℓ` induced by `ℓ`. -/
theorem prodNorm_dual_quotient_liftQ_le (Λ : MetrizedLattice K W) (ℓ : Module.Dual K W) :
    (Λ.quotient (LinearMap.ker ℓ)).dual.prodNorm ((LinearMap.ker ℓ).liftQ ℓ le_rfl) ≤
      Λ.dual.prodNorm ℓ := by
  rw [dual_toEuclideanStructure, dual_toEuclideanStructure, quotient_toEuclideanStructure]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => ?_)
  rw [EuclideanStructure.norm_dual_toSpace, EuclideanStructure.norm_dual_toSpace]
  exact Λ.toEuclideanStructure.norm_quotient_dualVector_liftQ_le w ℓ

end MetrizedLattice

end Formalization
