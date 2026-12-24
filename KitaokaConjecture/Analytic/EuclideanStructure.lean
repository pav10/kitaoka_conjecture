/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.UnitTorusGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-!
# Euclidean structures at the real places

[KKOY, §7]. For a vector space `W` over a totally real field `K`, a `EuclideanStructure`
models each real scalar extension `W ⊗_{K,σ_w} ℝ` by a finite-dimensional real inner
product space `E_w` equipped with a `σ_w`-semilinear map from `W`. The ambient space
`W_∞` is the sum of the `E_w` with the `ℓ²` inner product. This file also defines the
induced structures for the dual space, subspaces, and quotients.
-/

public section

noncomputable section

open NumberField MeasureTheory

namespace Formalization

universe u v

variable {K : Type u} [Field K] [hK : NumberField K] [IsTotallyReal K]

variable (K) in
/-- Euclidean norms at the real places on a `K`-vector space `W`: for each place `w`, a
finite-dimensional real inner product space `E_w` and a `σ_w`-semilinear map `W → E_w` whose
image spans `E_w`, with `dim_ℝ E_w = dim_K W` (so that `W ⊗_{K,σ_w} ℝ ≅ E_w`). -/
structure EuclideanStructure (W : Type v) [AddCommGroup W] [Module K W] where
  /-- The Euclidean space `E_w ≅ W ⊗_{K,σ_w} ℝ`. -/
  space : InfinitePlace K → Type
  [instNormed : ∀ w, NormedAddCommGroup (space w)]
  [instInner : ∀ w, InnerProductSpace ℝ (space w)]
  [instFinite : ∀ w, FiniteDimensional ℝ (space w)]
  /-- The map `x ↦ x_w`. -/
  toSpace : ∀ w, W →ₛₗ[realEmbedding K w] space w
  span_range : ∀ w, Submodule.span ℝ (Set.range (toSpace w)) = ⊤
  finrank_eq : ∀ w, Module.finrank ℝ (space w) = Module.finrank K W

attribute [instance] EuclideanStructure.instNormed EuclideanStructure.instInner
  EuclideanStructure.instFinite

namespace EuclideanStructure

variable {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)

/-- The Euclidean space `W_∞ = W_{w₁} ⊕ ⋯ ⊕ W_{w_d}` with `‖x‖² = ∑_w ‖x_w‖²`. -/
abbrev Ambient : Type u := PiLp 2 S.space

section AmbientGeometry

-- Retain the number-field binder of the ambient API even for operations that
-- now reduce directly to pointwise operations and do not use finiteness.
include hK

-- Use the canonical product instances directly, without transporting their fields
-- across the ambient type alias.
instance instNormedAddCommGroupAmbient : NormedAddCommGroup S.Ambient :=
  @PiLp.normedAddCommGroup 2 (InfinitePlace K) S.space
    fact_one_le_two_ennreal InfinitePlace.fintype S.instNormed

instance instInnerProductSpaceRealAmbient :
    @InnerProductSpace ℝ S.Ambient Real.instRCLike
      S.instNormedAddCommGroupAmbient.toSeminormedAddCommGroup :=
  @PiLp.innerProductSpace ℝ Real.instRCLike (InfinitePlace K) InfinitePlace.fintype
    S.space S.instNormed S.instInner

instance instFiniteDimensionalRealAmbient :
    @FiniteDimensional ℝ S.Ambient inferInstance
      (WithLp.instAddCommGroup 2 (∀ w, S.space w))
      (WithLp.instModule 2 ℝ (∀ w, S.space w)) :=
  WithLp.instModuleFinite 2 ℝ (∀ w, S.space w)

instance instMeasurableSpaceAmbient : MeasurableSpace S.Ambient :=
  @borel S.Ambient (PiLp.topologicalSpace 2 S.space)

instance instBorelSpaceAmbient :
    @BorelSpace S.Ambient (PiLp.topologicalSpace 2 S.space) S.instMeasurableSpaceAmbient :=
  ⟨rfl⟩

/-- The image of `W` in `W_∞`. -/
@[expose] def toAmbient : W →+ S.Ambient where
  toFun x := WithLp.toLp 2 (fun w => S.toSpace w x)
  map_zero' := by simp only [map_zero]; rfl
  map_add' x y := by simp only [map_add]; rfl

omit hK in
theorem ofLp_toAmbient {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    (x : W) (w : InfinitePlace K) :
    WithLp.ofLp (S.toAmbient x : PiLp 2 S.space) w = S.toSpace w x := rfl

/-- The projection `W_∞ → E_w`. -/
@[expose] def proj (w : InfinitePlace K) :
    @LinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) S.Ambient (S.space w)
      (WithLp.instAddCommGroup 2 (∀ w, S.space w)).toAddCommMonoid
      (S.instNormed w).toAddCommGroup.toAddCommMonoid
      (WithLp.instModule 2 ℝ (∀ w, S.space w)) (S.instInner w).toNormedSpace.toModule :=
  { toFun := fun x => WithLp.ofLp x w
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit hK in
theorem proj_toAmbient {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    (x : W) (w : InfinitePlace K) : S.proj w (S.toAmbient x) = S.toSpace w x :=
  rfl

omit hK in
theorem proj_apply {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    (y : S.Ambient) (w : InfinitePlace K) :
    S.proj w y = WithLp.ofLp (y : PiLp 2 S.space) w := rfl

end AmbientGeometry

/-- `p(x) = ∏_w ‖x_w‖`. -/
def prodNorm (x : W) : ℝ := ∏ w, ‖S.toSpace w x‖

omit [NumberField K] in
theorem toSpace_smul (w : InfinitePlace K) (a : K) (x : W) :
    S.toSpace w (a • x) = realEmbedding K w a • S.toSpace w x :=
  (S.toSpace w).map_smulₛₗ a x

omit [NumberField K] in
/-- Expansion of `x_w` along the images of a `K`-basis. -/
theorem toSpace_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι K W) (w : InfinitePlace K)
    (x : W) : S.toSpace w x = ∑ i, realEmbedding K w (b.repr x i) • S.toSpace w (b i) := by
  conv_lhs => rw [← b.sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun i _ => S.toSpace_smul w _ _

/-- The images `(b_i)_w` of a `K`-basis `b` of `W` form an `ℝ`-basis of `E_w`. -/
def basisAt {ι : Type*} [Fintype ι] (b : Module.Basis ι K W) (w : InfinitePlace K) :
    Module.Basis ι ℝ (S.space w) :=
  basisOfTopLeSpanOfCardEqFinrank (fun i => S.toSpace w (b i))
    (by
      rw [← S.span_range w, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [S.toSpace_eq_sum b w x]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (by rw [S.finrank_eq w, Module.finrank_eq_card_basis b])

omit [NumberField K] in
@[simp]
theorem basisAt_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι K W) (w : InfinitePlace K)
    (i : ι) : S.basisAt b w i = S.toSpace w (b i) := by
  simp [basisAt]

omit [NumberField K] in
theorem basisAt_repr_toSpace {ι : Type*} [Fintype ι] (b : Module.Basis ι K W)
    (w : InfinitePlace K) (x : W) (i : ι) :
    (S.basisAt b w).repr (S.toSpace w x) i = realEmbedding K w (b.repr x i) := by
  rw [S.toSpace_eq_sum b w x]
  simp only [← S.basisAt_apply b w, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (by simp)]
  simp

section Constructions

variable [FiniteDimensional K W]

omit [NumberField K] in
/-- The map `W → E_w` takes `K`-linearly independent families to `ℝ`-linearly independent
families. -/
theorem linearIndependent_toSpace (w : InfinitePlace K) {ι : Type*} {v : ι → W}
    (hv : LinearIndependent K v) : LinearIndependent ℝ (S.toSpace w ∘ v) := by
  have hs := hv.linearIndepOn_id
  let b := Module.Basis.extend hs
  let _ : Fintype (hs.extend (Set.subset_univ _)) :=
    @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let f : ι → hs.extend (Set.subset_univ _) := fun i => ⟨v i, hs.subset_extend _ ⟨i, rfl⟩⟩
  have h := (S.basisAt b w).linearIndependent.comp f
    (fun i j hij => hv.injective (congrArg Subtype.val hij))
  convert h using 1
  funext i
  simp [b, f, Module.Basis.coe_extend]

omit [NumberField K] in
theorem toSpace_injective (w : InfinitePlace K) : Function.Injective (S.toSpace w) := by
  refine (injective_iff_map_eq_zero (S.toSpace w)).2 fun x hx => ?_
  by_contra h0
  exact (S.linearIndependent_toSpace w
    ((linearIndependent_unique_iff (v := fun _ : Unit => x)).2 h0)).ne_zero () hx

theorem toAmbient_injective : Function.Injective S.toAmbient := fun _ _ h =>
  S.toSpace_injective (Classical.arbitrary _)
    (congrArg (fun z : S.Ambient => WithLp.ofLp z (Classical.arbitrary _)) h)

theorem exists_dualFunctional (w : InfinitePlace K) (ℓ : Module.Dual K W) :
    ∃ f : S.space w →ₗ[ℝ] ℝ, ∀ x, f (S.toSpace w x) = realEmbedding K w (ℓ x) := by
  let b := Module.finBasis K W
  refine ⟨(S.basisAt b w).constr ℝ fun i => realEmbedding K w (ℓ (b i)), fun x => ?_⟩
  rw [S.toSpace_eq_sum b w x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [← S.basisAt_apply b w, map_sum, map_smul, Module.Basis.constr_basis, smul_eq_mul,
    map_mul]

/-- The functional `ℓ_w` on `E_w`: the `ℝ`-linear extension of `σ_w ∘ ℓ`. -/
def dualFunctional (w : InfinitePlace K) (ℓ : Module.Dual K W) : S.space w →ₗ[ℝ] ℝ :=
  (S.exists_dualFunctional w ℓ).choose

theorem dualFunctional_toSpace (w : InfinitePlace K) (ℓ : Module.Dual K W) (x : W) :
    S.dualFunctional w ℓ (S.toSpace w x) = realEmbedding K w (ℓ x) :=
  (S.exists_dualFunctional w ℓ).choose_spec x

/-- `ℓ_w` is determined by its values on the image of `W`. -/
theorem eq_dualFunctional {w : InfinitePlace K} {ℓ : Module.Dual K W} {f : S.space w →ₗ[ℝ] ℝ}
    (hf : ∀ x, f (S.toSpace w x) = realEmbedding K w (ℓ x)) : f = S.dualFunctional w ℓ :=
  LinearMap.ext_on_range (S.span_range w) fun x => by rw [hf, dualFunctional_toSpace]

theorem dualFunctional_add (w : InfinitePlace K) (ℓ ℓ' : Module.Dual K W) :
    S.dualFunctional w (ℓ + ℓ') = S.dualFunctional w ℓ + S.dualFunctional w ℓ' :=
  (S.eq_dualFunctional fun x => by simp [dualFunctional_toSpace]).symm

theorem dualFunctional_smul (w : InfinitePlace K) (a : K) (ℓ : Module.Dual K W) :
    S.dualFunctional w (a • ℓ) = realEmbedding K w a • S.dualFunctional w ℓ :=
  (S.eq_dualFunctional fun x => by simp [dualFunctional_toSpace]).symm

/-- The vector of `E_w` representing `ℓ_w` (Riesz), so that the norm of `ℓ_w` in the dual space
`E_w^*` is the norm of this vector. -/
def dualVector (w : InfinitePlace K) (ℓ : Module.Dual K W) : S.space w :=
  (InnerProductSpace.toDual ℝ (S.space w)).symm
    (LinearMap.toContinuousLinearMap (S.dualFunctional w ℓ))

theorem inner_dualVector_apply (w : InfinitePlace K) (ℓ : Module.Dual K W) (y : S.space w) :
    inner ℝ (S.dualVector w ℓ) y = S.dualFunctional w ℓ y := by
  simp [dualVector, InnerProductSpace.toDual_symm_apply]

theorem inner_dualVector_toSpace (w : InfinitePlace K) (ℓ : Module.Dual K W) (x : W) :
    inner ℝ (S.dualVector w ℓ) (S.toSpace w x) = realEmbedding K w (ℓ x) := by
  rw [inner_dualVector_apply, dualFunctional_toSpace]

/-- `ℓ_w` is represented by the unique vector `v` with `⟪v, x_w⟫ = σ_w(ℓ(x))` for all `x`. -/
theorem eq_dualVector {w : InfinitePlace K} {ℓ : Module.Dual K W} {v : S.space w}
    (hv : ∀ x, inner ℝ v (S.toSpace w x) = realEmbedding K w (ℓ x)) : v = S.dualVector w ℓ := by
  have h : innerₛₗ ℝ v = S.dualFunctional w ℓ := S.eq_dualFunctional fun x => by simp [hv]
  apply (InnerProductSpace.toDual ℝ (S.space w)).injective
  ext y
  simp only [dualVector, LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap',
    InnerProductSpace.toDual_apply_apply, ← h]
  rfl

theorem dualVector_add (w : InfinitePlace K) (ℓ ℓ' : Module.Dual K W) :
    S.dualVector w (ℓ + ℓ') = S.dualVector w ℓ + S.dualVector w ℓ' :=
  (S.eq_dualVector fun x => by
    simp [inner_add_left, inner_dualVector_toSpace]).symm

theorem dualVector_smul (w : InfinitePlace K) (a : K) (ℓ : Module.Dual K W) :
    S.dualVector w (a • ℓ) = realEmbedding K w a • S.dualVector w ℓ :=
  (S.eq_dualVector fun x => by
    simp [real_inner_smul_left, inner_dualVector_toSpace]).symm

/-- The dual norms on `W^* = Hom_K(W, K)`: `E_w^* ≅ E_w` via the inner product. -/
@[expose] def dual : EuclideanStructure K (Module.Dual K W) where
  space := S.space
  toSpace w :=
    { toFun := S.dualVector w
      map_add' := S.dualVector_add w
      map_smul' := S.dualVector_smul w }
  span_range w := by
    let b := Module.finBasis K W
    have hli : LinearIndependent ℝ fun i => S.dualVector w (b.dualBasis i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have := congrArg (fun y => inner ℝ y (S.toSpace w (b i))) hc
      simp only [sum_inner, real_inner_smul_left, inner_dualVector_toSpace,
        Module.Basis.dualBasis_apply_self, inner_zero_left] at this
      simpa [apply_ite, Finset.sum_ite_eq'] using this
    have htop := hli.span_eq_top_of_card_eq_finrank' (by
      rw [S.finrank_eq w, Module.finrank_eq_card_basis b]; simp)
    refine top_le_iff.mp (htop ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  finrank_eq w := by rw [S.finrank_eq w, Subspace.dual_finrank_eq]

@[simp]
theorem dual_toSpace (w : InfinitePlace K) (ℓ : Module.Dual K W) :
    S.dual.toSpace w ℓ = S.dualVector w ℓ := rfl

/-- The `ℝ`-span `W'_w` of the image of a `K`-subspace `W'` in `E_w`. -/
@[expose] def subspaceAt (W' : Submodule K W) (w : InfinitePlace K) : Submodule ℝ (S.space w) :=
  Submodule.span ℝ (S.toSpace w '' (W' : Set W))

omit [NumberField K] [FiniteDimensional K W] in
theorem toSpace_mem_subspaceAt {W' : Submodule K W} {x : W} (hx : x ∈ W') (w : InfinitePlace K) :
    S.toSpace w x ∈ S.subspaceAt W' w :=
  Submodule.subset_span ⟨x, hx, rfl⟩

omit [NumberField K] [FiniteDimensional K W] in
/-- `W'_w` is spanned by the images of a `K`-basis of `W'`. -/
theorem subspaceAt_eq_span (W' : Submodule K W) (w : InfinitePlace K) {ι : Type*} [Finite ι]
    (b : Module.Basis ι K W') :
    S.subspaceAt W' w = Submodule.span ℝ (Set.range fun i => S.toSpace w (b i)) := by
  have := Fintype.ofFinite ι
  apply le_antisymm
  · rw [subspaceAt, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have h := congrArg (fun y : W' => S.toSpace w (y : W)) (b.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, S.toSpace_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact S.toSpace_mem_subspaceAt (b i).2 w

omit [NumberField K] in
theorem finrank_subspaceAt (W' : Submodule K W) (w : InfinitePlace K) :
    Module.finrank ℝ (S.subspaceAt W' w) = Module.finrank K W' := by
  let b := Module.finBasis K W'
  rw [S.subspaceAt_eq_span W' w b, finrank_span_eq_card, Fintype.card_fin]
  exact S.linearIndependent_toSpace w (b.linearIndependent.map' W'.subtype W'.ker_subtype)

/-- The induced norms on a subspace `W'`: `W'_w ⊂ E_w`. -/
@[expose] def restrict (W' : Submodule K W) : EuclideanStructure K W' where
  space w := S.subspaceAt W' w
  toSpace w :=
    { toFun := fun x => ⟨S.toSpace w x, S.toSpace_mem_subspaceAt x.2 w⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun a x => Subtype.ext (S.toSpace_smul w a x) }
  span_range w := by
    apply Submodule.map_injective_of_injective (S.subspaceAt W' w).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    unfold subspaceAt
    congr 1
    ext y
    simp
  finrank_eq w := S.finrank_subspaceAt W' w

omit [NumberField K] in
@[simp]
theorem coe_restrict_toSpace (W' : Submodule K W) (w : InfinitePlace K) (x : W') :
    (S.subspaceAt W' w).subtype ((S.restrict W').toSpace w x) = S.toSpace w x := rfl

/-- The orthogonal projection `E_w → (W'_w)^⊥` composed with `x ↦ x_w`. -/
@[expose] def quotientToSpace (W' : Submodule K W) (w : InfinitePlace K) :
    W →ₛₗ[realEmbedding K w] (S.subspaceAt W' w)ᗮ :=
  (S.subspaceAt W' w)ᗮ.orthogonalProjectionOnto.toLinearMap.comp (S.toSpace w)

omit [NumberField K] [FiniteDimensional K W] in
theorem le_ker_quotientToSpace (W' : Submodule K W) (w : InfinitePlace K) :
    W' ≤ LinearMap.ker (S.quotientToSpace W' w) := by
  intro x hx
  simp only [LinearMap.mem_ker, quotientToSpace, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe]
  exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (S.toSpace_mem_subspaceAt hx w)

/-- The norms on `W'' = W/W'` obtained by identifying `W''_w = E_w / W'_w` with the orthogonal
complement of `W'_w` in `E_w`. -/
@[expose] def quotient (W' : Submodule K W) : EuclideanStructure K (W ⧸ W') where
  space w := (S.subspaceAt W' w)ᗮ
  toSpace w := W'.liftQ (S.quotientToSpace W' w) (S.le_ker_quotientToSpace W' w)
  span_range w := by
    have hr : Set.range (W'.liftQ (S.quotientToSpace W' w) (S.le_ker_quotientToSpace W' w)) =
        (S.subspaceAt W' w)ᗮ.orthogonalProjectionOnto '' Set.range (S.toSpace w) := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W' q
        exact ⟨S.toSpace w x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hs := Submodule.span_image (s := Set.range (S.toSpace w))
      ((S.subspaceAt W' w)ᗮ.orthogonalProjectionOnto : S.space w →ₗ[ℝ] (S.subspaceAt W' w)ᗮ)
    rw [ContinuousLinearMap.coe_coe] at hs
    rw [hr, hs, S.span_range w, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨v, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  finrank_eq w := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (S.subspaceAt W' w)
    have h2 := Submodule.finrank_quotient_add_finrank W'
    rw [S.finrank_subspaceAt, S.finrank_eq] at h1
    change Module.finrank ℝ (S.subspaceAt W' w)ᗮ = _
    omega

omit [NumberField K] in
@[simp]
theorem quotient_toSpace_mk (W' : Submodule K W) (w : InfinitePlace K) (x : W) :
    (S.quotient W').toSpace w (Submodule.Quotient.mk x) = S.quotientToSpace W' w x := rfl

end Constructions

/-- The Euclidean structure on `K` with `x_w = c_w σ_w(x) ∈ ℝ`, i.e. norms `c_w |σ_w(·)|`. -/
def scaledEmbedding (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) : EuclideanStructure K K where
  space _ := ℝ
  toSpace w :=
    { toFun := fun x => c w * realEmbedding K w x
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun a x => by simp only [smul_eq_mul, map_mul]; ring }
  span_range w := by
    refine top_le_iff.mp fun y _ => ?_
    have h : c w * realEmbedding K w 1 ∈ Submodule.span ℝ (Set.range fun x : K =>
        c w * realEmbedding K w x) := Submodule.subset_span ⟨1, rfl⟩
    have := Submodule.smul_mem _ (y / c w) h
    rwa [map_one, mul_one, smul_eq_mul, div_mul_cancel₀ _ (hc w)] at this
  finrank_eq := by simp


end EuclideanStructure

end Formalization
