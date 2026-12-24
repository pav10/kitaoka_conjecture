/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
public import KitaokaConjecture.Analytic.LatticeProjection
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Covolumes of the sublattice and the quotient lattice

For a metrized lattice `Λ` in `W` and a subspace `W'`, the space `W'_∞ = ⊕_w W'_w` of
`Λ' = Λ ∩ W'` is identified isometrically with a subspace `V` of `W_∞`, and the space
`W''_∞ = ⊕_w (W'_w)^⊥` of the image `Λ''` of `Λ` in `W/W'` with `Vᗮ`. Under these identifications
the image of `Λ'` is `Λ_∞ ∩ V` and the image of `Λ''` is the orthogonal projection of `Λ_∞` onto
`Vᗮ`. Hence `vol(Λ) = vol(Λ') vol(Λ'')` (`MetrizedLattice.covolume_eq_mul`), the volume part of
[KKOY, Lemma 7.1(b)].
-/

public section

noncomputable section

open NumberField MeasureTheory

namespace Formalization

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

namespace EuclideanStructure

attribute [local instance] Classical.propDecidable

variable {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)

theorem inner_eq_sum (y z : S.Ambient) :
    inner ℝ y z = ∑ w, inner ℝ (S.proj w y) (S.proj w z) := by
  exact PiLp.inner_apply (𝕜 := ℝ) (f := S.space) y z

theorem norm_sq_eq_sum (y : S.Ambient) : ‖y‖ ^ 2 = ∑ w, ‖S.proj w y‖ ^ 2 := by
  exact PiLp.norm_sq_eq_of_L2 S.space y

omit [NumberField K] in
theorem ext_proj {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    {y z : S.Ambient} (h : ∀ w, S.proj w y = S.proj w z) : y = z := by
  exact WithLp.ofLp_injective 2 (funext h)

/-- The vector of `W_∞` with component `u` at `w` and `0` elsewhere. -/
def single (w : InfinitePlace K) (u : S.space w) : S.Ambient :=
  WithLp.toLp 2 (Pi.single w u)

omit [NumberField K] in
theorem proj_single {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    (w w' : InfinitePlace K) (u : S.space w) :
    S.proj w' (S.single w u) = Pi.single (M := S.space) w u w' := (rfl)

theorem inner_single (w : InfinitePlace K) (u : S.space w) (z : S.Ambient) :
    inner ℝ (S.single w u) z = inner ℝ u (S.proj w z) := by
  rw [inner_eq_sum, Finset.sum_eq_single w (fun w' _ hw' => by
    rw [proj_single, Pi.single_eq_of_ne hw', inner_zero_left]) (by simp), proj_single,
    Pi.single_eq_same]

/-- Assemble a vector of `W_∞` from its components. -/
def mkAmbient (f : ∀ w, S.space w) : S.Ambient := WithLp.toLp 2 f

omit [NumberField K] in
theorem proj_mkAmbient {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    (f : ∀ w, S.space w) (w : InfinitePlace K) :
    S.proj w (S.mkAmbient f) = f w := (rfl)

/-- A family of subspaces `U_w ⊂ E_w` gives the subspace `⊕_w U_w` of `W_∞`. -/
def piSubspace (U : ∀ w, Submodule ℝ (S.space w)) : Submodule ℝ S.Ambient :=
  ⨅ w, (U w).comap (S.proj w)

omit [NumberField K] in
theorem mem_piSubspace {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] (S : EuclideanStructure K W)
    {U : ∀ w, Submodule ℝ (S.space w)} {z : S.Ambient} :
    z ∈ S.piSubspace U ↔ ∀ w, S.proj w z ∈ U w := by
  simp [piSubspace, Submodule.mem_iInf]

theorem orthogonal_piSubspace (U : ∀ w, Submodule ℝ (S.space w)) :
    (S.piSubspace U)ᗮ = S.piSubspace fun w => (U w)ᗮ := by
  ext z
  rw [mem_piSubspace, Submodule.mem_orthogonal]
  constructor
  · intro h w
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← inner_single]
    refine h _ (S.mem_piSubspace.2 fun w' => ?_)
    rw [proj_single]
    by_cases hw : w' = w
    · subst hw
      simpa using hu
    · rw [Pi.single_eq_of_ne hw]
      exact (U w').zero_mem
  · intro h v hv
    rw [inner_eq_sum]
    exact Finset.sum_eq_zero fun w _ =>
      (Submodule.mem_orthogonal _ _).1 (h w) _ (S.mem_piSubspace.1 hv w)

/-- The inclusion `⊕_w U_w → W_∞` of the `ℓ²` sum of subspaces `U_w ⊂ E_w`. -/
def piInclusion (U : ∀ w, Submodule ℝ (S.space w)) : PiLp 2 (fun w => U w) →ₗᵢ[ℝ] S.Ambient where
  toFun z := S.mkAmbient fun w => (WithLp.ofLp z w : S.space w)
  map_add' y z := S.ext_proj fun w => by simp [proj_mkAmbient]
  map_smul' c z := S.ext_proj fun w => by
    simp only [proj_mkAmbient, WithLp.ofLp_smul, Pi.smul_apply, Submodule.coe_smul,
      RingHom.id_apply]
    rfl
  norm_map' z := by
    change ‖S.mkAmbient fun w => (WithLp.ofLp z w : S.space w)‖ = ‖z‖
    have h1 := S.norm_sq_eq_sum (S.mkAmbient fun w => (WithLp.ofLp z w : S.space w))
    have h2 := PiLp.norm_sq_eq_of_L2 (fun w => U w) z
    simp only [proj_mkAmbient, Submodule.norm_coe] at h1
    rw [← h2] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem proj_piInclusion (U : ∀ w, Submodule ℝ (S.space w)) (z : PiLp 2 (fun w => U w))
    (w : InfinitePlace K) : S.proj w (S.piInclusion U z) = (WithLp.ofLp z w : S.space w) := (rfl)

theorem range_piInclusion (U : ∀ w, Submodule ℝ (S.space w)) :
    LinearMap.range (S.piInclusion U).toLinearMap = S.piSubspace U := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact S.mem_piSubspace.2 fun w => by
      rw [LinearIsometry.coe_toLinearMap, proj_piInclusion]
      exact (WithLp.ofLp z w).2
  · intro hy
    refine ⟨WithLp.toLp 2 fun w => ⟨S.proj w y, S.mem_piSubspace.1 hy w⟩, S.ext_proj fun w => ?_⟩
    rw [LinearIsometry.coe_toLinearMap, proj_piInclusion]

/-- `⊕_w U_w ≃ₗᵢ piSubspace U`. -/
def piSubspaceEquiv (U : ∀ w, Submodule ℝ (S.space w)) :
    PiLp 2 (fun w => U w) ≃ₗᵢ[ℝ] S.piSubspace U :=
  (S.piInclusion U).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (S.range_piInclusion U))

theorem coe_piSubspaceEquiv (U : ∀ w, Submodule ℝ (S.space w)) (z : PiLp 2 (fun w => U w)) :
    (S.piSubspaceEquiv U z : S.Ambient) = S.piInclusion U z := (rfl)

/-- The orthogonal projection onto `⊕_w U_w^⊥` is computed componentwise. -/
theorem coe_orthogonalProjectionOnto_piSubspace (U : ∀ w, Submodule ℝ (S.space w)) (y : S.Ambient) :
    ((S.piSubspace U)ᗮ.orthogonalProjectionOnto y : S.Ambient) =
      S.mkAmbient fun w => ((U w)ᗮ.orthogonalProjectionOnto (S.proj w y) : S.space w) := by
  rw [← Submodule.starProjection_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun z hz => ?_
  · rw [orthogonal_piSubspace, mem_piSubspace]
    exact fun w => by rw [proj_mkAmbient]; exact Submodule.coe_mem _
  · rw [orthogonal_piSubspace, mem_piSubspace] at hz
    rw [inner_eq_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_sub, proj_mkAmbient]
    have hmem : S.proj w y - ((U w)ᗮ.orthogonalProjectionOnto (S.proj w y) : S.space w) ∈ U w := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := (U w)ᗮ) (S.proj w y)
      rwa [Submodule.orthogonal_orthogonal, Submodule.starProjection_apply] at this
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).1 (hz w) _ hmem

section Lattice

variable [FiniteDimensional K W]

omit [NumberField K] in
/-- `x_w ∈ W'_w` only if `x ∈ W'`. -/
theorem mem_of_toSpace_mem_subspaceAt {W' : Submodule K W} {x : W} {w : InfinitePlace K}
    (h : S.toSpace w x ∈ S.subspaceAt W' w) : x ∈ W' := by
  by_contra hx
  have hlt : W' < W' ⊔ K ∙ x := lt_of_le_of_ne le_sup_left fun heq =>
    hx (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hle : S.subspaceAt (W' ⊔ K ∙ x) w ≤ S.subspaceAt W' w := by
    rw [subspaceAt, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, S.toSpace_smul]
    exact add_mem (S.toSpace_mem_subspaceAt hy' w) (Submodule.smul_mem _ _ h)
  have := Submodule.finrank_mono hle
  rw [S.finrank_subspaceAt, S.finrank_subspaceAt] at this
  exact absurd this (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))

/-- `W'_∞ = ⊕_w W'_w ⊂ W_∞`. -/
def ambientSubspace (W' : Submodule K W) : Submodule ℝ S.Ambient :=
  S.piSubspace fun w => S.subspaceAt W' w

/-- The identification of `⊕_w W'_w` with `W'_∞ ⊂ W_∞`. -/
def restrictAmbientEquiv (W' : Submodule K W) :
    (S.restrict W').Ambient ≃ₗᵢ[ℝ] S.ambientSubspace W' :=
  S.piSubspaceEquiv fun w => S.subspaceAt W' w

theorem coe_restrictAmbientEquiv_toAmbient (W' : Submodule K W) (x : W') :
    (S.restrictAmbientEquiv W' ((S.restrict W').toAmbient x) : S.Ambient) =
      S.toAmbient (x : W) := S.ext_proj fun _ => rfl

/-- The identification of `⊕_w (W'_w)^⊥` with `(W'_∞)^⊥`. -/
def quotientAmbientEquiv (W' : Submodule K W) :
    (S.quotient W').Ambient ≃ₗᵢ[ℝ] (S.ambientSubspace W')ᗮ :=
  (S.piSubspaceEquiv fun w => (S.subspaceAt W' w)ᗮ).trans
    (LinearIsometryEquiv.ofEq _ _ (S.orthogonal_piSubspace _).symm)

theorem quotientAmbientEquiv_toAmbient (W' : Submodule K W) (x : W) :
    S.quotientAmbientEquiv W' ((S.quotient W').toAmbient (Submodule.Quotient.mk x)) =
      (S.ambientSubspace W')ᗮ.orthogonalProjectionOnto (S.toAmbient x) := by
  apply Subtype.ext
  refine (S.ext_proj fun _ => ?_).trans
    (S.coe_orthogonalProjectionOnto_piSubspace (fun w => S.subspaceAt W' w) _).symm
  rfl

end Lattice

end EuclideanStructure

namespace MetrizedLattice

open EuclideanStructure EuclideanLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W) (W' : Submodule K W)

/-- The identification of `(W')_∞` with `W'_∞ ⊂ W_∞`. -/
def restrictAmbientEquiv : (Λ.restrict W').Ambient ≃ₗᵢ[ℝ] Λ.ambientSubspace W' :=
  Λ.toEuclideanStructure.restrictAmbientEquiv W'

theorem coe_restrictAmbientEquiv_toAmbient (x : W') :
    (Λ.restrictAmbientEquiv W' ((Λ.restrict W').toAmbient x) : Λ.Ambient) = Λ.toAmbient (x : W) :=
  Λ.toEuclideanStructure.coe_restrictAmbientEquiv_toAmbient W' x

/-- The identification of `(W/W')_∞` with `(W'_∞)^⊥ ⊂ W_∞`. -/
def quotientAmbientEquiv : (Λ.quotient W').Ambient ≃ₗᵢ[ℝ] (Λ.ambientSubspace W')ᗮ :=
  Λ.toEuclideanStructure.quotientAmbientEquiv W'

theorem quotientAmbientEquiv_toAmbient (x : W) :
    Λ.quotientAmbientEquiv W' ((Λ.quotient W').toAmbient (Submodule.Quotient.mk x)) =
      (Λ.ambientSubspace W')ᗮ.orthogonalProjectionOnto (Λ.toAmbient x) :=
  Λ.toEuclideanStructure.quotientAmbientEquiv_toAmbient W' x

theorem mem_restrict_image_iff (z : (Λ.restrict W').Ambient) :
    z ∈ (Λ.restrict W').image ↔ (Λ.restrictAmbientEquiv W' z : Λ.Ambient) ∈ Λ.image := by
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (Λ.restrict W').mem_image.1 hz
    rw [coe_restrictAmbientEquiv_toAmbient]
    exact Λ.toAmbient_mem_image hx
  · intro hz
    obtain ⟨x, hx, hxz⟩ := Λ.mem_image.1 hz
    have hxW : x ∈ W' := by
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      refine Λ.mem_of_toSpace_mem_subspaceAt (w := w) ?_
      rw [← proj_toAmbient, hxz]
      exact Λ.mem_piSubspace.1 (Λ.restrictAmbientEquiv W' z).2 w
    refine (Λ.restrict W').mem_image.2 ⟨⟨x, hxW⟩, hx, ?_⟩
    apply (Λ.restrictAmbientEquiv W').injective
    apply Subtype.ext
    rw [coe_restrictAmbientEquiv_toAmbient]
    exact hxz

theorem span_image_inter :
    Submodule.span ℝ ((Λ.image : Set Λ.Ambient) ∩ Λ.ambientSubspace W') =
      Λ.ambientSubspace W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    exact Set.inter_subset_right
  · intro v hv
    have hz : (Λ.restrictAmbientEquiv W').symm ⟨v, hv⟩ ∈
        Submodule.span ℝ ((Λ.restrict W').image : Set (Λ.restrict W').Ambient) := by
      rw [(IsZLattice.span_top : Submodule.span ℝ
        ((Λ.restrict W').image : Set (Λ.restrict W').Ambient) = ⊤)]
      exact Submodule.mem_top
    have key : ∀ z ∈ Submodule.span ℝ ((Λ.restrict W').image : Set (Λ.restrict W').Ambient),
        (Λ.restrictAmbientEquiv W' z : Λ.Ambient) ∈
          Submodule.span ℝ ((Λ.image : Set Λ.Ambient) ∩ Λ.ambientSubspace W') := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        exact Submodule.subset_span
          ⟨(Λ.mem_restrict_image_iff W' z).1 hz, (Λ.restrictAmbientEquiv W' z).2⟩
      | zero => simp
      | add y z _ _ hy hz =>
        rw [map_add, Submodule.coe_add]
        exact add_mem hy hz
      | smul c z _ hz =>
        rw [map_smul, Submodule.coe_smul]
        exact Submodule.smul_mem _ c hz
    simpa using key _ hz

theorem covolume_restrict :
    (Λ.restrict W').covolume = ZLattice.covolume (inter Λ.image (Λ.ambientSubspace W')) := by
  have := isZLattice_inter Λ.image (Λ.ambientSubspace W') (Λ.span_image_inter W')
  let Φ := Λ.restrictAmbientEquiv W'
  have h := ZLattice.covolume_comap (inter Λ.image (Λ.ambientSubspace W')) volume volume
    (e := Φ.toContinuousLinearEquiv) Φ.measurePreserving
  have himage : (Λ.restrict W').image = ZLattice.comap ℝ (inter Λ.image (Λ.ambientSubspace W'))
      Φ.toContinuousLinearEquiv.toLinearMap := by
    apply SetLike.coe_injective
    rw [ZLattice.coe_comap]
    ext z
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, Λ.mem_restrict_image_iff W' z]
    exact (mem_inter _ _).symm
  rw [covolume, himage, h]

theorem covolume_quotient :
    (Λ.quotient W').covolume = ZLattice.covolume (proj Λ.image (Λ.ambientSubspace W')) := by
  have := discreteTopology_proj Λ.image (Λ.ambientSubspace W') (Λ.span_image_inter W')
  have := isZLattice_proj Λ.image (Λ.ambientSubspace W') (Λ.span_image_inter W')
  let Φ := Λ.quotientAmbientEquiv W'
  have h := ZLattice.covolume_comap (proj Λ.image (Λ.ambientSubspace W')) volume volume
    (e := Φ.toContinuousLinearEquiv) Φ.measurePreserving
  have himage : (Λ.quotient W').image = ZLattice.comap ℝ (proj Λ.image (Λ.ambientSubspace W'))
      Φ.toContinuousLinearEquiv.toLinearMap := by
    apply SetLike.coe_injective
    rw [ZLattice.coe_comap]
    ext z
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe]
    change z ∈ (Λ.quotient W').image ↔ Φ z ∈ proj Λ.image (Λ.ambientSubspace W')
    rw [mem_proj]
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (Λ.quotient W').mem_image.1 hz
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨Λ.toAmbient x, Λ.toAmbient_mem_image hx,
        (Λ.quotientAmbientEquiv_toAmbient W' x).symm⟩
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨x, hx, rfl⟩ := Λ.mem_image.1 hy
      refine (Λ.quotient W').mem_image.2 ⟨Submodule.Quotient.mk x, ⟨x, hx, rfl⟩, ?_⟩
      apply Φ.injective
      rw [← hyz]
      exact Λ.quotientAmbientEquiv_toAmbient W' x
  rw [covolume, himage, h]

/-- `vol(Λ) = vol(Λ') vol(Λ'')` [KKOY, proof of Lemma 7.1(b)]. -/
theorem covolume_eq_mul : Λ.covolume = (Λ.restrict W').covolume * (Λ.quotient W').covolume := by
  rw [covolume_restrict, covolume_quotient, covolume]
  exact covolume_eq_covolume_inter_mul_covolume_proj _ _ (Λ.span_image_inter W')

end MetrizedLattice

end Formalization

