/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.LatticeBasics
public import KitaokaConjecture.External
public import KitaokaConjecture.Analytic.Duality
import KitaokaConjecture.Analytic.GaussianMass
import all KitaokaConjecture.Analytic.Duality

/-!
# Theta series of the duals of a sublattice and a quotient

[KKOY, Lemma 7.1(b)]: for a nonzero proper subspace `W'`, with `Λ' = Λ ∩ W'` and `Λ''` the image of
`Λ` in `W/W'` (`W''_w` identified with the orthogonal complement of `W'_w`),
`Θ_{Λ^∨}(q, u) ≤ Θ_{Λ'^∨}(q, u) Θ_{Λ''^∨}(q, u)`, deduced from [RS, Lemma 2.3]
(`gaussianMass_le_mul`). The volume part
`ν(Λ) = ν(Λ') ν(Λ'')` is `MetrizedLattice.normalizedCovolume_eq_mul`.

Following [KKOY], `Λ^∨` is regarded as the dual lattice of `Λ` in `W_∞` (via `dualToAmbient`),
rescaled on each `E_w` by `u_w`; [RS, Lemma 2.3] is applied with the parameter `s = q⁻¹` to the
subspace `V = ⊕_w (W'_w)^⊥` of the functionals vanishing on `W'_∞`. The vectors of the rescaled
lattice in `V` are the images of `Λ''^∨`, and the orthogonal projection onto `V^⊥ = W'_∞` maps the
rescaled lattice into the image of `Λ'^∨` (restriction of functionals to `W'`).
-/

public section

noncomputable section

open NumberField
open scoped RealInnerProductSpace

namespace Formalization

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

namespace EuclideanStructure

variable {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (S : EuclideanStructure K W)

theorem proj_dualToAmbient (ℓ : Module.Dual K W) (w : InfinitePlace K) :
    S.proj w (S.dualToAmbient ℓ) = S.dualVector w ℓ := (rfl)

/-- A functional vanishing on `W'` is represented at `w` by a vector orthogonal to `W'_w`. -/
theorem dualVector_mem_orthogonal_subspaceAt {W' : Submodule K W} {ℓ : Module.Dual K W}
    (h : ∀ x ∈ W', ℓ x = 0) (w : InfinitePlace K) :
    S.dualVector w ℓ ∈ (S.subspaceAt W' w)ᗮ := by
  have hle : S.subspaceAt W' w ≤ LinearMap.ker (innerₛₗ ℝ (S.dualVector w ℓ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [S.inner_dualVector_toSpace, h x hx]
  exact (Submodule.mem_orthogonal' _ _).2 fun v hv => by simpa using hle hv

/-- If `ℓ_w` is orthogonal to `W'_w` for one place `w`, then `ℓ` vanishes on `W'`. -/
theorem eq_zero_of_dualVector_mem_orthogonal {W' : Submodule K W} {ℓ : Module.Dual K W}
    {w : InfinitePlace K} (h : S.dualVector w ℓ ∈ (S.subspaceAt W' w)ᗮ) {x : W} (hx : x ∈ W') :
    ℓ x = 0 := by
  have h1 := (Submodule.mem_orthogonal' _ _).1 h _ (S.toSpace_mem_subspaceAt hx w)
  rw [S.inner_dualVector_toSpace] at h1
  exact (realEmbedding K w).injective (h1.trans (map_zero _).symm)

/-- With `W''_w` identified with `(W'_w)^⊥ ⊂ E_w`, a functional `ℓ` on `W/W'` and its pullback
to `W` are represented by the same vector. -/
theorem coe_quotient_dualVector (W' : Submodule K W) (w : InfinitePlace K)
    (ℓ : Module.Dual K (W ⧸ W')) :
    (S.subspaceAt W' w)ᗮ.subtype ((S.quotient W').dualVector w ℓ) =
      S.dualVector w (ℓ.comp W'.mkQ) := by
  refine S.eq_dualVector fun x => ?_
  let g : (S.subspaceAt W' w)ᗮ := (S.quotient W').dualVector w ℓ
  have h := (S.quotient W').inner_dualVector_toSpace w ℓ (Submodule.Quotient.mk x)
  have h2 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right g (S.toSpace w x)
  change ⟪(g : S.space w), S.toSpace w x⟫ = _
  rw [real_inner_comm, ← h2, real_inner_comm]
  exact h

/-- The restriction of `ℓ` to `W'` is represented at `w` by the orthogonal projection of `ℓ_w`
onto `W'_w`. -/
theorem coe_restrict_dualVector (W' : Submodule K W) (w : InfinitePlace K)
    (ℓ : Module.Dual K W) :
    (S.subspaceAt W' w).subtype ((S.restrict W').dualVector w (ℓ.comp W'.subtype)) =
      (S.subspaceAt W' w).starProjection (S.dualVector w ℓ) := by
  rw [Submodule.starProjection_apply]
  have h : (S.subspaceAt W' w).orthogonalProjectionOnto (S.dualVector w ℓ) =
      (S.restrict W').dualVector w (ℓ.comp W'.subtype) := by
    refine (S.restrict W').eq_dualVector fun x => ?_
    have h2 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (((S.restrict W').toSpace w x : S.subspaceAt W' w)) (S.dualVector w ℓ)
    refine h2.trans ?_
    exact S.inner_dualVector_toSpace w ℓ x
  rw [← h, Submodule.subtype_apply]

end EuclideanStructure

namespace MetrizedLattice

open EuclideanStructure

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-- [KKOY, Lemma 7.1(b)]: `Θ_{Λ^∨}(q, u) ≤ Θ_{Λ'^∨}(q, u) Θ_{Λ''^∨}(q, u)` for `Λ' = Λ ∩ W'` and
`Λ''` the image of `Λ` in `W/W'`. The manuscript's assumption that `W'` is nonzero and proper is
kept in the statement; the argument does not use it. -/
theorem theta_dual_le_mul
    (W' : Submodule K W) (_h0 : W' ≠ ⊥) (_h1 : W' ≠ ⊤) {q : ℝ} (hq : 0 < q)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    Λ.dual.theta q u ≤ (Λ.restrict W').dual.theta q u * (Λ.quotient W').dual.theta q u := by
  classical
  have hu0 : ∀ w, u w ≠ 0 := fun w => (hu.1 w).ne'
  -- the rescaling `φ` of `W_∞` by `u_w` on `E_w`
  let φ : Λ.Ambient ≃L[ℝ] Λ.Ambient := Λ.scale u hu0
  have hφ : ∀ y w, Λ.proj w (φ y) = u w • Λ.proj w y := fun _ _ => rfl
  have hφn : ∀ y, ‖φ y‖ ^ 2 = ∑ w, u w ^ 2 * ‖Λ.proj w y‖ ^ 2 := fun y =>
    norm_sq_blockScale u hu0 y
  -- the Gaussian weight with parameter `s = q⁻¹`
  let g : Λ.Ambient → ℝ := fun y => Real.exp (-(Real.pi * ‖y‖ ^ 2) / q⁻¹ ^ 2)
  have hg : ∀ y, g (φ y) = Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.proj w y‖ ^ 2) := by
    intro y
    simp only [g, hφn, inv_pow, div_inv_eq_mul]
    ring_nf
  -- the rescaled image `L` of `Λ^∨` in `W_∞`
  let L : Submodule ℤ Λ.Ambient :=
    ZLattice.comap ℝ (dualLattice Λ.image) (φ.symm : Λ.Ambient →ₗ[ℝ] Λ.Ambient)
  have hLd : DiscreteTopology L := inferInstance
  let f : Λ.dual.lattice → Λ.Ambient := fun ℓ => φ (Λ.dualToAmbient ℓ)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Λ.dualToAmbient_injective (φ.injective h))
  have hL : (L : Set Λ.Ambient) = Set.range f := by
    ext y
    constructor
    · intro hy
      obtain ⟨ℓ, hℓ, h⟩ := Λ.exists_dualToAmbient_eq (y := φ.symm y) hy
      exact ⟨⟨ℓ, hℓ⟩, by simp [f, h]⟩
    · rintro ⟨ℓ, rfl⟩
      change φ.symm (φ _) ∈ dualLattice Λ.image
      rw [φ.symm_apply_apply]
      exact Λ.dualToAmbient_mem_dualLattice ℓ.2
  have hθ : Λ.dual.theta q u = ∑' ℓ, g (f ℓ) := tsum_congr fun ℓ => by rw [hg]; rfl
  -- the functionals vanishing on `W'_∞`
  let V : Submodule ℝ Λ.Ambient := Λ.piSubspace fun w => (Λ.subspaceAt W' w)ᗮ
  have hV : ∀ ℓ : Module.Dual K W, φ (Λ.dualToAmbient ℓ) ∈ V ↔ ∀ x ∈ W', ℓ x = 0 := by
    intro ℓ
    rw [mem_piSubspace]
    constructor
    · intro h x hx
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have h' := h w
      rw [hφ, proj_dualToAmbient, Submodule.smul_mem_iff _ (hu0 w)] at h'
      exact Λ.eq_zero_of_dualVector_mem_orthogonal h' hx
    · intro h w
      rw [hφ, proj_dualToAmbient]
      exact Submodule.smul_mem _ _ (Λ.dualVector_mem_orthogonal_subspaceAt h w)
  -- `Λ''^∨` and its rescaled image in `V`
  have hmemQ : ∀ ℓ : (Λ.quotient W').dual.lattice, (ℓ : Module.Dual K (W ⧸ W')).comp W'.mkQ ∈
      Λ.dual.lattice := fun ℓ x hx => ℓ.2 _ ⟨x, hx, rfl⟩
  let f'' : (Λ.quotient W').dual.lattice → Λ.Ambient := fun ℓ => f ⟨_, hmemQ ℓ⟩
  have hf'' : Function.Injective f'' := by
    intro a b h
    have h' := congrArg Subtype.val (hf h)
    exact Subtype.ext ((LinearMap.cancel_right (Submodule.mkQ_surjective W')).1 h')
  have hLV : (L : Set Λ.Ambient) ∩ V = Set.range f'' := by
    rw [hL]
    ext y
    constructor
    · rintro ⟨⟨ℓ, rfl⟩, hy⟩
      have h0 := (hV ℓ).1 hy
      have hle : W' ≤ LinearMap.ker (ℓ : Module.Dual K W) := fun x hx => h0 x hx
      have hmem : W'.liftQ (ℓ : Module.Dual K W) hle ∈ (Λ.quotient W').dual.lattice := by
        rintro _ ⟨x, hx, rfl⟩
        exact ℓ.2 x hx
      refine ⟨⟨_, hmem⟩, ?_⟩
      simp only [f'', Submodule.liftQ_mkQ]
    · rintro ⟨ℓ, rfl⟩
      refine ⟨⟨_, rfl⟩, (hV _).2 fun x hx => ?_⟩
      change (ℓ : Module.Dual K (W ⧸ W')) (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero W').2 hx, map_zero]
  have hθ'' : (Λ.quotient W').dual.theta q u = ∑' ℓ, g (f'' ℓ) := by
    refine tsum_congr fun ℓ => ?_
    rw [hg]
    congr 4
    funext w
    rw [proj_dualToAmbient, ← Λ.coe_quotient_dualVector W' w ℓ]
    rfl
  -- `L ∩ V` spans `V`
  let ψ : (Λ.quotient W').dual.Ambient →ₗ[ℝ] Λ.Ambient :=
    (φ : Λ.Ambient →ₗ[ℝ] Λ.Ambient) ∘ₗ
      (Λ.piInclusion fun w => (Λ.subspaceAt W' w)ᗮ).toLinearMap
  have hψ : ∀ ℓ : (Λ.quotient W').dual.lattice,
      ψ ((Λ.quotient W').dual.toAmbient ℓ) = f'' ℓ := by
    intro ℓ
    refine Λ.ext_proj fun w => ?_
    change Λ.proj w (φ _) = Λ.proj w (φ _)
    rw [hφ, hφ]
    congr 1
    refine (Λ.proj_piInclusion _ _ w).trans ?_
    rw [proj_dualToAmbient, ← Λ.coe_quotient_dualVector W' w ℓ]
    rfl
  have hspan : Submodule.span ℝ ((L : Set Λ.Ambient) ∩ V) = V := by
    refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) ?_
    intro y hy
    have hyψ : y ∈ LinearMap.range ψ := by
      refine ⟨WithLp.toLp 2 fun w => ⟨(u w)⁻¹ • Λ.proj w y,
        Submodule.smul_mem _ _ (Λ.mem_piSubspace.1 hy w)⟩, Λ.ext_proj fun w => ?_⟩
      change Λ.proj w (φ _) = _
      rw [hφ]
      refine (congrArg (u w • ·) (Λ.proj_piInclusion _ _ w)).trans ?_
      exact smul_inv_smul₀ (hu0 w) _
    rw [LinearMap.range_eq_map, ← IsZLattice.span_top (K := ℝ) (L := (Λ.quotient W').dual.image),
      Submodule.map_span] at hyψ
    refine Submodule.span_mono ?_ hyψ
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := (Λ.quotient W').dual.mem_image.1 hz
    rw [hLV]
    exact ⟨⟨ℓ, hℓ⟩, (hψ ⟨ℓ, hℓ⟩).symm⟩
  -- the projection onto `V^⊥ = W'_∞` and the restriction to `W'`
  let res : Λ.dual.lattice → (Λ.restrict W').dual.lattice := fun ℓ =>
    ⟨(ℓ : Module.Dual K W).comp W'.subtype, fun x hx => ℓ.2 (x : W) hx⟩
  let f' : (Λ.restrict W').dual.lattice → Λ.Ambient := fun ℓ =>
    φ (Λ.piInclusion (fun w => Λ.subspaceAt W' w) ((Λ.restrict W').dualToAmbient ℓ))
  have hf' : Function.Injective f' := fun a b h => Subtype.ext
    ((Λ.restrict W').dualToAmbient_injective ((Λ.piInclusion _).injective (φ.injective h)))
  have hpr : ∀ ℓ, Vᗮ.starProjection (f ℓ) = f' (res ℓ) := by
    intro ℓ
    refine Λ.ext_proj fun w => ?_
    rw [show V = Λ.piSubspace (fun w => (Λ.subspaceAt W' w)ᗮ) from rfl,
      Submodule.starProjection_apply, coe_orthogonalProjectionOnto_piSubspace, proj_mkAmbient,
      ← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    change (Λ.subspaceAt W' w).starProjection (Λ.proj w (φ _)) = Λ.proj w (φ _)
    rw [hφ, hφ, map_smul, proj_dualToAmbient]
    congr 1
    symm
    refine (Λ.proj_piInclusion _ _ w).trans ?_
    exact Λ.coe_restrict_dualVector W' w ℓ
  have hprS : Vᗮ.starProjection '' (L : Set Λ.Ambient) =
      Set.range fun x : Set.range res => f' x := by
    rw [hL, ← Set.range_comp]
    have h : Vᗮ.starProjection ∘ f = f' ∘ res := funext hpr
    rw [h, Set.range_comp, Set.image_eq_range]
  have hθ'pt : ∀ ℓ : (Λ.restrict W').dual.lattice,
      Real.exp (-Real.pi * q ^ 2 *
        ∑ w, u w ^ 2 * ‖(Λ.restrict W').dual.toSpace w (ℓ : Module.Dual K W')‖ ^ 2) =
      g (f' ℓ) := by
    intro ℓ
    rw [hg]
    congr 4
    funext w
    congr 2
    exact (congrArg (‖·‖) (Λ.proj_piInclusion (fun w => Λ.subspaceAt W' w)
      ((Λ.restrict W').dualToAmbient (ℓ : Module.Dual K W')) w)).symm
  have hθ' : (Λ.restrict W').dual.theta q u = ∑' ℓ, g (f' ℓ) := tsum_congr hθ'pt
  have hsum' : Summable fun ℓ => g (f' ℓ) :=
    ((Λ.restrict W').dual.summable_theta hq hu.1).congr hθ'pt
  have hle' : ∑' x : Set.range res, g (f' x) ≤ ∑' ℓ, g (f' ℓ) :=
    Summable.tsum_subtype_le (fun ℓ => g (f' ℓ)) (Set.range res)
      (fun _ => (Real.exp_pos _).le) hsum'
  -- [RS, Lemma 2.3] with `s = q⁻¹`
  have key : ∑' y : (L : Set Λ.Ambient), g y ≤
      (∑' y : ((L : Set Λ.Ambient) ∩ V : Set Λ.Ambient), g y) *
        ∑' y : (Vᗮ.starProjection '' (L : Set Λ.Ambient)), g y :=
    gaussianMass_le_mul Λ.Ambient L hLd V hspan q⁻¹ (inv_pos.2 hq)
  rw [hLV, hprS, tsum_range _ (fun a b h => Subtype.ext (hf' h)), tsum_range _ hf'', hL,
    tsum_range _ hf] at key
  rw [hθ, hθ', hθ'']
  exact key.trans ((mul_le_mul_of_nonneg_left hle'
    (tsum_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (mul_comm _ _))

end MetrizedLattice

end Formalization
