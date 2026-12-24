/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
public import KitaokaConjecture.Analytic.PoissonSummation
public import KitaokaConjecture.TraceNorm
public import KitaokaConjecture.Analytic.LatticeRescale
import Mathlib.Algebra.Module.LinearMap.Rat
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# The dual of a metrized lattice as a dual lattice in `W_∞`

[KKOY, §7]: for a metrized lattice `Λ` in `W`, the map `ℓ ↦ (ℓ_w)_w` identifies `Λ^∨` with the
dual lattice of the image of `Λ` in `W_∞` (`MetrizedLattice.dualLattice_image`). The proof uses
`⟪(ℓ_w)_w, (x_w)_w⟫ = ∑_w σ_w(ℓ(x)) = Tr(ℓ(x))`, the nondegeneracy of the trace form, and the fact
that `Tr(ℓ(Λ)) ⊂ ℤ` if and only if `ℓ(Λ) ⊂ 𝔡⁻¹`, as `ℓ(Λ)` is an `𝓞 K`-module.

We also record how full lattices and their dual lattices behave under a self-adjoint linear
automorphism `φ`, such as the map acting on each `E_w` as multiplication by `q u_w` in the proof
of [KKOY, Lemma 7.1(a)]: `vol(φ(L)) = |det φ| vol(L)` and `φ(L)^* = φ⁻¹(L^*)`.
-/

public section

noncomputable section

open NumberField MeasureTheory Module
open scoped RealInnerProductSpace

namespace Formalization

/-! ### Self-adjoint automorphisms of a Euclidean space and lattices -/

section SelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The covolume with respect to a scaled Lebesgue measure. -/
theorem covolume_smul_volume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ENNReal} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    ZLattice.covolume L (c • volume) = c.toReal * ZLattice.covolume L := by
  have := Measure.IsAddHaarMeasure.smul (volume : Measure E) hc0 hc
  let b := Module.Free.chooseBasis ℤ L
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L (c • volume)
      (ZLattice.isAddFundamentalDomain b _),
    ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZLattice.isAddFundamentalDomain b _),
    measureReal_def, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]

/-- `vol(φ(L)) = |det φ| vol(L)`, where `φ(L) = (φ⁻¹)⁻¹(L)`. -/
theorem covolume_comap_symm (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (φ : E ≃L[ℝ] E) :
    ZLattice.covolume (ZLattice.comap ℝ L (φ.symm : E →ₗ[ℝ] E)) =
      |LinearMap.det (φ : E →ₗ[ℝ] E)| * ZLattice.covolume L := by
  have hdet : LinearMap.det (φ : E →ₗ[ℝ] E) ≠ 0 :=
    LinearEquiv.isUnit_det' φ.toLinearEquiv |>.ne_zero
  have hmap : Measure.map φ volume =
      ENNReal.ofReal |(LinearMap.det (φ : E →ₗ[ℝ] E))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hmp : MeasurePreserving φ.symm (Measure.map φ volume) volume := by
    refine ⟨φ.symm.continuous.measurable, ?_⟩
    rw [Measure.map_map φ.symm.continuous.measurable φ.continuous.measurable]
    simp
  have h := ZLattice.covolume_comap L volume (Measure.map φ volume) hmp
  rw [hmap, covolume_smul_volume _ (by simpa using hdet) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h
  have hpos : 0 < |LinearMap.det (φ : E →ₗ[ℝ] E)| := abs_pos.2 hdet
  field_simp at h
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a self-adjoint `φ`, the dual lattice of `φ(L)` is `φ⁻¹(L^*)`. -/
theorem dualLattice_comap_symm (L : Submodule ℤ E) (φ : E ≃L[ℝ] E)
    (hφ : ∀ x y, ⟪φ x, y⟫ = ⟪x, φ y⟫) :
    dualLattice (ZLattice.comap ℝ L (φ.symm : E →ₗ[ℝ] E)) =
      ZLattice.comap ℝ (dualLattice L) (φ : E →ₗ[ℝ] E) := by
  ext y
  simp only [mem_dualLattice, ZLattice.comap, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  constructor
  · intro h x hx
    obtain ⟨m, hm⟩ := h (φ x) (by simpa using hx)
    exact ⟨m, by rw [hφ, hm]⟩
  · intro h x hx
    obtain ⟨m, hm⟩ := h _ hx
    refine ⟨m, ?_⟩
    rw [← hm, hφ, φ.apply_symm_apply]

/-- **Theta inversion** for `φ(L)`, with `φ` self-adjoint:
`∑_{x ∈ L} e^{-π‖φ x‖²} = (|det φ| vol(L))⁻¹ ∑_{y ∈ L^*} e^{-π‖φ⁻¹ y‖²}`. -/
theorem tsum_exp_neg_pi_norm_sq_comp_eq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (φ : E ≃L[ℝ] E) (hφ : ∀ x y, ⟪φ x, y⟫ = ⟪x, φ y⟫) :
    ∑' x : L, Real.exp (-Real.pi * ‖φ x‖ ^ 2) =
      (|LinearMap.det (φ : E →ₗ[ℝ] E)| * ZLattice.covolume L)⁻¹ *
        ∑' y : dualLattice L, Real.exp (-Real.pi * ‖φ.symm y‖ ^ 2) := by
  let L' := ZLattice.comap ℝ L (φ.symm : E →ₗ[ℝ] E)
  have h := tsum_exp_neg_pi_norm_sq_eq L'
  rw [covolume_comap_symm] at h
  have e₁ : L ≃ L' := (ZLattice.comap_equiv ℝ L φ.symm.toLinearEquiv).toEquiv
  have h₁ : ∑' x : L', Real.exp (-Real.pi * ‖(x : E)‖ ^ 2) =
      ∑' x : L, Real.exp (-Real.pi * ‖φ x‖ ^ 2) := by
    rw [← (ZLattice.comap_equiv ℝ L φ.symm.toLinearEquiv).toEquiv.tsum_eq]
    rfl
  have hmem : ∀ y : dualLattice L, φ.symm y ∈ dualLattice L' := fun y => by
    rw [dualLattice_comap_symm L φ hφ]
    simp [ZLattice.comap, y.2]
  let e₂ : dualLattice L ≃ dualLattice L' :=
    { toFun := fun y => ⟨φ.symm y, hmem y⟩
      invFun := fun ⟨z, hz⟩ => ⟨φ z, by
        rw [dualLattice_comap_symm L φ hφ] at hz
        simpa [ZLattice.comap] using hz⟩
      left_inv := fun y => by simp
      right_inv := fun z => by simp }
  have h₂ : ∑' y : dualLattice L', Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) =
      ∑' y : dualLattice L, Real.exp (-Real.pi * ‖φ.symm y‖ ^ 2) := by
    rw [← e₂.tsum_eq]
    rfl
  rw [← h₁, h, h₂]

end SelfAdjoint

/-! ### Scaling the factors of an orthogonal sum -/

section BlockScale

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- The automorphism `(x_i)_i ↦ (c_i x_i)_i` of `PiLp 2 E`, for nonzero scalars `c_i`. -/
def blockScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) : PiLp 2 E ≃L[ℝ] PiLp 2 E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun i => c i • WithLp.ofLp x i
      invFun := fun x => WithLp.toLp 2 fun i => (c i)⁻¹ • WithLp.ofLp x i
      map_add' := fun x y => by ext i; simp [smul_add]
      map_smul' := fun a x => by ext i; simp [smul_comm (c i) a]
      left_inv := fun x => by ext i; simp [smul_smul, inv_mul_cancel₀ (hc i)]
      right_inv := fun x => by ext i; simp [smul_smul, mul_inv_cancel₀ (hc i)] }

theorem blockScale_apply (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (x : PiLp 2 E) :
    blockScale c hc x = WithLp.toLp 2 fun i => c i • WithLp.ofLp x i := (rfl)

theorem blockScale_symm_apply (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (x : PiLp 2 E) :
    (blockScale c hc).symm x = WithLp.toLp 2 fun i => (c i)⁻¹ • WithLp.ofLp x i := (rfl)

theorem inner_blockScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (x y : PiLp 2 E) :
    ⟪blockScale c hc x, y⟫ = ⟪x, blockScale c hc y⟫ := by
  simp only [blockScale_apply, PiLp.inner_apply, real_inner_smul_left, real_inner_smul_right]

theorem norm_sq_blockScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (x : PiLp 2 E) :
    ‖blockScale c hc x‖ ^ 2 = ∑ i, c i ^ 2 * ‖WithLp.ofLp x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [blockScale_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

open scoped Classical in
theorem det_blockScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    LinearMap.det ((blockScale (E := E) c hc : PiLp 2 E ≃L[ℝ] PiLp 2 E) : PiLp 2 E →ₗ[ℝ] PiLp 2 E) =
      ∏ i, c i ^ finrank ℝ (E i) := by
  let B : Basis (Σ i, Fin (finrank ℝ (E i))) ℝ (PiLp 2 E) :=
    (Pi.basis fun i => Module.finBasis ℝ (E i)).map (WithLp.linearEquiv 2 ℝ (∀ i, E i)).symm
  have hB : ∀ k, blockScale c hc (B k) = c k.1 • B k := by
    intro k
    ext i
    simp only [blockScale_apply, B, Module.Basis.map_apply, WithLp.linearEquiv_symm_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply]
    rw [Pi.basis_apply]
    by_cases h : i = k.1
    · subst h; simp
    · simp [h]
  have hM : LinearMap.toMatrix B B
      ((blockScale (E := E) c hc : PiLp 2 E ≃L[ℝ] PiLp 2 E) : PiLp 2 E →ₗ[ℝ] PiLp 2 E) =
      Matrix.diagonal fun k => c k.1 := by
    ext j k
    rw [LinearMap.toMatrix_apply]
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, hB, map_smul,
      B.repr_self, Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix B, hM, Matrix.det_diagonal, Fintype.prod_sigma]
  simp

end BlockScale

/-! ### Traces and real embeddings -/

section Trace

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

omit [NumberField K] in
private theorem realEmbedding_injective : Function.Injective (realEmbedding K) := by
  intro w w' h
  apply InfinitePlace.ext
  intro x
  rw [← abs_realEmbedding, ← abs_realEmbedding, h]

theorem realEmbedding_bijective : Function.Bijective (realEmbedding K) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨realEmbedding_injective, ?_⟩
  rw [card_realEmbeddings, card_infinitePlace K]

/-- `Tr(x) = ∑_w σ_w(x)`. -/
theorem sum_realEmbedding (x : K) : ∑ w, realEmbedding K w x = (Algebra.trace ℚ K x : ℝ) := by
  rw [absoluteTrace_eq_sum_realEmbeddings]
  exact Fintype.sum_bijective _ realEmbedding_bijective _ _ fun _ => rfl

omit [IsTotallyReal K] in
/-- Nondegeneracy of the trace form. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {ξ : K}
    (h : ∀ a : K, Algebra.trace ℚ K (a * ξ) = 0) : ξ = 0 := by
  by_contra hξ
  have h1 := h ξ⁻¹
  rw [inv_mul_cancel₀ hξ, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap,
    nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h1
  exact Module.finrank_pos.ne' h1

omit [IsTotallyReal K] in
/-- An additive map `g : K → ℝ` taking integer values on `𝓞 K` is `x ↦ Tr(ξ x)` for some `ξ`. -/
theorem exists_trace_mul_eq (g : K →+ ℝ) (hg : ∀ a : 𝓞 K, ∃ n : ℤ, g a = n) :
    ∃ ξ : K, ∀ x, (Algebra.trace ℚ K (ξ * x) : ℝ) = g x := by
  let ω := integralBasis K
  choose n hn using fun i => hg (RingOfIntegers.basis K i)
  let g' : K →ₗ[ℚ] ℚ := ω.constr ℚ fun i => (n i : ℚ)
  have hB := traceForm_nondegenerate ℚ K
  let ξ := ((Algebra.traceForm ℚ K).toDual hB).symm g'
  refine ⟨ξ, fun x => ?_⟩
  have h1 : Algebra.trace ℚ K (ξ * x) = g' x := by
    rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]
  rw [h1]
  have h2 : (Algebra.linearMap ℚ ℝ).comp g' = g.toRatLinearMap := by
    refine ω.ext fun i => ?_
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, AddMonoidHom.coe_toRatLinearMap,
      Algebra.linearMap_apply, eq_ratCast, Rat.cast_intCast,
      show ω i = _ from integralBasis_apply K i]
    exact (hn i).symm
  exact congrArg (fun F : K →ₗ[ℚ] ℝ => F x) h2

omit [IsTotallyReal K] in
/-- A functional `ℓ ∈ W^*` with `Tr ∘ ℓ = 0` vanishes. -/
theorem dual_eq_zero_of_forall_trace {W : Type v} [AddCommGroup W] [Module K W]
    {ℓ : Module.Dual K W} (h : ∀ x, Algebra.trace ℚ K (ℓ x) = 0) : ℓ = 0 := by
  ext x
  exact eq_zero_of_forall_trace_mul_eq_zero fun a => by
    rw [← smul_eq_mul, ← map_smul]
    exact h _

end Trace

/-! ### The dual lattice of the image of a metrized lattice -/

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

namespace EuclideanStructure

variable {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (S : EuclideanStructure K W)

/-- The image `(ℓ_w)_w` of a functional `ℓ ∈ W^*` in `W_∞`, where `ℓ_w ∈ E_w^*` is identified with
a vector of `E_w` by the inner product. -/
def dualToAmbient (ℓ : Module.Dual K W) : S.Ambient := WithLp.toLp 2 fun w => S.dualVector w ℓ

/-- `⟪(ℓ_w)_w, (x_w)_w⟫ = Tr(ℓ(x))`. -/
theorem inner_dualToAmbient_toAmbient (ℓ : Module.Dual K W) (x : W) :
    ⟪S.dualToAmbient ℓ, S.toAmbient x⟫ = (Algebra.trace ℚ K (ℓ x) : ℝ) := by
  change ∑ w, ⟪S.dualVector w ℓ, S.toSpace w x⟫ = _
  simp only [inner_dualVector_toSpace, sum_realEmbedding]

/-- `ℓ ↦ (ℓ_w)_w` is injective. -/
theorem dualToAmbient_injective : Function.Injective S.dualToAmbient := by
  intro ℓ ℓ' h
  rw [← sub_eq_zero]
  refine dual_eq_zero_of_forall_trace fun x => ?_
  have h1 := S.inner_dualToAmbient_toAmbient ℓ x
  rw [h, S.inner_dualToAmbient_toAmbient ℓ' x] at h1
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact_mod_cast h1.symm

/-- `x ↦ (x_w)_w` is injective. -/
theorem injective_toAmbient : Function.Injective S.toAmbient := by
  refine (injective_iff_map_eq_zero S.toAmbient).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff K x).1 fun ℓ => ?_
  have h : ∀ ℓ' : Module.Dual K W, Algebra.trace ℚ K (ℓ' x) = 0 := fun ℓ' => by
    have h1 := S.inner_dualToAmbient_toAmbient ℓ' x
    rw [hx, inner_zero_right] at h1
    exact_mod_cast h1.symm
  exact eq_zero_of_forall_trace_mul_eq_zero fun a => by
    rw [← smul_eq_mul, ← LinearMap.smul_apply]
    exact h _

/-- The automorphism of `W_∞` acting on each `E_w` as multiplication by `c_w ≠ 0`. -/
def scale (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) : S.Ambient ≃L[ℝ] S.Ambient :=
  blockScale c hc

omit [FiniteDimensional K W] in
theorem inner_scale (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) (y z : S.Ambient) :
    ⟪S.scale c hc y, z⟫ = ⟪y, S.scale c hc z⟫ :=
  inner_blockScale c hc y z

omit [FiniteDimensional K W] in
theorem det_scale (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) :
    LinearMap.det ((S.scale c hc : S.Ambient ≃L[ℝ] S.Ambient) : S.Ambient →ₗ[ℝ] S.Ambient) =
      ∏ w, c w ^ finrank K W := by
  rw [show ∏ w, c w ^ finrank K W = ∏ w, c w ^ finrank ℝ (S.space w) by simp [S.finrank_eq]]
  exact det_blockScale c hc

omit [FiniteDimensional K W] in
/-- The squared norm after scaling an ambient vector is the sum of its scaled block norms. -/
theorem norm_sq_scale (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) (x : S.Ambient) :
    ‖S.scale c hc x‖ ^ 2 = ∑ w, c w ^ 2 * ‖S.proj w x‖ ^ 2 := by
  simp only [S.proj_apply]
  exact norm_sq_blockScale c hc x

omit [FiniteDimensional K W] in
theorem norm_sq_scale_toAmbient (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) (x : W) :
    ‖S.scale c hc (S.toAmbient x)‖ ^ 2 = ∑ w, c w ^ 2 * ‖S.toSpace w x‖ ^ 2 :=
  norm_sq_blockScale c hc _

theorem norm_sq_scale_symm_dualToAmbient (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0)
    (ℓ : Module.Dual K W) :
    ‖(S.scale c hc).symm (S.dualToAmbient ℓ)‖ ^ 2 = ∑ w, (c w)⁻¹ ^ 2 * ‖S.dualVector w ℓ‖ ^ 2 :=
  norm_sq_blockScale (E := S.space) (fun w => (c w)⁻¹) (fun w => inv_ne_zero (hc w)) _

end EuclideanStructure

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [NumberField K] [FiniteDimensional K W] in
private theorem mem_image_iff {y : Λ.Ambient} :
    y ∈ Λ.image ↔ ∃ x ∈ Λ.lattice, Λ.toAmbient x = y :=
  AddSubgroup.mem_map

omit [FiniteDimensional K W] in
/-- A vector of `W_∞` orthogonal to the image of `W` vanishes. -/
theorem eq_zero_of_forall_inner_toAmbient {y : Λ.Ambient}
    (h : ∀ x : W, ⟪y, Λ.toAmbient x⟫ = 0) : y = 0 := by
  have hle : Submodule.span ℝ (Λ.image : Set Λ.Ambient) ≤ LinearMap.ker (innerₛₗ ℝ y) := by
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨x, -, rfl⟩ := Λ.mem_image_iff.1 hz
    simp [h]
  have hy : y ∈ LinearMap.ker (innerₛₗ ℝ y) := hle (by rw [IsZLattice.span_top]; trivial)
  simpa using hy

theorem dualToAmbient_mem_dualLattice {ℓ : Module.Dual K W} (hℓ : ℓ ∈ Λ.dual.lattice) :
    Λ.dualToAmbient ℓ ∈ dualLattice Λ.image := by
  rw [mem_dualLattice]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Λ.mem_image_iff.1 hz
  obtain ⟨n, hn⟩ := hℓ x hx 1
  refine ⟨n, ?_⟩
  have hn' : Algebra.trace ℚ K (ℓ x) = n := by simpa using hn
  rw [Λ.inner_dualToAmbient_toAmbient, hn', Rat.cast_intCast]

theorem exists_dualToAmbient_eq {y : Λ.Ambient} (hy : y ∈ dualLattice Λ.image) :
    ∃ ℓ ∈ Λ.dual.lattice, Λ.dualToAmbient ℓ = y := by
  rw [mem_dualLattice] at hy
  let f : W →+ ℝ := (innerₛₗ ℝ y).toAddMonoidHom.comp Λ.toAmbient
  have hf : ∀ x, f x = ⟪y, Λ.toAmbient x⟫ := fun x => rfl
  have hfΛ : ∀ x ∈ Λ.lattice, ∃ n : ℤ, f x = n := fun x hx =>
    hy _ (Λ.mem_image_iff.2 ⟨x, hx, rfl⟩)
  have hsmul : ∀ (a : 𝓞 K) {x : W}, x ∈ Λ.lattice → ((a : K) • x) ∈ Λ.lattice := by
    intro a x hx
    have h := Λ.lattice.smul_mem a hx
    rwa [← algebraMap_smul K a x] at h
  have hspan : ⊤ ≤ Submodule.span K (Λ.lattice : Set W) := Λ.span_lattice.ge
  let b := Module.Basis.ofSpan hspan
  have : Fintype _ := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  have hb : ∀ i, b i ∈ Λ.lattice := fun i => Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  have hξ : ∀ i, ∃ ξ : K, ∀ k : K, (Algebra.trace ℚ K (ξ * k) : ℝ) = f (k • b i) := fun i =>
    exists_trace_mul_eq (f.comp (LinearMap.toSpanSingleton K W (b i)).toAddMonoidHom)
      fun a => hfΛ _ (hsmul a (hb i))
  choose ξ hξ using hξ
  let ℓ : Module.Dual K W := b.constr K ξ
  have hℓ : ∀ x, (Algebra.trace ℚ K (ℓ x) : ℝ) = f x := by
    intro x
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hx, map_sum, map_sum, Rat.cast_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Module.Basis.constr_basis, smul_eq_mul, mul_comm, hξ]
  refine ⟨ℓ, fun x hx a => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hfΛ _ (hsmul a hx)
    refine ⟨n, ?_⟩
    have h1 := hℓ ((a : K) • x)
    rw [map_smul, smul_eq_mul, hn] at h1
    rw [mul_comm]
    exact_mod_cast h1
  · apply sub_eq_zero.1
    refine Λ.eq_zero_of_forall_inner_toAmbient fun x => ?_
    rw [inner_sub_left, Λ.inner_dualToAmbient_toAmbient, hℓ, hf, sub_self]

theorem mem_dualLattice_image {y : Λ.Ambient} :
    y ∈ dualLattice Λ.image ↔ ∃ ℓ ∈ Λ.dual.lattice, Λ.dualToAmbient ℓ = y :=
  ⟨Λ.exists_dualToAmbient_eq, by
    rintro ⟨ℓ, hℓ, rfl⟩
    exact Λ.dualToAmbient_mem_dualLattice hℓ⟩

/-- The space `⊕_w E_w` of the dual lattice is `W_∞` itself (`E_w^* ≅ E_w` by the inner
product). -/
def dualAmbientEquiv : Λ.dual.Ambient ≃ₗᵢ[ℝ] Λ.Ambient := LinearIsometryEquiv.refl ℝ Λ.Ambient

/-- The ambient identification for the dual lattice acts as the identity on vectors. -/
theorem dualAmbientEquiv_apply (y : Λ.dual.Ambient) :
    Λ.dualAmbientEquiv y = (y : Λ.Ambient) := (rfl)

theorem dualAmbientEquiv_toAmbient (ℓ : Module.Dual K W) :
    Λ.dualAmbientEquiv (Λ.dual.toAmbient ℓ) = Λ.dualToAmbient ℓ := (rfl)

/-- [KKOY, §7]: under the identification `dualAmbientEquiv` of `(W^*)_∞` with `W_∞`, the image
of `Λ^∨` is the dual lattice of the image of `Λ`. -/
theorem dualLattice_image : dualLattice Λ.image =
    Λ.dual.image.map (Λ.dualAmbientEquiv.toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
  ext y
  rw [mem_dualLattice_image, Submodule.mem_map]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨Λ.dual.toAmbient ℓ, Λ.dual.mem_image_iff.2 ⟨ℓ, hℓ, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := Λ.dual.mem_image_iff.1 hz
    exact ⟨ℓ, hℓ, rfl⟩

/-- `x ↦ (x_w)_w` as a bijection from `Λ` onto its image in `W_∞`. -/
def latticeEquivImage : Λ.lattice ≃ Λ.image :=
  Equiv.ofBijective (fun x => ⟨Λ.toAmbient x, Λ.mem_image_iff.2 ⟨x, x.2, rfl⟩⟩)
    ⟨fun x x' h => Subtype.ext (Λ.injective_toAmbient (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Λ.mem_image_iff.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

theorem coe_latticeEquivImage (x : Λ.lattice) :
    (Λ.latticeEquivImage x : Λ.Ambient) = Λ.toAmbient x := (rfl)

/-- `ℓ ↦ (ℓ_w)_w` as a bijection from `Λ^∨` onto the dual lattice of the image of `Λ`. -/
def dualLatticeEquiv : Λ.dual.lattice ≃ dualLattice Λ.image :=
  Equiv.ofBijective (fun ℓ => ⟨Λ.dualToAmbient ℓ, Λ.dualToAmbient_mem_dualLattice ℓ.2⟩)
    ⟨fun ℓ ℓ' h => Subtype.ext (Λ.dualToAmbient_injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨ℓ, hℓ, hℓy⟩ := Λ.exists_dualToAmbient_eq y.2
      exact ⟨⟨ℓ, hℓ⟩, Subtype.ext hℓy⟩⟩

theorem coe_dualLatticeEquiv (ℓ : Λ.dual.lattice) :
    (Λ.dualLatticeEquiv ℓ : Λ.Ambient) = Λ.dualToAmbient ℓ := (rfl)

theorem norm_dual_toSpace (w : InfinitePlace K) (ℓ : Module.Dual K W) :
    ‖Λ.dual.toSpace w ℓ‖ = ‖Λ.dualVector w ℓ‖ := (rfl)

end MetrizedLattice

end Formalization
