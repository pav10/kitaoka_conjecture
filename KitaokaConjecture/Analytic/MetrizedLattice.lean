/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.Torus
public import KitaokaConjecture.Analytic.EuclideanStructure
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import all KitaokaConjecture.Analytic.Torus
import all KitaokaConjecture.Analytic.EuclideanStructure -- Preserve unfolding for `import all` clients.
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Tactic.Ring

/-!
# Metrized lattices

Section 7 of [KKOY]. A *metrized lattice* of rank `r` over the ring of integers `𝓞 K` of a totally
real field `K` is a finitely generated `𝓞 K`-submodule `Λ` of an `r`-dimensional `K`-vector space
`W` with `K Λ = W`, together with a Euclidean norm on `W_w = W ⊗_{K,σ_w} ℝ` for every place `w`.

Rather than constructing the tensor products `W ⊗_{K,σ_w} ℝ`, a `EuclideanStructure` (defined in
`KitaokaConjecture.Analytic.EuclideanStructure`) records for
each place `w` a finite-dimensional real inner product space `E_w` with a `σ_w`-semilinear map
`W → E_w` whose image spans `E_w` and with `dim_ℝ E_w = dim_K W`; such a map identifies
`W ⊗_{K,σ_w} ℝ` with `E_w`. We write `‖x_w‖` for the norm of the image of `x` in `E_w`,
`p(x) = ∏_w ‖x_w‖`, `W_∞ = ⊕_w E_w` with the `ℓ²` inner product (`Ambient`), `vol(Λ)` for the
covolume of the image of `Λ` in `W_∞`, `ν(Λ) = vol(Λ)^{1/d} D^{-r/2}` and
`m(Λ) = min_{x ∈ Λ ∖ 0} p(x)^{1/d}`, where `D = |disc K|^{1/d}`.
-/

public section

noncomputable section

open NumberField MeasureTheory

namespace Formalization

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

variable (K) in
/-- The root discriminant `D = |disc K|^{1/d}`. -/
def rootDiscriminant : ℝ := (|(discr K : ℝ)|) ^ ((Module.finrank ℚ K : ℝ)⁻¹)

/-- The root discriminant is the `d`-th root of the absolute discriminant. -/
theorem rootDiscriminant_eq (F : Type*) [Field F] [NumberField F] :
    rootDiscriminant F = |(discr F : ℝ)| ^ ((Module.finrank ℚ F : ℝ)⁻¹) := (rfl)

/-- The root discriminant `D = |disc K|^{1/d}` is positive. -/
theorem rootDiscriminant_pos (F : Type*) [Field F] [NumberField F] : 0 < rootDiscriminant F :=
  Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))) _

variable (K) in
/-- The codifferent `𝔡⁻¹ = {ξ ∈ K | Tr(ξ 𝓞) ⊂ ℤ}`. -/
def codifferent : Submodule (𝓞 K) K where
  carrier := {ξ | ∀ x : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (ξ * x) = n}
  add_mem' := by
    intro a b ha hb x
    obtain ⟨m, hm⟩ := ha x
    obtain ⟨n, hn⟩ := hb x
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
  zero_mem' := fun x => ⟨0, by simp⟩
  smul_mem' := by
    intro c a ha x
    obtain ⟨n, hn⟩ := ha (c * x)
    exact ⟨n, by rw [← hn]; simp only [Algebra.smul_def, map_mul]; ring_nf⟩

variable (K) in
/-- A metrized lattice [KKOY, §7]: a finitely generated `𝓞 K`-submodule `Λ` of a
finite-dimensional `K`-vector space `W` spanning `W` over `K`, with Euclidean norms at the real
places. Its rank is `dim_K W`. -/
structure MetrizedLattice (W : Type v) [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] extends EuclideanStructure K W where
  /-- The lattice `Λ`. -/
  lattice : Submodule (𝓞 K) W
  fg : lattice.FG
  span_lattice : Submodule.span K (lattice : Set W) = ⊤

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [NumberField K] [FiniteDimensional K W] in
/-- `W` is finite-dimensional: it is spanned by the finitely generated `Λ`. -/
theorem finiteDimensional (Λ : MetrizedLattice K W) : FiniteDimensional K W := by
  obtain ⟨g, hg⟩ := Λ.fg
  refine Module.finite_def.2 ⟨g, ?_⟩
  rw [← Λ.span_lattice, ← hg, Submodule.span_span_of_tower]

/-- The image of `Λ` in `W_∞`, a full lattice there. -/
def image : Submodule ℤ Λ.Ambient :=
  AddSubgroup.toIntSubmodule ((Λ.lattice.toAddSubgroup).map Λ.toAmbient)

omit [NumberField K] [FiniteDimensional K W] in
theorem mem_image {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (Λ : MetrizedLattice K W) {y : Λ.Ambient} : y ∈ Λ.image ↔ ∃ x ∈ Λ.lattice, Λ.toAmbient x = y := by
  change y ∈ AddSubgroup.map _ _ ↔ _
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]

omit [FiniteDimensional K W] in
theorem toAmbient_mem_image {x : W} (hx : x ∈ Λ.lattice) : Λ.toAmbient x ∈ Λ.image :=
  Λ.mem_image.2 ⟨x, hx, rfl⟩

/-- A `K`-basis of `W` consisting of vectors of `Λ`. -/
def latticeBasis : Module.Basis (Fin (Module.finrank K W)) K W :=
  let b := Module.Basis.extendLe (linearIndepOn_empty K id) (Set.empty_subset (Λ.lattice : Set W))
    Λ.span_lattice.ge
  b.reindex (b.indexEquiv (Module.finBasis K W))

omit [NumberField K] in
theorem latticeBasis_mem (i : Fin (Module.finrank K W)) : Λ.latticeBasis i ∈ Λ.lattice := by
  simp only [latticeBasis, Module.Basis.reindex_apply, Module.Basis.coe_extendLe]
  exact (linearIndepOn_empty K id).extend_subset _ (Subtype.coe_prop _)

/-- `Λ` lies between the `𝓞 K`-span of `latticeBasis` and `N⁻¹` times it, for some integer
`N ≠ 0`. -/
theorem exists_int_smul_mem_span : ∃ N : ℤ, N ≠ 0 ∧ ∀ x ∈ Λ.lattice,
    N • x ∈ Submodule.span (𝓞 K) (Set.range Λ.latticeBasis) := by
  classical
  obtain ⟨g, hg⟩ := Λ.fg
  obtain ⟨N, hN0, hN⟩ := exists_integral_multiples ℤ ℚ
    ((g ×ˢ (Finset.univ : Finset (Fin (Module.finrank K W)))).image
      fun p => Λ.latticeBasis.repr p.1 p.2)
  refine ⟨N, hN0, fun x hx => ?_⟩
  rw [Module.Basis.mem_span_iff_repr_mem]
  rw [← hg] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    intro i
    have := hN (Λ.latticeBasis.repr y i)
      (Finset.mem_image.2 ⟨(y, i), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩, rfl⟩)
    obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 this
    exact ⟨a, by rw [ha, map_zsmul, Finsupp.smul_apply]⟩
  | zero => simp
  | add y z _ _ hy hz =>
    intro i
    obtain ⟨a, ha⟩ := hy i
    obtain ⟨b, hb⟩ := hz i
    exact ⟨a + b, by rw [smul_add, map_add, map_add, Finsupp.add_apply, ha, hb]⟩
  | smul c y _ hy =>
    intro i
    obtain ⟨a, ha⟩ := hy i
    refine ⟨c * a, ?_⟩
    rw [smul_comm, ← algebraMap_smul K c, map_smul, Finsupp.smul_apply, ← ha, map_mul,
      smul_eq_mul]

/-- A `ℤ`-basis of `𝓞 K` and the real embeddings: `(σ_w(ω_j))_w` are `ℝ`-linearly
independent. -/
theorem linearIndependent_realEmbedding_integralBasis :
    LinearIndependent ℝ fun j : Module.Free.ChooseBasisIndex ℤ (𝓞 K) =>
      fun w : InfinitePlace K => realEmbedding K w (integralBasis K j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := (mixedEmbedding.latticeBasis K).linearIndependent
  rw [Fintype.linearIndependent_iff] at h
  refine h c ?_
  ext w
  · have := congrFun hc w.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mixedEmbedding.latticeBasis_apply, mixedEmbedding.mixedEmbedding_apply_isReal,
      Prod.fst_zero, Pi.zero_apply]
    exact this
  · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)

private theorem card_infinitePlace_aux : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

omit [FiniteDimensional K W] in
theorem finrank_ambient :
    Module.finrank ℝ Λ.Ambient = Module.finrank ℚ K * Module.finrank K W := by
  change Module.finrank ℝ (PiLp 2 Λ.space) = _
  rw [(WithLp.linearEquiv 2 ℝ (∀ w, Λ.space w)).finrank_eq, Module.finrank_pi_fintype]
  simp [Λ.finrank_eq, card_infinitePlace_aux]

/-- The `ℝ`-basis `(ω_j b_i)` of `W_∞`, where `b` is `latticeBasis` and `ω` an integral basis. -/
def ambientBasis :
    Module.Basis (Fin (Module.finrank K W) × Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ Λ.Ambient :=
  have hli : LinearIndependent ℝ
      (fun p : Fin (Module.finrank K W) × Module.Free.ChooseBasisIndex ℤ (𝓞 K) =>
        Λ.toAmbient ((integralBasis K p.2) • Λ.latticeBasis p.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      have hw : ∀ w i, ∑ j, c (i, j) * realEmbedding K w (integralBasis K j) = 0 := by
        intro w i
        have := congrArg (fun z : Λ.Ambient => (Λ.basisAt Λ.latticeBasis w).repr
          (Λ.proj w z) i) hc
        simp only [map_sum, map_smul, EuclideanStructure.proj_toAmbient, Λ.toSpace_smul,
          ← Λ.basisAt_apply Λ.latticeBasis w, map_zero, Finsupp.zero_apply] at this
        simp only [Fintype.sum_prod_type, Module.Basis.repr_self, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero] at this
        rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [hj])
          (by simp)] at this
        simpa [integralBasis_apply] using this
      have := Fintype.linearIndependent_iff.1 linearIndependent_realEmbedding_integralBasis
        (fun j => c (p.1, j)) (funext fun w => by simpa [Finset.sum_apply] using hw w p.1)
      exact this p.2
  Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_prod, Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex,
        RingOfIntegers.rank, Λ.finrank_ambient, mul_comm])).ge

theorem ambientBasis_apply (p : Fin (Module.finrank K W) × Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    Λ.ambientBasis p = Λ.toAmbient ((integralBasis K p.2) • Λ.latticeBasis p.1) := by
  simp [ambientBasis, Module.Basis.mk_apply]

theorem ambientBasis_mem_image (p) : Λ.ambientBasis p ∈ Λ.image := by
  rw [ambientBasis_apply, integralBasis_apply, algebraMap_smul]
  exact Λ.toAmbient_mem_image (Λ.lattice.smul_mem _ (Λ.latticeBasis_mem p.1))

theorem toAmbient_mem_span_ambientBasis {x : W}
    (hx : x ∈ Submodule.span (𝓞 K) (Set.range Λ.latticeBasis)) :
    Λ.toAmbient x ∈ Submodule.span ℤ (Set.range Λ.ambientBasis) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 hx
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have ha : algebraMap (𝓞 K) K (a i) =
      ∑ j, (RingOfIntegers.basis K).repr (a i) j • integralBasis K j := by
    conv_lhs => rw [← (RingOfIntegers.basis K).sum_repr (a i)]
    simp [integralBasis_apply, map_sum]
  rw [← algebraMap_smul K, ha, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [smul_assoc, map_zsmul, ← ambientBasis_apply Λ (i, j)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

omit [FiniteDimensional K W] in
instance instDiscreteTopologySubtypeAmbientMemSubmoduleIntImage : DiscreteTopology Λ.image := by
  have := Λ.finiteDimensional
  obtain ⟨N, hN0, hN⟩ := Λ.exists_int_smul_mem_span
  have hu : ∀ _ : Fin (Module.finrank K W) × Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      IsUnit ((N : ℝ)⁻¹) := fun _ => (inv_ne_zero (Int.cast_ne_zero.2 hN0)).isUnit
  let B' := Λ.ambientBasis.isUnitSMul hu
  refine DiscreteTopology.of_subset (s := (Submodule.span ℤ (Set.range B') : Set Λ.Ambient))
    (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range B'))) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Λ.mem_image.1 hy
  have h1 := Λ.toAmbient_mem_span_ambientBasis (hN x hx)
  rw [map_zsmul] at h1
  have h2 : ∀ z ∈ Submodule.span ℤ (Set.range Λ.ambientBasis),
      (N : ℝ)⁻¹ • z ∈ Submodule.span ℤ (Set.range B') := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      exact Submodule.subset_span ⟨p, by simp [B', Module.Basis.isUnitSMul_apply]⟩
    | zero => simp
    | add z z' _ _ h h' => rw [smul_add]; exact add_mem h h'
    | smul n z _ h => rw [smul_comm]; exact Submodule.smul_mem _ n h
  have := h2 _ h1
  rwa [← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ (Int.cast_ne_zero.2 hN0)] at this

omit [FiniteDimensional K W] in
instance instIsZLatticeRealAmbientImage : IsZLattice ℝ Λ.image where
  span_top := by
    have := Λ.finiteDimensional
    rw [eq_top_iff, ← Λ.ambientBasis.span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.2 Λ.ambientBasis_mem_image)

/-- The covolume `vol(Λ)` of the image of `Λ` in `W_∞`. -/
def covolume : ℝ := ZLattice.covolume Λ.image

omit [FiniteDimensional K W] in
/-- The covolume of a metrized lattice is the Euclidean covolume of its image. -/
theorem covolume_eq_covolume_image : Λ.covolume = ZLattice.covolume Λ.image := (rfl)

/-- The normalized covolume `ν(Λ) = vol(Λ)^{1/d} D^{-r/2}`. -/
def normalizedCovolume : ℝ :=
  Λ.covolume ^ ((Module.finrank ℚ K : ℝ)⁻¹) * rootDiscriminant K ^ (-(Module.finrank K W : ℝ) / 2)

omit [FiniteDimensional K W] in
/-- The normalized covolume in terms of the Euclidean covolume and root discriminant. -/
theorem normalizedCovolume_eq :
    Λ.normalizedCovolume =
      Λ.covolume ^ ((Module.finrank ℚ K : ℝ)⁻¹) *
        rootDiscriminant K ^ (-(Module.finrank K W : ℝ) / 2) := (rfl)

/-- The minimum `m(Λ) = min {p(x)^{1/d} | x ∈ Λ ∖ 0}` (it is attained, see
`exists_minimum_eq`). -/
def minimum : ℝ :=
  sInf ((fun x => Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹)) '' ((Λ.lattice : Set W) \ {0}))

omit [FiniteDimensional K W] in
/-- The minimum is the infimum of the normalized product norms of nonzero lattice vectors. -/
theorem minimum_eq_sInf : Λ.minimum =
    sInf ((fun x => Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹)) '' ((Λ.lattice : Set W) \ {0})) :=
  (rfl)

/-- The theta series `Θ_Λ(q, u) = ∑_{x ∈ Λ} exp(-π q² ∑_w u_w² ‖x_w‖²)`. -/
def theta (q : ℝ) (u : InfinitePlace K → ℝ) : ℝ :=
  ∑' x : Λ.lattice, Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2)

omit [FiniteDimensional K W] in
/-- The theta series is the sum of the scaled Gaussian over the lattice vectors. -/
theorem theta_eq_tsum (q : ℝ) (u : InfinitePlace K → ℝ) :
    Λ.theta q u =
      ∑' x : Λ.lattice, Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2) :=
  (rfl)

/-- `A_Λ(q) = av_u Θ_Λ(q, u)`. -/
def thetaAverage (q : ℝ) : ℝ := torusAverage K (Λ.theta q)

omit [FiniteDimensional K W] in
/-- The theta average is the torus average of the theta series. -/
theorem thetaAverage_eq (q : ℝ) : Λ.thetaAverage q = torusAverage K (Λ.theta q) := (rfl)

/-- The nonzero vectors of `Λ`, on which the units act by multiplication. -/
abbrev NonzeroVectors : Type v := {x : Λ.lattice // x ≠ 0}

omit [NumberField K] [IsTotallyReal K] in
theorem coe_unit_ne_zero (ε : (𝓞 K)ˣ) : ((ε : 𝓞 K) : K) ≠ 0 := by
  simp [ε.ne_zero]

omit [NumberField K] [FiniteDimensional K W] in
theorem unit_smul_mem {x : W} (hx : x ∈ Λ.lattice) (ε : (𝓞 K)ˣ) :
    ((ε : 𝓞 K) : K) • x ∈ Λ.lattice := by
  rw [show ((ε : 𝓞 K) : K) • x = (ε : 𝓞 K) • x from algebraMap_smul K (ε : 𝓞 K) x]
  exact Λ.lattice.smul_mem _ hx

/-- The action `x ↦ εx` of a unit on `Λ ∖ 0`. -/
@[expose] def unitSMul (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) : Λ.NonzeroVectors :=
  ⟨⟨((ε : 𝓞 K) : K) • (x.1 : W), Λ.unit_smul_mem x.1.2 ε⟩, fun h =>
    x.2 (Subtype.ext ((smul_eq_zero.1 (congrArg Subtype.val h)).resolve_left
      (coe_unit_ne_zero ε)))⟩

omit [NumberField K] [FiniteDimensional K W] in
theorem coe_unitSMul (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) :
    ((Λ.unitSMul ε x).1 : W) = ((ε : 𝓞 K) : K) • (x.1 : W) := rfl

instance instMulActionUnitsRingOfIntegersNonzeroVectors : MulAction (𝓞 K)ˣ Λ.NonzeroVectors where
  smul := Λ.unitSMul
  one_smul x := Subtype.ext (Subtype.ext (by
    change ((Λ.unitSMul 1 x).1 : W) = (x.1 : W)
    simp [coe_unitSMul]))
  mul_smul ε η x := Subtype.ext (Subtype.ext (by
    change ((Λ.unitSMul (ε * η) x).1 : W) = ((Λ.unitSMul ε (Λ.unitSMul η x)).1 : W)
    simp [coe_unitSMul, mul_smul]))

omit [NumberField K] [FiniteDimensional K W] in
theorem coe_unit_smul (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) :
    (((ε • x : Λ.NonzeroVectors).1 : Λ.lattice) : W) = ((ε : 𝓞 K) : K) • (x.1 : W) := rfl

omit [FiniteDimensional K W] in
/-- `|N(ε)| = ∏_w |σ_w(ε)| = 1` for a unit `ε`. -/
theorem prod_abs_realEmbedding_unit (ε : (𝓞 K)ˣ) :
    ∏ w, |realEmbedding K w ((ε : 𝓞 K) : K)| = 1 := by
  have h := InfinitePlace.prod_eq_abs_norm ((ε : 𝓞 K) : K)
  rw [Units.norm K ε, Rat.cast_one] at h
  simp only [abs_realEmbedding]
  rw [← h]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [InfinitePlace.mult, IsTotallyReal.isReal w]

omit [FiniteDimensional K W] in
theorem prodNorm_smul' (a : K) (x : W) :
    Λ.prodNorm (a • x) = (∏ w, |realEmbedding K w a|) * Λ.prodNorm x := by
  simp only [EuclideanStructure.prodNorm, Λ.toSpace_smul, norm_smul, Real.norm_eq_abs,
    Finset.prod_mul_distrib]

omit [FiniteDimensional K W] in
theorem prodNorm_smul (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) :
    Λ.prodNorm (((ε • x : Λ.NonzeroVectors).1 : Λ.lattice) : W) =
      Λ.prodNorm ((x.1 : Λ.lattice) : W) := by
  rw [coe_unit_smul, prodNorm_smul', prod_abs_realEmbedding_unit, one_mul]

/-- `p` on the orbits `(Λ ∖ 0)/U`. -/
def orbitProdNorm : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors → ℝ :=
  Quotient.lift (fun x : Λ.NonzeroVectors => Λ.prodNorm ((x.1 : Λ.lattice) : W)) (by
    rintro x y ⟨ε, rfl⟩
    exact Λ.prodNorm_smul ε y)

/-- The zeta function `Z_Λ(s) = (2/Reg_K) ∑_{x ∈ (Λ∖0)/U} p(x)^{-s}`. -/
def zeta (s : ℂ) : ℂ :=
  2 / (NumberField.Units.regulator K : ℂ) *
    ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
      ((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s)

/-- `Ξ_Λ(s) = d ∫_0^∞ (A_Λ(q) - 1) q^{ds} dq/q`, for `Re s > r`. -/
def xiIntegral (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) *
    mellin (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ)) ((Module.finrank ℚ K : ℂ) * s)

/-- `I_Λ(s) = d ∫_1^∞ (A_Λ(q) - 1) q^{ds} dq/q`, an entire function. -/
def xiTail (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * ∫ q in Set.Ioi (1 : ℝ),
    ((Λ.thetaAverage q - 1 : ℝ) : ℂ) * (q : ℂ) ^ ((Module.finrank ℚ K : ℂ) * s - 1)

section Constructions

/-- Every vector has a nonzero integral multiple in `Λ`. -/
theorem exists_int_smul_mem (y : W) : ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ Λ.lattice := by
  classical
  obtain ⟨N, hN0, hN⟩ := exists_integral_multiples ℤ ℚ
    ((Finset.univ : Finset (Fin (Module.finrank K W))).image fun i => Λ.latticeBasis.repr y i)
  refine ⟨N, hN0, ?_⟩
  have hmem : N • y ∈ Submodule.span (𝓞 K) (Set.range Λ.latticeBasis) := by
    rw [Module.Basis.mem_span_iff_repr_mem]
    intro i
    obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1
      (hN _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact ⟨a, by rw [ha, map_zsmul, Finsupp.smul_apply]⟩
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨i, rfl⟩
  exact Λ.latticeBasis_mem i

omit [IsTotallyReal K] in
/-- Elements of `𝓞 K` lie in the codifferent. -/
theorem algebraMap_mem_codifferent (a : 𝓞 K) : algebraMap (𝓞 K) K a ∈ codifferent K := by
  intro x
  have h : IsIntegral ℤ (Algebra.trace ℚ K (algebraMap (𝓞 K) K (a * x))) :=
    Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe _)
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 h
  exact ⟨n, by rw [← map_mul, ← hn, eq_intCast]⟩

/-- The trace-dual basis `ω^*` of the integral basis: `Tr(ω^*_i ω_j) = δ_{ij}`. -/
def traceDualBasis : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ K :=
  (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)

omit [IsTotallyReal K] in
/-- The codifferent is contained in the `ℤ`-span of the trace-dual basis. -/
theorem codifferent_le_span :
    (codifferent K : Set K) ⊆ Submodule.span ℤ (Set.range (traceDualBasis (K := K))) := by
  intro ξ hξ
  rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
  intro j
  obtain ⟨n, hn⟩ := hξ (RingOfIntegers.basis K j)
  refine ⟨n, ?_⟩
  rw [traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply,
    integralBasis_apply, hn, eq_intCast]

/-- The dual `Λ^∨ = {ℓ ∈ W^* | ℓ(Λ) ⊂ 𝔡⁻¹}` with the dual norms [KKOY, §7]. -/
@[expose] def dual : MetrizedLattice K (Module.Dual K W) where
  toEuclideanStructure := Λ.toEuclideanStructure.dual
  lattice :=
    { carrier := {ℓ | ∀ x ∈ Λ.lattice, ℓ x ∈ codifferent K}
      add_mem' := fun ha hb x hx => (codifferent K).add_mem (ha x hx) (hb x hx)
      zero_mem' := fun _ _ => (codifferent K).zero_mem
      smul_mem' := fun c ℓ hℓ x hx => (codifferent K).smul_mem c (hℓ x hx) }
  fg := by
    classical
    let b := Λ.latticeBasis
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun p :
        Fin (Module.finrank K W) × Module.Free.ChooseBasisIndex ℤ (𝓞 K) =>
          traceDualBasis (K := K) p.2 • b.dualBasis p.1)) ?_
    intro ℓ hℓ
    have hℓ' : ∀ i, ℓ (b i) ∈ Submodule.span ℤ (Set.range (traceDualBasis (K := K))) :=
      fun i => codifferent_le_span (hℓ (b i) (Λ.latticeBasis_mem i))
    rw [← b.dualBasis.sum_repr ℓ]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Module.Basis.dualBasis_repr]
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hℓ' i)
    rw [← hn, Finset.sum_smul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_assoc]
    exact Submodule.span_le_restrictScalars ℤ (𝓞 K) _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩))
  span_lattice := by
    classical
    obtain ⟨N, hN0, hN⟩ := Λ.exists_int_smul_mem_span
    let b := Λ.latticeBasis
    have hmem : ∀ i, (N : K) • b.dualBasis i ∈ {ℓ : Module.Dual K W |
        ∀ x ∈ Λ.lattice, ℓ x ∈ codifferent K} := by
      intro i x hx
      have h := (Module.Basis.mem_span_iff_repr_mem (𝓞 K) b _).1 (hN x hx) i
      obtain ⟨a, ha⟩ := h
      have : ((N : K) • b.dualBasis i) x = algebraMap (𝓞 K) K a := by
        rw [ha, LinearMap.smul_apply, Module.Basis.dualBasis_apply, map_zsmul,
          Finsupp.smul_apply, zsmul_eq_mul, smul_eq_mul]
      rw [this]
      exact algebraMap_mem_codifferent a
    rw [eq_top_iff, ← b.dualBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h := Submodule.smul_mem (Submodule.span K _) ((N : K)⁻¹)
      (Submodule.subset_span (R := K) (hmem i))
    rwa [inv_smul_smul₀ (Int.cast_ne_zero.2 hN0)] at h

/-- The metrized lattice `Λ' = Λ ∩ W'` in a subspace `W'` [KKOY, Lemma 7.1(b)]. -/
@[expose] def restrict (W' : Submodule K W) : MetrizedLattice K W' where
  toEuclideanStructure := Λ.toEuclideanStructure.restrict W'
  lattice := Λ.lattice.comap ((W'.subtype).restrictScalars (𝓞 K))
  fg := by
    refine Submodule.fg_of_fg_map_injective ((W'.subtype).restrictScalars (𝓞 K))
      W'.injective_subtype ?_
    exact Λ.fg.of_le (Submodule.map_comap_le _ _)
  span_lattice := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨n, hn0, hn⟩ := Λ.exists_int_smul_mem (y : W)
    have hy : n • y ∈ Λ.lattice.comap ((W'.subtype).restrictScalars (𝓞 K)) := hn
    have h := Submodule.smul_mem (Submodule.span K _) ((n : K)⁻¹)
      (Submodule.subset_span (R := K) hy)
    rwa [← Int.cast_smul_eq_zsmul K, inv_smul_smul₀ (Int.cast_ne_zero.2 hn0)] at h

/-- The image `Λ''` of `Λ` in `W'' = W/W'`, with `W''_w` identified with the orthogonal
complement of `W'_w` [KKOY, Lemma 7.1(b)]. -/
@[expose] def quotient (W' : Submodule K W) : MetrizedLattice K (W ⧸ W') where
  toEuclideanStructure := Λ.toEuclideanStructure.quotient W'
  lattice := Λ.lattice.map ((W'.mkQ).restrictScalars (𝓞 K))
  fg := Λ.fg.map _
  span_lattice := by
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, Λ.span_lattice,
      Submodule.map_top, Submodule.range_mkQ]

/-- A metrized lattice of rank one in `K`: an `𝓞 K`-submodule `I` of `K` (a fractional ideal)
with the norms `c_w |σ_w(·)|`. -/
@[expose] def ofSubmodule (I : Submodule (𝓞 K) K) (hI : I.FG) (hI0 : I ≠ ⊥)
    (c : InfinitePlace K → ℝ) (hc : ∀ w, c w ≠ 0) : MetrizedLattice K K where
  toEuclideanStructure := EuclideanStructure.scaledEmbedding c hc
  lattice := I
  fg := hI
  span_lattice := by
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff I).1 hI0
    rw [eq_top_iff]
    intro y _
    have h := Submodule.smul_mem (Submodule.span K (I : Set K)) (y / a)
      (Submodule.subset_span (R := K) ha)
    rwa [smul_eq_mul, div_mul_cancel₀ _ ha0] at h


end Constructions

/-- The meromorphic continuation of `Ξ_Λ` (proof of [KKOY, Lemma 8.1]):
`Ξ_Λ(s) = I_Λ(s) + V⁻¹ I_{Λ^∨}(r - s) + V⁻¹/(s - r) - 1/s`, where `V = vol(Λ)`. It agrees with
`xiIntegral` for `Re s > r`. -/
def xi (s : ℂ) : ℂ :=
  Λ.xiTail s + (Λ.covolume : ℂ)⁻¹ * Λ.dual.xiTail (Module.finrank K W - s) +
    (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W) - 1 / s

/-- `Z_Λ(s)` for real `s`: `(2/Reg_K) ∑_{x ∈ (Λ∖0)/U} p(x)^{-s}`. -/
def zetaReal (s : ℝ) : ℝ :=
  2 / NumberField.Units.regulator K *
    ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors, Λ.orbitProdNorm o ^ (-s)

end MetrizedLattice

end Formalization
