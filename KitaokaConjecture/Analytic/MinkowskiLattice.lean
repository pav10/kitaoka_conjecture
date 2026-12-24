/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
public import KitaokaConjecture.Analytic.PoissonSummation
public import KitaokaConjecture.Analytic.UnitTorusGeometry
public import KitaokaConjecture.TraceNorm
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# The ring of integers as a lattice in `ℝ^d`

For a totally real field `K` of degree `d`, the real embeddings `σ_w` map `K` into
`ℝ^d = EuclideanSpace ℝ (InfinitePlace K)`. The image of `𝓞 K` is a full lattice of covolume
`√|disc K| = D^{d/2}`, and with respect to the standard inner product, which restricts to the trace
form, its dual lattice is the image of the codifferent `𝔡⁻¹` [KKOY, proof of Lemma 9.3]. Nonzero
elements `ξ` of the codifferent satisfy `|N(ξ)| ≥ N(𝔡)⁻¹ = |disc K|⁻¹`. We obtain the lattice by
transporting Mathlib's `NumberField.mixedEmbedding.integerLattice` along the identification of
`ℝ^d` with the mixed space of `K`, which preserves volume as `K` has no complex places.
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped nonZeroDivisors

namespace Formalization

universe u

/-- `D^d = |disc K|`. -/
theorem rootDiscriminant_pow_finrank (F : Type*) [Field F] [NumberField F] :
    rootDiscriminant F ^ Module.finrank ℚ F = |(discr F : ℝ)| :=
  Real.rpow_inv_natCast_pow (abs_nonneg _) Module.finrank_pos.ne'

variable (K : Type u) [Field K] [NumberField K] [IsTotallyReal K]

section Places

omit [NumberField K] in
theorem realEmbedding_injective : Function.Injective (realEmbedding K) := by
  intro w w' h
  exact InfinitePlace.ext w w' fun x => by rw [← abs_realEmbedding, ← abs_realEmbedding, h]

theorem card_infinitePlace : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← InfinitePlace.card_add_two_mul_card_eq_rank,
    IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, add_zero]

/-- For a totally real field, the places correspond to the real embeddings. -/
def realEmbeddingEquiv : InfinitePlace K ≃ (K →+* ℝ) :=
  Equiv.ofBijective (realEmbedding K) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨realEmbedding_injective K, by rw [card_infinitePlace, card_realEmbeddings]⟩

theorem realEmbeddingEquiv_apply (w : InfinitePlace K) :
    realEmbeddingEquiv K w = realEmbedding K w := (rfl)

variable {K}

/-- `Tr_{K/ℚ}(x) = ∑_w σ_w(x)`. -/
theorem trace_eq_sum_realEmbedding (x : K) :
    (Algebra.trace ℚ K x : ℝ) = ∑ w, realEmbedding K w x := by
  rw [absoluteTrace_eq_sum_realEmbeddings]
  exact (Fintype.sum_equiv (realEmbeddingEquiv K) _ _ fun _ => rfl).symm

/-- `|N_{K/ℚ}(x)| = ∏_w |σ_w(x)|`. -/
theorem abs_norm_eq_prod_abs_realEmbedding (x : K) :
    (|Algebra.norm ℚ x| : ℝ) = ∏ w, |realEmbedding K w x| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [show w.mult = 1 by simp, pow_one, abs_realEmbedding]

/-- A field element is totally positive iff it is positive at every place. -/
theorem totallyPositive_iff (x : K) :
    TotallyPositive x ↔ ∀ w, 0 < realEmbedding K w x := by
  refine ⟨fun h w => h _, fun h σ => ?_⟩
  obtain ⟨w, rfl⟩ := (realEmbeddingEquiv K).surjective σ
  exact h w

end Places

section Lattice

/-- The embedding `x ↦ (σ_w(x))_w` of `K` into `ℝ^d`. -/
def minkowski : K →+ EuclideanSpace ℝ (InfinitePlace K) where
  toFun x := WithLp.toLp 2 fun w => realEmbedding K w x
  map_zero' := by ext w; simp
  map_add' x y := by ext w; simp

variable {K}

theorem minkowski_apply (x : K) (w : InfinitePlace K) :
    (minkowski K x).ofLp w = realEmbedding K w x := (rfl)

theorem minkowski_injective : Function.Injective (minkowski K) := by
  intro x y h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (realEmbedding K w).injective (by rw [← minkowski_apply, h, minkowski_apply])

/-- The standard inner product restricts to the trace form: `⟪σ(x), σ(y)⟫ = Tr(x y)`. -/
theorem inner_minkowski (x y : K) :
    inner ℝ (minkowski K x) (minkowski K y) = (Algebra.trace ℚ K (x * y) : ℝ) := by
  rw [trace_eq_sum_realEmbedding, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [minkowski_apply, mul_comm]

theorem minkowski_intCast_smul (n : ℤ) (x : K) : minkowski K ((n : K) * x) = n • minkowski K x := by
  rw [← zsmul_eq_mul, map_zsmul]

instance isEmpty_complexPlaces : IsEmpty {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
  ⟨fun w => InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal w.1) w.2⟩

variable (K) in
/-- `ℝ^d` is the mixed space of a totally real field. -/
def toMixed : EuclideanSpace ℝ (InfinitePlace K) ≃L[ℝ] mixedEmbedding.mixedSpace K :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := (fun w => x.ofLp w.1, 0)
      invFun p := WithLp.toLp 2 fun w => p.1 ⟨w, IsTotallyReal.isReal w⟩
      map_add' x y := by ext <;> simp
      map_smul' c x := by ext <;> simp
      left_inv x := rfl
      right_inv p := Prod.ext rfl (Subsingleton.elim _ _) }

theorem toMixed_apply (x : EuclideanSpace ℝ (InfinitePlace K)) :
    toMixed K x = (fun w => x.ofLp w.1, 0) := (rfl)

theorem toMixed_minkowski (x : K) : toMixed K (minkowski K x) = mixedEmbedding K x :=
  Prod.ext (funext fun w => (mixedEmbedding.mixedEmbedding_apply_isReal K x w).symm)
    (Subsingleton.elim _ _)

open Classical in
theorem measurePreserving_toMixed :
    MeasurePreserving (toMixed K) (volume : Measure (EuclideanSpace ℝ (InfinitePlace K)))
      (volume : Measure (mixedEmbedding.mixedSpace K)) := by
  let f : {w : InfinitePlace K // InfinitePlace.IsReal w} ≃ InfinitePlace K :=
    Equiv.subtypeUnivEquiv fun w => IsTotallyReal.isReal w
  have h1 := PiLp.volume_preserving_ofLp (InfinitePlace K)
  have h2 := (measurePreserving_piCongrLeft (fun _ : InfinitePlace K => (volume : Measure ℝ))
    f).symm
  have h3 : MeasurePreserving
      (fun p : {w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ =>
        (p, (0 : {w : InfinitePlace K // InfinitePlace.IsComplex w} → ℂ))) volume volume := by
    refine ⟨measurable_prodMk_right, ?_⟩
    rw [show (volume : Measure (mixedEmbedding.mixedSpace K)) =
      (volume : Measure ({w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ)).prod volume from rfl,
      show (volume : Measure ({w : InfinitePlace K // InfinitePlace.IsComplex w} → ℂ)) =
        Measure.dirac 0 from Measure.pi_of_empty _ 0, Measure.prod_dirac]
  have h := h3.comp (h2.comp h1)
  convert h using 1
  funext x
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  funext w
  simp [toMixed_apply, f, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

open Classical in
variable (K) in
/-- The image `σ(𝓞 K)` of the ring of integers, a full lattice in `ℝ^d`. -/
def integerLattice : Submodule ℤ (EuclideanSpace ℝ (InfinitePlace K)) :=
  ZLattice.comap (E := mixedEmbedding.mixedSpace K) (F := EuclideanSpace ℝ (InfinitePlace K)) ℝ
    (mixedEmbedding.integerLattice K) (toMixed K).toLinearEquiv.toLinearMap

open Classical in
instance instDiscreteTopologySubtypeEuclideanSpaceRealInfinitePlaceMemSubmoduleIntIntegerLattice :
    DiscreteTopology (integerLattice K) := by
  unfold integerLattice; infer_instance

open Classical in
instance instIsZLatticeRealEuclideanSpaceInfinitePlaceIntegerLattice :
    IsZLattice ℝ (integerLattice K) := by
  unfold integerLattice; infer_instance

open Classical in
theorem mem_integerLattice {y : EuclideanSpace ℝ (InfinitePlace K)} :
    y ∈ integerLattice K ↔ ∃ α : 𝓞 K, minkowski K α = y := by
  rw [integerLattice, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    mixedEmbedding.integerLattice, LinearMap.mem_range]
  refine exists_congr fun α => ?_
  change mixedEmbedding K (α : K) = toMixed K y ↔ _
  rw [← toMixed_minkowski]
  exact (toMixed K).injective.eq_iff

theorem minkowski_mem_integerLattice (α : 𝓞 K) : minkowski K α ∈ integerLattice K :=
  mem_integerLattice.2 ⟨α, rfl⟩

open Classical in
/-- The covolume of `σ(𝓞 K)` is `√|disc K|`. -/
theorem covolume_integerLattice :
    ZLattice.covolume (integerLattice K) = Real.sqrt |(discr K : ℝ)| := by
  rw [integerLattice, ZLattice.covolume_comap _ volume volume measurePreserving_toMixed,
    mixedEmbedding.covolume_integerLattice, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero,
    one_mul]

/-- `𝓞 K ≃ σ(𝓞 K)`. -/
def integerLatticeEquiv : 𝓞 K ≃ integerLattice K :=
  Equiv.ofBijective (fun α => ⟨minkowski K α, minkowski_mem_integerLattice α⟩)
    ⟨fun _ _ h => RingOfIntegers.coe_injective (minkowski_injective (congrArg Subtype.val h)),
      fun y => (mem_integerLattice.1 y.2).imp fun _ h => Subtype.ext h⟩

theorem coe_integerLatticeEquiv (α : 𝓞 K) :
    (integerLatticeEquiv α : EuclideanSpace ℝ (InfinitePlace K)) = minkowski K α := (rfl)

end Lattice

section Codifferent

variable {K}

omit [IsTotallyReal K] in
theorem mem_codifferent {ξ : K} :
    ξ ∈ codifferent K ↔ ∀ x : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (ξ * x) = n := Iff.rfl

omit [IsTotallyReal K] in
/-- The codifferent is Mathlib's trace dual `FractionalIdeal.dual ℤ ℚ 1`. -/
theorem mem_codifferent_iff_mem_dual {ξ : K} :
    ξ ∈ codifferent K ↔ ξ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [FractionalIdeal.mem_dual one_ne_zero, mem_codifferent]
  constructor
  · intro h a ha
    obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨n, hn⟩ := h x
    exact ⟨n, by rw [Algebra.traceForm_apply]; simpa using hn.symm⟩
  · intro h x
    obtain ⟨n, hn⟩ := h (algebraMap (𝓞 K) K x) ((FractionalIdeal.mem_one_iff _).2 ⟨x, rfl⟩)
    exact ⟨n, by rw [Algebra.traceForm_apply] at hn; simpa using hn.symm⟩

omit [IsTotallyReal K] in
theorem codifferent_eq_dual :
    codifferent K = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
  SetLike.ext fun _ => mem_codifferent_iff_mem_dual

omit [IsTotallyReal K] in
theorem fg_codifferent : (codifferent K).FG := by
  rw [codifferent_eq_dual]
  exact FractionalIdeal.fg_of_isNoetherianRing le_rfl _

omit [IsTotallyReal K] in
theorem one_mem_codifferent : (1 : K) ∈ codifferent K :=
  mem_codifferent.2 fun x => ⟨Algebra.trace ℤ (𝓞 K) x, by rw [one_mul, Algebra.coe_trace_int]⟩

omit [IsTotallyReal K] in
theorem codifferent_ne_bot : codifferent K ≠ ⊥ := fun h =>
  one_ne_zero ((Submodule.mem_bot _).1 (h ▸ one_mem_codifferent))

omit [IsTotallyReal K] in
/-- `|N(ξ)| ≥ N(𝔡)⁻¹ = |disc K|⁻¹` for nonzero `ξ ∈ 𝔡⁻¹`, as `ξ 𝔡` is integral
[KKOY, proof of Lemma 9.3]. -/
theorem one_le_abs_discr_mul_abs_norm {ξ : K} (hξ : ξ ∈ codifferent K) (h0 : ξ ≠ 0) :
    1 ≤ |(discr K : ℝ)| * |(Algebra.norm ℚ ξ : ℝ)| := by
  set I : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.spanSingleton _ ξ
  set 𝔡 : FractionalIdeal (𝓞 K)⁰ K := ↑(differentIdeal ℤ (𝓞 K))
  have hd0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero _ _ one_ne_zero
  have hle : I * 𝔡 ≤ 1 := by
    have h1 : I ≤ FractionalIdeal.dual ℤ ℚ 1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.2 (mem_codifferent_iff_mem_dual.1 hξ)
    calc I * 𝔡 ≤ FractionalIdeal.dual ℤ ℚ 1 * 𝔡 := mul_le_mul_left h1 _
      _ = 1 := by rw [show 𝔡 = _ from coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), mul_inv_cancel₀ hd0]
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  have hI0 : I ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact h0
  have h𝔡0 : 𝔡 ≠ 0 := by
    rw [show 𝔡 = _ from coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]; exact inv_ne_zero hd0
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact mul_ne_zero hI0 h𝔡0 (by rw [← hJ]; simp)
  have hnorm : (Ideal.absNorm J : ℚ) = |Algebra.norm ℚ ξ| * |(discr K : ℚ)| := by
    rw [← FractionalIdeal.coeIdeal_absNorm (K := K), hJ, map_mul,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm (K := K),
      absNorm_differentIdeal K, Nat.cast_natAbs, Int.cast_abs]
  have hJ1 : (1 : ℚ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hJ0)
  rw [hnorm] at hJ1
  have : (1 : ℝ) ≤ ((|Algebra.norm ℚ ξ| * |(discr K : ℚ)| : ℚ) : ℝ) := by exact_mod_cast hJ1
  push_cast at this
  linarith

/-- The image of the codifferent is the dual lattice of `σ(𝓞 K)` for the standard inner product
[KKOY, proof of Lemma 9.3]. -/
theorem minkowski_mem_dualLattice {ξ : K} (hξ : ξ ∈ codifferent K) :
    minkowski K ξ ∈ dualLattice (integerLattice K) := by
  rw [mem_dualLattice]
  intro x hx
  obtain ⟨α, rfl⟩ := mem_integerLattice.1 hx
  obtain ⟨n, hn⟩ := mem_codifferent.1 hξ α
  exact ⟨n, by rw [inner_minkowski, hn]; push_cast; rfl⟩

theorem exists_mem_codifferent_of_mem_dualLattice {y : EuclideanSpace ℝ (InfinitePlace K)}
    (hy : y ∈ dualLattice (integerLattice K)) : ∃ ξ ∈ codifferent K, minkowski K ξ = y := by
  classical
  have hy' := mem_dualLattice.1 hy
  set B := RingOfIntegers.basis K
  set b := integralBasis K
  have hb : ∀ i, b i = (B i : K) := fun i => integralBasis_apply K i
  choose n hn using fun i => hy' _ (minkowski_mem_integerLattice (B i))
  set ξ : K := b.traceDual.equivFun.symm fun i => (n i : ℚ)
  have hξ : ∀ i, Algebra.trace ℚ K (ξ * b i) = n i := fun i => by
    have := b.traceDual_repr_apply ξ i
    rw [Algebra.traceForm_apply] at this
    rw [← this, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  let φ : 𝓞 K →ₗ[ℤ] ℝ := ((Rat.castHom ℝ).toAddMonoidHom.comp
    ((Algebra.trace ℚ K).toAddMonoidHom.comp
    ((AddMonoidHom.mulLeft ξ).comp (algebraMap (𝓞 K) K).toAddMonoidHom))).toIntLinearMap
  let ψ : 𝓞 K →ₗ[ℤ] ℝ := ((innerₛₗ ℝ y).toAddMonoidHom.comp
    ((minkowski K).comp (algebraMap (𝓞 K) K).toAddMonoidHom)).toIntLinearMap
  have hφψ : φ = ψ := B.ext fun i => by
    change ((Algebra.trace ℚ K (ξ * (B i : K)) : ℚ) : ℝ) = inner ℝ y (minkowski K (B i : K))
    rw [hn i, ← hb, hξ i]
    simp
  have key : ∀ x : 𝓞 K, (Algebra.trace ℚ K (ξ * x) : ℝ) = inner ℝ y (minkowski K x) :=
    fun x => LinearMap.congr_fun hφψ x
  refine ⟨ξ, mem_codifferent.2 fun x => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hy' _ (minkowski_mem_integerLattice x)
    exact ⟨m, by exact_mod_cast (key x).trans hm⟩
  · have horth : ∀ v ∈ (integerLattice K : Set (EuclideanSpace ℝ (InfinitePlace K))),
        v ∈ LinearMap.ker (innerₛₗ ℝ (minkowski K ξ - y)) := by
      intro v hv
      obtain ⟨α, rfl⟩ := mem_integerLattice.1 hv
      rw [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_sub_left, inner_minkowski, key, sub_self]
    have hle := Submodule.span_le.2 horth
    rw [IsZLattice.span_top] at hle
    have h := hle (Submodule.mem_top (x := minkowski K ξ - y))
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero, sub_eq_zero] at h
    exact h

theorem mem_dualLattice_integerLattice {y : EuclideanSpace ℝ (InfinitePlace K)} :
    y ∈ dualLattice (integerLattice K) ↔ ∃ ξ ∈ codifferent K, minkowski K ξ = y :=
  ⟨exists_mem_codifferent_of_mem_dualLattice, fun ⟨_, hξ, h⟩ => h ▸ minkowski_mem_dualLattice hξ⟩

/-- `𝔡⁻¹ ≃ σ(𝔡⁻¹) = σ(𝓞 K)^*`. -/
def codifferentEquiv : codifferent K ≃ dualLattice (integerLattice K) :=
  Equiv.ofBijective (fun ξ => ⟨minkowski K ξ, minkowski_mem_dualLattice ξ.2⟩)
    ⟨fun _ _ h => Subtype.ext (minkowski_injective (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨ξ, hξ, h⟩ := exists_mem_codifferent_of_mem_dualLattice y.2
        exact ⟨⟨ξ, hξ⟩, Subtype.ext h⟩⟩

theorem coe_codifferentEquiv (ξ : codifferent K) :
    (codifferentEquiv ξ : EuclideanSpace ℝ (InfinitePlace K)) = minkowski K ξ := (rfl)

end Codifferent

section RankOne

/-- The metrized lattice `Λ` of rank one of [KKOY, proof of Lemma 9.3]: the codifferent `𝔡⁻¹`
with the norms `‖ξ_w‖ = D |σ_w(ξ)|`. -/
def codifferentLattice : MetrizedLattice K K :=
  MetrizedLattice.ofSubmodule (codifferent K) fg_codifferent codifferent_ne_bot
    (fun _ => rootDiscriminant K) fun _ => (rootDiscriminant_pos K).ne'

variable {K}

theorem codifferentLattice_lattice : (codifferentLattice K).lattice = codifferent K := (rfl)

theorem norm_codifferentLattice_toSpace (w : InfinitePlace K) (x : K) :
    ‖(codifferentLattice K).toSpace w x‖ = rootDiscriminant K * |realEmbedding K w x| := by
  change ‖rootDiscriminant K * realEmbedding K w x‖ = _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rootDiscriminant_pos K)]

theorem prodNorm_codifferentLattice (x : K) :
    (codifferentLattice K).prodNorm x = |(discr K : ℝ)| * |(Algebra.norm ℚ x : ℝ)| := by
  simp_rw [EuclideanStructure.prodNorm, norm_codifferentLattice_toSpace,
    Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, card_infinitePlace, rootDiscriminant_pow_finrank,
    abs_norm_eq_prod_abs_realEmbedding]

/-- `m(Λ) ≥ 1` [KKOY, proof of Lemma 9.3]. -/
theorem one_le_minimum_codifferentLattice : 1 ≤ (codifferentLattice K).minimum := by
  rw [MetrizedLattice.minimum]
  have h1 : (1 : K) ∈ (codifferentLattice K).lattice := by
    rw [codifferentLattice_lattice]
    exact one_mem_codifferent
  refine le_csInf ⟨_, Set.mem_image_of_mem _ ⟨h1, one_ne_zero⟩⟩ ?_
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  rw [codifferentLattice_lattice] at hx
  refine Real.one_le_rpow ?_ (by positivity)
  rw [prodNorm_codifferentLattice]
  exact one_le_abs_discr_mul_abs_norm hx hx0

end RankOne

end Formalization
