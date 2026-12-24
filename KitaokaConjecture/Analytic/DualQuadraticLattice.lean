/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.QuadraticMetrized
public import Mathlib.RingTheory.DedekindDomain.Different
import KitaokaConjecture.DegreeBound.OrthogonalProjection
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# The dual of the metrized lattice of a quadratic lattice

[KKOY, §7]: for a positive definite quadratic lattice `(L, Q)` with bilinear form `B`, let
`L^# = {v ∈ L ⊗ K | B(v, L) ⊂ 𝓞}` be the usual dual lattice. Then `v ↦ B(v, ·)` identifies
`𝔡⁻¹ L^#`, with the norms `Q_w(v_w)^{1/2}`, isometrically with the dual `L^∨` of the metrized
lattice of `L`:

* `QuadLattice.mem_dual_lattice_toMetrized_iff`: `ℓ ∈ L^∨` if and only if `ℓ = B(v, ·)` for some
  `v ∈ 𝔡⁻¹ L^#`, and `QuadLattice.extendedBilin_injective`: such a `v` is unique;
* `QuadLattice.norm_dual_toSpace_extendedBilin`: the dual norm of `B(v, ·)` at `w` is `‖v_w‖`.

We also describe `𝔡⁻¹ L^#` as `{v | B(v, L) ⊂ 𝔡⁻¹}` (`QuadLattice.mem_codifferentSharpDual_iff`),
using that the codifferent is an invertible fractional ideal.
-/

public section

noncomputable section

open NumberField TensorProduct

namespace Formalization

namespace QuadLattice

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L]

/-- The usual dual lattice `L^# = {v ∈ L ⊗ K | B(v, L) ⊂ 𝓞}` of a quadratic lattice [KKOY, §7]. -/
def sharpDual (Q : QuadraticForm (𝓞 K) L) : Submodule (𝓞 K) (K ⊗[𝓞 K] L) :=
  (extendedBilin Q).dualSubmodule (LinearMap.range (TensorProduct.mk (𝓞 K) K L 1))

/-- `𝔡⁻¹ L^#`: the `𝓞`-span of the products `ξ v` with `ξ` in the codifferent `𝔡⁻¹` and
`v ∈ L^#` [KKOY, §7]. -/
def codifferentSharpDual (Q : QuadraticForm (𝓞 K) L) : Submodule (𝓞 K) (K ⊗[𝓞 K] L) :=
  Submodule.span (𝓞 K) (Set.image2 (fun (ξ : K) (v : K ⊗[𝓞 K] L) => ξ • v)
    (codifferent K : Set K) (sharpDual Q : Set (K ⊗[𝓞 K] L)))

omit [NumberField K] in
theorem mem_sharpDual_iff (Q : QuadraticForm (𝓞 K) L) (v : K ⊗[𝓞 K] L) :
    v ∈ sharpDual Q ↔ ∀ x : L, ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = extendedBilin Q v (1 ⊗ₜ x) := by
  simp only [sharpDual, LinearMap.BilinForm.mem_dualSubmodule, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, TensorProduct.mk_apply, Submodule.mem_one]

/-- The codifferent `𝔡⁻¹` is Mathlib's trace dual of `𝓞` over `ℤ`. -/
private theorem codifferent_eq_coe_dual :
    codifferent K =
      ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) := by
  ext ξ
  rw [FractionalIdeal.mem_coe, FractionalIdeal.mem_dual one_ne_zero]
  change (∀ x : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (ξ * x) = n) ↔ _
  constructor
  · intro h a ha
    obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨n, hn⟩ := h x
    exact ⟨n, by rw [Algebra.traceForm_apply]; simpa using hn.symm⟩
  · intro h x
    obtain ⟨n, hn⟩ := h (algebraMap (𝓞 K) K x) ((FractionalIdeal.mem_one_iff _).2 ⟨x, rfl⟩)
    exact ⟨n, by rw [Algebra.traceForm_apply] at hn; simpa using hn.symm⟩

/-- `𝔡⁻¹ L^# = {v | B(v, L) ⊂ 𝔡⁻¹}`, as `𝔡⁻¹ 𝔡 = 𝓞`. -/
theorem mem_codifferentSharpDual_iff (Q : QuadraticForm (𝓞 K) L) (v : K ⊗[𝓞 K] L) :
    v ∈ codifferentSharpDual Q ↔ ∀ x : L, extendedBilin Q v (1 ⊗ₜ x) ∈ codifferent K := by
  constructor
  · intro hv x
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ξ, hξ, u, hu, rfl⟩ := hy
      obtain ⟨r, hr⟩ := (mem_sharpDual_iff Q u).1 hu x
      rw [LinearMap.map_smul₂, smul_eq_mul, ← hr, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hξ
    | zero => simp
    | add y z _ _ hy hz =>
      rw [LinearMap.map_add₂]
      exact add_mem hy hz
    | smul a y _ hy =>
      rw [← algebraMap_smul K a y, LinearMap.map_smul₂, smul_eq_mul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ a hy
  · intro hv
    set D : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have hD : D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have h1 : (1 : K) ∈ (D : Submodule (𝓞 K) K) * ((D⁻¹ : FractionalIdeal _ K) :
        Submodule (𝓞 K) K) := by
      rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ hD, FractionalIdeal.mem_coe]
      exact FractionalIdeal.one_mem_one _
    have key : ∀ t ∈ (D : Submodule (𝓞 K) K) * ((D⁻¹ : FractionalIdeal _ K) :
        Submodule (𝓞 K) K), t • v ∈ codifferentSharpDual Q := by
      intro t ht
      refine Submodule.mul_induction_on ht ?_ ?_
      · intro a ha b hb
        rw [mul_smul]
        refine Submodule.subset_span ⟨a, ?_, b • v, ?_, rfl⟩
        · rw [codifferent_eq_coe_dual]
          exact ha
        · rw [SetLike.mem_coe, mem_sharpDual_iff]
          intro x
          have hx := hv x
          rw [codifferent_eq_coe_dual] at hx
          obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1
            ((FractionalIdeal.mem_inv_iff hD).1 hb _ hx)
          refine ⟨r, ?_⟩
          rw [hr, LinearMap.map_smul₂, smul_eq_mul]
      · intro x y hx hy
        rw [add_smul]
        exact add_mem hx hy
    simpa using key 1 h1

variable [IsTotallyReal K]

omit [IsTotallyReal K] in
/-- Every `v ∈ L ⊗ K` has a nonzero multiple `N v` in the image of `L`. -/
theorem exists_smul_eq_one_tmul (v : K ⊗[𝓞 K] L) :
    ∃ N : 𝓞 K, N ≠ 0 ∧ ∃ y : L, N • v = 1 ⊗ₜ y := by
  induction v using TensorProduct.inductionOn with
  | tmul a l =>
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
    refine ⟨s, nonZeroDivisors.coe_ne_zero s, r • l, ?_⟩
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]
    exact hrs
  | add v₁ v₂ h₁ h₂ =>
    obtain ⟨N₁, hN₁, y₁, hy₁⟩ := h₁
    obtain ⟨N₂, hN₂, y₂, hy₂⟩ := h₂
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, N₂ • y₁ + N₁ • y₂, ?_⟩
    rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← hy₁,
      ← hy₂, mul_comm N₁ N₂, mul_smul, mul_comm N₂ N₁, mul_smul]

/-- The extended form of a positive definite quadratic lattice is anisotropic. -/
theorem eq_zero_of_extendedForm_eq_zero {Q : QuadraticForm (𝓞 K) L} (hQ : PosDef Q)
    {v : K ⊗[𝓞 K] L} (hv : extendedForm Q v = 0) : v = 0 := by
  obtain ⟨N, hN, y, hy⟩ := exists_smul_eq_one_tmul v
  have hNK : algebraMap (𝓞 K) K N ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
  have hy0 : y = 0 := by
    by_contra hy0
    have h := extendedForm_one_tmul Q y
    rw [← hy, ← algebraMap_smul K N v, QuadraticMap.map_smul, hv, smul_zero, eq_comm,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)] at h
    exact Pos.ne_zero (hQ y hy0) h
  rw [hy0, TensorProduct.tmul_zero, ← algebraMap_smul K N v] at hy
  exact (smul_eq_zero.1 hy).resolve_left hNK

/-- For positive definite `Q`, `v ↦ B(v, ·)` is injective. -/
theorem extendedBilin_injective {Q : QuadraticForm (𝓞 K) L} (hQ : PosDef Q) :
    Function.Injective (extendedBilin Q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  refine eq_zero_of_extendedForm_eq_zero hQ ?_
  have h := extendedBilin_eq_half_polar Q v v
  rw [hv, LinearMap.zero_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul,
    mul_div_cancel_left₀ _ two_ne_zero] at h
  exact h.symm

variable [Module.Finite (𝓞 K) L]

/-- For positive definite `Q`, `v ↦ B(v, ·)` is a bijection `L ⊗ K → (L ⊗ K)^*`. -/
theorem extendedBilin_bijective {Q : QuadraticForm (𝓞 K) L} (hQ : PosDef Q) :
    Function.Bijective (extendedBilin Q) := by
  refine ⟨extendedBilin_injective hQ, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 (extendedBilin_injective hQ)

variable [Module.IsTorsionFree (𝓞 K) L]

/-- `ℓ ∈ L^∨` if and only if `ℓ(L) ⊂ 𝔡⁻¹`. -/
theorem mem_dual_lattice_toMetrized_iff_forall (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (ℓ : Module.Dual K (K ⊗[𝓞 K] L)) :
    ℓ ∈ (toMetrized Q hQ).dual.lattice ↔ ∀ x : L, ℓ (1 ⊗ₜ x) ∈ codifferent K := by
  rw [MetrizedLattice.mem_dual_lattice, lattice_toMetrized]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    TensorProduct.mk_apply]

/-- [KKOY, §7]: `v ↦ B(v, ·)` maps `𝔡⁻¹ L^#` onto the dual `L^∨` of the metrized lattice of `L`
(and injectively, by `extendedBilin_injective`). -/
theorem mem_dual_lattice_toMetrized_iff (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (ℓ : Module.Dual K (K ⊗[𝓞 K] L)) :
    ℓ ∈ (toMetrized Q hQ).dual.lattice ↔ ∃ v ∈ codifferentSharpDual Q, extendedBilin Q v = ℓ := by
  rw [mem_dual_lattice_toMetrized_iff_forall]
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := (extendedBilin_bijective hQ).2 ℓ
    exact ⟨v, (mem_codifferentSharpDual_iff Q v).2 h, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (mem_codifferentSharpDual_iff Q v).1 hv

/-- [KKOY, §7]: `v ↦ B(v, ·)` maps `𝔡⁻¹ L^#` onto `L^∨`. -/
theorem map_codifferentSharpDual (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q) :
    (codifferentSharpDual Q).map ((extendedBilin Q).restrictScalars (𝓞 K)) =
      (toMetrized Q hQ).dual.lattice := by
  ext ℓ
  rw [mem_dual_lattice_toMetrized_iff, Submodule.mem_map]
  rfl

/-- At each place `w`, the vector of `W_w` representing the functional `B(v, ·)_w` is `v_w`. -/
theorem dualVector_extendedBilin (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (w : InfinitePlace K) (v : K ⊗[𝓞 K] L) :
    (toMetrized Q hQ).dualVector w (extendedBilin Q v) = (toMetrized Q hQ).toSpace w v := by
  set Λ := toMetrized Q hQ
  have hfun : Λ.dualFunctional w (extendedBilin Q v) = innerₛₗ ℝ (Λ.toSpace w v) := by
    refine LinearMap.ext_on_range (Λ.span_range w) fun x => ?_
    rw [EuclideanStructure.dualFunctional_toSpace, innerₛₗ_apply_apply, inner_toSpace]
  refine ext_inner_right ℝ fun y => ?_
  rw [EuclideanStructure.inner_dualVector, hfun, innerₛₗ_apply_apply]

/-- [KKOY, §7]: the identification `v ↦ B(v, ·)` of `𝔡⁻¹ L^#` with `L^∨` is isometric at every
place: the dual norm of `B(v, ·)` at `w` is `‖v_w‖ = Q_w(v_w)^{1/2}`. -/
theorem norm_dual_toSpace_extendedBilin (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (w : InfinitePlace K) (v : K ⊗[𝓞 K] L) :
    ‖(toMetrized Q hQ).dual.toSpace w (extendedBilin Q v)‖ = ‖(toMetrized Q hQ).toSpace w v‖ := by
  rw [MetrizedLattice.dual_toEuclideanStructure, EuclideanStructure.norm_dual_toSpace,
    dualVector_extendedBilin]

/-- The squared dual norm of `B(v, ·)` at `w` is `σ_w(Q(v))` [KKOY, §7]. -/
theorem norm_dual_toSpace_extendedBilin_sq (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (w : InfinitePlace K) (v : K ⊗[𝓞 K] L) :
    ‖(toMetrized Q hQ).dual.toSpace w (extendedBilin Q v)‖ ^ 2 =
      realEmbedding K w (extendedForm Q v) := by
  rw [norm_dual_toSpace_extendedBilin, norm_toSpace_sq]

end QuadLattice

end Formalization
