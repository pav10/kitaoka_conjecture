/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.Duality
public import KitaokaConjecture.Analytic.LatticeCovolume
public import KitaokaConjecture.Analytic.LatticeBasics
import all KitaokaConjecture.Analytic.EuclideanStructure

/-!
# Covolume, theta series and minimum of dual and double dual lattices

[KKOY, §7]: since `ℓ ↦ (ℓ_w)_w` maps `Λ^∨` onto the dual lattice of the image of `Λ` in `W_∞`
(`MetrizedLattice.dualLattice_image`), we get `vol(Λ^∨) = vol(Λ)⁻¹`, (7.3), and the double dual
`Λ^∨∨` has the same image in `W_∞` as `Λ`, hence the same theta series, covolume and minimum.
-/

public section

noncomputable section

open NumberField

namespace Formalization

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-- The image of `Λ^∨` in `W_∞` is the dual lattice of the image of `Λ`. -/
theorem dual_image_eq : Λ.dual.image = dualLattice Λ.image := by
  rw [Λ.dualLattice_image]
  ext y
  change y ∈ Λ.dual.image ↔ ∃ z ∈ Λ.dual.image, Λ.dualAmbientEquiv z = y
  simp only [Λ.dualAmbientEquiv_apply]
  exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, hzy⟩ => hzy ▸ hz⟩

/-- The image of `Λ^∨∨` in `W_∞` is the image of `Λ`. -/
theorem dual_dual_image_eq : Λ.dual.dual.image = Λ.image := by
  rw [Λ.dual.dual_image_eq, Λ.dual_image_eq]
  exact EuclideanLattice.dualLattice_dualLattice Λ.image

/-- Canonical evaluation into the bidual preserves each Euclidean component [KKOY, §7]. -/
theorem toSpace_dual_dual_eval (x : W) (w : InfinitePlace K) :
    Λ.dual.dual.toSpace w (Module.Dual.eval K W x) = Λ.toSpace w x := by
  change Λ.toEuclideanStructure.dual.dualVector w (Module.Dual.eval K W x) = Λ.toSpace w x
  symm
  apply Λ.toEuclideanStructure.dual.eq_dualVector
  intro ℓ
  exact (real_inner_comm (Λ.dualVector w ℓ) (Λ.toSpace w x)).trans
    (Λ.inner_dualVector_toSpace w ℓ x)

/-- Canonical evaluation identifies `Λ` with `Λ^∨∨` [KKOY, §7, before (7.3)]. -/
theorem eval_mem_dual_dual_lattice_iff (x : W) :
    Module.Dual.eval K W x ∈ Λ.dual.dual.lattice ↔ x ∈ Λ.lattice := by
  have h : Λ.dual.dual.toAmbient (Module.Dual.eval K W x) = Λ.toAmbient x := by
    change (WithLp.toLp 2 fun w => Λ.dual.dual.toSpace w (Module.Dual.eval K W x)) =
      (WithLp.toLp 2 fun w => Λ.toSpace w x)
    congr 1
    exact funext (Λ.toSpace_dual_dual_eval x)
  constructor
  · intro hx
    have hy := Λ.dual.dual.toAmbient_mem_image hx
    rw [h, Λ.dual_dual_image_eq] at hy
    obtain ⟨y, hy, hyx⟩ := Λ.mem_image.1 hy
    rwa [← Λ.toAmbient_injective hyx]
  · intro hx
    have hy := Λ.toAmbient_mem_image hx
    rw [← Λ.dual_dual_image_eq, ← h] at hy
    obtain ⟨y, hy, hyx⟩ := Λ.dual.dual.mem_image.1 hy
    rwa [← Λ.dual.dual.toAmbient_injective hyx]

/-- The `𝓞 K`-linear equivalence `Λ ≃ Λ^∨∨` induced by evaluation. -/
noncomputable def latticeBidualEquiv : Λ.lattice ≃ₗ[𝓞 K] Λ.dual.dual.lattice :=
  let e := (Module.evalEquiv K W).restrictScalars (𝓞 K)
  e.ofSubmodules Λ.lattice Λ.dual.dual.lattice (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Λ.eval_mem_dual_dual_lattice_iff x).2 hx
    · intro hy
      refine ⟨e.symm y, (Λ.eval_mem_dual_dual_lattice_iff (e.symm y)).1 ?_, e.apply_symm_apply y⟩
      change e (e.symm y) ∈ Λ.dual.dual.lattice
      rwa [e.apply_symm_apply])

@[simp]
theorem coe_latticeBidualEquiv (x : Λ.lattice) :
    (Λ.latticeBidualEquiv x : Module.Dual K (Module.Dual K W)) =
      Module.Dual.eval K W (x : W) := by
  simp only [latticeBidualEquiv, LinearEquiv.ofSubmodules_apply, LinearEquiv.restrictScalars_apply,
    Module.evalEquiv_apply]

omit [FiniteDimensional K W] in
theorem theta_eq_tsum_image (q : ℝ) (u : InfinitePlace K → ℝ) :
    Λ.theta q u = ∑' z : Λ.image,
      Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.proj w (z : Λ.Ambient)‖ ^ 2) := by
  rw [theta_eq_tsum, ← Λ.latticeImageEquiv.tsum_eq]
  simp only [coe_latticeImageEquiv, EuclideanStructure.proj_toAmbient]

/-- `vol(Λ^∨) = vol(Λ)⁻¹` [KKOY, §7]. -/
theorem covolume_dual : Λ.dual.covolume = Λ.covolume⁻¹ := by
  rw [covolume_eq_covolume_image, covolume_eq_covolume_image, Λ.dual_image_eq]
  exact EuclideanLattice.covolume_dualLattice Λ.image

theorem covolume_dual_dual : Λ.dual.dual.covolume = Λ.covolume := by
  rw [covolume_eq_covolume_image, covolume_eq_covolume_image, Λ.dual_dual_image_eq]
  rfl

theorem theta_dual_dual : Λ.dual.dual.theta = Λ.theta := by
  funext q u
  rw [Λ.dual.dual.theta_eq_tsum_image, Λ.theta_eq_tsum_image]
  have h := Λ.dual_dual_image_eq
  refine Equiv.tsum_eq (Equiv.subtypeEquivRight fun x => ?_) fun z : Λ.image =>
    Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.proj w (z : Λ.Ambient)‖ ^ 2)
  rw [h]
  exact Iff.rfl

/-- (7.3): `ν(Λ^∨) = 1 / (D^r ν(Λ))` [KKOY, §7]. -/
theorem normalizedCovolume_dual :
    Λ.dual.normalizedCovolume =
      1 / (rootDiscriminant K ^ (Module.finrank K W) * Λ.normalizedCovolume) := by
  have hD := rootDiscriminant_pos' (K := K)
  have hV : 0 < Λ.covolume := by
    rw [covolume_eq_covolume_image]
    exact ZLattice.covolume_pos Λ.image
  have hV' : 0 < Λ.covolume ^ ((Module.finrank ℚ K : ℝ)⁻¹) := Real.rpow_pos_of_pos hV _
  have hE : 0 < rootDiscriminant K ^ ((Module.finrank K W : ℝ) / 2) := Real.rpow_pos_of_pos hD _
  have key : rootDiscriminant K ^ Module.finrank K W =
      (rootDiscriminant K ^ ((Module.finrank K W : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hD.le]
    ring_nf
  rw [normalizedCovolume_eq, normalizedCovolume_eq, Λ.covolume_dual, Subspace.dual_finrank_eq,
    Real.inv_rpow hV.le, show -(Module.finrank K W : ℝ) / 2 = -((Module.finrank K W : ℝ) / 2) by
      ring, Real.rpow_neg hD.le, key]
  field_simp

omit [FiniteDimensional K W] in
theorem minimum_eq_sInf_image : Λ.minimum = sInf ((fun z : Λ.Ambient =>
    (∏ w, ‖Λ.proj w z‖) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) '' ((Λ.image : Set Λ.Ambient) \ {0})) := by
  have := Λ.finiteDimensional
  rw [minimum_eq_sInf]
  congr 1
  ext t
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨Λ.toAmbient x, ⟨Λ.toAmbient_mem_image hx, fun h => hx0 ?_⟩, rfl⟩
    exact Λ.toAmbient_injective ((h : Λ.toAmbient x = 0).trans (map_zero _).symm)
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Λ.mem_image.1 hz
    refine ⟨x, ⟨hx, fun h => hz0 ?_⟩, rfl⟩
    rw [Set.mem_singleton_iff.1 h, map_zero]
    rfl

theorem minimum_dual_dual : Λ.dual.dual.minimum = Λ.minimum := by
  rw [Λ.dual.dual.minimum_eq_sInf_image, Λ.minimum_eq_sInf_image]
  have h := Λ.dual_dual_image_eq
  rw [h]
  rfl

end MetrizedLattice

end Formalization
