/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.LatticeBasics
public import KitaokaConjecture.External
public import KitaokaConjecture.Analytic.PoissonSummation
public import KitaokaConjecture.Analytic.Duality
import Mathlib.Tactic.Ring

/-!
# Two properties of theta series

[KKOY, Lemma 7.1]: (a) the Poisson–Riemann–Roch formula
`Θ_Λ(q, u) = Θ_{Λ^∨}(q⁻¹, u⁻¹) / (q^{rd} vol(Λ))`; (b) for a nonzero proper subspace `W'`,
`Λ' = Λ ∩ W'` and the image `Λ''` of `Λ` in `W/W'` are metrized lattices with
`ν(Λ) = ν(Λ') ν(Λ'')` (`MetrizedLattice.normalizedCovolume_eq_mul`) and
`Θ_{Λ^∨}(q, u) ≤ Θ_{Λ'^∨}(q, u) Θ_{Λ''^∨}(q, u)`, from [RS, Lemma 2.3].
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

/-- [KKOY, Lemma 7.1(a)], the Poisson–Riemann–Roch formula
`Θ_Λ(q, u) = Θ_{Λ^∨}(q⁻¹, u⁻¹) / (q^{rd} vol(Λ))`. -/
theorem theta_eq_theta_dual {q : ℝ} (hq : 0 < q)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    Λ.theta q u = Λ.dual.theta q⁻¹ (fun w => (u w)⁻¹) /
      (q ^ (Module.finrank K W * Module.finrank ℚ K) * Λ.covolume) := by
  let c : InfinitePlace K → ℝ := fun w => q * u w
  have hc : ∀ w, c w ≠ 0 := fun w => mul_ne_zero hq.ne' (hu.1 w).ne'
  let φ := Λ.scale c hc
  have h := tsum_exp_neg_pi_norm_sq_comp_eq Λ.image φ (Λ.inner_scale c hc)
  have hdet : |LinearMap.det ((φ : Λ.Ambient ≃L[ℝ] Λ.Ambient) : Λ.Ambient →ₗ[ℝ] Λ.Ambient)| =
      q ^ (Module.finrank K W * Module.finrank ℚ K) := by
    rw [Λ.det_scale, Finset.prod_pow, Finset.prod_mul_distrib, hu.2, mul_one, Finset.prod_const,
      Finset.card_univ, card_infinitePlace K, ← pow_mul, mul_comm]
    exact abs_of_pos (by positivity)
  have h1 : Λ.theta q u = ∑' y : Λ.image, Real.exp (-Real.pi * ‖φ y‖ ^ 2) := by
    rw [theta_eq_tsum, ← Λ.latticeEquivImage.tsum_eq]
    refine tsum_congr fun x => ?_
    rw [coe_latticeEquivImage, Λ.norm_sq_scale_toAmbient, mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [c]
    ring
  have h2 : Λ.dual.theta q⁻¹ (fun w => (u w)⁻¹) =
      ∑' y : dualLattice Λ.image, Real.exp (-Real.pi * ‖φ.symm y‖ ^ 2) := by
    rw [theta_eq_tsum, ← Λ.dualLatticeEquiv.tsum_eq]
    refine tsum_congr fun ℓ => ?_
    rw [coe_dualLatticeEquiv, Λ.norm_sq_scale_symm_dualToAmbient, mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [norm_dual_toSpace]
    simp only [c, mul_inv]
    ring
  rw [h1, h, h2, hdet, covolume_eq_covolume_image, div_eq_inv_mul]

end MetrizedLattice

end Formalization
