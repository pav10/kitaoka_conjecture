/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.QuadraticMetrized
import KitaokaConjecture.Analytic.LatticeBasics
import all KitaokaConjecture.Analytic.Torus
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Comparing a universal lattice with the totally positive integers

[KKOY, §9, (9.1)]: if `L` is universal, distinct elements of `𝓞⁺` are represented by distinct
vectors of `L`, so `∑_{α ∈ 𝓞⁺} exp(-π y² ∑_w u_w² σ_w(α)) ≤ Θ_L(y, u)`; both sides are
invariant under the units.
-/

public section

noncomputable section

open NumberField TensorProduct

namespace Formalization

namespace QuadLattice

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L] [Module.Finite (𝓞 K) L]
  [Module.IsTorsionFree (𝓞 K) L]

/-- The left-hand side of (9.1): `∑_{α ∈ 𝓞⁺} exp(-π y² ∑_w u_w² σ_w(α))`. -/
def positiveThetaSum (y : ℝ) (u : InfinitePlace K → ℝ) : ℝ :=
  ∑' α : {α : 𝓞 K // Pos α},
    Real.exp (-Real.pi * y ^ 2 * ∑ w, u w ^ 2 * realEmbedding K w ((α : 𝓞 K) : K))

/-- (9.1) [KKOY, §9]. -/
theorem positiveThetaSum_le_theta (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (hU : IsUniversal Q) {y : ℝ} (hy : 0 < y) {u : InfinitePlace K → ℝ}
    (hu : IsTorusPoint K u) :
    positiveThetaSum y u ≤ (toMetrized Q hQ).theta y u := by
  set Λ := toMetrized Q hQ
  choose l hl using fun α : {α : 𝓞 K // Pos α} => hU α α.2
  have hmem : ∀ α, (1 : K) ⊗ₜ[𝓞 K] l α ∈ Λ.lattice := fun α => by
    rw [lattice_toMetrized]
    exact ⟨l α, rfl⟩
  let f : {α : 𝓞 K // Pos α} → Λ.lattice := fun α => ⟨_, hmem α⟩
  have hform : ∀ α, extendedForm Q ((f α : Λ.lattice) : K ⊗[𝓞 K] L) = ((α : 𝓞 K) : K) :=
    fun α => by simp only [f, extendedForm_one_tmul, hl]
  have hf : Function.Injective f := fun α β h => by
    have := hform α
    rw [h, hform β] at this
    exact Subtype.ext (RingOfIntegers.coe_injective this).symm
  have hterm : ∀ α : {α : 𝓞 K // Pos α},
      Real.exp (-Real.pi * y ^ 2 * ∑ w, u w ^ 2 * realEmbedding K w ((α : 𝓞 K) : K)) =
        Real.exp (-Real.pi * y ^ 2 *
          ∑ w, u w ^ 2 * ‖Λ.toSpace w ((f α : Λ.lattice) : K ⊗[𝓞 K] L)‖ ^ 2) := fun α => by
    simp_rw [Λ, norm_toSpace_sq, hform]
  rw [positiveThetaSum, MetrizedLattice.theta, tsum_congr hterm]
  exact tsum_comp_le_tsum_of_inj (Λ.summable_theta hy hu.1) (fun _ => (Real.exp_pos _).le) hf

theorem isUnitInvariant_positiveThetaSum (y : ℝ) :
    IsUnitInvariant K (positiveThetaSum (K := K) y) := by
  intro ε u
  have hε : Pos ((ε : 𝓞 K) ^ 2) := fun σ => by
    have h0 : σ ((ε : 𝓞 K) : K) ≠ 0 := by
      rw [_root_.map_ne_zero]
      exact_mod_cast ε.ne_zero
    push_cast
    rw [map_pow]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
  let e : {α : 𝓞 K // Pos α} ≃ {α : 𝓞 K // Pos α} :=
    (Units.mulLeft (ε ^ 2)).subtypeEquiv fun α => by
      simp only [Units.mulLeft_apply, Units.val_pow_eq_pow_val]
      exact ⟨Pos.mul hε, Pos.of_mul_left hε⟩
  rw [positiveThetaSum, positiveThetaSum, ← e.tsum_eq (fun α : {α : 𝓞 K // Pos α} =>
    Real.exp (-Real.pi * y ^ 2 * ∑ w, u w ^ 2 * realEmbedding K w ((α : 𝓞 K) : K)))]
  refine tsum_congr fun α => ?_
  congr 3
  funext w
  simp only [e, Equiv.subtypeEquiv_apply, Units.mulLeft_apply, Units.val_pow_eq_pow_val, unitScale,
    ← abs_realEmbedding]
  push_cast
  rw [map_mul, map_pow, mul_pow, sq_abs]
  ring

end QuadLattice

end Formalization
