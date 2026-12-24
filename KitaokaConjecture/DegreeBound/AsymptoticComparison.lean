/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.DegreeBound.AsymptoticTheta
public import KitaokaConjecture.DegreeBound.ParametricSplit

/-! # The optimized large-degree upper estimate

For [KKOY, Remark 9.5, p. 22], combine the variable split in the proof of Lemma 9.2
with the strict margins above the limiting rank-one and rank-two cutoffs. -/

public section

namespace Formalization.AsymptoticThreshold

open NumberField QuadLattice

universe u

/-- Every ratio above the optimized lower endpoint in [KKOY, Remark 9.5] admits the
upper theta comparison of Lemma 9.2 in sufficiently high degree, uniformly in the lattice. -/
theorem exists_degree_bound_theta_dual_le_prod
    (hZ : ZimmertPositivity)
    {x : ℝ} (hx : threshold < x) :
    ∃ N : ℕ, ∀ {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
      {L : Type u} [AddCommGroup L] [Module (𝓞 K) L] [Module.Finite (𝓞 K) L]
      [Module.IsTorsionFree (𝓞 K) L], N ≤ Module.finrank ℚ K →
      ∀ (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q),
        Module.finrank (𝓞 K) L = 3 → Represents Q 1 →
        let q := rootDiscriminant K * (x * (toMetrized Q hQ).normalizedCovolume)
        ∃ Λs : List (BundledMetrizedLattice K), Λs.length ≤ 3 ∧
          (∀ Λ ∈ Λs, Module.finrank K Λ.W = 1 ∨ Module.finrank K Λ.W = 2) ∧
          (∀ Λ ∈ Λs, Λ.lattice.thetaAverage q < 1.05) ∧
          ∀ u, IsTorusPoint K u → (toMetrized Q hQ).dual.theta q u ≤
            (Λs.map fun Λ => Λ.lattice.theta q u).prod := by
  let b := optimalSplit
  have hb : 1 ≤ b := one_lt_optimalSplit.le
  have hb₀ : 0 < b := by linarith
  have hx₁ : 2 * b * alphaOne < x := optimalSplit_balances.1.trans_lt hx
  have hx₂ : alphaTwo / b < x := optimalSplit_balances.2.trans_lt hx
  have hx₀ : 0 < x := (mul_pos (by positivity : 0 < 2 * b) alphaOne_pos).trans hx₁
  let c₁ := x / (2 * b)
  let c₂ := x * b
  have h₁ : alphaOne < c₁ := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have h₂ : alphaTwo < c₂ := (div_lt_iff₀ hb₀).1 hx₂
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁b : 2 * b * c₁ = x := mul_div_cancel₀ x (by positivity)
  have hc₁x : 2 * c₁ ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hc₁.le]
  obtain ⟨N₁, hN₁⟩ := exists_degree_bound_rank_one.{u, u} hZ h₁
  obtain ⟨N₂, hN₂⟩ := exists_degree_bound_rank_two.{u, u} hZ h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro K _ _ _ L _ _ _ _ hd Q hQ hr hu q
  have hc₂x : c₂ / b ≤ x := (div_le_iff₀ hb₀).2 le_rfl
  obtain ⟨Λs, hlen, hmin, hθ⟩ := exists_theta_dual_le_prod_of_minimum_cutoffs
    Q hQ hr hu (a₁ := c₁) (a₂ := c₂) hx₀ hb hc₁x hc₁b.le hc₂x
  have hν := one_half_le_normalizedCovolume Q hQ hr
  have hq : 0 < q :=
    mul_pos (rootDiscriminant_pos K) (mul_pos hx₀ (by linarith))
  refine ⟨Λs, hlen, fun Λ hΛ => (hmin Λ hΛ).imp And.left And.left, ?_, hθ⟩
  intro Λ hΛ
  rcases hmin Λ hΛ with ⟨hRank, hCutoff⟩ | ⟨hRank, hCutoff⟩
  · exact hN₁ ((le_max_left N₁ N₂).trans hd) hRank Λ.lattice hq hCutoff
  · exact hN₂ ((le_max_right N₁ N₂).trans hd) hRank Λ.lattice hq hCutoff

end Formalization.AsymptoticThreshold
