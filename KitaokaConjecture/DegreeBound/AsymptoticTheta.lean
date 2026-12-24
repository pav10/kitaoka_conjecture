/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.DegreeBound.AsymptoticThreshold
public import KitaokaConjecture.Analytic.AverageBound
import all KitaokaConjecture.Analytic.ZimmertWeight
import all KitaokaConjecture.DegreeBound.AsymptoticThreshold

/-! # From the limiting cutoffs to theta bounds

For [KKOY, Remark 9.5, p. 22], fix `β > 0` first, with `η = 2β`, and then fix `Y`
strictly above `limitingY` but with `ω_r` strictly below the desired cutoff. In
(8.4) this makes `τ_d → 0`, so the prefactor stays bounded. Combining (8.3) and
(8.4), the strict margin in `ω_r` gives a geometrically decreasing bound. -/

public section

namespace Formalization.AsymptoticThreshold

open Filter NumberField Real Set ZimmertWeight
open scoped Topology

universe u v

private theorem exists_fixed_parameters {r : ℕ} {a c : ℝ}
    (hlim : Tendsto (fun β => omega r β (2 * β) (limitingY r β)) (𝓝[>] 0) (𝓝 a))
    (hc : a < c) :
    ∃ β > 0, ∃ Y > 0, limitingY r β < Y ∧ omega r β (2 * β) Y < c := by
  have he : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β ∧ omega r β (2 * β) (limitingY r β) < c :=
    (show ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β from self_mem_nhdsWithin).and
      (hlim.eventually_lt_const hc)
  obtain ⟨β, hβ, hω⟩ := he.exists
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hv : 0 < ((r : ℝ) - β) / 2 + 2 * β := by linarith
  have hw : 0 < (r : ℝ) + 2 * β := by positivity
  have hY₀ : 0 < limitingY r β :=
    rpow_pos_of_pos (gammaRatioAt_pos (by positivity) hv) _
  let k := omega r β (2 * β) 1
  have hk : 0 < k := omega_pos one_pos hv hw
  have hlin (y : ℝ) : omega r β (2 * β) y = y * k := by
    unfold k omega
    ring
  rw [hlin, ← lt_div_iff₀ hk] at hω
  obtain ⟨Y, hY₁, hY₂⟩ := exists_between hω
  exact ⟨β, hβ, Y, hY₀.trans hY₁, hY₁, by rw [hlin]; exact (lt_div_iff₀ hk).mp hY₂⟩

private theorem eventually_tau_le_half {r : ℕ} {β Y : ℝ} (hβ : 0 < β) (hY : 0 < Y)
    (hY₁ : limitingY r β < Y) : ∀ᶠ d : ℕ in atTop, tau r β (2 * β) Y d ≤ 1 / 2 := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hu : 0 < ((r : ℝ) + β) / 2 := by positivity
  have hv : 0 < ((r : ℝ) - β) / 2 + 2 * β := by linarith
  have hc : (2 * (2 * β) - β) / β = 3 := by field_simp; ring
  obtain ⟨N, hN, hYN⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_criticalY r β).eventually_lt_const hY₁)).exists
  have hτN := (tau_lt_one_iff_criticalY_lt r hβ hY hN).mpr hYN
  have hb := tauBase_lt_one hY hu hv hτN (by rw [hc]; norm_num)
  have hb₀ := div_nonneg (rpow_nonneg hY.le (β - 2 * β)) (gammaRatioAt_pos hu hv).le
  have hτ : Tendsto (tau r β (2 * β) Y) atTop (𝓝 0) := by
    change Tendsto (fun d => tau r β (2 * β) Y d) atTop (𝓝 0)
    simp only [tau, hc]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb).const_mul 3
  exact (hτ.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ hd => hd.le

private theorem exists_degree_bound {r : ℕ} {c β Y : ℝ} (hr : r = 1 ∨ r = 2)
    (hβ : 0 < β) (hY : 0 < Y) (hY₁ : limitingY r β < Y)
    (hωc : omega r β (2 * β) Y < c) (hZ : ZimmertPositivity) :
    ∃ D : ℕ, ∀ {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
      {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
      [FiniteDimensional K W], D ≤ Module.finrank ℚ K → Module.finrank K W = r →
      ∀ (Λ : MetrizedLattice K W) {q : ℝ}, 0 < q → c ≤ q * Λ.minimum → Λ.thetaAverage q < 1.05 := by
  let ρ := (r : ℝ) + β
  let η := 2 * β
  have hβη : β < η := by dsimp [η]; linarith
  have hη : 0 < η := hβ.trans hβη
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hv : 0 < ((r : ℝ) - β) / 2 + η := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hw : 0 < (r : ℝ) + η := by positivity
  have hω : 0 < omega r β η Y := omega_pos hY hv hw
  have hc : 0 < c := hω.trans hωc
  let B := (omega r β η Y / c) ^ ρ
  have hB : 0 ≤ B := rpow_nonneg (div_nonneg hω.le hc.le) _
  have hB₁ : B < 1 := rpow_lt_one (div_nonneg hω.le hc.le) ((div_lt_one hc).2 hωc) hρ
  let P := weightReal β η r / ((1 / 2) * residue β η)
  have hR : 0 ≤ weightReal β η r := by
    unfold weightReal
    have : 0 < (r : ℝ) + 2 * η - β := by linarith [Nat.cast_nonneg (α := ℝ) r]
    positivity
  have hκ : 0 < residue β η := by
    unfold residue
    have : 0 < η - β := sub_pos.mpr hβη
    have : 0 < 2 * η - β := by linarith
    positivity
  have hP₀ : 0 ≤ P := div_nonneg hR (mul_nonneg (by norm_num) hκ.le)
  have hdecay : Tendsto (fun d : ℕ => (P * ρ) * B ^ d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hB hB₁).const_mul (P * ρ)
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((eventually_ge_atTop (3 : ℕ)).and
    ((eventually_tau_le_half hβ hY hY₁).and
      (hdecay.eventually_lt_const (by norm_num : (0 : ℝ) < 0.05))))
  refine ⟨D, ?_⟩
  intro K _ _ _ W _ _ _ _ _ hd hRank Λ q hq hqm
  let d := Module.finrank ℚ K
  obtain ⟨hd₃, hτ, hsmall⟩ := hD d hd
  have hRank' : Module.finrank K W = 1 ∨ Module.finrank K W = 2 := hRank ▸ hr
  have hm : 0 < Λ.minimum := pos_of_mul_pos_right (hc.trans_le hqm) hq.le
  have hinv : 0 < Λ.minimum⁻¹ := inv_pos.mpr hm
  let Λ' := Λ.rescale Λ.minimum⁻¹ hinv.ne'
  have hm' : Λ'.minimum = 1 := by
    rw [MetrizedLattice.minimum_rescale (by rcases hRank' with h | h <;> omega) hinv,
      inv_mul_cancel₀ hm.ne']
  have hA : Λ'.thetaAverage (q * Λ.minimum) = Λ.thetaAverage q := by
    rw [MetrizedLattice.thetaAverage_rescale hinv, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
  rw [← hA]
  refine (Λ'.thetaAverage_antitoneOn hc (hc.trans_le hqm) hqm).trans_lt ?_
  have hτ₁ : tau r β η Y d < 1 := hτ.trans_lt (by norm_num)
  have hZb := Λ'.zetaReal_le hZ hRank' hm' hβ hβη hY (by rwa [hRank])
  rw [hRank] at hZb
  change Λ'.zetaReal ρ ≤ weightReal β η r / ((1 - tau r β η Y d) * residue β η) *
    zetaBase r β η Y ^ d at hZb
  have hZP : Λ'.zetaReal ρ ≤ P * zetaBase r β η Y ^ d := by
    have hH := zetaBase_pos hY (by positivity : 0 < ((r : ℝ) + β) / 2) hv hw
    refine hZb.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hH.le _))
    exact div_le_div_of_nonneg_left hR (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hκ.le)
  have h82 := Λ'.thetaAverage_sub_one_le (by omega) (ρ := ρ)
    (by rw [hRank]; exact lt_add_of_pos_right _ hβ) hc
  let F := Gamma (ρ / 2) / (2 * π ^ (ρ / 2) * c ^ ρ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG₀ := mellinBoundFactor_nonneg d hρ.le
  have hbase : F * zetaBase r β η Y = B := by
    change F * zetaBase r β η Y = (omega r β η Y / c) ^ ρ
    rw [div_rpow hω.le hc.le, ← Gamma_mul_zetaBase_eq hY hρ hv hw]
    dsimp [F]
    ring
  have hG : mellinBoundFactor d ρ ≤ ρ := by
    refine (mellinBoundFactor_le hd₃ hρ.le).trans ?_
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd₃
    have hs : 1 ≤ √(2 * π * ((d : ℝ) - 2)) := one_le_sqrt.mpr (by nlinarith [pi_gt_three])
    exact div_le_self hρ.le hs
  have hstep : Λ'.thetaAverage c - 1 ≤ (P * ρ) * B ^ d := calc
    _ ≤ mellinBoundFactor d ρ * F ^ d * Λ'.zetaReal ρ := h82
    _ ≤ mellinBoundFactor d ρ * F ^ d * (P * zetaBase r β η Y ^ d) := by
      exact mul_le_mul_of_nonneg_left hZP (mul_nonneg hG₀ (pow_nonneg hF _))
    _ = (P * mellinBoundFactor d ρ) * B ^ d := by rw [← hbase, mul_pow]; ring
    _ ≤ _ := by gcongr
  linarith

/-- [KKOY, Remark 9.5, p. 22], rank one: any cutoff strictly above `α₁` gives
`A_Λ(q) < 1.05` for all sufficiently large degrees, uniformly in `Λ` and `q`. -/
theorem exists_degree_bound_rank_one (hZ : ZimmertPositivity)
    {c : ℝ} (hc : alphaOne < c) :
    ∃ D : ℕ, ∀ {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
      {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
      [FiniteDimensional K W], D ≤ Module.finrank ℚ K → Module.finrank K W = 1 →
      ∀ (Λ : MetrizedLattice K W) {q : ℝ}, 0 < q → c ≤ q * Λ.minimum → Λ.thetaAverage q < 1.05 := by
  obtain ⟨β, hβ, Y, hY, hY₁, hωc⟩ := exists_fixed_parameters tendsto_omega_rank_one hc
  exact exists_degree_bound (Or.inl rfl) hβ hY hY₁ hωc hZ

/-- [KKOY, Remark 9.5, p. 22], rank two: any cutoff strictly above `α₂` gives
`A_Λ(q) < 1.05` for all sufficiently large degrees, uniformly in `Λ` and `q`. -/
theorem exists_degree_bound_rank_two (hZ : ZimmertPositivity)
    {c : ℝ} (hc : alphaTwo < c) :
    ∃ D : ℕ, ∀ {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
      {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
      [FiniteDimensional K W], D ≤ Module.finrank ℚ K → Module.finrank K W = 2 →
      ∀ (Λ : MetrizedLattice K W) {q : ℝ}, 0 < q → c ≤ q * Λ.minimum → Λ.thetaAverage q < 1.05 := by
  obtain ⟨β, hβ, Y, hY, hY₁, hωc⟩ := exists_fixed_parameters tendsto_omega_rank_two hc
  exact exists_degree_bound (Or.inr rfl) hβ hY hY₁ hωc hZ

end Formalization.AsymptoticThreshold
