/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ZimmertWeight
public import KitaokaConjecture.Numerics.DegreeBoundNumerics
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import all KitaokaConjecture.Analytic.ZimmertWeight

/-! # The lower threshold in [KKOY, Remark 9.5, p. 22]

We first take the degree to infinity at fixed positive `β`, with `η = 2β`,
and then let `β` tend to zero from the right. -/

public section

namespace Formalization.AsymptoticThreshold

open Filter Real Set ZimmertWeight
open scoped Topology

local notation "γ" => Real.eulerMascheroniConstant

/-- The boundary value of `Y` at which `τ_d = 1`, for `η = 2β`. -/
noncomputable def criticalY (r : ℕ) (β : ℝ) (d : ℕ) : ℝ :=
  (3 : ℝ) ^ (1 / ((d : ℝ) * β)) * gammaRatioAt r β (2 * β) ^ (-1 / β)

/-- The fixed-`β` limit of the boundary value. -/
noncomputable def limitingY (r : ℕ) (β : ℝ) : ℝ :=
  gammaRatioAt r β (2 * β) ^ (-1 / β)

private theorem gammaRatioAt_double (r : ℕ) (β : ℝ) :
    gammaRatioAt r β (2 * β) = Gamma ((r : ℝ) / 2 + β / 2) /
      Gamma ((r : ℝ) / 2 + 3 * β / 2) := by
  unfold gammaRatioAt
  congr 2 <;> ring

private theorem gammaRatioAt_double_pos (r : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < gammaRatioAt r β (2 * β) := by
  rw [gammaRatioAt_double]
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  exact div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))

/-- The positivity condition in [KKOY, Lemma 8.4], expressed as a strict bound on `Y`. -/
theorem tau_lt_one_iff_criticalY_lt (r : ℕ) {β Y : ℝ} {d : ℕ}
    (hβ : 0 < β) (hY : 0 < Y) (hd : 0 < d) :
    tau r β (2 * β) Y d < 1 ↔ criticalY r β d < Y := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp := gammaRatioAt_double_pos r hβ
  have hn : 0 < Y ^ (-β) := rpow_pos_of_pos hY _
  have hq := div_pos hn hp
  unfold tau criticalY
  rw [show (2 * (2 * β) - β) / β = 3 by field_simp; ring,
      show β - 2 * β = -β by ring]
  rw [← log_lt_log_iff (mul_pos (by norm_num) (pow_pos hq _)) zero_lt_one,
      ← log_lt_log_iff (mul_pos (rpow_pos_of_pos (by norm_num) _)
        (rpow_pos_of_pos hp _)) hY,
      log_mul (by norm_num) (ne_of_gt (pow_pos hq _)), log_pow, log_div hn.ne' hp.ne',
      log_rpow hY, log_one,
      log_mul (ne_of_gt (rpow_pos_of_pos (by norm_num) _)) (ne_of_gt (rpow_pos_of_pos hp _)),
      log_rpow (by norm_num : (0 : ℝ) < 3), log_rpow hp]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (mul_pos hd' hβ), mul_add]
  have heq : (d : ℝ) * β * (1 / ((d : ℝ) * β) * log 3) = log 3 := by
    field_simp
  have heq' : (d : ℝ) * β * (-1 / β * log (gammaRatioAt r β (2 * β))) =
      -(d : ℝ) * log (gammaRatioAt r β (2 * β)) := by
    field_simp
  rw [heq, heq']
  constructor <;> intro h <;> linarith

/-- At fixed positive `β`, the degree-dependent factor `3^(1/(dβ))` tends to one. -/
theorem tendsto_criticalY (r : ℕ) (β : ℝ) :
    Tendsto (criticalY r β) atTop (𝓝 (limitingY r β)) := by
  have hinv : Tendsto (fun d : ℕ => ((d : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have he : Tendsto (fun d : ℕ => 1 / ((d : ℝ) * β)) atTop (𝓝 0) := by
    simpa [one_div, mul_inv_rev, mul_comm] using hinv.mul_const β⁻¹
  unfold criticalY limitingY
  simpa only [rpow_zero, one_mul] using
    ((tendsto_const_nhds (x := (3 : ℝ))).rpow he (Or.inl (by norm_num))).mul_const
      (gammaRatioAt r β (2 * β) ^ (-1 / β))

/-- The fixed-`β` limit for `ω_r` evaluated at the boundary `Y`. -/
theorem tendsto_omega_criticalY (r : ℕ) (β : ℝ) :
    Tendsto (fun d => omega r β (2 * β) (criticalY r β d)) atTop
      (𝓝 (omega r β (2 * β) (limitingY r β))) := by
  exact ((tendsto_criticalY r β).div_const _).mul_const _

private theorem tendsto_limitingY_of_logGamma_deriv (r : ℕ) {ψ : ℝ}
    (hψ : HasDerivAt (fun x => log (Gamma x)) ψ ((r : ℝ) / 2)) :
    Tendsto (limitingY r) (𝓝[>] 0) (𝓝 (exp ψ)) := by
  let a : ℝ := (r : ℝ) / 2
  have hlin (c : ℝ) : HasDerivAt (fun β : ℝ => a + c * β) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
  have hcomp (c : ℝ) : HasDerivAt (fun β : ℝ => log (Gamma (a + c * β))) (ψ * c) 0 := by
    exact (show HasDerivAt (fun x => log (Gamma x)) ψ (a + c * 0) by simpa using hψ).comp 0
      (hlin c)
  have hdiff : HasDerivAt (fun β : ℝ => log (Gamma (a + 3 / 2 * β)) -
      log (Gamma (a + 1 / 2 * β))) ψ 0 := by
    convert (hcomp (3 / 2)).sub (hcomp (1 / 2)) using 1; ring
  have hs := hdiff.tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi 0 ⊆ ({0} : Set ℝ)ᶜ from fun x hx =>
      mem_compl_singleton_iff.mpr (ne_of_gt (mem_Ioi.mp hx))))
  refine (continuous_exp.continuousAt.tendsto.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg₁ : 0 < Gamma (a + β / 2) := Gamma_pos_of_pos (by linarith)
  have hg₂ : 0 < Gamma (a + 3 * β / 2) := Gamma_pos_of_pos (by linarith)
  rw [limitingY, gammaRatioAt_double, rpow_def_of_pos (div_pos hg₁ hg₂), log_div hg₁.ne' hg₂.ne']
  change exp (slope _ 0 β) = exp _
  apply congrArg exp
  simp only [slope_def_field, sub_zero, mul_zero, add_zero, sub_self]
  dsimp [a] at *
  rw [show (3 : ℝ) / 2 * β = 3 * β / 2 by ring,
      show (1 : ℝ) / 2 * β = β / 2 by ring]
  ring

private theorem tendsto_omega_limitingY (r : ℕ) (hr : 0 < r) {L : ℝ}
    (hY : Tendsto (limitingY r) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun β => omega r β (2 * β) (limitingY r β)) (𝓝[>] 0)
      (𝓝 (L / √π * (Gamma ((r : ℝ) / 2) / Gamma r) ^ (1 / (r : ℝ)))) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h₁ : Tendsto (fun β : ℝ => ((r : ℝ) - β) / 2 + 2 * β) (𝓝[>] 0)
      (𝓝 ((r : ℝ) / 2)) := by
    have hc : Continuous (fun β : ℝ => ((r : ℝ) - β) / 2 + 2 * β) := by fun_prop
    simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h₂ : Tendsto (fun β : ℝ => (r : ℝ) + 2 * β) (𝓝[>] 0) (𝓝 (r : ℝ)) := by
    have hc : Continuous (fun β : ℝ => (r : ℝ) + 2 * β) := by fun_prop
    simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h₃ : Tendsto (fun β : ℝ => 1 / ((r : ℝ) + β)) (𝓝[>] 0) (𝓝 (1 / (r : ℝ))) := by
    have hc : ContinuousAt (fun β : ℝ => 1 / ((r : ℝ) + β)) 0 := by
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      simpa using hr'.ne'
    simpa using hc.tendsto.mono_left (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hg (x : ℝ) (hx : 0 < x) : ContinuousAt Gamma x :=
    (differentiableAt_Gamma
      (fun m => ((neg_nonpos.mpr m.cast_nonneg).trans_lt hx).ne')).continuousAt
  have hγ : ContinuousAt Gamma ((r : ℝ) / 2) := hg _ (by positivity)
  have hratio := (hγ.tendsto.comp h₁).div
    ((hg _ hr').tendsto.comp h₂) (Gamma_pos_of_pos hr').ne'
  exact (hY.div_const _).mul (hratio.rpow h₃ (Or.inr (by positivity)))

/-- The rank-one limit from [KKOY, Proposition 8.5 and Remark 9.5]. -/
theorem tendsto_omega_rank_one :
    Tendsto (fun β => omega 1 β (2 * β) (limitingY 1 β)) (𝓝[>] 0)
      (𝓝 (exp (-γ) / 4)) := by
  have h := hasDerivAt_Gamma_one_half.log (by rw [Gamma_one_half_eq]; positivity)
  rw [Gamma_one_half_eq, neg_mul, neg_div, mul_div_cancel_left₀ _ (by positivity : √π ≠ 0)] at h
  have hY := tendsto_limitingY_of_logGamma_deriv 1 (ψ := -(γ + 2 * log 2)) (by simpa using h)
  convert tendsto_omega_limitingY 1 (by decide) hY using 2
  simp only [Nat.cast_one, Gamma_one_half_eq, Gamma_one, div_one, rpow_one]
  rw [show -(γ + 2 * log 2) = -γ - 2 * log 2 by ring,
      exp_sub, mul_comm 2 (log 2), ← rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) 2]
  norm_num [Real.rpow_natCast]
  field_simp

/-- The rank-two limit from [KKOY, Proposition 8.5 and Remark 9.5]. -/
theorem tendsto_omega_rank_two :
    Tendsto (fun β => omega 2 β (2 * β) (limitingY 2 β)) (𝓝[>] 0)
      (𝓝 (exp (-γ) / √π)) := by
  have h := hasDerivAt_Gamma_one.log (by simp [Gamma_one])
  rw [Gamma_one, div_one] at h
  have hY := tendsto_limitingY_of_logGamma_deriv 2 (by norm_num; exact h)
  simpa [Gamma_one, Gamma_two] using tendsto_omega_limitingY 2 (by decide) hY

/-- The limiting rank-one cutoff for `q m(Λ)`. -/
noncomputable def alphaOne : ℝ := exp (-γ) / 4

/-- The limiting rank-two cutoff for `q m(Λ)`. -/
noncomputable def alphaTwo : ℝ := exp (-γ) / √π

/-- The optimized lower boundary for `x = t / ν(L)` in Remark 9.5. -/
noncomputable def threshold : ℝ := exp (-γ) / √(2 * √π)

/-- The optimizing split in Lemma 9.2 is `b / ν(L)` with this value of `b`. -/
noncomputable def optimalSplit : ℝ := √(alphaTwo / (2 * alphaOne))

theorem alphaOne_pos : 0 < alphaOne := by unfold alphaOne; positivity
private theorem alphaTwo_pos : 0 < alphaTwo := by
  unfold alphaTwo
  exact div_pos (exp_pos _) (Real.sqrt_pos_of_pos pi_pos)

private theorem alphaTwo_div_two_alphaOne : alphaTwo / (2 * alphaOne) = 2 / √π := by
  unfold alphaOne alphaTwo
  field_simp [ne_of_gt (exp_pos (-γ)), ne_of_gt (Real.sqrt_pos_of_pos pi_pos)]
  ring

/-- The optimizing split is `√(2/√π)` and in particular exceeds one. -/
theorem optimalSplit_eq : optimalSplit = √(2 / √π) := by
  rw [optimalSplit, alphaTwo_div_two_alphaOne]

theorem one_lt_optimalSplit : 1 < optimalSplit := by
  rw [optimalSplit_eq, Real.lt_sqrt (by norm_num), one_pow,
    one_lt_div (Real.sqrt_pos_of_pos pi_pos)]
  exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num; exact pi_lt_four)

private theorem sqrt_mul_alpha : √(2 * alphaOne * alphaTwo) = threshold := by
  have h : 2 * alphaOne * alphaTwo = exp (-γ) ^ 2 / (2 * √π) := by
    unfold alphaOne alphaTwo
    field_simp [ne_of_gt (Real.sqrt_pos_of_pos pi_pos)]
    ring
  rw [h, threshold, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs, abs_of_pos (exp_pos _)]

/-- At the optimal split the two split-dependent constraints coincide. -/
theorem optimalSplit_balances :
    2 * optimalSplit * alphaOne = threshold ∧ alphaTwo / optimalSplit = threshold := by
  have ha : 0 < 2 * alphaOne := by linarith [alphaOne_pos]
  have hb : 0 < optimalSplit := lt_trans zero_lt_one one_lt_optimalSplit
  have hb₂ : optimalSplit ^ 2 = alphaTwo / (2 * alphaOne) :=
    sq_sqrt (div_nonneg alphaTwo_pos.le ha.le)
  have hprod : 2 * optimalSplit * alphaOne = √(2 * alphaOne * alphaTwo) := by
    have hnon : 0 ≤ 2 * alphaOne * alphaTwo := mul_nonneg ha.le alphaTwo_pos.le
    apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg (by norm_num) hb.le) alphaOne_pos.le)
      (sqrt_nonneg _)).mp
    rw [sq_sqrt hnon, show (2 * optimalSplit * alphaOne) ^ 2 =
      (2 * alphaOne) ^ 2 * optimalSplit ^ 2 by ring, hb₂]
    field_simp
  rw [sqrt_mul_alpha] at hprod
  refine ⟨hprod, (div_eq_iff hb.ne').2 ?_⟩
  calc alphaTwo = (2 * alphaOne) * optimalSplit ^ 2 := by
        rw [hb₂, mul_div_cancel₀ _ ha.ne']
    _ = (2 * optimalSplit * alphaOne) * optimalSplit := by ring
    _ = threshold * optimalSplit := by rw [hprod]

private theorem threshold_le_of_split {x b : ℝ} (hb : 0 < b)
    (h₁ : 2 * b * alphaOne ≤ x) (h₂ : alphaTwo / b ≤ x) : threshold ≤ x := by
  rcases le_total b optimalSplit with h | h
  · rw [← optimalSplit_balances.2]
    exact (div_le_div_of_nonneg_left alphaTwo_pos.le hb h).trans h₂
  · rw [← optimalSplit_balances.1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      alphaOne_pos.le).trans h₁

private theorem two_alphaOne_lt_threshold : 2 * alphaOne < threshold := by
  rw [← optimalSplit_balances.1]
  nlinarith [mul_pos (sub_pos.mpr one_lt_optimalSplit) alphaOne_pos]

/-- The lower endpoint is attained for the non-strict limiting constraints from Lemma 9.2. -/
theorem feasible_iff {x : ℝ} :
    (∃ b > 0, 2 * alphaOne ≤ x ∧ 2 * b * alphaOne ≤ x ∧ alphaTwo / b ≤ x) ↔
      threshold ≤ x := by
  constructor
  · rintro ⟨b, hb, _, h₁, h₂⟩
    exact threshold_le_of_split hb h₁ h₂
  · intro h
    exact ⟨optimalSplit, lt_trans zero_lt_one one_lt_optimalSplit,
      two_alphaOne_lt_threshold.le.trans h, optimalSplit_balances.1.le.trans h,
      optimalSplit_balances.2.le.trans h⟩

/-- Every ratio above the optimized boundary has a strict margin in all three constraints. -/
theorem strictly_feasible_iff {x : ℝ} :
    (∃ b > 0, 2 * alphaOne < x ∧ 2 * b * alphaOne < x ∧ alphaTwo / b < x) ↔
      threshold < x := by
  constructor
  · rintro ⟨b, hb, _, h₁, h₂⟩
    exact lt_of_le_of_lt (threshold_le_of_split hb (le_max_of_le_left (le_refl _))
      (le_max_of_le_right (le_refl _))) (max_lt h₁ h₂)
  · intro h
    exact ⟨optimalSplit, lt_trans zero_lt_one one_lt_optimalSplit,
      two_alphaOne_lt_threshold.trans h, optimalSplit_balances.1.trans_lt h,
      optimalSplit_balances.2.trans_lt h⟩

/-- The infimum of ratios satisfying the limiting constraints. -/
theorem inf_feasible :
    sInf {x : ℝ | ∃ b > 0, 2 * alphaOne ≤ x ∧ 2 * b * alphaOne ≤ x ∧ alphaTwo / b ≤ x} =
      exp (-γ) / √(2 * √π) := by
  have h : {x : ℝ | ∃ b > 0, 2 * alphaOne ≤ x ∧ 2 * b * alphaOne ≤ x ∧ alphaTwo / b ≤ x} =
      Ici threshold := Set.ext fun _ => feasible_iff
  rw [h, csInf_Ici, threshold]

private theorem exists_Y_of_omega_criticalY_lt (r : ℕ) {β cap : ℝ} {d : ℕ}
    (hβ : 0 < β) (hd : 0 < d) (hcap : omega r β (2 * β) (criticalY r β d) < cap) :
    ∃ Y > 0, tau r β (2 * β) Y d < 1 ∧ omega r β (2 * β) Y < cap := by
  let Y₀ := criticalY r β d
  have hY₀ : 0 < Y₀ := mul_pos (rpow_pos_of_pos (by norm_num) _)
    (rpow_pos_of_pos (gammaRatioAt_double_pos r hβ) _)
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hω : 0 < omega r β (2 * β) Y₀ := by
    unfold omega
    exact mul_pos (div_pos hY₀ (sqrt_pos_of_pos pi_pos)) (rpow_pos_of_pos
      (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))) _)
  let k := (1 + cap / omega r β (2 * β) Y₀) / 2
  have hk : 1 < k := by
    have : 1 < cap / omega r β (2 * β) Y₀ := (one_lt_div hω).2 hcap
    dsimp [k]
    linarith
  have hkω : k * omega r β (2 * β) Y₀ < cap := by
    dsimp [k]
    rw [show (1 + cap / omega r β (2 * β) Y₀) / 2 * omega r β (2 * β) Y₀ =
      (omega r β (2 * β) Y₀ + cap) / 2 by field_simp]
    change omega r β (2 * β) Y₀ < cap at hcap
    linarith
  refine ⟨k * Y₀, mul_pos (lt_trans zero_lt_one hk) hY₀,
    (tau_lt_one_iff_criticalY_lt r hβ (mul_pos (lt_trans zero_lt_one hk) hY₀) hd).2 ?_, ?_⟩
  · simpa [Y₀] using mul_lt_mul_of_pos_right hk hY₀
  · convert hkω using 1
    unfold omega
    ring

/-- Above the optimized boundary, for all sufficiently small positive `β` and then for all
sufficiently large degrees, the three inequalities from Lemma 9.2 admit strict margins with
actual admissible choices of `Y` for both ranks (so both `τ_d` are strictly below one). -/
theorem eventually_admissible_of_threshold_lt {x : ℝ} (hx : threshold < x) :
    ∃ b > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      ∃ Y₁ > 0, ∃ Y₂ > 0, tau 1 β (2 * β) Y₁ d < 1 ∧ tau 2 β (2 * β) Y₂ d < 1 ∧
        2 * omega 1 β (2 * β) Y₁ < x ∧ 2 * b * omega 1 β (2 * β) Y₁ < x ∧
        omega 2 β (2 * β) Y₂ / b < x := by
  obtain ⟨b, hb, h1, h2, h3⟩ := strictly_feasible_iff.mpr hx
  let c₁ := min (x / 2) (x / (2 * b))
  let c₂ := x * b
  have hc₁ : alphaOne < c₁ := lt_min ((lt_div_iff₀ (by norm_num)).2 (by linarith))
    ((lt_div_iff₀ (by positivity)).2 (by linarith))
  have hc₂ : alphaTwo < c₂ := (div_lt_iff₀ hb).1 h3
  refine ⟨b, hb, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    tendsto_omega_rank_one.eventually_lt_const hc₁,
    tendsto_omega_rank_two.eventually_lt_const hc₂] with β (hβ : 0 < β) hβ₁ hβ₂
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_omega_criticalY 1 β).eventually_lt_const hβ₁,
    (tendsto_omega_criticalY 2 β).eventually_lt_const hβ₂] with d hd hd₁ hd₂
  obtain ⟨Y₁, hp₁, ht₁, hω₁⟩ := exists_Y_of_omega_criticalY_lt 1 hβ hd hd₁
  obtain ⟨Y₂, hp₂, ht₂, hω₂⟩ := exists_Y_of_omega_criticalY_lt 2 hβ hd hd₂
  refine ⟨Y₁, hp₁, Y₂, hp₂, ht₁, ht₂, ?_, ?_, (div_lt_iff₀ hb).2 hω₂⟩
  · have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 (lt_min_iff.mp hω₁).1
    linarith
  · have hh := (lt_div_iff₀ (by positivity : 0 < 2 * b)).1 (lt_min_iff.mp hω₁).2
    linarith

/-- The degree-exponential comparison base in the proof of Theorem 1.3 is strictly below
one precisely under the upper bound of [KKOY, Remark 9.5]. -/
theorem upper_base_lt_one_iff {x a : ℝ} (ha : 1 < a) :
    π * x * a / (a - 1) < 1 ↔ x < (1 - 1 / a) / π := by
  rw [div_lt_iff₀ (sub_pos.mpr ha), lt_div_iff₀ pi_pos, one_mul, mul_comm x π]
  conv_rhs => rw [← mul_lt_mul_iff_left₀ (lt_trans zero_lt_one ha)]
  have h : (1 - 1 / a) * a = a - 1 := by
    field_simp [ne_of_gt (lt_trans zero_lt_one ha)]
  rw [h]

/-- With the smoothing parameter from Theorem 1.3 the upper boundary is below `0.3166`. -/
theorem upper_cap : (1 - 1 / 180) / π < 0.3166 := Numerics.one_sub_inv_div_pi_lt

private theorem log_step_bounds {x : ℝ} (hx : 0 < x) :
    (1 / x + 1 / (x + 1)) / 2 - (1 / (4 * x ^ 2) - 1 / (4 * (x + 1) ^ 2)) ≤
      log ((x + 1) / x) ∧ log ((x + 1) / x) ≤ (1 / x + 1 / (x + 1)) / 2 := by
  let z := 1 / (2 * x + 1)
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hzden : 0 < 1 - z ^ 2 := by nlinarith
  have harg : 1 ≤ (x + 1) / x := (le_div_iff₀ hx).2 (by linarith)
  have hzarg : (((x + 1) / x) - 1) / (((x + 1) / x) + 1) = z := by
    dsimp [z]
    field_simp
    ring
  have hL := Numerics.atanhSum_le_log harg 1
  have hU := Numerics.log_le_atanhSum_add harg 1
  rw [hzarg, Numerics.atanhSum_succ, Numerics.atanhSum_zero] at hL hU
  rw [Numerics.atanhTail_eq] at hU
  norm_num at hL hU
  constructor
  · refine le_trans ?_ hL
    have hdiff : (1 / x + 1 / (x + 1)) / 2 - 2 * z = 1 / (2 * x * (x + 1) * (2 * x + 1)) := by
      dsimp [z]
      field_simp
      ring
    have hc : 1 / (4 * x ^ 2) - 1 / (4 * (x + 1) ^ 2) =
        (2 * x + 1) / (4 * x ^ 2 * (x + 1) ^ 2) := by
      field_simp
      ring
    have := (div_le_div_iff₀ (by positivity : 0 < 2 * x * (x + 1) * (2 * x + 1))
      (by positivity : 0 < 4 * x ^ 2 * (x + 1) ^ 2)).2
        (show 1 * (4 * x ^ 2 * (x + 1) ^ 2) ≤ (2 * x + 1) * (2 * x * (x + 1) * (2 * x + 1)) by
          nlinarith [sq_nonneg x, pow_nonneg hx.le 3, pow_nonneg hx.le 4])
    linarith
  · calc log ((x + 1) / x) ≤ 2 * z + 2 * z ^ 3 / (3 * (1 - z ^ 2)) := hU
      _ ≤ 2 * z + 2 * z ^ 3 / (1 - z ^ 2) := by
        gcongr
        linarith
      _ = (1 / x + 1 / (x + 1)) / 2 := by
        have he : 2 * z + 2 * z ^ 3 / (1 - z ^ 2) = 2 * z / (1 - z ^ 2) := by
          field_simp
          ring
        rw [he, div_eq_iff hzden.ne']
        dsimp [z]
        field_simp
        ring

/- Bound γ by the corrected harmonic sums `H_m - log m - 1/(2m)` and
`H_m - log m - 1/(2m) + 1/(4m²)`. The step bounds above make them monotone
in opposite directions with the same limit, so `m = 32` suffices. -/
private theorem euler_constant_bounds : (0.5771 : ℝ) < γ ∧ γ < 0.5774 := by
  let g (n : ℕ) : ℝ := harmonic (n + 1) - log ((n : ℝ) + 1)
  let lo (n : ℕ) : ℝ := g n - 1 / (2 * ((n : ℝ) + 1))
  let hi (n : ℕ) : ℝ := lo n + 1 / (4 * ((n : ℝ) + 1) ^ 2)
  have hstep (n : ℕ) : g n - g (n + 1) =
      log (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) - ((n : ℝ) + 1 + 1)⁻¹ := by
    simp only [g, harmonic_succ (n + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one]
    rw [log_div (by positivity) (by positivity)]
    ring
  have hmono : Monotone lo := monotone_nat_of_le_succ fun n => by
    have h := (log_step_bounds (show 0 < (n : ℝ) + 1 by positivity)).2
    simp only [lo, Nat.cast_add, Nat.cast_one, one_div, mul_inv_rev] at h ⊢
    linarith [hstep n]
  have hanti : Antitone hi := antitone_nat_of_succ_le fun n => by
    have h := (log_step_bounds (show 0 < (n : ℝ) + 1 by positivity)).1
    simp only [hi, lo, Nat.cast_add, Nat.cast_one, one_div, mul_inv_rev] at h ⊢
    linarith [hstep n]
  have hg : Tendsto g atTop (𝓝 γ) := by
    simpa [g, Function.comp_def] using tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)
  have hinv := hnat.inv_tendsto_atTop
  have hlo : Tendsto lo atTop (𝓝 γ) := by
    simpa [lo, one_div, mul_inv_rev, mul_comm] using hg.sub (hinv.mul_const (2 : ℝ)⁻¹)
  have hhi : Tendsto hi atTop (𝓝 γ) := by
    simpa [hi, one_div, mul_inv_rev, mul_comm, inv_pow] using
      hlo.add ((hinv.pow 2).mul_const (4 : ℝ)⁻¹)
  have h₁ : lo 31 ≤ γ := ge_of_tendsto hlo
    ((eventually_ge_atTop (31 : ℕ)).mono fun _ hn => hmono hn)
  have h₂ : γ ≤ hi 31 := le_of_tendsto hhi
    ((eventually_ge_atTop (31 : ℕ)).mono fun _ hn => hanti hn)
  have hH : (harmonic 32 : ℚ) = 586061125622639 / 144403552893600 := by
    norm_num [harmonic, Finset.sum_range_succ]
  norm_num [hi, lo, g, hH] at h₁ h₂
  rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, log_pow] at h₁ h₂
  exact ⟨by linarith [log_two_lt_d9], by linarith [log_two_gt_d9]⟩

private theorem exp_euler_bounds : (1.780 : ℝ) < exp γ ∧ exp γ < 1.783 := by
  have h₁ := exp_bound (x := 0.5771) (by norm_num) (n := 8) (by decide)
  have h₂ := exp_bound (x := 0.5774) (by norm_num) (n := 8) (by decide)
  norm_num [Finset.sum_range_succ] at h₁ h₂
  refine ⟨lt_trans ?_ (exp_lt_exp.mpr euler_constant_bounds.1),
    lt_trans (exp_lt_exp.mpr euler_constant_bounds.2) ?_⟩
  · linarith [(abs_le.mp h₁).1]
  · linarith [(abs_le.mp h₂).2]

/-- The exact threshold in [KKOY, Remark 9.5] rounds to `0.298` to three decimal places. -/
theorem threshold_rounds_to_298 : (0.2975 : ℝ) < threshold ∧ threshold < 0.2985 := by
  have h₁ : (1.8825 : ℝ) < √(2 * √π) := by
    have hh : (1.8825 : ℝ) ^ 2 / 2 < √π := (Real.lt_sqrt (by norm_num)).2
      (by linarith [pi_gt_d4])
    exact (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have h₂ : √(2 * √π) < (1.884 : ℝ) := by
    have hh : √π < (1.884 : ℝ) ^ 2 / 2 := (Real.sqrt_lt' (by norm_num)).2
      (by linarith [pi_lt_d4])
    exact (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hs : 0 < √(2 * √π) := lt_trans (by norm_num) h₁
  have he := exp_pos γ
  rw [threshold, exp_neg, div_eq_mul_inv, ← mul_inv, ← one_div,
    lt_div_iff₀ (mul_pos he hs), div_lt_iff₀ (mul_pos he hs)]
  constructor
  · have hh : exp γ * √(2 * √π) < 1.783 * 1.884 := by
      exact mul_lt_mul exp_euler_bounds.2 h₂.le hs (by norm_num)
    linarith
  · have hh : (1.780 : ℝ) * 1.8825 < exp γ * √(2 * √π) := by
      exact mul_lt_mul exp_euler_bounds.1 h₁.le (by norm_num) he.le
    linarith

end Formalization.AsymptoticThreshold
