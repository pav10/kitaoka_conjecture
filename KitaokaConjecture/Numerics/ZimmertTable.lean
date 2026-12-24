/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ZimmertWeight
public import KitaokaConjecture.Numerics.GammaBounds
public import KitaokaConjecture.Numerics.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import all KitaokaConjecture.Analytic.ZimmertWeight

/-!
# The numerical table in the proof of Proposition 8.5

For the two rows of the table in the proof of [KKOY, Proposition 8.5],
`(r, β, η, Y) = (1, 0.018, 0.029, 0.15615)` and `(2, 0.030, 0.052, 0.59780)`, we prove the
strict upper bounds of the last four columns: `τ_2000 < 0.98862, 0.98829`, `P < 4, 2.2`,
`H < 0.301, 0.680` and `ω_r < 0.15125, 0.3302`, together with the consequences used in the
proof: `(2η - β)/β > 1`, `Y^(β-η)/T(-β) < 1`, `τ_d ≤ τ_2000` for `d ≥ 2000`, and
`P ρ / √(2π · 1998) < 0.05`. Remark 9.4 of [KKOY] reports these as checked by rational
arithmetic; here they are derived from the series bounds for `log` in
`KitaokaConjecture.Numerics.LogBounds` and the Stirling enclosure of `log Γ` in
`KitaokaConjecture.Numerics.GammaBounds`, the latter proved in
`KitaokaConjecture.Numerics.StirlingSeries` (the remainder bound of [DLMF, §5.11(ii)] after `B₄`).

The bounds on `τ_2000` are delicate: `log τ_2000` is `2000` times a difference of values of
`log Γ` near `1/2`, and the margin is about `6 · 10⁻⁶`. Each value of `log Γ` is enclosed by
Stirling's series at the argument shifted by `20`, and every logarithm is written as
`k log 2 + log a` with `1 ≤ a < 2`, so that the contributions of `log 2` cancel when the two
values are subtracted.
-/

public section

namespace Formalization

namespace ZimmertWeight

open Real Numerics

section Reduction

variable {r : ℕ} {β η Y : ℝ}

theorem gammaRatioAt_pos (hu : 0 < ((r : ℝ) + β) / 2) (hv : 0 < ((r : ℝ) - β) / 2 + η) :
    0 < gammaRatioAt r β η :=
  div_pos (Gamma_pos_of_pos hu) (Gamma_pos_of_pos hv)

theorem log_gammaRatioAt (hu : 0 < ((r : ℝ) + β) / 2) (hv : 0 < ((r : ℝ) - β) / 2 + η) :
    log (gammaRatioAt r β η) =
      log (Gamma (((r : ℝ) + β) / 2)) - log (Gamma (((r : ℝ) - β) / 2 + η)) :=
  log_div (Gamma_pos_of_pos hu).ne' (Gamma_pos_of_pos hv).ne'

theorem tau_pos (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y) (hu : 0 < ((r : ℝ) + β) / 2)
    (hv : 0 < ((r : ℝ) - β) / 2 + η) (N : ℕ) : 0 < tau r β η Y N := by
  have hT := gammaRatioAt_pos hu hv
  have : 0 < Y ^ (β - η) := rpow_pos_of_pos hY _
  unfold tau
  have : 0 < 2 * η - β := by linarith
  positivity

theorem log_tau (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y) (hu : 0 < ((r : ℝ) + β) / 2)
    (hv : 0 < ((r : ℝ) - β) / 2 + η) (N : ℕ) :
    log (tau r β η Y N) = log ((2 * η - β) / β) +
      N * ((β - η) * log Y - log (gammaRatioAt r β η)) := by
  have hT := gammaRatioAt_pos hu hv
  have hc : 0 < (2 * η - β) / β := div_pos (by linarith) hβ
  have hb : 0 < Y ^ (β - η) := rpow_pos_of_pos hY _
  rw [tau, log_mul hc.ne' (pow_pos (div_pos hb hT) N).ne', log_pow, log_div hb.ne' hT.ne',
    log_rpow hY]

theorem zetaBase_pos (hY : 0 < Y) (hu : 0 < ((r : ℝ) + β) / 2)
    (hv : 0 < ((r : ℝ) - β) / 2 + η) (hw : 0 < (r : ℝ) + η) : 0 < zetaBase r β η Y := by
  have hT := gammaRatioAt_pos hu hv
  have := Gamma_pos_of_pos hw
  have : 0 < Y ^ ((r : ℝ) + β) := rpow_pos_of_pos hY _
  unfold zetaBase
  positivity

theorem log_zetaBase (hY : 0 < Y) (hu : 0 < ((r : ℝ) + β) / 2)
    (hv : 0 < ((r : ℝ) - β) / 2 + η) (hw : 0 < (r : ℝ) + η) :
    log (zetaBase r β η Y) = log 2 + ((r : ℝ) + β) * log Y - log (Gamma ((r : ℝ) + η)) -
      log (gammaRatioAt r β η) := by
  have hT := gammaRatioAt_pos hu hv
  have hG := Gamma_pos_of_pos hw
  have hb : 0 < Y ^ ((r : ℝ) + β) := rpow_pos_of_pos hY _
  rw [zetaBase, log_div (by positivity) (by positivity), log_mul (by norm_num) hb.ne',
    log_rpow hY, log_mul hG.ne' hT.ne']
  ring

theorem omega_pos (hY : 0 < Y) (hv : 0 < ((r : ℝ) - β) / 2 + η) (hw : 0 < (r : ℝ) + η) :
    0 < omega r β η Y := by
  have := Gamma_pos_of_pos hv
  have := Gamma_pos_of_pos hw
  unfold omega
  have : 0 < Gamma (((r : ℝ) - β) / 2 + η) / Gamma ((r : ℝ) + η) := by positivity
  have := rpow_pos_of_pos this (1 / ((r : ℝ) + β))
  have := sqrt_pos.2 pi_pos
  positivity

theorem log_omega (hY : 0 < Y) (hv : 0 < ((r : ℝ) - β) / 2 + η) (hw : 0 < (r : ℝ) + η) :
    log (omega r β η Y) = log Y - log π / 2 +
      (log (Gamma (((r : ℝ) - β) / 2 + η)) - log (Gamma ((r : ℝ) + η))) /
        ((r : ℝ) + β) := by
  have hGv := Gamma_pos_of_pos hv
  have hGw := Gamma_pos_of_pos hw
  have hq : 0 < Gamma (((r : ℝ) - β) / 2 + η) / Gamma ((r : ℝ) + η) := by positivity
  have hs := sqrt_pos.2 pi_pos
  rw [omega, log_mul (div_pos hY hs).ne' (rpow_pos_of_pos hq _).ne', log_div hY.ne' hs.ne',
    log_sqrt pi_pos.le, log_rpow hq, log_div hGv.ne' hGw.ne']
  ring

/-- If `τ_N < 1` and `(2η - β)/β > 1`, then the base `Y^(β-η)/T(-β)` of `τ` lies
in `(0, 1)`. -/
theorem tauBase_lt_one (hY : 0 < Y) (hu : 0 < ((r : ℝ) + β) / 2)
    (hv : 0 < ((r : ℝ) - β) / 2 + η) {N : ℕ} (hτ : tau r β η Y N < 1)
    (hc : 1 < (2 * η - β) / β) : Y ^ (β - η) / gammaRatioAt r β η < 1 := by
  have hb : 0 < Y ^ (β - η) / gammaRatioAt r β η :=
    div_pos (rpow_pos_of_pos hY _) (gammaRatioAt_pos hu hv)
  by_contra h
  push Not at h
  have : 1 ≤ (Y ^ (β - η) / gammaRatioAt r β η) ^ N := one_le_pow₀ h
  unfold tau at hτ
  nlinarith

/-- `τ_d ≤ τ_N` for `d ≥ N` when the base of `τ` lies in `(0, 1)`. -/
theorem tau_le_of_le (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y) (hu : 0 < ((r : ℝ) + β) / 2)
    (hv : 0 < ((r : ℝ) - β) / 2 + η) (h1 : Y ^ (β - η) / gammaRatioAt r β η < 1)
    {N d : ℕ} (hNd : N ≤ d) : tau r β η Y d ≤ tau r β η Y N := by
  have hb : 0 < Y ^ (β - η) / gammaRatioAt r β η :=
    div_pos (rpow_pos_of_pos hY _) (gammaRatioAt_pos hu hv)
  unfold tau
  have hc : 0 < (2 * η - β) / β := div_pos (by linarith) hβ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le h1.le hNd) hc.le

end Reduction

private theorem log_pi_ge : log 2 + (0.4515824972453405269 : ℝ) ≤ log π := by
  have h := log_ge_of_two_pow_mul_le (x := π) (a := 1.570796)
    (lo := (0.4515824972453405269 : ℝ)) 1 14
    (by norm_num) (by linarith [pi_gt_d6]) (by norm_num [atanhSum_eq, Finset.sum_range_succ])
  simpa using h

/-! ### The row `r = 1` -/

private theorem rankOne_lzu :
    4 * log 2 + (0.2482750919518144676 : ℝ) ≤
        log (20.509) ∧
      log (20.509) ≤
        4 * log 2 + (0.2482750919518144677 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := 20.509)
      (a := (1.2818125 : ℝ))
      (lo := (0.2482750919518144676 : ℝ)) 4 10 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := 20.509)
      (a := (1.2818125 : ℝ))
      (hi := (0.2482750919518144677 : ℝ)) 4 10 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lPu :
    58 * log 2 + (0.1010378601453253024 : ℝ) ≤
        log (∏ j ∈ Finset.range 20, (0.509 + (j : ℝ))) ∧
      log (∏ j ∈ Finset.range 20, (0.509 + (j : ℝ))) ≤
        58 * log 2 + (0.1010378601453253115 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ∏ j ∈ Finset.range 20, (0.509 + (j : ℝ)))
      (a := (1.10631852635072395 : ℝ))
      (lo := (0.1010378601453253024 : ℝ)) 58 7 (by norm_num)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ∏ j ∈ Finset.range 20, (0.509 + (j : ℝ)))
      (a := (1.10631852635072396 : ℝ))
      (hi := (0.1010378601453253115 : ℝ)) 58 7 (by norm_num) (by positivity)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lzv :
    4 * log 2 + (0.2488112980627875473 : ℝ) ≤
        log (20.52) ∧
      log (20.52) ≤
        4 * log 2 + (0.2488112980627875474 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := 20.52)
      (a := (1.2825 : ℝ))
      (lo := (0.2488112980627875473 : ℝ)) 4 10 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := 20.52)
      (a := (1.2825 : ℝ))
      (hi := (0.2488112980627875474 : ℝ)) 4 10 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lPv :
    58 * log 2 + (0.154831330605842172 : ℝ) ≤
        log (∏ j ∈ Finset.range 20, (0.52 + (j : ℝ))) ∧
      log (∏ j ∈ Finset.range 20, (0.52 + (j : ℝ))) ≤
        58 * log 2 + (0.1548313306058421807 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ∏ j ∈ Finset.range 20, (0.52 + (j : ℝ)))
      (a := (1.1674610295528716 : ℝ))
      (lo := (0.154831330605842172 : ℝ)) 58 8 (by norm_num)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ∏ j ∈ Finset.range 20, (0.52 + (j : ℝ)))
      (a := (1.16746102955287161 : ℝ))
      (hi := (0.1548313306058421807 : ℝ)) 58 8 (by norm_num) (by positivity)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lzw :
    4 * log 2 + (0.2733137152267856898 : ℝ) ≤
        log (21.029) ∧
      log (21.029) ≤
        4 * log 2 + (0.27331371522678569 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := 21.029)
      (a := (1.3143125 : ℝ))
      (lo := (0.2733137152267856898 : ℝ)) 4 10 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := 21.029)
      (a := (1.3143125 : ℝ))
      (hi := (0.27331371522678569 : ℝ)) 4 10 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lPw :
    61 * log 2 + (0.1573112854506341333 : ℝ) ≤
        log (∏ j ∈ Finset.range 20, (1.029 + (j : ℝ))) ∧
      log (∏ j ∈ Finset.range 20, (1.029 + (j : ℝ))) ≤
        61 * log 2 + (0.1573112854506341419 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ∏ j ∈ Finset.range 20, (1.029 + (j : ℝ)))
      (a := (1.17035987320419601 : ℝ))
      (lo := (0.1573112854506341333 : ℝ)) 61 8 (by norm_num)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ∏ j ∈ Finset.range 20, (1.029 + (j : ℝ)))
      (a := (1.17035987320419602 : ℝ))
      (hi := (0.1573112854506341419 : ℝ)) 61 8 (by norm_num) (by positivity)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lY :
    2 * log 2 + (0.4706438341331588514 : ℝ) ≤
        log ((0.15615 : ℝ)⁻¹) ∧
      log ((0.15615 : ℝ)⁻¹) ≤
        2 * log 2 + (0.4706438341331588516 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.15615 : ℝ)⁻¹)
      (a := ((5000 : ℝ) / 3123))
      (lo := (0.4706438341331588514 : ℝ)) 2 14 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.15615 : ℝ)⁻¹)
      (a := ((5000 : ℝ) / 3123))
      (hi := (0.4706438341331588516 : ℝ)) 2 14 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lc :
    1 * log 2 + (0.1053605156578263012 : ℝ) ≤
        log (((20 : ℝ) / 9)) ∧
      log (((20 : ℝ) / 9)) ≤
        1 * log 2 + (0.1053605156578263013 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ((20 : ℝ) / 9))
      (a := ((10 : ℝ) / 9))
      (lo := (0.1053605156578263012 : ℝ)) 1 7 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ((20 : ℝ) / 9))
      (a := ((10 : ℝ) / 9))
      (hi := (0.1053605156578263013 : ℝ)) 1 7 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_ltau :
    0 * log 2 + (0.0114452476847419822 : ℝ) ≤
        log ((0.98862 : ℝ)⁻¹) ∧
      log ((0.98862 : ℝ)⁻¹) ≤
        0 * log 2 + (0.0114452476847419823 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.98862 : ℝ)⁻¹)
      (a := ((50000 : ℝ) / 49431))
      (lo := (0.0114452476847419822 : ℝ)) 0 4 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.98862 : ℝ)⁻¹)
      (a := ((50000 : ℝ) / 49431))
      (hi := (0.0114452476847419823 : ℝ)) 0 4 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lH :
    1 * log 2 + (0.507497833673316014 : ℝ) ≤
        log ((0.301 : ℝ)⁻¹) ∧
      log ((0.301 : ℝ)⁻¹) ≤
        1 * log 2 + (0.5074978336733160141 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.301 : ℝ)⁻¹)
      (a := ((500 : ℝ) / 301))
      (lo := (0.507497833673316014 : ℝ)) 1 15 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.301 : ℝ)⁻¹)
      (a := ((500 : ℝ) / 301))
      (hi := (0.5074978336733160141 : ℝ)) 1 15 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankOne_lom :
    2 * log 2 + (0.5025268209512955893 : ℝ) ≤
        log ((0.15125 : ℝ)⁻¹) ∧
      log ((0.15125 : ℝ)⁻¹) ≤
        2 * log 2 + (0.5025268209512955894 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.15125 : ℝ)⁻¹)
      (a := ((200 : ℝ) / 121))
      (lo := (0.5025268209512955893 : ℝ)) 2 15 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.15125 : ℝ)⁻¹)
      (a := ((200 : ℝ) / 121))
      (hi := (0.5025268209512955894 : ℝ)) 2 15 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

/-- The `τ_2000` entry of the row `r = 1` of the table in the proof of
[KKOY, Proposition 8.5]. -/
theorem tau_rankOne_lt :
    tau 1 0.018 0.029 0.15615 2000 < 0.98862 := by
  have hu : (0 : ℝ) < (((1 : ℕ) : ℝ) + 0.018) / 2 := by norm_num
  have hv : (0 : ℝ) < (((1 : ℕ) : ℝ) - 0.018) / 2 + 0.029 := by norm_num
  rw [← log_lt_log_iff (tau_pos (by norm_num) (by norm_num) (by norm_num) hu hv _) (by norm_num),
    log_tau (by norm_num) (by norm_num) (by norm_num) hu hv, log_gammaRatioAt hu hv,
    show (((1 : ℕ) : ℝ) + 0.018) / 2 = 0.509 by norm_num,
    show (((1 : ℕ) : ℝ) - 0.018) / 2 + 0.029 = 0.52 by norm_num,
    show (2 * (0.029 : ℝ) - 0.018) / 0.018 = ((20 : ℝ) / 9) by norm_num]
  obtain ⟨hGu, -⟩ := log_Gamma_mem_shift (x := 0.509) (z := 20.509)
    (by norm_num) (by norm_num)
  obtain ⟨-, hGv⟩ := log_Gamma_mem_shift (x := 0.52) (z := 20.52)
    (by norm_num) (by norm_num)
  have hY : log (0.15615 : ℝ) = -log (0.15615 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have ht : log (0.98862 : ℝ) = -log (0.98862 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have := rankOne_lzu
  have := rankOne_lzv
  have := rankOne_lPu
  have := rankOne_lPv
  have := rankOne_lY
  have := rankOne_lc
  have := rankOne_ltau
  push_cast
  linarith [log_two_gt_d9, log_two_lt_d9]

/-- The `H` entry of the row `r = 1` of the table in the proof of [KKOY, Proposition 8.5]. -/
theorem zetaBase_rankOne_lt :
    zetaBase 1 0.018 0.029 0.15615 < 0.301 := by
  have hu : (0 : ℝ) < (((1 : ℕ) : ℝ) + 0.018) / 2 := by norm_num
  have hv : (0 : ℝ) < (((1 : ℕ) : ℝ) - 0.018) / 2 + 0.029 := by norm_num
  have hw : (0 : ℝ) < ((1 : ℕ) : ℝ) + 0.029 := by norm_num
  rw [← log_lt_log_iff (zetaBase_pos (by norm_num) hu hv hw) (by norm_num),
    log_zetaBase (by norm_num) hu hv hw, log_gammaRatioAt hu hv,
    show (((1 : ℕ) : ℝ) + 0.018) / 2 = 0.509 by norm_num,
    show (((1 : ℕ) : ℝ) - 0.018) / 2 + 0.029 = 0.52 by norm_num,
    show ((1 : ℕ) : ℝ) + 0.018 = 1.018 by norm_num,
    show ((1 : ℕ) : ℝ) + 0.029 = 1.029 by norm_num]
  obtain ⟨hGu, -⟩ := log_Gamma_mem_shift (x := 0.509) (z := 20.509)
    (by norm_num) (by norm_num)
  obtain ⟨-, hGv⟩ := log_Gamma_mem_shift (x := 0.52) (z := 20.52)
    (by norm_num) (by norm_num)
  obtain ⟨hGw, -⟩ := log_Gamma_mem_shift (x := 1.029) (z := 21.029)
    (by norm_num) (by norm_num)
  have hY : log (0.15615 : ℝ) = -log (0.15615 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have ht : log (0.301 : ℝ) = -log (0.301 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have h2π : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
  have := rankOne_lzu
  have := rankOne_lzv
  have := rankOne_lzw
  have := rankOne_lPu
  have := rankOne_lPv
  have := rankOne_lPw
  have := rankOne_lY
  have := rankOne_lH
  linarith [log_two_gt_d9, log_two_lt_d9, log_pi_ge]

/-- The `ω_r` entry of the row `r = 1` of the table in the proof of
[KKOY, Proposition 8.5]. -/
theorem omega_rankOne_lt :
    omega 1 0.018 0.029 0.15615 < 0.15125 := by
  have hv : (0 : ℝ) < (((1 : ℕ) : ℝ) - 0.018) / 2 + 0.029 := by norm_num
  have hw : (0 : ℝ) < ((1 : ℕ) : ℝ) + 0.029 := by norm_num
  rw [← log_lt_log_iff (omega_pos (by norm_num) hv hw) (by norm_num),
    log_omega (by norm_num) hv hw, div_eq_mul_one_div _ (((1 : ℕ) : ℝ) + 0.018),
    show (((1 : ℕ) : ℝ) - 0.018) / 2 + 0.029 = 0.52 by norm_num,
    show (1 : ℝ) / (((1 : ℕ) : ℝ) + 0.018) = ((500 : ℝ) / 509) by norm_num,
    show ((1 : ℕ) : ℝ) + 0.029 = 1.029 by norm_num]
  obtain ⟨-, hGv⟩ := log_Gamma_mem_shift (x := 0.52) (z := 20.52)
    (by norm_num) (by norm_num)
  obtain ⟨hGw, -⟩ := log_Gamma_mem_shift (x := 1.029) (z := 21.029)
    (by norm_num) (by norm_num)
  have hY : log (0.15615 : ℝ) = -log (0.15615 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have ht : log (0.15125 : ℝ) = -log (0.15125 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have h2π : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
  have := rankOne_lzv
  have := rankOne_lzw
  have := rankOne_lPv
  have := rankOne_lPw
  have := rankOne_lY
  have := rankOne_lom
  linarith [log_two_gt_d9, log_two_lt_d9, log_pi_ge]

theorem gammaRatioAt_rankOne_pos : 0 < gammaRatioAt 1 0.018 0.029 :=
  gammaRatioAt_pos (by norm_num) (by norm_num)

theorem one_lt_rankOne_ratio : 1 < (2 * 0.029 - 0.018) / (0.018 : ℝ) := by norm_num

/-- `Y^(β-η)/T(-β) < 1` in the row `r = 1`: this follows from `τ_2000 < 1` and
`(2η - β)/β > 1`, as in the proof of [KKOY, Proposition 8.5]. -/
theorem tauBase_rankOne_lt_one :
    (0.15615 : ℝ) ^ (0.018 - 0.029 : ℝ) / gammaRatioAt 1 0.018 0.029 < 1 :=
  tauBase_lt_one (N := 2000) (by norm_num) (by norm_num) (by norm_num)
    (tau_rankOne_lt.trans (by norm_num)) one_lt_rankOne_ratio

/-- `τ_d ≤ τ_2000` for `d ≥ 2000` in the row `r = 1`. -/
theorem tau_rankOne_le {d : ℕ} (hd : 2000 ≤ d) :
    tau 1 0.018 0.029 0.15615 d ≤ tau 1 0.018 0.029 0.15615 2000 :=
  tau_le_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tauBase_rankOne_lt_one hd

theorem zetaBase_rankOne_pos : 0 < zetaBase 1 0.018 0.029 0.15615 :=
  zetaBase_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem zetaConst_rankOne_pos :
    0 < zetaConst 1 0.018 0.029 0.15615 := by
  have ht := tau_rankOne_lt
  unfold zetaConst weightReal residue
  have : 0 < 1 - tau 1 0.018 0.029 0.15615 2000 := by linarith
  apply div_pos (by norm_num)
  exact mul_pos this (by norm_num)

/-- The `P` entry of the row `r = 1` of the table in the proof of [KKOY, Proposition 8.5]. -/
theorem zetaConst_rankOne_lt :
    zetaConst 1 0.018 0.029 0.15615 < 4 := by
  have ht := tau_rankOne_lt
  unfold zetaConst weightReal residue
  have : 0 < 1 - tau 1 0.018 0.029 0.15615 2000 := by linarith
  rw [div_lt_iff₀ (mul_pos this (by norm_num))]
  norm_num
  linarith

/-- `P ρ / √(2π · 1998) < 0.05` in the row `r = 1`, as in the proof of
[KKOY, Proposition 8.5]. -/
theorem zetaConst_rankOne_mul_div_sqrt_lt :
    zetaConst 1 0.018 0.029 0.15615 * (((1 : ℕ) : ℝ) + 0.018) / Real.sqrt (2 * π * 1998) <
      0.05 := by
  have hP := zetaConst_rankOne_lt
  have hP0 := zetaConst_rankOne_pos
  have hs : (100 : ℝ) < Real.sqrt (2 * π * 1998) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith [pi_gt_three]
  rw [div_lt_iff₀ (by linarith)]
  push_cast
  nlinarith

/-! ### The row `r = 2` -/

private theorem rankTwo_lzu :
    4 * log 2 + (0.2726477462172987791 : ℝ) ≤
        log (21.015) ∧
      log (21.015) ≤
        4 * log 2 + (0.2726477462172987792 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := 21.015)
      (a := (1.3134375 : ℝ))
      (lo := (0.2726477462172987791 : ℝ)) 4 10 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := 21.015)
      (a := (1.3134375 : ℝ))
      (hi := (0.2726477462172987792 : ℝ)) 4 10 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lPu :
    61 * log 2 + (0.1074263105232701684 : ℝ) ≤
        log (∏ j ∈ Finset.range 20, (1.015 + (j : ℝ))) ∧
      log (∏ j ∈ Finset.range 20, (1.015 + (j : ℝ))) ≤
        61 * log 2 + (0.1074263105232701775 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ∏ j ∈ Finset.range 20, (1.015 + (j : ℝ)))
      (a := (1.11340881121079505 : ℝ))
      (lo := (0.1074263105232701684 : ℝ)) 61 7 (by norm_num)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ∏ j ∈ Finset.range 20, (1.015 + (j : ℝ)))
      (a := (1.11340881121079506 : ℝ))
      (hi := (0.1074263105232701775 : ℝ)) 61 7 (by norm_num) (by positivity)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lzv :
    4 * log 2 + (0.2736940699121109624 : ℝ) ≤
        log (21.037) ∧
      log (21.037) ≤
        4 * log 2 + (0.2736940699121109626 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := 21.037)
      (a := (1.3148125 : ℝ))
      (lo := (0.2736940699121109624 : ℝ)) 4 10 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := 21.037)
      (a := (1.3148125 : ℝ))
      (hi := (0.2736940699121109626 : ℝ)) 4 10 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lPv :
    61 * log 2 + (0.1856820228888463087 : ℝ) ≤
        log (∏ j ∈ Finset.range 20, (1.037 + (j : ℝ))) ∧
      log (∏ j ∈ Finset.range 20, (1.037 + (j : ℝ))) ≤
        61 * log 2 + (0.1856820228888463171 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ∏ j ∈ Finset.range 20, (1.037 + (j : ℝ)))
      (a := (1.2040393425494444 : ℝ))
      (lo := (0.1856820228888463087 : ℝ)) 61 9 (by norm_num)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ∏ j ∈ Finset.range 20, (1.037 + (j : ℝ)))
      (a := (1.20403934254944441 : ℝ))
      (hi := (0.1856820228888463171 : ℝ)) 61 9 (by norm_num) (by positivity)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lzw :
    4 * log 2 + (0.3208145784876559144 : ℝ) ≤
        log (22.052) ∧
      log (22.052) ≤
        4 * log 2 + (0.3208145784876559145 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := 22.052)
      (a := (1.37825 : ℝ))
      (lo := (0.3208145784876559144 : ℝ)) 4 11 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := 22.052)
      (a := (1.37825 : ℝ))
      (hi := (0.3208145784876559145 : ℝ)) 4 11 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lPw :
    65 * log 2 + (0.4623310081997481104 : ℝ) ≤
        log (∏ j ∈ Finset.range 20, (2.052 + (j : ℝ))) ∧
      log (∏ j ∈ Finset.range 20, (2.052 + (j : ℝ))) ≤
        65 * log 2 + (0.4623310081997481168 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ∏ j ∈ Finset.range 20, (2.052 + (j : ℝ)))
      (a := (1.58777078139996955 : ℝ))
      (lo := (0.4623310081997481104 : ℝ)) 65 14 (by norm_num)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ∏ j ∈ Finset.range 20, (2.052 + (j : ℝ)))
      (a := (1.58777078139996956 : ℝ))
      (hi := (0.4623310081997481168 : ℝ)) 65 14 (by norm_num) (by positivity)
      (by norm_num [Finset.prod_range_succ])
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lY :
    0 * log 2 + (0.5144990291322995676 : ℝ) ≤
        log ((0.59780 : ℝ)⁻¹) ∧
      log ((0.59780 : ℝ)⁻¹) ≤
        0 * log 2 + (0.5144990291322995677 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.59780 : ℝ)⁻¹)
      (a := ((5000 : ℝ) / 2989))
      (lo := (0.5144990291322995676 : ℝ)) 0 15 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.59780 : ℝ)⁻¹)
      (a := ((5000 : ℝ) / 2989))
      (hi := (0.5144990291322995677 : ℝ)) 0 15 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lc :
    1 * log 2 + (0.2097205309820690689 : ℝ) ≤
        log (((37 : ℝ) / 15)) ∧
      log (((37 : ℝ) / 15)) ≤
        1 * log 2 + (0.209720530982069069 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := ((37 : ℝ) / 15))
      (a := ((37 : ℝ) / 30))
      (lo := (0.2097205309820690689 : ℝ)) 1 9 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := ((37 : ℝ) / 15))
      (a := ((37 : ℝ) / 30))
      (hi := (0.209720530982069069 : ℝ)) 1 9 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_ltau :
    0 * log 2 + (0.0117791020362957859 : ℝ) ≤
        log ((0.98829 : ℝ)⁻¹) ∧
      log ((0.98829 : ℝ)⁻¹) ≤
        0 * log 2 + (0.011779102036295786 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.98829 : ℝ)⁻¹)
      (a := ((100000 : ℝ) / 98829))
      (lo := (0.0117791020362957859 : ℝ)) 0 4 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.98829 : ℝ)⁻¹)
      (a := ((100000 : ℝ) / 98829))
      (hi := (0.011779102036295786 : ℝ)) 0 4 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lH :
    0 * log 2 + (0.3856624808119846688 : ℝ) ≤
        log ((0.680 : ℝ)⁻¹) ∧
      log ((0.680 : ℝ)⁻¹) ≤
        0 * log 2 + (0.385662480811984669 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.680 : ℝ)⁻¹)
      (a := ((25 : ℝ) / 17))
      (lo := (0.3856624808119846688 : ℝ)) 0 12 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.680 : ℝ)⁻¹)
      (a := ((25 : ℝ) / 17))
      (hi := (0.385662480811984669 : ℝ)) 0 12 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

private theorem rankTwo_lom :
    1 * log 2 + (0.4149095669361641081 : ℝ) ≤
        log ((0.3302 : ℝ)⁻¹) ∧
      log ((0.3302 : ℝ)⁻¹) ≤
        1 * log 2 + (0.4149095669361641082 : ℝ) := by
  constructor
  · have h := log_ge_of_two_pow_mul_le (x := (0.3302 : ℝ)⁻¹)
      (a := ((2500 : ℝ) / 1651))
      (lo := (0.4149095669361641081 : ℝ)) 1 13 (by norm_num)
      (by norm_num)
      (by norm_num [atanhSum_eq, Finset.sum_range_succ])
    exact_mod_cast h
  · have h := log_le_of_le_two_pow_mul (x := (0.3302 : ℝ)⁻¹)
      (a := ((2500 : ℝ) / 1651))
      (hi := (0.4149095669361641082 : ℝ)) 1 13 (by norm_num) (by positivity)
      (by norm_num)
      (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
    exact_mod_cast h

/-- The `τ_2000` entry of the row `r = 2` of the table in the proof of
[KKOY, Proposition 8.5]. -/
theorem tau_rankTwo_lt :
    tau 2 0.030 0.052 0.59780 2000 < 0.98829 := by
  have hu : (0 : ℝ) < (((2 : ℕ) : ℝ) + 0.030) / 2 := by norm_num
  have hv : (0 : ℝ) < (((2 : ℕ) : ℝ) - 0.030) / 2 + 0.052 := by norm_num
  rw [← log_lt_log_iff (tau_pos (by norm_num) (by norm_num) (by norm_num) hu hv _) (by norm_num),
    log_tau (by norm_num) (by norm_num) (by norm_num) hu hv, log_gammaRatioAt hu hv,
    show (((2 : ℕ) : ℝ) + 0.030) / 2 = 1.015 by norm_num,
    show (((2 : ℕ) : ℝ) - 0.030) / 2 + 0.052 = 1.037 by norm_num,
    show (2 * (0.052 : ℝ) - 0.030) / 0.030 = ((37 : ℝ) / 15) by norm_num]
  obtain ⟨hGu, -⟩ := log_Gamma_mem_shift (x := 1.015) (z := 21.015)
    (by norm_num) (by norm_num)
  obtain ⟨-, hGv⟩ := log_Gamma_mem_shift (x := 1.037) (z := 21.037)
    (by norm_num) (by norm_num)
  have hY : log (0.59780 : ℝ) = -log (0.59780 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have ht : log (0.98829 : ℝ) = -log (0.98829 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have := rankTwo_lzu
  have := rankTwo_lzv
  have := rankTwo_lPu
  have := rankTwo_lPv
  have := rankTwo_lY
  have := rankTwo_lc
  have := rankTwo_ltau
  push_cast
  linarith [log_two_gt_d9, log_two_lt_d9]

/-- The `H` entry of the row `r = 2` of the table in the proof of [KKOY, Proposition 8.5]. -/
theorem zetaBase_rankTwo_lt :
    zetaBase 2 0.030 0.052 0.59780 < 0.680 := by
  have hu : (0 : ℝ) < (((2 : ℕ) : ℝ) + 0.030) / 2 := by norm_num
  have hv : (0 : ℝ) < (((2 : ℕ) : ℝ) - 0.030) / 2 + 0.052 := by norm_num
  have hw : (0 : ℝ) < ((2 : ℕ) : ℝ) + 0.052 := by norm_num
  rw [← log_lt_log_iff (zetaBase_pos (by norm_num) hu hv hw) (by norm_num),
    log_zetaBase (by norm_num) hu hv hw, log_gammaRatioAt hu hv,
    show (((2 : ℕ) : ℝ) + 0.030) / 2 = 1.015 by norm_num,
    show (((2 : ℕ) : ℝ) - 0.030) / 2 + 0.052 = 1.037 by norm_num,
    show ((2 : ℕ) : ℝ) + 0.030 = 2.03 by norm_num,
    show ((2 : ℕ) : ℝ) + 0.052 = 2.052 by norm_num]
  obtain ⟨hGu, -⟩ := log_Gamma_mem_shift (x := 1.015) (z := 21.015)
    (by norm_num) (by norm_num)
  obtain ⟨-, hGv⟩ := log_Gamma_mem_shift (x := 1.037) (z := 21.037)
    (by norm_num) (by norm_num)
  obtain ⟨hGw, -⟩ := log_Gamma_mem_shift (x := 2.052) (z := 22.052)
    (by norm_num) (by norm_num)
  have hY : log (0.59780 : ℝ) = -log (0.59780 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have ht : log (0.680 : ℝ) = -log (0.680 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have h2π : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
  have := rankTwo_lzu
  have := rankTwo_lzv
  have := rankTwo_lzw
  have := rankTwo_lPu
  have := rankTwo_lPv
  have := rankTwo_lPw
  have := rankTwo_lY
  have := rankTwo_lH
  linarith [log_two_gt_d9, log_two_lt_d9, log_pi_ge]

/-- The `ω_r` entry of the row `r = 2` of the table in the proof of
[KKOY, Proposition 8.5]. -/
theorem omega_rankTwo_lt :
    omega 2 0.030 0.052 0.59780 < 0.3302 := by
  have hv : (0 : ℝ) < (((2 : ℕ) : ℝ) - 0.030) / 2 + 0.052 := by norm_num
  have hw : (0 : ℝ) < ((2 : ℕ) : ℝ) + 0.052 := by norm_num
  rw [← log_lt_log_iff (omega_pos (by norm_num) hv hw) (by norm_num),
    log_omega (by norm_num) hv hw, div_eq_mul_one_div _ (((2 : ℕ) : ℝ) + 0.030),
    show (((2 : ℕ) : ℝ) - 0.030) / 2 + 0.052 = 1.037 by norm_num,
    show (1 : ℝ) / (((2 : ℕ) : ℝ) + 0.030) = ((100 : ℝ) / 203) by norm_num,
    show ((2 : ℕ) : ℝ) + 0.052 = 2.052 by norm_num]
  obtain ⟨-, hGv⟩ := log_Gamma_mem_shift (x := 1.037) (z := 21.037)
    (by norm_num) (by norm_num)
  obtain ⟨hGw, -⟩ := log_Gamma_mem_shift (x := 2.052) (z := 22.052)
    (by norm_num) (by norm_num)
  have hY : log (0.59780 : ℝ) = -log (0.59780 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have ht : log (0.3302 : ℝ) = -log (0.3302 : ℝ)⁻¹ := by rw [log_inv, neg_neg]
  have h2π : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
  have := rankTwo_lzv
  have := rankTwo_lzw
  have := rankTwo_lPv
  have := rankTwo_lPw
  have := rankTwo_lY
  have := rankTwo_lom
  linarith [log_two_gt_d9, log_two_lt_d9, log_pi_ge]

theorem gammaRatioAt_rankTwo_pos : 0 < gammaRatioAt 2 0.030 0.052 :=
  gammaRatioAt_pos (by norm_num) (by norm_num)

theorem one_lt_rankTwo_ratio : 1 < (2 * 0.052 - 0.030) / (0.030 : ℝ) := by norm_num

/-- `Y^(β-η)/T(-β) < 1` in the row `r = 2`: this follows from `τ_2000 < 1` and
`(2η - β)/β > 1`, as in the proof of [KKOY, Proposition 8.5]. -/
theorem tauBase_rankTwo_lt_one :
    (0.59780 : ℝ) ^ (0.030 - 0.052 : ℝ) / gammaRatioAt 2 0.030 0.052 < 1 :=
  tauBase_lt_one (N := 2000) (by norm_num) (by norm_num) (by norm_num)
    (tau_rankTwo_lt.trans (by norm_num)) one_lt_rankTwo_ratio

/-- `τ_d ≤ τ_2000` for `d ≥ 2000` in the row `r = 2`. -/
theorem tau_rankTwo_le {d : ℕ} (hd : 2000 ≤ d) :
    tau 2 0.030 0.052 0.59780 d ≤ tau 2 0.030 0.052 0.59780 2000 :=
  tau_le_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tauBase_rankTwo_lt_one hd

theorem zetaBase_rankTwo_pos : 0 < zetaBase 2 0.030 0.052 0.59780 :=
  zetaBase_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem zetaConst_rankTwo_pos :
    0 < zetaConst 2 0.030 0.052 0.59780 := by
  have ht := tau_rankTwo_lt
  unfold zetaConst weightReal residue
  have : 0 < 1 - tau 2 0.030 0.052 0.59780 2000 := by linarith
  apply div_pos (by norm_num)
  exact mul_pos this (by norm_num)

/-- The `P` entry of the row `r = 2` of the table in the proof of [KKOY, Proposition 8.5]. -/
theorem zetaConst_rankTwo_lt :
    zetaConst 2 0.030 0.052 0.59780 < 2.2 := by
  have ht := tau_rankTwo_lt
  unfold zetaConst weightReal residue
  have : 0 < 1 - tau 2 0.030 0.052 0.59780 2000 := by linarith
  rw [div_lt_iff₀ (mul_pos this (by norm_num))]
  norm_num
  linarith

/-- `P ρ / √(2π · 1998) < 0.05` in the row `r = 2`, as in the proof of
[KKOY, Proposition 8.5]. -/
theorem zetaConst_rankTwo_mul_div_sqrt_lt :
    zetaConst 2 0.030 0.052 0.59780 * (((2 : ℕ) : ℝ) + 0.030) / Real.sqrt (2 * π * 1998) <
      0.05 := by
  have hP := zetaConst_rankTwo_lt
  have hP0 := zetaConst_rankTwo_pos
  have hs : (100 : ℝ) < Real.sqrt (2 * π * 1998) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith [pi_gt_three]
  rw [div_lt_iff₀ (by linarith)]
  push_cast
  nlinarith

end ZimmertWeight

end Formalization
