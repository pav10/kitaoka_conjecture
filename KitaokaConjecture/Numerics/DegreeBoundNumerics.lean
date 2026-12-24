/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Numerics.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numerical inequalities of Section 9

The elementary numerical inequalities used in Lemmas 9.2 and 9.3 and the proof of
Theorem 1.3 of [KKOY], and in Remark 9.5, which Remark 9.4 reports as checked by rational
arithmetic. Here they are proved from Mathlib's bounds for `π` and `exp` and the series bounds
for `log` in `KitaokaConjecture.Numerics.LogBounds`.
-/

public section

namespace Formalization

namespace Numerics

open Real

/-! ### Lemma 9.2: the constants `0.3162`, `0.1581` and `1.045` -/

theorem half_of_0_3162 : (0.3162 : ℝ) / 2 = 0.1581 := by norm_num

theorem half_of_0_3162_ge : (0.3162 : ℝ) / 2 ≥ 0.1581 := by norm_num

theorem rankOne_threshold_lt : (0.15125 : ℝ) < 0.1581 / 1.045 := by norm_num

theorem rankOne_threshold_lt_mul : (1.045 : ℝ) * 0.15125 < 0.1581 := by norm_num

theorem rankTwo_threshold_lt : (0.3302 : ℝ) < 0.3162 * 1.045 := by norm_num

/-! ### Lemma 9.3 -/

/-- `43.5 < 60.1 e^(-0.127)`, i.e. `log (60.1/43.5) > 0.127`. -/
theorem lt_mul_exp_neg : (43.5 : ℝ) < 60.1 * exp (-0.127) := by
  have h := exp_bound_div_one_sub_of_interval (x := 0.127) (by norm_num) (by norm_num)
  have hpos := exp_pos (0.127 : ℝ)
  rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ hpos]
  have : (1 : ℝ) / (1 - 0.127) < 60.1 / 43.5 := by norm_num
  nlinarith

theorem lt_two_mul_mul_sq : (2.17 : ℝ) < 2 * 43.5 * 0.1581 ^ 2 := by norm_num

/-! ### The proof of Theorem 1.3 -/

theorem rpow_180_lt_1_099 : (180 : ℝ) ^ (0.018 : ℝ) < 1.099 := by
  have key : (180 : ℝ) ^ 9 < 1.099 ^ 500 := by
    rw [show 500 = 50 * 10 by norm_num, pow_mul]
    calc (180 : ℝ) ^ 9 < 112 ^ 10 := by norm_num
      _ ≤ (1.099 ^ 50) ^ 10 := pow_le_pow_left₀ (by norm_num) (by norm_num) 10
  refine lt_of_pow_lt_pow_left₀ 500 (by norm_num) ?_
  rw [← rpow_natCast, ← rpow_mul (by norm_num),
    show (0.018 : ℝ) * ((500 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_natCast]
  exact key

theorem rpow_180_lt_1_1 : (180 : ℝ) ^ (0.018 : ℝ) < 1.1 :=
  rpow_180_lt_1_099.trans (by norm_num)

/-- `arsinh √180 = log (√180 + √181) < log 27`. -/
theorem arsinh_sqrt_180_lt_log_27 : arsinh (sqrt 180) < log 27 := by
  rw [lt_log_iff_exp_lt (by norm_num), exp_arsinh, sq_sqrt (by norm_num)]
  have h1 : sqrt 180 < 13.42 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : sqrt (1 + 180) < 13.46 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  exact (add_lt_add h1 h2).trans (by norm_num)

theorem log_27_lt : log 27 < 3.2959 := by
  have h := log_le_of_le_two_pow_mul (x := 27) (a := 1.6875) (hi := 0.52325) 4 6
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanhSum_eq, atanhTail_eq, Finset.sum_range_succ])
  push_cast at h
  linarith [log_two_lt_d9]

/-- The bound `(1 + 180^β) arsinh √180 + 180^β β/(1 - β) < 7` for `β = 0.018`. -/
theorem arsinh_bound_lt_seven :
    (1 + (180 : ℝ) ^ (0.018 : ℝ)) * arsinh (sqrt 180) +
      (180 : ℝ) ^ (0.018 : ℝ) * (0.018 / (1 - 0.018)) < 7 := by
  have ha := rpow_180_lt_1_099
  have ha0 : (0 : ℝ) ≤ 180 ^ (0.018 : ℝ) := rpow_nonneg (by norm_num) _
  have hA := arsinh_sqrt_180_lt_log_27.trans log_27_lt
  have hA0 : 0 ≤ arsinh (sqrt 180) := arsinh_nonneg_iff.2 (sqrt_nonneg _)
  nlinarith

theorem four_mul_pow_2000_lt : 4 * (7 * 0.301 / 2.17 : ℝ) ^ 2000 < 0.01 := by
  have h50 : (7 * 0.301 / 2.17 : ℝ) ^ 50 < 0.25 := by norm_num
  have h0 : (0 : ℝ) ≤ (7 * 0.301 / 2.17 : ℝ) ^ 50 := by positivity
  have h : (7 * 0.301 / 2.17 : ℝ) ^ 2000 ≤ 0.25 ^ 40 := by
    rw [show 2000 = 50 * 40 by norm_num, pow_mul]
    exact pow_le_pow_left₀ h0 h50.le 40
  calc 4 * (7 * 0.301 / 2.17 : ℝ) ^ 2000 ≤ 4 * 0.25 ^ 40 :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ < 0.01 := by norm_num

/-- The form used in the proof of Theorem 1.3: `4 (7 · 0.301 / 2.17)^d < 0.01` for `d ≥ 2000`. -/
theorem four_mul_pow_lt {d : ℕ} (hd : 2000 ≤ d) : 4 * (7 * 0.301 / 2.17 : ℝ) ^ d < 0.01 := by
  have h : (7 * 0.301 / 2.17 : ℝ) ^ d ≤ (7 * 0.301 / 2.17 : ℝ) ^ 2000 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt four_mul_pow_2000_lt

theorem mul_pi_mul_lt : 0.3162 * π * (180 / 179) < 0.999 := by
  nlinarith [pi_lt_d6]

theorem exp_mul_pow_2000_lt : exp 0.2 * (0.999 : ℝ) ^ 2000 < 0.8 := by
  have he := exp_bound_div_one_sub_of_interval (x := 0.2) (by norm_num) (by norm_num)
  have h100 : (0.999 : ℝ) ^ 100 < 0.905 := by norm_num
  have h0 : (0 : ℝ) ≤ (0.999 : ℝ) ^ 100 := by positivity
  have hp : (0.999 : ℝ) ^ 2000 ≤ 0.905 ^ 20 := by
    rw [show 2000 = 100 * 20 by norm_num, pow_mul]
    exact pow_le_pow_left₀ h0 h100.le 20
  calc exp 0.2 * (0.999 : ℝ) ^ 2000 ≤ 1 / (1 - 0.2) * 0.905 ^ 20 :=
        mul_le_mul he hp (by positivity) (by norm_num)
    _ < 0.8 := by norm_num

/-- The form used in the proof of Theorem 1.3:
`e^0.2 (0.3162 π · 180/179)^d < 0.8` for `d ≥ 2000`. -/
theorem exp_mul_pow_lt {d : ℕ} (hd : 2000 ≤ d) :
    exp 0.2 * (0.3162 * π * (180 / 179)) ^ d < 0.8 := by
  have hq0 : 0 ≤ 0.3162 * π * (180 / 179) := by positivity
  have hq := mul_pi_mul_lt
  have h1 : (0.3162 * π * (180 / 179)) ^ d ≤ (0.3162 * π * (180 / 179)) ^ 2000 :=
    pow_le_pow_of_le_one hq0 (by linarith) hd
  have h2 : (0.3162 * π * (180 / 179)) ^ 2000 ≤ (0.999 : ℝ) ^ 2000 :=
    pow_le_pow_left₀ hq0 hq.le 2000
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (exp_pos _).le).trans_lt exp_mul_pow_2000_lt

/-! ### Remark 9.5 -/

theorem one_sub_inv_div_pi_lt : (1 - 1 / 180) / π < 0.3166 := by
  rw [div_lt_iff₀ pi_pos]
  nlinarith [pi_gt_d6]

end Numerics

end Formalization
