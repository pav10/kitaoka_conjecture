/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Stirling's series for `log Γ` with two correction terms

For real `z > 0`, the remainder of Stirling's series [DLMF, eq. (5.11.1)] after the terms
`B₂/(2z) = 1/(12z)` and `B₄/(12z³) = -1/(360z³)` lies strictly between `0` and the next term
`B₆/(30z⁵) = 1/(1260z⁵)` [DLMF, §5.11(ii)].

The proof is elementary. Write `g(y) = log Γ(y) - ((y - 1/2) log y - y + log(2π)/2)`. By
`Γ(y + 1) = y Γ(y)`, `g(y) - g(y + 1) = (y + 1/2) log(1 + 1/y) - 1`, and the series
`log(1 + 1/y) = 2 ∑ₖ t^(2k+1)/(2k+1)`, `t = 1/(2y+1)`, bounds this difference from both sides by
rational functions. These bounds are compared with the differences of the truncated series,
`h(y) - h(y + 1)`, by clearing denominators. Since `g(z + n) → 0` (the Euler limit for `log Γ`
and Stirling's formula for `n!`), and `h(z + n) → 0`, the strictly decreasing sequences
`g(z + n) - h(z + n)` and `h(z + n) + 1/(1260 (z + n)⁵) - g(z + n)` have positive first terms.
-/

public section

namespace Formalization

namespace Numerics

open Filter Finset Real Topology
open scoped Nat

/-- `log Γ(y)` minus the leading terms of Stirling's formula. -/
private noncomputable def stirlingDefect (y : ℝ) : ℝ :=
  log (Gamma y) - ((y - 1 / 2) * log y - y + log (2 * π) / 2)

private theorem stirlingDefect_sub_succ {y : ℝ} (hy : 0 < y) :
    stirlingDefect y - stirlingDefect (y + 1) = (y + 1 / 2) * log (1 + 1 / y) - 1 := by
  unfold stirlingDefect
  rw [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne',
    show 1 + 1 / y = (y + 1) / y by field_simp, log_div (by positivity) hy.ne']
  ring

private theorem hasSum_mul_log_one_add_inv {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => (1 / (2 * y + 1)) ^ (2 * k) / (2 * k + 1))
      ((y + 1 / 2) * log (1 + 1 / y)) := by
  have := (Real.hasSum_log_one_add_inv hy).mul_left (y + 1 / 2)
  rw [one_div y]
  convert this using 1
  funext k
  rw [pow_succ]
  field_simp

private theorem one_add_partial_le {y : ℝ} (hy : 0 < y) :
    1 + (1 / (2 * y + 1)) ^ 2 / 3 + (1 / (2 * y + 1)) ^ 4 / 5 + (1 / (2 * y + 1)) ^ 6 / 7 ≤
      (y + 1 / 2) * log (1 + 1 / y) := by
  have := sum_le_hasSum (range 4) (fun k _ => by positivity) (hasSum_mul_log_one_add_inv hy)
  refine le_trans (le_of_eq ?_) this
  simp only [sum_range_succ, sum_range_zero]
  norm_num

private theorem le_partial_add_tail {y : ℝ} (hy : 0 < y) :
    (y + 1 / 2) * log (1 + 1 / y) ≤
      1 + (1 / (2 * y + 1)) ^ 2 / 3 + (1 / (2 * y + 1)) ^ 4 / 5 + (1 / (2 * y + 1)) ^ 6 / 7 +
        (1 / (2 * y + 1)) ^ 8 / 9 + (1 / (2 * y + 1)) ^ 10 / 11 / (1 - (1 / (2 * y + 1)) ^ 2) := by
  set t := 1 / (2 * y + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hs := hasSum_mul_log_one_add_inv hy
  rw [← ht, ← hasSum_nat_add_iff' 5] at hs
  have hg : HasSum (fun n : ℕ => t ^ 10 / 11 * (t ^ 2) ^ n) (t ^ 10 / 11 * (1 - t ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) ht2).mul_left _
  have hle := hasSum_le (fun n => ?_) hs hg
  · simp only [sum_range_succ, sum_range_zero] at hle
    norm_num at hle
    rw [← one_div y] at hle
    rw [div_eq_mul_inv _ (1 - t ^ 2)]
    linarith
  · have e : t ^ (2 * (n + 5)) = t ^ 10 * (t ^ 2) ^ n := by ring
    push_cast
    rw [e, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem two_term_sub_lt {y : ℝ} (hy : 0 < y) :
    (1 / (12 * y) - 1 / (360 * y ^ 3)) - (1 / (12 * (y + 1)) - 1 / (360 * (y + 1) ^ 3)) <
      (1 / (2 * y + 1)) ^ 2 / 3 + (1 / (2 * y + 1)) ^ 4 / 5 + (1 / (2 * y + 1)) ^ 6 / 7 := by
  rw [← sub_pos]
  have e : (1 / (2 * y + 1)) ^ 2 / 3 + (1 / (2 * y + 1)) ^ 4 / 5 + (1 / (2 * y + 1)) ^ 6 / 7 -
      ((1 / (12 * y) - 1 / (360 * y ^ 3)) - (1 / (12 * (y + 1)) - 1 / (360 * (y + 1) ^ 3))) =
      (640 * y ^ 6 + 1920 * y ^ 5 + 2298 * y ^ 4 + 1396 * y ^ 3 + 483 * y ^ 2 + 105 * y + 7) /
        (2520 * y ^ 3 * (y + 1) ^ 3 * (2 * y + 1) ^ 6) := by
    field_simp
    ring
  rw [e]
  positivity

private theorem partial_add_tail_lt {y : ℝ} (hy : 0 < y) :
    (1 / (2 * y + 1)) ^ 2 / 3 + (1 / (2 * y + 1)) ^ 4 / 5 + (1 / (2 * y + 1)) ^ 6 / 7 +
        (1 / (2 * y + 1)) ^ 8 / 9 + (1 / (2 * y + 1)) ^ 10 / 11 / (1 - (1 / (2 * y + 1)) ^ 2) <
      (1 / (12 * y) - 1 / (360 * y ^ 3) + 1 / (1260 * y ^ 5)) -
        (1 / (12 * (y + 1)) - 1 / (360 * (y + 1) ^ 3) + 1 / (1260 * (y + 1) ^ 5)) := by
  have h1 : 1 - (1 / (2 * y + 1)) ^ 2 = 4 * y * (y + 1) / (2 * y + 1) ^ 2 := by
    field_simp
    ring
  rw [h1, ← sub_pos]
  have e : (1 / (12 * y) - 1 / (360 * y ^ 3) + 1 / (1260 * y ^ 5)) -
        (1 / (12 * (y + 1)) - 1 / (360 * (y + 1) ^ 3) + 1 / (1260 * (y + 1) ^ 5)) -
      ((1 / (2 * y + 1)) ^ 2 / 3 + (1 / (2 * y + 1)) ^ 4 / 5 + (1 / (2 * y + 1)) ^ 6 / 7 +
        (1 / (2 * y + 1)) ^ 8 / 9 + (1 / (2 * y + 1)) ^ 10 / 11 /
          (4 * y * (y + 1) / (2 * y + 1) ^ 2)) =
      (29568 * y ^ 10 + 147840 * y ^ 9 + 330624 * y ^ 8 + 435456 * y ^ 7 + 373993 * y ^ 6 +
          218811 * y ^ 5 + 88316 * y ^ 4 + 24299 * y ^ 3 + 4367 * y ^ 2 + 462 * y + 22) /
        (27720 * y ^ 5 * (y + 1) ^ 5 * (2 * y + 1) ^ 8) := by
    field_simp
    ring
  rw [e]
  positivity

private theorem log_Gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    log (Gamma (x + n)) = log (Gamma x) + ∑ m ∈ range n, log (x + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + n := by positivity
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc, Gamma_add_one hxn.ne',
      log_mul hxn.ne' (Gamma_pos_of_pos hxn).ne', ih]
    ring

private theorem tendsto_log_Gamma_sub {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => log (Gamma (x + n + 1)) - log (n ! : ℝ) - x * log n) atTop (𝓝 0) := by
  have := (BohrMollerup.tendsto_log_gamma hx).const_sub (log (Gamma x))
  rw [sub_self] at this
  refine this.congr fun n => ?_
  have h := log_Gamma_add_nat hx (n + 1)
  push_cast at h
  rw [← add_assoc] at h
  rw [BohrMollerup.logGammaSeq, h]
  ring

private theorem tendsto_log_factorial_sub :
    Tendsto (fun n : ℕ => log (n ! : ℝ) - ((n + 1 / 2) * log n - n + log (2 * π) / 2))
      atTop (𝓝 0) := by
  have h := ((continuousAt_log (by positivity : (√π : ℝ) ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).sub_const (log √π)
  rw [sub_self] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Function.comp_apply]
  rw [Stirling.log_stirlingSeq_formula, log_mul two_ne_zero hn0, log_div hn0 (exp_pos 1).ne',
    log_exp, log_sqrt pi_pos.le, log_mul two_ne_zero pi_pos.ne']
  ring

private theorem tendsto_mul_log_sub {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (x + n + 1 / 2) * log (x + n + 1) - (n + 1 / 2) * log n - x * log n -
      (x + 1)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_mul_log_one_add_div_atTop (x + 1)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (x + 1 / 2) * log (1 + (x + 1) / n)) atTop (𝓝 0) := by
    have h3 := ((tendsto_const_div_atTop_nhds_zero_nat (x + 1)).const_add 1)
    rw [add_zero] at h3
    have h4 := ((continuousAt_log one_ne_zero).tendsto.comp h3).const_mul (x + 1 / 2)
    rw [log_one, mul_zero] at h4
    exact h4
  have h := (h1.sub_const (x + 1)).add h2
  rw [sub_self, zero_add] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e : 1 + (x + 1) / n = (x + n + 1) / n := by field_simp; ring
  simp only [Function.comp_apply]
  rw [e, log_div (by positivity) hn0.ne']
  ring

private theorem tendsto_stirlingDefect {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => stirlingDefect (x + n)) atTop (𝓝 0) := by
  have h := ((tendsto_log_Gamma_sub hx).add tendsto_log_factorial_sub).sub
    (tendsto_mul_log_sub hx)
  rw [add_zero, sub_zero] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h.congr fun n => ?_
  unfold stirlingDefect
  push_cast
  rw [← add_assoc]
  ring

private theorem tendsto_one_div_mul_pow {z c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => 1 / (c * (z + n) ^ k)) atTop (𝓝 0) := by
  have hy : Tendsto (fun n : ℕ => z + n) atTop atTop :=
    tendsto_atTop_add_const_left _ z tendsto_natCast_atTop_atTop
  have := tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop hk).comp hy).const_mul_atTop hc)
  simpa only [one_div, Function.comp_def] using this

private theorem pos_of_lt_of_tendsto {a : ℕ → ℝ} (ha : ∀ n, a (n + 1) < a n)
    (hlim : Tendsto a atTop (𝓝 0)) : 0 < a 0 :=
  ((antitone_nat_of_succ_le fun n => (ha n).le).le_of_tendsto hlim 1).trans_lt (ha 0)

/-- Stirling's series with the terms `B₂/(2z)` and `B₄/(12z³)`: for every `z > 0` the remainder
lies strictly between `0` and the next term `B₆/(30z⁵) = 1/(1260 z⁵)`. -/
theorem stirling_remainder_bounds_of_pos {z : ℝ} (hz : 0 < z) :
    let R := Real.log (Real.Gamma z) -
      ((z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2 + 1 / (12 * z) -
        1 / (360 * z ^ 3))
    0 < R ∧ R < 1 / (1260 * z ^ 5) := by
  intro R
  have hG := tendsto_stirlingDefect hz
  have h12 := tendsto_one_div_mul_pow (z := z) (by norm_num : (0 : ℝ) < 12) one_ne_zero
  have h360 := tendsto_one_div_mul_pow (z := z) (by norm_num : (0 : ℝ) < 360) three_ne_zero
  have h1260 := tendsto_one_div_mul_pow (z := z) (by norm_num : (0 : ℝ) < 1260)
    (by norm_num : 5 ≠ 0)
  simp only [pow_one] at h12
  have hstep : ∀ n : ℕ, z + ((n + 1 : ℕ) : ℝ) = (z + n) + 1 := fun n => by push_cast; ring
  constructor
  · have key := pos_of_lt_of_tendsto
      (a := fun n : ℕ => stirlingDefect (z + n) - (1 / (12 * (z + n)) - 1 / (360 * (z + n) ^ 3)))
      (fun n => ?_) (by simpa using hG.sub (h12.sub h360))
    · simp only [Nat.cast_zero, add_zero] at key
      unfold stirlingDefect at key
      simp only [R]
      linarith
    · have hy : 0 < z + n := by positivity
      have h1 := stirlingDefect_sub_succ hy
      have h2 := one_add_partial_le hy
      have h3 := two_term_sub_lt hy
      simp only [hstep]
      linarith
  · have key := pos_of_lt_of_tendsto
      (a := fun n : ℕ => (1 / (12 * (z + n)) - 1 / (360 * (z + n) ^ 3) +
        1 / (1260 * (z + n) ^ 5)) - stirlingDefect (z + n))
      (fun n => ?_) (by simpa using (h12.sub h360).add h1260 |>.sub hG)
    · simp only [Nat.cast_zero, add_zero] at key
      unfold stirlingDefect at key
      simp only [R]
      linarith
    · have hy : 0 < z + n := by positivity
      have h1 := stirlingDefect_sub_succ hy
      have h2 := le_partial_add_tail hy
      have h3 := partial_add_tail_lt hy
      simp only [hstep]
      linarith

/-- The Stirling remainder bounds of `stirling_remainder_bounds_of_pos` for `z > 20`. -/
theorem stirling_remainder_bounds {z : ℝ} (hz : 20 < z) :
    let R := Real.log (Real.Gamma z) -
      ((z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2 + 1 / (12 * z) -
        1 / (360 * z ^ 3))
    0 < R ∧ R < 1 / (1260 * z ^ 5) :=
  stirling_remainder_bounds_of_pos (by linarith)

end Numerics

end Formalization
