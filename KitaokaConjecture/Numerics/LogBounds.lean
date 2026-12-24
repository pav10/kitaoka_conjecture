/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified bounds for the logarithm

Two-sided bounds for `log x` from the series
`log ((1 + z) / (1 - z)) = 2 ∑_{k ≥ 0} z^(2k+1) / (2k+1)`, `z = (x - 1)/(x + 1)`, truncated
after `n` terms with a geometric bound for the tail. Combined with a power of `2` these give
bounds of the form `k log 2 + lo ≤ log x ≤ k log 2 + hi`, in which `log 2` is kept as a
symbol so that its contributions can cancel in linear combinations. These are the logarithm
bounds used for the numerical claims of Sections 8 and 9 of [KKOY] (Remark 9.4).
-/

public section

namespace Formalization

namespace Numerics

open Finset Real

/-- The `n`-th partial sum of the series `2 ∑ z^(2k+1)/(2k+1)` for `log ((1+z)/(1-z))`. -/
noncomputable def atanhSum (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)

/-- The geometric bound `2 z^(2n+1) / ((2n+1)(1 - z²))` for the tail of the series after `n`
terms. -/
noncomputable def atanhTail (n : ℕ) (z : ℝ) : ℝ :=
  2 * z ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2))

theorem atanhSum_eq (n : ℕ) (z : ℝ) :
    atanhSum n z = ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1) := (rfl)

theorem atanhTail_eq (n : ℕ) (z : ℝ) :
    atanhTail n z = 2 * z ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2)) := (rfl)

theorem atanhSum_succ (n : ℕ) (z : ℝ) :
    atanhSum (n + 1) z = atanhSum n z + 2 * (1 / (2 * (n : ℝ) + 1)) * z ^ (2 * n + 1) := by
  simp [atanhSum, sum_range_succ]

theorem atanhSum_zero (z : ℝ) : atanhSum 0 z = 0 := by
  simp [atanhSum]

theorem atanhSum_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (n : ℕ) :
    atanhSum n z ≤ log (1 + z) - log (1 - z) := by
  have hz : |z| < 1 := by rwa [abs_of_nonneg h0]
  refine sum_le_hasSum (range n) (fun k _ => ?_) (hasSum_log_sub_log_of_abs_lt_one hz)
  positivity

theorem le_atanhSum_add_atanhTail {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (n : ℕ) :
    log (1 + z) - log (1 - z) ≤ atanhSum n z + atanhTail n z := by
  have hz : |z| < 1 := by rwa [abs_of_nonneg h0]
  have hS := hasSum_log_sub_log_of_abs_lt_one hz
  have htail := (hasSum_nat_add_iff' n).mpr hS
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hgeom : HasSum (fun k : ℕ => 2 * (1 / (2 * (n : ℝ) + 1)) * z ^ (2 * n + 1) * (z ^ 2) ^ k)
      (2 * (1 / (2 * (n : ℝ) + 1)) * z ^ (2 * n + 1) * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hz2).mul_left _
  have hle := hasSum_le (fun k => ?_) htail hgeom
  · have : atanhTail n z = 2 * (1 / (2 * (n : ℝ) + 1)) * z ^ (2 * n + 1) * (1 - z ^ 2)⁻¹ := by
      rw [atanhTail]
      field_simp
    rw [this]
    unfold atanhSum
    linarith
  · have hk : 2 * ((k + n : ℕ) : ℝ) + 1 ≥ 2 * (n : ℝ) + 1 := by
      push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have hpow : z ^ (2 * (k + n) + 1) = z ^ (2 * n + 1) * (z ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]
    have hzp : 0 ≤ z ^ (2 * n + 1) * (z ^ 2) ^ k := by positivity
    have : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk
    nlinarith

theorem log_eq_log_one_add_sub_log_one_sub {x : ℝ} (hx : 0 < x) :
    log x = log (1 + (x - 1) / (x + 1)) - log (1 - (x - 1) / (x + 1)) := by
  have h1 : x + 1 ≠ 0 := by positivity
  have ha : 1 + (x - 1) / (x + 1) = 2 * x / (x + 1) := by field_simp; ring
  have hb : 1 - (x - 1) / (x + 1) = 2 / (x + 1) := by field_simp; ring
  rw [ha, hb, ← log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The series lower bound for `log a`, `a ≥ 1`. -/
theorem atanhSum_le_log {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    atanhSum n ((a - 1) / (a + 1)) ≤ log a := by
  rw [log_eq_log_one_add_sub_log_one_sub (by linarith)]
  exact atanhSum_le (div_nonneg (by linarith) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith)) n

/-- The series upper bound for `log a`, `a ≥ 1`. -/
theorem log_le_atanhSum_add {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    log a ≤ atanhSum n ((a - 1) / (a + 1)) + atanhTail n ((a - 1) / (a + 1)) := by
  rw [log_eq_log_one_add_sub_log_one_sub (by linarith)]
  exact le_atanhSum_add_atanhTail (div_nonneg (by linarith) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith)) n

/-- Lower bound `k log 2 + lo ≤ log x` from a rational point `a ≥ 1` with `2^k a ≤ x`. -/
theorem log_ge_of_two_pow_mul_le {x a lo : ℝ} (k n : ℕ) (ha : 1 ≤ a) (hax : 2 ^ k * a ≤ x)
    (h : lo ≤ atanhSum n ((a - 1) / (a + 1))) : k * log 2 + lo ≤ log x := by
  have hpos : 0 < 2 ^ k * a := by positivity
  calc k * log 2 + lo ≤ log (2 ^ k * a) := by
        rw [log_mul (by positivity) (by linarith), log_pow]
        linarith [atanhSum_le_log ha n]
    _ ≤ log x := log_le_log hpos hax

/-- Upper bound `log x ≤ k log 2 + hi` from a rational point `a ≥ 1` with `x ≤ 2^k a`. -/
theorem log_le_of_le_two_pow_mul {x a hi : ℝ} (k n : ℕ) (ha : 1 ≤ a) (hx : 0 < x)
    (hxa : x ≤ 2 ^ k * a)
    (h : atanhSum n ((a - 1) / (a + 1)) + atanhTail n ((a - 1) / (a + 1)) ≤ hi) :
    log x ≤ k * log 2 + hi := by
  calc log x ≤ log (2 ^ k * a) := log_le_log hx hxa
    _ = k * log 2 + log a := by rw [log_mul (by positivity) (by linarith), log_pow]
    _ ≤ k * log 2 + hi := by linarith [log_le_atanhSum_add ha n]

/-- The logarithm truncation in [KKOY, Remark 9.4, p. 22], through `j = 15` inclusive. -/
theorem log_tail_after_fifteen {x : ℝ} (hx : 1 ≤ x) (_hx' : x ≤ 2) :
    let w := (x - 1) / (x + 1)
    let tail := log x - ∑ j ∈ range 16, 2 * w ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
    0 ≤ tail ∧ tail ≤ 2 * w ^ 33 / (33 * (1 - w ^ 2)) := by
  dsimp only
  have hsum (w : ℝ) : atanhSum 16 w =
      ∑ j ∈ range 16, 2 * w ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    unfold atanhSum
    apply sum_congr rfl
    intro j _
    ring
  have hlo := atanhSum_le_log hx 16
  have hhi := log_le_atanhSum_add hx 16
  rw [hsum] at hlo hhi
  norm_num [atanhTail] at hhi
  constructor <;> linarith only [hlo, hhi]

/-- The exact rational π interval in [KKOY, Remark 9.4, p. 22], from the stronger
Mathlib bounds rather than a separate calculation using Machin's formula. -/
theorem pi_mem_five_decimal_interval : (3.14159 : ℝ) < π ∧ π < 3.14160 :=
  ⟨lt_trans (by norm_num) Real.pi_gt_d6, lt_trans Real.pi_lt_d6 (by norm_num)⟩

end Numerics

end Formalization
