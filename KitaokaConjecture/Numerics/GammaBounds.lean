/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Numerics.StirlingSeries
public import Mathlib.NumberTheory.Bernoulli

/-!
# Certified bounds for `log Γ` on the positive real axis

Stirling's series [DLMF, eq. (5.11.1)] truncated after the terms with `B₂` and `B₄` gives
`log Γ(z)`, `z > 0`, up to an error in `(0, 1/(1260 z⁵))` [DLMF, §5.11(ii)]. This bound is
proved in `KitaokaConjecture.Numerics.StirlingSeries` by telescoping the functional equation
`Γ(y + 1) = y Γ(y)` against the series for `log(1 + 1/y)`. Shifting the argument by `20` with
`Γ(x + 1) = x Γ(x)` makes this error negligible for `x > 0`. This is the enclosure of
`log Γ` used for the table in the proof of [KKOY, Proposition 8.5] (Remark 9.4).
-/

public section

namespace Formalization

namespace Numerics

open Finset Real

theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]

theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  rw [bernoulli'_def]
  norm_num [sum_range_succ, bernoulli'_four, bernoulli'_three, bernoulli'_two, bernoulli'_one,
    bernoulli'_zero, h5, Nat.choose]

theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six]

/-- Stirling's formula with the terms `B₂/(2z)` and `B₄/(12z³)` and the signed remainder
bound: `log Γ(z)` lies between the truncated series and the series plus `1/(1260 z⁵)`. -/
theorem log_Gamma_mem_stirling {z : ℝ} (hz : 0 < z) :
    (z - 1 / 2) * log z - z + log (2 * π) / 2 + 1 / (12 * z) - 1 / (360 * z ^ 3) ≤
        log (Gamma z) ∧
      log (Gamma z) ≤
        (z - 1 / 2) * log z - z + log (2 * π) / 2 + 1 / (12 * z) - 1 / (360 * z ^ 3) +
          1 / (1260 * z ^ 5) := by
  obtain ⟨h1, h2⟩ := stirling_remainder_bounds_of_pos hz
  constructor <;> linarith

/-- `Γ(x + n) = Γ(x) ∏_{j < n} (x + j)` for `x > 0`. -/
theorem Gamma_add_nat_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Gamma (x + n) = Gamma x * ∏ j ∈ range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih]
    ring

/-- The enclosure of `log Γ(x)`, `x > 0`, obtained from Stirling's series at `z = x + 20`:
`log Γ(x) = log Γ(z) - log ∏_{j < 20} (x + j)`. -/
theorem log_Gamma_mem_shift {x z : ℝ} (hx : 0 < x) (hz : z = x + 20) :
    (z - 1 / 2) * log z - z + log (2 * π) / 2 + 1 / (12 * z) - 1 / (360 * z ^ 3) -
          log (∏ j ∈ range 20, (x + j)) ≤ log (Gamma x) ∧
      log (Gamma x) ≤
        (z - 1 / 2) * log z - z + log (2 * π) / 2 + 1 / (12 * z) - 1 / (360 * z ^ 3) +
          1 / (1260 * z ^ 5) - log (∏ j ∈ range 20, (x + j)) := by
  have hzpos : 0 < z := by linarith
  have hprod : 0 < ∏ j ∈ range 20, (x + j) := prod_pos fun j _ => by positivity
  have hG : log (Gamma z) = log (Gamma x) + log (∏ j ∈ range 20, (x + j)) := by
    rw [hz, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Gamma_add_nat_eq hx,
      log_mul (Gamma_pos_of_pos hx).ne' hprod.ne']
  obtain ⟨h1, h2⟩ := log_Gamma_mem_stirling hzpos
  constructor <;> linarith

/-- Strict Stirling remainder bound for the shifted argument of [KKOY, Remark 9.4, p. 22]. -/
theorem stirling_remainder_strict {z : ℝ} (hz : 20 < z) :
    let R := log (Gamma z) -
      ((z - 1 / 2) * log z - z + log (2 * π) / 2 + 1 / (12 * z) - 1 / (360 * z ^ 3))
    0 < R ∧ R < 1 / (1260 * z ^ 5) :=
  stirling_remainder_bounds hz

/-- The exact remainder inequality in [KKOY, Remark 9.4, p. 22], at `z = x + 20`, `x > 0`. -/
theorem stirling_remainder_strict_shift {x z : ℝ} (hx : 0 < x) (hz : z = x + 20) :
    let R := log (Gamma z) -
      ((z - 1 / 2) * log z - z + log (2 * π) / 2 + 1 / (12 * z) - 1 / (360 * z ^ 3))
    0 < R ∧ R < 1 / (1260 * z ^ 5) :=
  stirling_remainder_strict (by linarith)

end Numerics

end Formalization
