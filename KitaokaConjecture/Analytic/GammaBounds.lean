/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Elementary bounds for the gamma function

Bounds for the complex gamma function used in Sections 8 and 9 of [KKOY]:

* `norm_Gamma_le_Gamma_re`: `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0`, from Euler's integral
  (proof of [KKOY, Lemma 8.2]);
* `norm_Gamma_div_Gamma_add_le`: `‖Γ(z) / Γ(z + λ)‖ ≤ Γ(Re z) / Γ(Re z + λ)` for `Re z > 0` and
  real `λ > 0`, from the beta integral. This gives the boundedness of `Γ(s/2) / Γ(s/2 + λ)` on
  vertical lines used in the proof of [KKOY, Lemma 8.3].
-/

public section

namespace Formalization

open Complex MeasureTheory Set

/-- `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0`, from Euler's integral `Γ(z) = ∫₀^∞ e^{-x} x^{z-1} dx`
(proof of [KKOY, Lemma 8.2]). -/
theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- The beta-integrand `x ^ (u - 1) (1 - x) ^ (λ - 1)` has norm depending only on `Re u` on
`(0, 1]` when `λ` is real. -/
private theorem norm_betaIntegrand_eq (u : ℂ) (l : ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ ((l : ℂ) - 1)‖ =
      ‖(x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((l : ℂ) - 1)‖ := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  simp

/-- For real `a, b > 0` the complex beta integral is the real number
`Γ(a) Γ(b) / Γ(a + b)`, and it bounds the integral of the norm of the integrand. -/
private theorem integral_norm_betaIntegrand_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖ =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hreal : ∀ x ∈ uIcc (0 : ℝ) 1,
      (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
        ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    push_cast [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1]
    rfl
  have hnn : ∀ x ∈ uIcc (0 : ℝ) 1, 0 ≤ x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2]) _)
  have hB : Complex.betaIntegral a b =
      ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr hreal
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at hG
  have hpos : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
  rw [intervalIntegral.integral_congr (g := fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)), hG,
    mul_div_cancel_left₀ _ hpos.ne']
  intro x hx
  simp only
  rw [hreal x hx, Complex.norm_real, Real.norm_of_nonneg (hnn x hx)]

/-- `‖Γ(z) / Γ(z + λ)‖ ≤ Γ(Re z) / Γ(Re z + λ)` for `Re z > 0` and real `λ > 0`, from
`Γ(z) Γ(λ) = Γ(z + λ) B(z, λ)` and `‖B(z, λ)‖ ≤ B(Re z, λ)`. -/
theorem norm_Gamma_div_Gamma_add_le {z : ℂ} (hz : 0 < z.re) {l : ℝ} (hl : 0 < l) :
    ‖Complex.Gamma z / Complex.Gamma (z + l)‖ ≤
      Real.Gamma z.re / Real.Gamma (z.re + l) := by
  have hl' : 0 < (l : ℂ).re := by simpa using hl
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hz hl'
  have hΓl : Complex.Gamma l ≠ 0 := by
    rw [Complex.Gamma_ofReal]; exact_mod_cast (Real.Gamma_pos_of_pos hl).ne'
  have hzl : 0 < (z + l).re := by simp; linarith
  have hΓzl : Complex.Gamma (z + l) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hzl
  have hratio : Complex.Gamma z / Complex.Gamma (z + l) =
      Complex.betaIntegral z l / Complex.Gamma l := by
    field_simp
    linear_combination hG
  have hnorm : ‖Complex.betaIntegral z l‖ ≤
      Real.Gamma z.re * Real.Gamma l / Real.Gamma (z.re + l) := by
    rw [Complex.betaIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
    rw [← integral_norm_betaIntegrand_real hz hl]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    exact norm_betaIntegrand_eq z l hx
  rw [hratio, norm_div, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos hl).le]
  have hlpos := Real.Gamma_pos_of_pos hl
  have hzlpos : 0 < Real.Gamma (z.re + l) := Real.Gamma_pos_of_pos (by linarith)
  calc ‖Complex.betaIntegral z l‖ / Real.Gamma l
      ≤ Real.Gamma z.re * Real.Gamma l / Real.Gamma (z.re + l) / Real.Gamma l :=
        div_le_div_of_nonneg_right hnorm hlpos.le
    _ = Real.Gamma z.re / Real.Gamma (z.re + l) := by field_simp

/-- `‖sin z‖ ≤ exp |Im z|`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [le_abs_self])
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [neg_le_abs])
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  calc ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2
      ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

/-- If `‖w + k‖ ≥ 1` for all `k < n`, then `‖Γ(w)‖ ≤ ‖Γ(w + n)‖`, by `Γ(z + 1) = z Γ(z)`. -/
theorem norm_Gamma_le_norm_Gamma_add_nat {w : ℂ} {n : ℕ}
    (hw : ∀ k : ℕ, k < n → 1 ≤ ‖w + k‖) :
    ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih fun k hk => hw k (by omega)).trans ?_
    have hne : w + n ≠ 0 := by
      intro h; have := hw n (by omega); rw [h, norm_zero] at this; linarith
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (hw n (by omega))

/-- On a vertical strip `a ≤ Re s ≤ b`, the reciprocal gamma function grows at most
exponentially in `|Im s|` (used in the proof of [KKOY, Lemma 8.4]). The proof uses the reflection
formula `Γ(s) Γ(1 - s) = π / sin(π s)` for `|Im s| ≥ 1` and compactness for `|Im s| ≤ 1`. -/
theorem exists_norm_inv_Gamma_le (a b : ℝ) :
    ∃ C c₀ : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (c₀ * |s.im|) := by
  -- the compact part `|Im s| ≤ 1`
  have hK : IsCompact (Icc a b ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C₁, hC₁⟩ :=
    hK.exists_bound_of_continuousOn Complex.differentiable_one_div_Gamma.continuous.continuousOn
  -- a bound for `Γ` on `[1, 1 - a + n]`
  set n : ℕ := ⌈b⌉₊
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 1 - a + n)).exists_bound_of_continuousOn
    (f := Real.Gamma) (fun x hx => (Real.differentiableAt_Gamma (fun m h => by
      have : (0 : ℝ) < 1 := one_pos
      have hx1 := hx.1
      rw [h] at hx1
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)).continuousAt.continuousWithinAt)
  refine ⟨max C₁ (M / Real.pi), Real.pi, fun s ha hb => ?_⟩
  have hexp1 : 1 ≤ Real.exp (Real.pi * |s.im|) :=
    Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  rcases le_or_gt |s.im| 1 with him | him
  · have hmem : s ∈ Icc a b ×ℂ Icc (-1 : ℝ) 1 :=
      ⟨⟨ha, hb⟩, abs_le.mp him⟩
    calc ‖(Complex.Gamma s)⁻¹‖ ≤ C₁ := hC₁ s hmem
      _ ≤ max C₁ (M / Real.pi) := le_max_left _ _
      _ ≤ max C₁ (M / Real.pi) * Real.exp (Real.pi * |s.im|) :=
        le_mul_of_one_le_right ((norm_nonneg _).trans ((hC₁ s hmem).trans (le_max_left _ _)))
          hexp1
  · have him0 : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
    have hnotint : ∀ z : ℂ, z.im ≠ 0 → ∀ m : ℕ, z ≠ -m := by
      intro z hz m h; apply hz; rw [h]; simp
    have hΓs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero (hnotint s him0)
    have hΓ1s : Complex.Gamma (1 - s) ≠ 0 :=
      Complex.Gamma_ne_zero (hnotint (1 - s) (by simpa using him0))
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have hsin : Complex.sin (Real.pi * s) ≠ 0 := by
      intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓs hΓ1s hrefl
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hinv : (Complex.Gamma s)⁻¹ =
        Complex.Gamma (1 - s) * Complex.sin (Real.pi * s) / Real.pi := by
      field_simp
      rw [hrefl]
      field_simp
    -- bound `‖Γ(1 - s)‖` by shifting to `Re ≥ 1`
    have hshift : ‖Complex.Gamma (1 - s)‖ ≤ ‖Complex.Gamma (1 - s + n)‖ := by
      refine norm_Gamma_le_norm_Gamma_add_nat fun k _ => ?_
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.natCast_im, add_zero,
        zero_sub, abs_neg]
      exact him.le
    have hre : 1 ≤ (1 - s + n).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      linarith [Nat.le_ceil b]
    have hre' : (1 - s + n).re ≤ 1 - a + n := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      linarith
    have hΓ : ‖Complex.Gamma (1 - s)‖ ≤ M := by
      refine hshift.trans ((norm_Gamma_le_Gamma_re (by linarith)).trans ?_)
      exact (le_abs_self _).trans (hM _ ⟨hre, hre'⟩)
    have hsinb : ‖Complex.sin (Real.pi * s)‖ ≤ Real.exp (Real.pi * |s.im|) := by
      refine (norm_sin_le_exp_abs_im _).trans_eq ?_
      congr 1
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_pos Real.pi_pos]
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (Real.pi * s)‖ / Real.pi
        ≤ M * Real.exp (Real.pi * |s.im|) / Real.pi := by
          gcongr
          · exact (norm_nonneg _).trans hΓ
      _ = M / Real.pi * Real.exp (Real.pi * |s.im|) := by ring
      _ ≤ max C₁ (M / Real.pi) * Real.exp (Real.pi * |s.im|) := by
          gcongr; exact le_max_right _ _

end Formalization
