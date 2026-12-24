/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.PoissonSummation
public import KitaokaConjecture.Analytic.Hyperplane
public import KitaokaConjecture.Analytic.Torus
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import all KitaokaConjecture.Analytic.Torus

/-!
# The smoothed exponential of Section 9

Before Lemma 9.3, [KKOY] replaces `f₀(x) = e^{-x}` (`x > 0`) by the continuous function
`f(x) = e^{-x} - e^{-ax}` for `x > 0` and `f(x) = 0` for `x ≤ 0`, whose Fourier transform
`f̂(ξ) = (a - 1)/((1 + 2πiξ)(a + 2πiξ))` decays like `|ξ|^{-2}`, and puts
`g(x) = ((1 + x²)(1 + x²/a²))^{-1/2}`, so that `|f̂(ξ)| = f̂(0) g(2πξ)`. The manuscript takes
`a = 180`; we work with any `a > 1`. In the proof of Lemma 9.3 it bounds the norms of
`k(z) = e^{sz} g(e^z)`, `s = 1 + β`, and an integral over the hyperplane `z₁ + ⋯ + z_d = 0`.
-/

public section

namespace Formalization

open MeasureTheory Set
open scoped FourierTransform

/-- The unsmoothed exponential `f₀(x) = e^{-x}` for `x > 0`, and `0` for `x ≤ 0`
[KKOY, §9, p. 20]. -/
noncomputable def positiveExp (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x) else 0

open Complex in
/-- The Fourier transform `f̂₀(ξ) = 1 / (1 + 2πiξ)` of the positive exponential
[KKOY, §9, p. 20]. -/
theorem fourier_positiveExp (ξ : ℝ) :
    𝓕 (fun x => (positiveExp x : ℂ)) ξ = 1 / (1 + 2 * Real.pi * I * ξ) := by
  have h : ((-1 - 2 * Real.pi * I * ξ : ℂ)).re < 0 := by simp
  rw [Real.fourier_real_eq]
  have hfun : (fun v : ℝ => Real.fourierChar (-(v * ξ)) • (positiveExp v : ℂ)) =
      Set.indicator (Ioi 0) (fun v : ℝ => cexp ((-1 - 2 * Real.pi * I * ξ) * v)) := by
    ext v
    by_cases hv : 0 < v
    · rw [Set.indicator_of_mem (show v ∈ Ioi 0 from hv), positiveExp, ite_eq_left hv,
        Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem (show v ∉ Ioi 0 from hv), positiveExp, ite_eq_right hv]
      simp
  rw [hfun, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi h]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show (-1 - 2 * Real.pi * I * ξ : ℂ) = -(1 + 2 * Real.pi * I * ξ) by ring, div_neg, neg_div,
    neg_neg]

/-- The smoothed exponential `f(x) = e^{-x} - e^{-ax}` for `x > 0`, `f(x) = 0` for `x ≤ 0`
[KKOY, §9, before Lemma 9.3]. -/
noncomputable def smoothedExp (a x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x) - Real.exp (-(a * x)) else 0

/-- The profile `g(x) = 1/√((1 + x²)(1 + x²/a²))` of the Fourier transform of `smoothedExp a`
[KKOY, §9, before Lemma 9.3]. -/
noncomputable def smoothedExpProfile (a x : ℝ) : ℝ :=
  1 / Real.sqrt ((1 + x ^ 2) * (1 + x ^ 2 / a ^ 2))

/-- The weight `k(z) = e^{sz} g(e^z)`, `s = 1 + β`, of the proof of [KKOY, Lemma 9.3]. -/
noncomputable def profileWeight (a β z : ℝ) : ℝ :=
  Real.exp ((1 + β) * z) * smoothedExpProfile a (Real.exp z)

section SmoothedExp

variable {a : ℝ}

theorem smoothedExp_of_pos {x : ℝ} (hx : 0 < x) :
    smoothedExp a x = Real.exp (-x) - Real.exp (-(a * x)) := by
  simp [smoothedExp, hx]

theorem smoothedExp_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothedExp a x = 0 := by
  simp [smoothedExp, not_lt.2 hx]

theorem smoothedExp_eq_max (x : ℝ) :
    smoothedExp a x = Real.exp (-max x 0) - Real.exp (-(a * max x 0)) := by
  by_cases hx : 0 < x
  · rw [smoothedExp_of_pos hx, max_eq_left hx.le]
  · rw [smoothedExp_of_nonpos (not_lt.1 hx), max_eq_right (not_lt.1 hx)]
    simp

theorem continuous_smoothedExp : Continuous (smoothedExp a) := by
  simp_rw [funext smoothedExp_eq_max]
  fun_prop

theorem smoothedExp_nonneg (ha : 1 ≤ a) (x : ℝ) : 0 ≤ smoothedExp a x := by
  by_cases hx : 0 < x
  · rw [smoothedExp_of_pos hx, sub_nonneg, Real.exp_le_exp]
    nlinarith
  · rw [smoothedExp_of_nonpos (not_lt.1 hx)]

theorem smoothedExp_le_exp_neg {x : ℝ} (hx : 0 < x) : smoothedExp a x ≤ Real.exp (-x) := by
  rw [smoothedExp_of_pos hx]
  linarith [Real.exp_pos (-(a * x))]

open Complex in
/-- The Fourier transform `f̂(ξ) = (a - 1)/((1 + 2πiξ)(a + 2πiξ))` of the smoothed exponential
[KKOY, §9, before Lemma 9.3]. -/
theorem fourier_smoothedExp (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => (smoothedExp a x : ℂ)) ξ =
      (a - 1) / ((1 + 2 * Real.pi * I * ξ) * (a + 2 * Real.pi * I * ξ)) := by
  have h1 : ((-1 - 2 * Real.pi * I * ξ : ℂ)).re < 0 := by simp
  have h2 : ((-a - 2 * Real.pi * I * ξ : ℂ)).re < 0 := by simpa using ha
  have hne1 : (1 + 2 * Real.pi * I * ξ : ℂ) ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  have hne2 : ((a : ℂ) + 2 * Real.pi * I * ξ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [Real.fourier_real_eq]
  have hfun : (fun v : ℝ => Real.fourierChar (-(v * ξ)) • (smoothedExp a v : ℂ)) =
      Set.indicator (Ioi 0) (fun v : ℝ => cexp ((-1 - 2 * Real.pi * I * ξ) * v) -
        cexp ((-a - 2 * Real.pi * I * ξ) * v)) := by
    ext v
    by_cases hv : 0 < v
    · rw [Set.indicator_of_mem (show v ∈ Ioi 0 from hv), smoothedExp_of_pos hv, Circle.smul_def,
        Real.fourierChar_apply, smul_eq_mul, ofReal_sub, ofReal_exp, ofReal_exp, mul_sub,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> push_cast <;> ring
    · rw [Set.indicator_of_notMem (show v ∉ Ioi 0 from hv), smoothedExp_of_nonpos (not_lt.1 hv)]
      simp
  rw [hfun, integral_indicator measurableSet_Ioi,
    integral_sub (integrableOn_exp_mul_complex_Ioi h1 0) (integrableOn_exp_mul_complex_Ioi h2 0),
    integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have hne1' : (-1 - 2 * Real.pi * I * ξ : ℂ) ≠ 0 := fun h => hne1 (by linear_combination -h)
  have hne2' : (-a - 2 * Real.pi * I * ξ : ℂ) ≠ 0 := fun h => hne2 (by linear_combination -h)
  field_simp
  ring

/-- `f̂(0) = 1 - 1/a`. -/
theorem fourier_smoothedExp_zero (ha : 0 < a) :
    𝓕 (fun x => (smoothedExp a x : ℂ)) 0 = ((1 - 1 / a : ℝ) : ℂ) := by
  rw [fourier_smoothedExp ha]
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  push_cast
  field_simp

theorem smoothedExpProfile_pos (a x : ℝ) : 0 < smoothedExpProfile a x := by
  unfold smoothedExpProfile
  positivity

theorem smoothedExpProfile_le_one (a x : ℝ) : smoothedExpProfile a x ≤ 1 := by
  unfold smoothedExpProfile
  rw [div_le_one (by positivity), Real.one_le_sqrt]
  nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 / a ^ 2), div_nonneg (sq_nonneg x) (sq_nonneg a)]

theorem smoothedExpProfile_le_inv_sqrt (a x : ℝ) :
    smoothedExpProfile a x ≤ (Real.sqrt (1 + x ^ 2))⁻¹ := by
  unfold smoothedExpProfile
  rw [one_div]
  gcongr
  nlinarith [sq_nonneg x, div_nonneg (sq_nonneg x) (sq_nonneg a)]

theorem smoothedExpProfile_le_inv {x : ℝ} (hx : 0 < x) : smoothedExpProfile a x ≤ 1 / x := by
  unfold smoothedExpProfile
  gcongr
  rw [Real.le_sqrt hx.le (by positivity)]
  nlinarith [sq_nonneg x, div_nonneg (sq_nonneg x) (sq_nonneg a)]

theorem smoothedExpProfile_le_div_sq (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    smoothedExpProfile a x ≤ a / x ^ 2 := by
  unfold smoothedExpProfile
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← div_le_iff₀' ha, Real.le_sqrt (by positivity) (by positivity)]
  have h : x ^ 2 / a ^ 2 ≤ 1 + x ^ 2 / a ^ 2 := by linarith
  calc (x ^ 2 / a) ^ 2 = x ^ 2 * (x ^ 2 / a ^ 2) := by field_simp
    _ ≤ (1 + x ^ 2) * (1 + x ^ 2 / a ^ 2) := by gcongr; nlinarith

theorem smoothedExpProfile_le_div_one_add_sq (ha : 1 ≤ a) (x : ℝ) :
    smoothedExpProfile a x ≤ a / (1 + x ^ 2) := by
  have ha0 : 0 < a := by linarith
  unfold smoothedExpProfile
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← div_le_iff₀' ha0, Real.le_sqrt (by positivity) (by positivity)]
  have : (1 + x ^ 2) / a ^ 2 ≤ 1 + x ^ 2 / a ^ 2 := by
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith
  calc ((1 + x ^ 2) / a) ^ 2 = (1 + x ^ 2) * ((1 + x ^ 2) / a ^ 2) := by field_simp
    _ ≤ (1 + x ^ 2) * (1 + x ^ 2 / a ^ 2) := by gcongr

/-- `g(a/x) = (x²/a) g(x)` for `x > 0`. -/
theorem smoothedExpProfile_div (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    smoothedExpProfile a (a / x) = x ^ 2 / a * smoothedExpProfile a x := by
  unfold smoothedExpProfile
  have h : (1 + (a / x) ^ 2) * (1 + (a / x) ^ 2 / a ^ 2) =
      (a / x ^ 2) ^ 2 * ((1 + x ^ 2) * (1 + x ^ 2 / a ^ 2)) := by
    field_simp
    ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

open Complex in
/-- `|f̂(ξ)| = f̂(0) g(2πξ)` with `f̂(0) = 1 - 1/a` [KKOY, §9, before Lemma 9.3]. -/
theorem norm_fourier_smoothedExp (ha : 1 < a) (ξ : ℝ) :
    ‖𝓕 (fun x => (smoothedExp a x : ℂ)) ξ‖ =
      (1 - 1 / a) * smoothedExpProfile a (2 * Real.pi * ξ) := by
  have ha0 : 0 < a := by linarith
  rw [fourier_smoothedExp ha0, norm_div, norm_mul]
  have e1 : (1 + 2 * Real.pi * I * ξ : ℂ) = ((1 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I := by
    push_cast; ring
  have e2 : ((a : ℂ) + 2 * Real.pi * I * ξ) = (a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I := by
    push_cast; ring
  have e3 : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, Complex.norm_add_mul_I, Complex.norm_add_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  unfold smoothedExpProfile
  set X := 2 * Real.pi * ξ
  have hs : Real.sqrt ((1 + X ^ 2) * (1 + X ^ 2 / a ^ 2)) =
      Real.sqrt (1 ^ 2 + X ^ 2) * Real.sqrt (a ^ 2 + X ^ 2) / a := by
    rw [← Real.sqrt_mul (by positivity), eq_div_iff ha0.ne']
    rw [← Real.sqrt_sq ha0.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le]
    congr 1
    field_simp
  rw [hs]
  field_simp

end SmoothedExp

section Weight

variable {a β : ℝ}

theorem continuous_smoothedExpProfile (a : ℝ) : Continuous (smoothedExpProfile a) := by
  unfold smoothedExpProfile
  exact continuous_const.div (by fun_prop) fun x => (Real.sqrt_pos.2 (by positivity)).ne'

theorem continuous_profileWeight : Continuous (profileWeight a β) := by
  unfold profileWeight
  exact (by fun_prop : Continuous fun z => Real.exp ((1 + β) * z)).mul
    ((continuous_smoothedExpProfile a).comp Real.continuous_exp)

theorem profileWeight_pos (z : ℝ) : 0 < profileWeight a β z :=
  mul_pos (Real.exp_pos _) (smoothedExpProfile_pos _ _)

theorem exp_sq_eq_exp_two_mul (z : ℝ) : Real.exp z ^ 2 = Real.exp (2 * z) := by
  rw [← Real.exp_nat_mul]; norm_num

theorem profileWeight_le_exp (z : ℝ) : profileWeight a β z ≤ Real.exp ((1 + β) * z) := by
  unfold profileWeight
  exact mul_le_of_le_one_right (Real.exp_pos _).le (smoothedExpProfile_le_one _ _)

theorem profileWeight_le_exp_mul (ha : 0 < a) (z : ℝ) :
    profileWeight a β z ≤ a * Real.exp ((β - 1) * z) := by
  unfold profileWeight
  calc Real.exp ((1 + β) * z) * smoothedExpProfile a (Real.exp z)
      ≤ Real.exp ((1 + β) * z) * (a / Real.exp z ^ 2) := by
        gcongr; exact smoothedExpProfile_le_div_sq ha (Real.exp_pos z)
    _ = a * Real.exp ((β - 1) * z) := by
        rw [exp_sq_eq_exp_two_mul, mul_div_assoc', mul_comm, mul_div_assoc, ← Real.exp_sub]; ring_nf

/-- `‖k‖_∞ ≤ a^β` [KKOY, proof of Lemma 9.3]: `k(z) = x^{1+β} g(x)` with `x = e^z`, and
`g(x) ≤ min(1/x, a/x²)`. -/
theorem profileWeight_le (ha : 1 < a) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (z : ℝ) :
    profileWeight a β z ≤ a ^ β := by
  have ha0 : 0 < a := by linarith
  rw [Real.rpow_def_of_pos ha0]
  by_cases hz : z ≤ Real.log a
  · calc profileWeight a β z ≤ Real.exp ((1 + β) * z) * (1 / Real.exp z) := by
          unfold profileWeight
          gcongr; exact smoothedExpProfile_le_inv (Real.exp_pos z)
      _ = Real.exp (β * z) := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Real.log a * β) := Real.exp_le_exp.2 (by nlinarith)
  · calc profileWeight a β z ≤ a * Real.exp ((β - 1) * z) := profileWeight_le_exp_mul ha0 z
      _ ≤ a * Real.exp ((β - 1) * Real.log a) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) ha0.le
      _ = Real.exp (Real.log a * β) := by
          rw [show (β - 1) * Real.log a = Real.log a * β - Real.log a by ring, Real.exp_sub,
            Real.exp_log ha0]
          field_simp

theorem integrable_profileWeight (ha : 1 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Integrable (profileWeight a β) := by
  have ha0 : 0 < a := by linarith
  have hmeas : AEStronglyMeasurable (profileWeight a β) volume :=
    continuous_profileWeight.aestronglyMeasurable
  have h1 : IntegrableOn (profileWeight a β) (Iic 0) := by
    refine Integrable.mono' (integrableOn_exp_mul_Iic (by linarith : 0 < 1 + β) 0)
      hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Iic fun z _ => ?_
    rw [Real.norm_of_nonneg (profileWeight_pos z).le]
    exact profileWeight_le_exp z
  have h2 : IntegrableOn (profileWeight a β) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 1 - β)).const_mul a)
      hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun z _ => ?_
    rw [Real.norm_of_nonneg (profileWeight_pos z).le]
    calc profileWeight a β z ≤ a * Real.exp ((β - 1) * z) := profileWeight_le_exp_mul ha0 z
      _ = a * Real.exp (-(1 - β) * z) := by ring_nf
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- `‖k‖₁ = ∫_0^∞ x^β g(x) dx` [KKOY, proof of Lemma 9.3], by the substitution `x = e^z`. -/
theorem integral_profileWeight_eq :
    ∫ z, profileWeight a β z = ∫ x in Ioi 0, x ^ β * smoothedExpProfile a x := by
  rw [← integral_comp_exp]
  congr 1
  ext z
  rw [profileWeight, smul_eq_mul, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- `k(log a - z) = a^β e^{(1-β)z} g(e^z)`: the substitution `x ↦ a/x` of [KKOY, proof of
Lemma 9.3], via `g(a/x) = (x²/a) g(x)`. -/
theorem profileWeight_log_sub (ha : 0 < a) (z : ℝ) :
    profileWeight a β (Real.log a - z) =
      a ^ β * (Real.exp ((1 - β) * z) * smoothedExpProfile a (Real.exp z)) := by
  have hx : Real.exp (Real.log a - z) = a / Real.exp z := by rw [Real.exp_sub, Real.exp_log ha]
  rw [profileWeight, hx, smoothedExpProfile_div ha (Real.exp_pos z), Real.rpow_def_of_pos ha,
    exp_sq_eq_exp_two_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  calc Real.exp ((1 + β) * (Real.log a - z)) * (Real.exp (2 * z) / a)
      = Real.exp ((1 + β) * (Real.log a - z)) * Real.exp (2 * z) / Real.exp (Real.log a) := by
        rw [Real.exp_log ha, mul_div_assoc]
    _ = Real.exp ((1 + β) * (Real.log a - z) + 2 * z - Real.log a) := by
        rw [Real.exp_sub, Real.exp_add]
    _ = Real.exp (Real.log a * β) * Real.exp ((1 - β) * z) := by
        rw [← Real.exp_add]; ring_nf

theorem exp_log_div_two (ha : 0 < a) : Real.exp (Real.log a / 2) = Real.sqrt a := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
  ring_nf

theorem continuous_inv_sqrt_mul_exp :
    Continuous fun z => (Real.sqrt (1 + Real.exp z ^ 2))⁻¹ * Real.exp z :=
  (Continuous.inv₀ (by fun_prop) fun z => (Real.sqrt_pos.2 (by positivity)).ne').mul
    Real.continuous_exp

theorem integrableOn_Iic_inv_sqrt_mul_exp (m : ℝ) :
    IntegrableOn (fun z => (Real.sqrt (1 + Real.exp z ^ 2))⁻¹ * Real.exp z) (Iic m) := by
  refine Integrable.mono' (integrableOn_exp_mul_Iic one_pos m)
    continuous_inv_sqrt_mul_exp.aestronglyMeasurable.restrict ?_
  refine ae_restrict_of_forall_mem measurableSet_Iic fun z _ => ?_
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  refine mul_le_of_le_one_left (Real.exp_pos z).le (inv_le_one_of_one_le₀ ?_)
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg (Real.exp z)]

/-- `∫_{-∞}^m e^z (1 + e^{2z})^{-1/2} dz = arsinh(e^m)`. -/
theorem integral_Iic_exp_mul_inv_sqrt (m : ℝ) :
    ∫ z in Iic m, (Real.sqrt (1 + Real.exp z ^ 2))⁻¹ * Real.exp z = Real.arsinh (Real.exp m) := by
  have hint := integrableOn_Iic_inv_sqrt_mul_exp m
  have h := integral_Iic_of_hasDerivAt_of_tendsto (f := fun z => Real.arsinh (Real.exp z))
    (m := 0) (Real.continuous_arsinh.comp Real.continuous_exp).continuousWithinAt
    (fun z _ => (Real.hasDerivAt_arsinh (Real.exp z)).comp z (Real.hasDerivAt_exp z)) hint
    (by simpa [Function.comp_def] using
      (Real.continuous_arsinh.tendsto 0).comp Real.tendsto_exp_atBot)
  rw [h, sub_zero]

/-- `‖k‖₁ ≤ (1 + a^β) arsinh √a + a^β β/(1 - β)` [KKOY, proof of Lemma 9.3]. We split `ℝ` at
`m = log √a` and move the part beyond `m` to `(-∞, m]` by `z ↦ log a - z`, which corresponds to
the manuscript's `x ↦ a/x` on `(√a, ∞)` in the coordinate `x = e^z`. -/
theorem integral_profileWeight_le (ha : 1 < a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ z, profileWeight a β z ≤
      (1 + a ^ β) * Real.arsinh (Real.sqrt a) + a ^ β * (β / (1 - β)) := by
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos ha
  set m := Real.log a / 2 with hm
  set A := a ^ β with hA
  have hA' : A = Real.exp (Real.log a * β) := Real.rpow_def_of_pos ha0 β
  have hk := integrable_profileWeight ha hβ0.le hβ1
  have hkr : Integrable (fun z => profileWeight a β (Real.log a - z)) :=
    hk.comp_sub_left (Real.log a)
  -- the two halves
  have hrefl : ∫ z in Ioi m, profileWeight a β z =
      ∫ z in Iic m, profileWeight a β (Real.log a - z) := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Iio,
      ← integral_sub_left_eq_self ((Ioi m).indicator (profileWeight a β)) volume (Real.log a)]
    congr 1
    ext z
    by_cases hz : z < m
    · rw [Set.indicator_of_mem (show Real.log a - z ∈ Ioi m by simp only [mem_Ioi]; linarith),
        Set.indicator_of_mem (show z ∈ Iio m from hz)]
    · rw [Set.indicator_of_notMem (show Real.log a - z ∉ Ioi m by simp only [mem_Ioi]; linarith),
        Set.indicator_of_notMem (show z ∉ Iio m from hz)]
  have hsplit : ∫ z, profileWeight a β z =
      ∫ z in Iic m, (profileWeight a β z + profileWeight a β (Real.log a - z)) := by
    rw [← integral_add_compl measurableSet_Iic hk, compl_Iic, hrefl,
      integral_add hk.integrableOn hkr.integrableOn]
  -- the majorant
  set B : ℝ → ℝ := fun z => (1 + A) * ((Real.sqrt (1 + Real.exp z ^ 2))⁻¹ * Real.exp z) +
    A * (Iic 0).indicator (fun z => Real.exp ((1 - β) * z) - Real.exp (1 * z)) z with hB
  have hpt : ∀ z ∈ Iic m, profileWeight a β z + profileWeight a β (Real.log a - z) ≤ B z := by
    intro z hzm
    simp only [mem_Iic] at hzm
    set x := Real.exp z
    set u := Real.exp (β * z)
    set G := smoothedExpProfile a x
    have hx : 0 < x := Real.exp_pos z
    have hu : 0 < u := Real.exp_pos _
    have hG1 : G ≤ 1 := smoothedExpProfile_le_one _ _
    have hGS : G ≤ (Real.sqrt (1 + x ^ 2))⁻¹ := smoothedExpProfile_le_inv_sqrt _ _
    have hG0 : 0 < G := smoothedExpProfile_pos _ _
    have hApos : 0 < A := by rw [hA']; exact Real.exp_pos _
    have hk1 : profileWeight a β z = x * u * G := by
      rw [profileWeight, show (1 + β) * z = z + β * z by ring, Real.exp_add]
    have hk2 : profileWeight a β (Real.log a - z) = A * (x * u⁻¹ * G) := by
      rw [profileWeight_log_sub ha0, show (1 - β) * z = z - β * z by ring, Real.exp_sub,
        div_eq_mul_inv]
    have hsum : x * u * G + A * (x * u⁻¹ * G) = x * G * (u + A * u⁻¹) := by ring
    rw [hk1, hk2, hsum, hB]
    simp only
    by_cases hz0 : 0 ≤ z
    · have hu1 : 1 ≤ u := Real.one_le_exp (by positivity)
      have huA : u ≤ A := by
        rw [hA']; exact Real.exp_le_exp.2 (by nlinarith)
      have h1 : u + A * u⁻¹ ≤ 1 + A := by
        rw [← sub_nonneg]
        have : 1 + A - (u + A * u⁻¹) = (u - 1) * (A - u) / u := by field_simp; ring
        rw [this]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hu.le
      have hind : 0 ≤ (Iic 0).indicator (fun z => Real.exp ((1 - β) * z) - Real.exp (1 * z)) z := by
        rcases eq_or_lt_of_le hz0 with h | h
        · subst h; simp
        · rw [Set.indicator_of_notMem (by simpa using h)]
      calc x * G * (u + A * u⁻¹) ≤ x * G * (1 + A) := by gcongr
        _ ≤ x * (Real.sqrt (1 + x ^ 2))⁻¹ * (1 + A) := by gcongr
        _ ≤ _ := by nlinarith
    · replace hz0 : z < 0 := lt_of_not_ge hz0
      have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hinv : 1 ≤ u⁻¹ := one_le_inv_iff₀.2 ⟨hu, hu1⟩
      rw [Set.indicator_of_mem (show z ∈ Iic 0 from hz0.le)]
      have hval : Real.exp ((1 - β) * z) - Real.exp (1 * z) = x * (u⁻¹ - 1) := by
        rw [one_mul, show (1 - β) * z = z - β * z by ring, Real.exp_sub]; ring
      rw [hval]
      have h1 : u + A * u⁻¹ ≤ (1 + A) + A * (u⁻¹ - 1) := by nlinarith
      calc x * G * (u + A * u⁻¹) ≤ x * G * ((1 + A) + A * (u⁻¹ - 1)) := by gcongr
        _ = (1 + A) * (G * x) + A * (G * (x * (u⁻¹ - 1))) := by ring
        _ ≤ (1 + A) * ((Real.sqrt (1 + x ^ 2))⁻¹ * x) + A * (1 * (x * (u⁻¹ - 1))) := by
          gcongr
        _ = _ := by ring
  -- integrability of the majorant
  have hint1 := integrableOn_Iic_inv_sqrt_mul_exp m
  have hint2 : IntegrableOn (fun z => Real.exp ((1 - β) * z) - Real.exp (1 * z)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (by linarith) 0).sub (integrableOn_exp_mul_Iic one_pos 0)
  have hint2' : IntegrableOn
      ((Iic 0).indicator fun z => Real.exp ((1 - β) * z) - Real.exp (1 * z)) (Iic m) :=
    ((integrable_indicator_iff measurableSet_Iic).2 hint2).integrableOn
  have hBint : IntegrableOn B (Iic m) := (hint1.const_mul _).add (hint2'.const_mul _)
  -- integral of the majorant
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hIB : ∫ z in Iic m, B z = (1 + A) * Real.arsinh (Real.sqrt a) + A * (β / (1 - β)) := by
    rw [hB, integral_add (hint1.const_mul _) (hint2'.const_mul _), integral_const_mul,
      integral_const_mul, integral_Iic_exp_mul_inv_sqrt, hm, exp_log_div_two ha0,
      setIntegral_indicator measurableSet_Iic, Iic_inter_Iic, min_eq_right hm0,
      integral_sub (integrableOn_exp_mul_Iic (by linarith) 0) (integrableOn_exp_mul_Iic one_pos 0),
      integral_exp_mul_Iic (by linarith), integral_exp_mul_Iic one_pos]
    have : (1 - β) ≠ 0 := by linarith
    field_simp
    simp
  rw [hsplit, ← hIB]
  exact setIntegral_mono_on (hk.integrableOn.add hkr.integrableOn) hBint measurableSet_Iic hpt

end Weight

section HyperplaneIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuous_hyperplaneEmbed_apply (i₀ i : ι) :
    Continuous fun z => hyperplaneEmbed i₀ z i := by
  by_cases h : i = i₀
  · subst h
    simp_rw [hyperplaneEmbed_self]
    fun_prop
  · simp_rw [hyperplaneEmbed_of_ne i₀ _ h]
    fun_prop

theorem smoothedExpProfile_exp_eq (a β t : ℝ) :
    smoothedExpProfile a (Real.exp t) = Real.exp (-(1 + β) * t) * profileWeight a β t := by
  rw [profileWeight, ← mul_assoc, ← Real.exp_add, show -(1 + β) * t + (1 + β) * t = 0 by ring,
    Real.exp_zero, one_mul]

/-- The substitution `w_i = z_i + log(c x_i)` of [KKOY, proof of Lemma 9.3]: on the hyperplane
`∑ z_i = 0`, `∏ g(c e^{z_i} x_i) = (c^d ∏ x_i)^{-s} ∏ k(z_i + log(c x_i))`. -/
theorem prod_smoothedExpProfile_eq (i₀ : ι) (a β : ℝ) {c : ℝ} (hc : 0 < c) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (z : {i // i ≠ i₀} → ℝ) :
    ∏ i, smoothedExpProfile a (c * Real.exp (hyperplaneEmbed i₀ z i) * x i) =
      (c ^ Fintype.card ι * ∏ i, x i) ^ (-(1 + β)) *
        ∏ i, profileWeight a β (hyperplaneEmbed i₀ z i + Real.log (c * x i)) := by
  have h1 : ∀ i, c * Real.exp (hyperplaneEmbed i₀ z i) * x i =
      Real.exp (hyperplaneEmbed i₀ z i + Real.log (c * x i)) := fun i => by
    rw [Real.exp_add, Real.exp_log (mul_pos hc (hx i))]; ring
  simp_rw [h1, smoothedExpProfile_exp_eq a β, Finset.prod_mul_distrib]
  congr 1
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, sum_hyperplaneEmbed, zero_add,
    ← Real.log_prod fun i _ => (mul_pos hc (hx i)).ne', Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ,
    Real.rpow_def_of_pos (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hx i)), mul_comm]

private theorem integrable_prod_profileWeight (i₀ : ι) {a β : ℝ} (ha : 1 < a) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (l : ι → ℝ) :
    Integrable fun z : {i // i ≠ i₀} → ℝ => ∏ j, profileWeight a β (z j + l j) :=
  Integrable.fintype_prod (f := fun (j : {i // i ≠ i₀}) t => profileWeight a β (t + l j))
    fun _ => (integrable_profileWeight ha hβ0 hβ1).comp_add_right _

private theorem prod_le_mul_prod (i₀ : ι) {a β : ℝ} (ha : 1 < a) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (l : ι → ℝ) (z : {i // i ≠ i₀} → ℝ) :
    ∏ i, profileWeight a β (hyperplaneEmbed i₀ z i + l i) ≤
      a ^ β * ∏ j : {i // i ≠ i₀}, profileWeight a β (z j + l j) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  have : ∀ j : {i // i ≠ i₀}, hyperplaneEmbed i₀ z j = z j := fun j =>
    hyperplaneEmbed_of_ne i₀ z j.2
  simp_rw [this]
  exact mul_le_mul_of_nonneg_right (profileWeight_le ha hβ0 hβ1 _)
    (Finset.prod_nonneg fun j _ => (profileWeight_pos _).le)

/-- The integrand of the hyperplane integral in [KKOY, proof of Lemma 9.3] is integrable. -/
theorem integrable_prod_smoothedExpProfile (i₀ : ι) {a β c : ℝ} (ha : 1 < a) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 < c) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Integrable fun z : {i // i ≠ i₀} → ℝ =>
      ∏ i, smoothedExpProfile a (c * Real.exp (hyperplaneEmbed i₀ z i) * x i) := by
  have hG := (integrable_prod_profileWeight i₀ ha hβ0 hβ1 fun i => Real.log (c * x i)).const_mul
    ((c ^ Fintype.card ι * ∏ i, x i) ^ (-(1 + β)) * a ^ β)
  refine hG.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun i _ => ?_)
    exact (continuous_smoothedExpProfile a).comp (by
      have := continuous_hyperplaneEmbed_apply i₀ i
      fun_prop)
  · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (smoothedExpProfile_pos _ _).le),
      prod_smoothedExpProfile_eq i₀ a β hc hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left (prod_le_mul_prod i₀ ha hβ0 hβ1.le _ z)
      (Real.rpow_nonneg (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hx i)).le _)

/-- The hyperplane integral bound of [KKOY, proof of Lemma 9.3]: for `c > 0`, `x_i > 0`,
`s = 1 + β` with `0 < β < 1` and `a > 1`,
`∫_{ℝ^d_0} ∏ g(c e^{z_i} x_i) dz ≤ (c^d ∏ x_i)^{-s} ‖k‖_∞ ‖k‖₁^{d-1}` with `‖k‖_∞ ≤ a^β`.
The manuscript writes the integral as `e^{-sw} k^{*d}(w)` and bounds the convolution
`k^{*d} ≤ ‖k‖_∞ ‖k‖₁^{d-1}`; here we bound the factor at `i₀` by `a^β` and integrate the others
directly, which is the same estimate. -/
theorem integral_prod_smoothedExpProfile_le (i₀ : ι) {a β c : ℝ} (ha : 1 < a) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 < c) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∫ z : {i // i ≠ i₀} → ℝ,
        ∏ i, smoothedExpProfile a (c * Real.exp (hyperplaneEmbed i₀ z i) * x i) ≤
      (c ^ Fintype.card ι * ∏ i, x i) ^ (-(1 + β)) * a ^ β *
        (∫ t, profileWeight a β t) ^ (Fintype.card ι - 1) := by
  have hG := integrable_prod_profileWeight i₀ ha hβ0 hβ1 fun i => Real.log (c * x i)
  have hint : ∫ z : {i // i ≠ i₀} → ℝ, ∏ j, profileWeight a β (z j + Real.log (c * x j)) =
      (∫ t, profileWeight a β t) ^ (Fintype.card ι - 1) := by
    rw [volume_pi, integral_fintype_prod_eq_prod (f := fun (j : {i // i ≠ i₀}) t =>
      profileWeight a β (t + Real.log (c * x j)))]
    simp_rw [integral_add_right_eq_self (profileWeight a β)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← hint, ← integral_const_mul]
  refine integral_mono (integrable_prod_smoothedExpProfile i₀ ha hβ0 hβ1 hc hx)
    (hG.const_mul _) fun z => ?_
  rw [prod_smoothedExpProfile_eq i₀ a β hc hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left (prod_le_mul_prod i₀ ha hβ0 hβ1.le _ z)
    (Real.rpow_nonneg (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hx i)).le _)

end HyperplaneIntegral

section Product

/-! ### The product function `F(x) = ∏ f(c_i x_i)` and Poisson summation for it -/

variable {ι : Type*} [Fintype ι] {a : ℝ} {c : ι → ℝ}

theorem continuous_prod_smoothedExp (c : ι → ℝ) :
    Continuous fun x : EuclideanSpace ℝ ι => ∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ) :=
  continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp
    (continuous_smoothedExp.comp (continuous_const.mul ((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 _))))

/-- The Fourier transform of `F(x) = ∏ f(c_i x_i)` is `F̂(ξ) = ∏ c_i⁻¹ f̂(ξ_i / c_i)`
[KKOY, proof of Lemma 9.3]. -/
theorem fourier_prod_smoothedExp (hc : ∀ i, 0 < c i) (ξ : EuclideanSpace ℝ ι) :
    𝓕 (fun x : EuclideanSpace ℝ ι => ∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ)) ξ =
      ∏ i, (((c i)⁻¹ : ℝ) : ℂ) * 𝓕 (fun t => (smoothedExp a t : ℂ)) (ξ.ofLp i / c i) := by
  rw [fourier_prod (fun i t => (smoothedExp a (c i * t) : ℂ))]
  exact Finset.prod_congr rfl fun i _ =>
    fourier_comp_mul_left (fun t => (smoothedExp a t : ℂ)) (hc i) _

/-- `|F̂(ξ)| = ∏ c_i⁻¹ (1 - 1/a) g(2π ξ_i / c_i)`. -/
theorem norm_fourier_prod_smoothedExp (ha : 1 < a) (hc : ∀ i, 0 < c i)
    (ξ : EuclideanSpace ℝ ι) :
    ‖𝓕 (fun x : EuclideanSpace ℝ ι => ∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ)) ξ‖ =
      ∏ i, (c i)⁻¹ * ((1 - 1 / a) * smoothedExpProfile a (2 * Real.pi * (ξ.ofLp i / c i))) := by
  rw [fourier_prod_smoothedExp hc, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hc i)).le,
    norm_fourier_smoothedExp ha]

theorem norm_le_sum_ofLp_of_nonneg {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) :
    ‖x‖ ≤ ∑ i, x.ofLp i := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (Finset.sum_nonneg fun i _ => hx i)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx i

/-- `F` decays exponentially; in particular `|F(x)| ≤ C (1 + ‖x‖)^{-d-1}`, the decay
hypothesis of the Poisson summation formula. -/
theorem exists_norm_prod_smoothedExp_le (ha : 1 ≤ a) (hc : ∀ i, 0 < c i) :
    ∃ C, ∀ x : EuclideanSpace ℝ ι,
      ‖∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ)‖ ≤
        C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - 1) := by
  set c₀ := (1 + ∑ i, (c i)⁻¹)⁻¹
  have hS : 0 ≤ ∑ i, (c i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hc i)).le
  have hc₀ : 0 < c₀ := inv_pos.2 (by linarith)
  have hc₀i : ∀ i, c₀ ≤ c i := fun i => inv_le_of_inv_le₀ (hc i) (by
    linarith [Finset.single_le_sum (fun j _ => (inv_pos.2 (hc j)).le) (Finset.mem_univ i)])
  obtain ⟨C, hC⟩ := exists_exp_neg_mul_le hc₀ (Fintype.card ι + 1)
  refine ⟨C, fun x => ?_⟩
  rw [show -(Fintype.card ι : ℝ) - 1 = -((Fintype.card ι + 1 : ℕ) : ℝ) by push_cast; ring]
  refine le_trans ?_ (hC ‖x‖ (norm_nonneg _))
  rw [norm_prod]
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (smoothedExp_nonneg ha _)]
  by_cases hx : ∀ i, 0 < x.ofLp i
  · calc ∏ i, smoothedExp a (c i * x.ofLp i) ≤ ∏ i, Real.exp (-(c₀ * x.ofLp i)) := by
          refine Finset.prod_le_prod₀ (fun i _ => smoothedExp_nonneg ha _) fun i _ => ?_
          refine (smoothedExp_le_exp_neg (mul_pos (hc i) (hx i))).trans ?_
          exact Real.exp_le_exp.2 (by nlinarith [hc₀i i, hx i])
      _ = Real.exp (-(c₀ * ∑ i, x.ofLp i)) := by
          rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(c₀ * ‖x‖)) := Real.exp_le_exp.2 (by
          nlinarith [norm_le_sum_ofLp_of_nonneg (fun i => (hx i).le)])
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (smoothedExp_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hc i).le hi))]
    exact (Real.exp_pos _).le

/-- `|F̂(ξ)| ≤ K ∏ (1 + ξ_i²)^{-1}`. -/
theorem exists_norm_fourier_prod_smoothedExp_le (ha : 1 < a) (hc : ∀ i, 0 < c i) :
    ∃ K, ∀ ξ : EuclideanSpace ℝ ι,
      ‖𝓕 (fun x : EuclideanSpace ℝ ι => ∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ)) ξ‖ ≤
        K * ∏ i, (1 + ξ.ofLp i ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  set m : ι → ℝ := fun i => min 1 ((2 * Real.pi / c i) ^ 2)
  have hm : ∀ i, 0 < m i := fun i => lt_min one_pos (by have := hc i; positivity)
  refine ⟨∏ i, ((c i)⁻¹ * a * (m i)⁻¹), fun ξ => ?_⟩
  rw [norm_fourier_prod_smoothedExp ha hc, ← Finset.prod_mul_distrib]
  have h1a : 1 - 1 / a ≤ 1 := by
    have : 0 < 1 / a := by positivity
    linarith
  have h1a' : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one ha0]; exact ha.le
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.2 (hc i)).le
    (mul_nonneg h1a' (smoothedExpProfile_pos _ _).le)) fun i _ => ?_
  have hci := hc i
  set X := 2 * Real.pi * (ξ.ofLp i / c i)
  have hX : m i * (1 + ξ.ofLp i ^ 2) ≤ 1 + X ^ 2 := by
    have hX2 : X ^ 2 = (2 * Real.pi / c i) ^ 2 * ξ.ofLp i ^ 2 := by
      simp only [X]; field_simp
    rw [hX2, mul_add, mul_one]
    have h1 : m i ≤ 1 := min_le_left _ _
    have h2 : m i ≤ (2 * Real.pi / c i) ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg (ξ.ofLp i)]
  have hg : smoothedExpProfile a X ≤ a * (m i)⁻¹ * (1 + ξ.ofLp i ^ 2)⁻¹ := by
    refine (smoothedExpProfile_le_div_one_add_sq ha.le X).trans ?_
    rw [mul_assoc, ← mul_inv, div_eq_mul_inv]
    gcongr
  calc (c i)⁻¹ * ((1 - 1 / a) * smoothedExpProfile a X)
      ≤ (c i)⁻¹ * (1 * (a * (m i)⁻¹ * (1 + ξ.ofLp i ^ 2)⁻¹)) := by
        gcongr
        exact (smoothedExpProfile_pos _ _).le
    _ = (c i)⁻¹ * a * (m i)⁻¹ * (1 + ξ.ofLp i ^ 2)⁻¹ := by ring

theorem integrable_prod_inv_one_add_sq :
    Integrable fun ξ : EuclideanSpace ℝ ι => ∏ i, (1 + ξ.ofLp i ^ 2)⁻¹ := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp _
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  exact Integrable.fintype_prod (f := fun _ t => (1 + t ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq

theorem abs_ofLp_sub_le (x y : EuclideanSpace ℝ ι) (i : ι) :
    |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => ‖(x - y).ofLp j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- `∏ (1 + ξ_i²)^{-1}` is summable over every discrete subgroup of `EuclideanSpace ℝ ι`: it is
integrable and changes at most by the factor `3^d` when `ξ` moves by less than `1`
[KKOY, proof of Lemma 9.3]. -/
theorem summable_prod_inv_one_add_sq (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] :
    Summable fun ξ : L => ∏ i, (1 + (ξ : EuclideanSpace ℝ ι).ofLp i ^ 2)⁻¹ := by
  refine summable_of_integrable_of_le_mul L
    (φ := fun ξ : EuclideanSpace ℝ ι => ∏ i, (1 + ξ.ofLp i ^ 2)⁻¹)
    (fun ξ => Finset.prod_nonneg fun i _ => by positivity)
    integrable_prod_inv_one_add_sq one_pos (C := 3 ^ Fintype.card ι) fun x y hxy => ?_
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have h := (abs_ofLp_sub_le x y i).trans hxy.le
  have h2 : (x.ofLp i - y.ofLp i) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp i - y.ofLp i)]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x.ofLp i + y.ofLp i), sq_nonneg (x.ofLp i)]

/-- `F̂` is absolutely summable over every discrete subgroup, in particular over the dual of a
full lattice: the hypothesis of the Poisson summation formula for `F`. -/
theorem summable_norm_fourier_prod_smoothedExp (ha : 1 < a) (hc : ∀ i, 0 < c i)
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] :
    Summable fun ξ : L =>
      ‖𝓕 (fun x : EuclideanSpace ℝ ι => ∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ)) ξ‖ := by
  obtain ⟨K, hK⟩ := exists_norm_fourier_prod_smoothedExp_le ha hc
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => hK ξ)
    ((summable_prod_inv_one_add_sq L).mul_left K)

/-- `F` is absolutely summable over every full lattice. -/
theorem summable_norm_prod_smoothedExp (ha : 1 ≤ a) (hc : ∀ i, 0 < c i)
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Summable fun x : L => ‖∏ i, (smoothedExp a (c i * (x : EuclideanSpace ℝ ι).ofLp i) : ℂ)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_prod_smoothedExp_le ha hc
  refine summable_norm_of_le_rpow L
    (f := fun x : EuclideanSpace ℝ ι => ∏ i, (smoothedExp a (c i * x.ofLp i) : ℂ))
    (C := C) (p := Fintype.card ι + 1)
    (by rw [finrank_euclideanSpace]; linarith) fun x => ?_
  rw [neg_add']
  exact hC x

/-- **Poisson summation for `F(x) = ∏ f(c_i x_i)`** over a full lattice `L` in
`EuclideanSpace ℝ ι` [KKOY, proof of Lemma 9.3]:
`∑_{x ∈ L} F(x) = vol(L)⁻¹ ∑_{ξ ∈ L*} ∏ c_i⁻¹ f̂(ξ_i / c_i)`. -/
theorem tsum_prod_smoothedExp_eq (ha : 1 < a) (hc : ∀ i, 0 < c i)
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∑' x : L, ∏ i, (smoothedExp a (c i * (x : EuclideanSpace ℝ ι).ofLp i) : ℂ) =
      (ZLattice.covolume L : ℂ)⁻¹ * ∑' ξ : dualLattice L,
        ∏ i, (((c i)⁻¹ : ℝ) : ℂ) *
          𝓕 (fun t => (smoothedExp a t : ℂ)) ((ξ : EuclideanSpace ℝ ι).ofLp i / c i) := by
  obtain ⟨C, hC⟩ := exists_norm_prod_smoothedExp_le ha.le hc
  have h := tsum_eq_covolume_inv_mul_tsum_fourier L _ (continuous_prod_smoothedExp c)
    ⟨C, 1, one_pos, by rw [finrank_euclideanSpace]; exact hC⟩
    (summable_norm_fourier_prod_smoothedExp ha hc (dualLattice L))
  simp_rw [fourier_prod_smoothedExp hc] at h
  exact h

end Product

open NumberField in
/-- The primal sum in [KKOY, Lemma 9.3, pp. 20–21] descends to the torus: replacing
`u_w` by `|σ_w(ε)| u_w` reindexes `α` by `ε²α`. -/
theorem isUnitInvariant_tsum_prod_smoothedExp {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (a y : ℝ) :
    IsUnitInvariant K (fun u => ∑' α : 𝓞 K, ∏ w,
      smoothedExp a (Real.pi * y ^ 2 * u w ^ 2 * realEmbedding K w (α : K))) := by
  intro ε u
  let f : 𝓞 K → ℝ := fun α => ∏ w,
    smoothedExp a (Real.pi * y ^ 2 * u w ^ 2 * realEmbedding K w (α : K))
  change (∑' α : 𝓞 K, ∏ w, smoothedExp a
    (Real.pi * y ^ 2 * (unitScale K ε u w) ^ 2 * realEmbedding K w (α : K))) = ∑' α, f α
  rw [← (Units.mulLeft (ε ^ 2)).tsum_eq f]
  refine tsum_congr fun α => Finset.prod_congr rfl fun w _ => ?_
  congr 1
  simp only [Units.mulLeft_apply, Units.val_pow_eq_pow_val, unitScale_apply, ← abs_realEmbedding]
  push_cast
  rw [map_mul, map_pow, mul_pow, sq_abs]
  ring

end Formalization
