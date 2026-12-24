/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.External
public import KitaokaConjecture.Analytic.GammaBounds
public import KitaokaConjecture.Analytic.ZimmertWeight
import all KitaokaConjecture.Analytic.ZimmertWeight

/-!
# Positivity of Zimmert's integral (Lemma 8.3)

For `r ∈ {1, 2}`, `0 < β < η`, `λ = r/2 + η`, an integer `d ≥ 1` and `X > 0`, the function
`R(s) (Γ(s/2) / Γ(s/2 + λ))^d X^s` is integrable on the line `Re s = 2r`, and
`(2πi)⁻¹ ∫_{Re s = 2r} R(s) (Γ(s/2) / Γ(s/2 + λ))^d X^s ds ≥ 0` [KKOY, Lemma 8.3].

On the line `s = 2r + it` we have `ds = i dt`, so the integral is
`(2π)⁻¹ ∫_ℝ (…)(2r + it) dt`; the inequality is in `ComplexOrder`.

Integrability uses `|R(s)| ≤ (1 + t²)⁻¹` on the line and the bound
`‖Γ(z) / Γ(z + λ)‖ ≤ Γ(Re z) / Γ(Re z + λ)` from the beta integral (in place of Stirling's
formula, which the manuscript quotes). The inequality is Zimmert's lemma `ZimmertPositivity`:
directly for `r = 1`, and for `r = 2` after the substitution `s = 2z` and the duplication
formula, as in the manuscript.
-/

public section

namespace Formalization

namespace ZimmertWeight

open Complex MeasureTheory
open scoped ComplexOrder

/-- The integrand `R(s) (Γ(s/2) / Γ(s/2 + λ))^d X^s`, `λ = r/2 + η`, of [KKOY, Lemma 8.3]. -/
noncomputable def positivityIntegrand (r : ℕ) (β η : ℝ) (d : ℕ) (X : ℝ) (s : ℂ) : ℂ :=
  weight β η s * (Complex.Gamma (s / 2) / Complex.Gamma (s / 2 + ((r / 2 + η : ℝ) : ℂ))) ^ d *
    (X : ℂ) ^ s

theorem positivityIntegrand_def (r : ℕ) (β η : ℝ) (d : ℕ) (X : ℝ) (s : ℂ) :
    positivityIntegrand r β η d X s = weight β η s *
      (Complex.Gamma (s / 2) / Complex.Gamma (s / 2 + ((r / 2 + η : ℝ) : ℂ))) ^ d *
        (X : ℂ) ^ s :=
  (rfl)

/-- `‖s‖ ≤ ‖s + c‖` for `Re s ≥ 0` and real `c ≥ 0`. -/
private theorem norm_le_norm_add_ofReal {s : ℂ} (hs : 0 ≤ s.re) {c : ℝ} (hc : 0 ≤ c) :
    ‖s‖ ≤ ‖s + c‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  nlinarith

/-- `|R(s)| ≤ ‖s‖⁻²` for `Re s > 0` and `0 < β < 2η`. -/
private theorem norm_weight_le {β η : ℝ} (hβ : 0 < β) (hβη : β < 2 * η) {s : ℂ}
    (hs : 0 < s.re) : ‖weight β η s‖ ≤ (‖s‖ ^ 2)⁻¹ := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have h1 : ‖s‖ ≤ ‖s + β‖ := norm_le_norm_add_ofReal hs.le hβ.le
  have h2 : ‖s‖ ≤ ‖s + 2 * η‖ := by
    have := norm_le_norm_add_ofReal hs.le (c := 2 * η) (by linarith)
    simpa using this
  have h3 : ‖s‖ ≤ ‖s + 2 * η - β‖ := by
    have := norm_le_norm_add_ofReal hs.le (c := 2 * η - β) (by linarith)
    have e : s + ((2 * η - β : ℝ) : ℂ) = s + 2 * η - β := by push_cast; ring
    rwa [e] at this
  have hden : 0 < ‖s + β‖ * ‖s + 2 * η‖ * ‖s + 2 * η - β‖ :=
    mul_pos (mul_pos (hpos.trans_le h1) (hpos.trans_le h2)) (hpos.trans_le h3)
  rw [weight, norm_div, norm_mul, norm_mul, div_le_iff₀ hden]
  calc ‖s‖ = (‖s‖ ^ 2)⁻¹ * (‖s‖ * ‖s‖ * ‖s‖) := by field_simp
    _ ≤ (‖s‖ ^ 2)⁻¹ * (‖s + β‖ * ‖s + 2 * η‖ * ‖s + 2 * η - β‖) := by gcongr

/-- `Γ` is continuous at every point of the right half-plane. -/
private theorem continuousAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.Gamma z :=
  (Complex.differentiableAt_Gamma z fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt

/-- The integrand of Lemma 8.3 is integrable on the line `Re s = 2r` for every integer `r ≥ 1`
[KKOY, Lemma 8.3]. -/
theorem integrable_positivityIntegrand {r : ℕ} (hr : 1 ≤ r) {β η : ℝ} (hβ : 0 < β)
    (hβη : β < η) (d : ℕ) {X : ℝ} (hX : 0 < X) :
    Integrable fun t : ℝ => positivityIntegrand r β η d X (2 * r + t * I) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hη : 0 < η := hβ.trans hβη
  set l : ℝ := r / 2 + η
  have hl : 0 < l := by positivity
  set K : ℝ := (Real.Gamma r / Real.Gamma (r + l)) ^ d * X ^ (2 * (r : ℝ))
  have hsre : ∀ t : ℝ, ((2 * r + t * I : ℂ)).re = 2 * r := by intro t; simp
  have hzre : ∀ t : ℝ, ((2 * r + t * I : ℂ) / 2).re = r := by intro t; simp
  -- continuity
  have hcont : Continuous fun t : ℝ => positivityIntegrand r β η d X (2 * r + t * I) := by
    have hlin : Continuous fun t : ℝ => (2 * r + t * I : ℂ) := by fun_prop
    unfold positivityIntegrand weight
    refine ((hlin.div ?_ ?_).mul ((?_ : Continuous _).pow d)).mul ?_
    · fun_prop
    · intro t
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;>
        have := congrArg Complex.re h <;> simp at this <;> linarith
    · refine Continuous.div ?_ ?_ fun t => Complex.Gamma_ne_zero_of_re_pos ?_
      · exact continuous_iff_continuousAt.mpr fun t =>
          (continuousAt_Gamma_of_re_pos (by rw [hzre]; positivity)).comp (by fun_prop)
      · exact continuous_iff_continuousAt.mpr fun t =>
          (continuousAt_Gamma_of_re_pos (by
            rw [Complex.add_re, hzre, Complex.ofReal_re]; linarith)).comp (by fun_prop)
      · rw [Complex.add_re, hzre, Complex.ofReal_re]; linarith
    · exact Continuous.const_cpow hlin (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  set s : ℂ := 2 * r + t * I
  have hs : 0 < s.re := by rw [hsre]; positivity
  have hnorm_s : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    simp
    nlinarith
  have hw : ‖weight β η s‖ ≤ (1 + t ^ 2)⁻¹ :=
    (norm_weight_le hβ (by linarith) hs).trans
      (inv_anti₀ (by positivity) hnorm_s)
  have hg : ‖Complex.Gamma (s / 2) / Complex.Gamma (s / 2 + (l : ℂ))‖ ≤
      Real.Gamma r / Real.Gamma (r + l) := by
    have := norm_Gamma_div_Gamma_add_le (z := s / 2) (by rw [hzre]; positivity) hl
    rwa [hzre] at this
  have hXs : ‖(X : ℂ) ^ s‖ = X ^ (2 * (r : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hsre]
  unfold positivityIntegrand
  rw [norm_mul, norm_mul, norm_pow, hXs]
  calc ‖weight β η s‖ * ‖Complex.Gamma (s / 2) / Complex.Gamma (s / 2 + (l : ℂ))‖ ^ d *
        X ^ (2 * (r : ℝ))
      ≤ (1 + t ^ 2)⁻¹ * (Real.Gamma r / Real.Gamma (r + l)) ^ d * X ^ (2 * (r : ℝ)) := by
        gcongr
    _ = K * (1 + t ^ 2)⁻¹ := by ring

/-- The duplication formula in the form used for `r = 2` in the proof of [KKOY, Lemma 8.3]:
`Γ(z) / Γ(z + 1 + η) = 2^{-1-η} Γ(z/2) Γ(z/2 + 1/2) / (Γ(z/2 + 1/2 + η/2) Γ(z/2 + 1 + η/2))`. -/
theorem Gamma_div_Gamma_eq_duplication {z : ℂ} (hz : 0 < z.re) {η : ℝ} (hη : 0 < η) :
    Complex.Gamma z / Complex.Gamma (z + (1 + η)) =
      (2 : ℂ) ^ (-(1 + (η : ℂ))) *
        ((Complex.Gamma (z / 2) / Complex.Gamma (z / 2 + 1 / 2 + η / 2)) *
          (Complex.Gamma ((z + 1) / 2) / Complex.Gamma (z / 2 + 1 + η / 2))) := by
  have h1 := Complex.Gamma_mul_Gamma_add_half (z / 2)
  have h2 := Complex.Gamma_mul_Gamma_add_half (z / 2 + 1 / 2 + η / 2)
  rw [show z / 2 + 1 / 2 = (z + 1) / 2 by ring, show 2 * (z / 2) = z by ring] at h1
  rw [show z / 2 + 1 / 2 + η / 2 + 1 / 2 = z / 2 + 1 + η / 2 by ring,
    show 2 * (z / 2 + 1 / 2 + η / 2) = z + (1 + η) by ring] at h2
  have hne : ∀ w : ℂ, (2 : ℂ) ^ w ≠ 0 := fun w => by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : Complex.Gamma (z + (1 + η)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpow : (2 : ℂ) ^ (-(1 + (η : ℂ))) * (2 : ℂ) ^ (1 - z) = (2 : ℂ) ^ (1 - (z + (1 + η))) := by
    rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
  rw [div_mul_div_comm, h1, h2]
  calc Complex.Gamma z / Complex.Gamma (z + (1 + η))
      = ((2 : ℂ) ^ (-(1 + (η : ℂ))) * (2 : ℂ) ^ (1 - z)) * Complex.Gamma z *
          ((Real.sqrt Real.pi : ℝ) : ℂ) /
        (Complex.Gamma (z + (1 + η)) * (2 : ℂ) ^ (1 - (z + (1 + η))) *
          ((Real.sqrt Real.pi : ℝ) : ℂ)) := by
        rw [hpow]; field_simp [hne (1 - (z + (1 + η)))]
    _ = _ := by ring

/-- For `X > 0`, `X^{2z} = (X²)^z`. -/
private theorem ofReal_cpow_two_mul {X : ℝ} (hX : 0 < X) (z : ℂ) :
    (X : ℂ) ^ (2 * z) = ((X ^ 2 : ℝ) : ℂ) ^ z := by
  have hX2 : (0 : ℝ) < X ^ 2 := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX2.ne'),
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hX2.le, Real.log_pow]
  push_cast
  ring_nf

/-- The nonnegativity in [KKOY, Lemma 8.3]: for `r ∈ {1, 2}`, `0 < β < η`, `d ≥ 1` and `X > 0`,
`(2πi)⁻¹ ∫_{Re s = 2r} R(s) (Γ(s/2) / Γ(s/2 + λ))^d X^s ds ≥ 0` (written as
`(2π)⁻¹ ∫_ℝ (…)(2r + it) dt`), assuming Zimmert's lemma [Zim, Lemma 1]. -/
theorem positivityIntegral_nonneg (hZ : ZimmertPositivity) {r : ℕ} (hr : r = 1 ∨ r = 2)
    {β η : ℝ} (hβ : 0 < β) (hβη : β < η) {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 0 < X) :
    0 ≤ (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, positivityIntegrand r β η d X (2 * r + t * I) := by
  have hη : 0 < η := hβ.trans hβη
  rcases hr with rfl | rfl
  · -- `r = 1`: Zimmert's lemma with `a = d`, `b = 0`, `α = 0`, `γ = η`, `x = X`
    refine (hZ d 0 0 β η X (by omega) le_rfl hβ hβη hX).trans_eq ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hs : ((2 : ℂ) + t * I) = 2 * ((1 : ℕ) : ℂ) + t * I := by push_cast; ring
    have hl : ((2 : ℂ) + t * I) / 2 + ((((1 : ℕ) : ℝ) / 2 + η : ℝ) : ℂ) =
        ((2 : ℂ) + t * I) / 2 + 1 / 2 + η := by push_cast; ring
    simp only [positivityIntegrand, weight, ← hs, hl, pow_zero, mul_one, Complex.ofReal_zero,
      add_zero, sub_zero]
    ring
  · -- `r = 2`: substitute `s = 2z` and apply Zimmert's lemma with `a = b = d`, `α = 0`,
    -- `β/2`, `γ = η/2`, `x = X²`
    have hZ2 := hZ d d 0 (β / 2) (η / 2) (X ^ 2) (by omega) le_rfl (by positivity)
      (by linarith) (by positivity)
    set c : ℝ := 1 / 4 * ((2 : ℝ) ^ (-(1 + η))) ^ d
    have hc : 0 ≤ c := by positivity
    have hsub := Measure.integral_comp_mul_left
      (fun t : ℝ => positivityIntegrand 2 β η d X (2 * ((2 : ℕ) : ℂ) + t * I)) 2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hsub
    have hpt : ∀ u : ℝ, positivityIntegrand 2 β η d X (2 * ((2 : ℕ) : ℂ) + ((2 * u : ℝ) : ℂ) * I) =
        (c : ℂ) * ((((X ^ 2 : ℝ) : ℂ)) ^ ((2 : ℂ) + u * I) *
        ((((2 : ℂ) + u * I) + ((0 : ℝ) : ℂ)) / ((((2 : ℂ) + u * I) + ((β / 2 : ℝ) : ℂ)) *
          (((2 : ℂ) + u * I) + 2 * ((η / 2 : ℝ) : ℂ) - ((β / 2 : ℝ) : ℂ)) *
          (((2 : ℂ) + u * I) + 2 * ((η / 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) *
        ((Complex.Gamma (((2 : ℂ) + u * I) / 2) /
            Complex.Gamma (((2 : ℂ) + u * I) / 2 + 1 / 2 + ((η / 2 : ℝ) : ℂ))) ^ d *
          (Complex.Gamma ((((2 : ℂ) + u * I) + 1) / 2) /
            Complex.Gamma (((2 : ℂ) + u * I) / 2 + 1 + ((η / 2 : ℝ) : ℂ))) ^ d)) := by
      intro u
      set z : ℂ := (2 : ℂ) + u * I
      have hzre : z.re = 2 := by simp [z]
      have hs : 2 * ((2 : ℕ) : ℂ) + ((2 * u : ℝ) : ℂ) * I = 2 * z := by
        simp only [z]; push_cast; ring
      have hz2 : 2 * z / 2 = z := by ring
      have hl : z + ((((2 : ℕ) : ℝ) / 2 + η : ℝ) : ℂ) = z + (1 + η) := by
        push_cast; ring
      have hdup := Gamma_div_Gamma_eq_duplication (z := z) (by rw [hzre]; norm_num) hη
      have hnz : ∀ e : ℝ, 0 ≤ e → z + e ≠ 0 := fun e he h => by
        have := congrArg Complex.re h; simp [hzre] at this; linarith
      have h1 := hnz (β / 2) (by positivity)
      have h2 := hnz η hη.le
      have h3 := hnz (η - β / 2) (by linarith)
      have hc' : (c : ℂ) = 1 / 4 * ((2 : ℂ) ^ (-(1 + (η : ℂ)))) ^ d := by
        simp only [c]
        push_cast
        rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        ring
      rw [hs, positivityIntegrand, hz2, hl, hdup, ofReal_cpow_two_mul hX, hc', weight, mul_pow]
      push_cast
      simp only [add_zero, sub_zero]
      have e1 : z + ↑η - ↑β / 2 ≠ 0 := by
        have : z + ↑η - ↑β / 2 = z + ((η - β / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact h3
      have e2 : z + ↑β / 2 ≠ 0 := by
        have : z + ↑β / 2 = z + ((β / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact h1
      have e3 : z + ↑η ≠ 0 := h2
      have e4 : 2 * z + ↑β ≠ 0 := by
        have : 2 * z + ↑β = 2 * (z + ↑β / 2) := by ring
        rw [this]; exact mul_ne_zero two_ne_zero e2
      have e5 : 2 * z + 2 * ↑η ≠ 0 := by
        have : 2 * z + 2 * ↑η = 2 * (z + ↑η) := by ring
        rw [this]; exact mul_ne_zero two_ne_zero e3
      have e6 : 2 * z + 2 * ↑η - ↑β ≠ 0 := by
        have : 2 * z + 2 * ↑η - ↑β = 2 * (z + ↑η - ↑β / 2) := by ring
        rw [this]; exact mul_ne_zero two_ne_zero e1
      have e7 : z + 2 * (↑η / 2) - ↑β / 2 = z + ↑η - ↑β / 2 := by ring
      have e8 : z + 2 * (↑η / 2) = z + ↑η := by ring
      rw [e7, e8]
      field_simp
      ring
    have hsub' : ∫ y : ℝ, positivityIntegrand 2 β η d X (2 * ((2 : ℕ) : ℂ) + y * I) =
        (2 : ℝ) • ∫ u : ℝ, positivityIntegrand 2 β η d X
          (2 * ((2 : ℕ) : ℂ) + ((2 * u : ℝ) : ℂ) * I) := by
      rw [hsub, smul_smul]; norm_num
    rw [hsub']
    simp_rw [hpt]
    rw [integral_const_mul]
    have h2c : (0 : ℂ) ≤ ((2 * c : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
    calc (0 : ℂ) ≤ ((2 * c : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) * _) := mul_nonneg h2c hZ2
      _ = _ := by rw [Complex.real_smul]; push_cast; ring

end ZimmertWeight

end Formalization
