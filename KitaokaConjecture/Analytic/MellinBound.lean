/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.GammaBounds
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Mellin inversion bound of Lemma 8.2

The analytic part of [KKOY, Lemma 8.2], stated for an abstract function `f`:

* `mellinBoundFactor d ρ = G_d(ρ) = ρ / (2π) ∫_ℝ (1 + v²)^{-d/2} dv`;
* `mellinBoundFactor_le`: `G_d(ρ) ≤ ρ / √(2π (d - 2))` for `d ≥ 3`, by the substitution
  `v = tan θ` and `cos θ ≤ exp(-θ²/2)` on `[-π/2, π/2]`;
* `le_of_norm_mellin_le`: if the Mellin transform of `f` converges on `Re s = ρ` and is bounded
  there by `C |s|^{-d}`, then `f x ≤ x^{-ρ} C ρ^{1-d} (2π)⁻¹ ∫_ℝ (1 + v²)^{-d/2} dv` at every
  point `x > 0` of continuity of `f`;
* `norm_Gamma_half_le`: `‖Γ((ρ + i w)/2)‖ ≤ ρ Γ(ρ/2) / |ρ + i w|` for `ρ > 0`.
-/

public section

namespace Formalization

open Complex MeasureTheory Set Real

/-- The constant `G_d(ρ) = ρ / (2π) ∫_ℝ (1 + v²)^{-d/2} dv` of [KKOY, Lemma 8.2]. -/
noncomputable def mellinBoundFactor (d : ℕ) (ρ : ℝ) : ℝ :=
  ρ / (2 * π) * ∫ v : ℝ, (1 + v ^ 2) ^ (-(d : ℝ) / 2)

theorem mellinBoundFactor_def (d : ℕ) (ρ : ℝ) :
    mellinBoundFactor d ρ = ρ / (2 * π) * ∫ v : ℝ, (1 + v ^ 2) ^ (-(d : ℝ) / 2) :=
  (rfl)

private theorem one_add_sq_pos (v : ℝ) : 0 < 1 + v ^ 2 := by positivity

private theorem continuous_one_add_sq_rpow (p : ℝ) :
    Continuous fun v : ℝ => (1 + v ^ 2) ^ p :=
  (by fun_prop : Continuous fun v : ℝ => 1 + v ^ 2).rpow_const fun v =>
    Or.inl (one_add_sq_pos v).ne'

/-- `(1 + v²)^{-d/2}` is integrable on `ℝ` for `d ≥ 2`. -/
theorem integrable_one_add_sq_rpow_neg {d : ℕ} (hd : 2 ≤ d) :
    Integrable fun v : ℝ => (1 + v ^ 2) ^ (-(d : ℝ) / 2) := by
  refine integrable_inv_one_add_sq.mono' (continuous_one_add_sq_rpow _).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (one_add_sq_pos v).le _), ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg v]) ?_
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- `cos θ ≤ exp(-θ²/2)` for `|θ| ≤ π/2`. -/
theorem cos_le_exp_neg_sq_div_two {θ : ℝ} (h1 : -(π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    Real.cos θ ≤ Real.exp (-(θ ^ 2 / 2)) := by
  -- reduce to `0 ≤ θ`
  suffices h : ∀ x : ℝ, 0 ≤ x → x ≤ π / 2 → Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) by
    have := h |θ| (abs_nonneg θ) (abs_le.mpr ⟨h1, h2⟩)
    rwa [Real.cos_abs, sq_abs] at this
  intro x hx0 hx1
  set g : ℝ → ℝ := fun t => Real.cos t * Real.exp (t ^ 2 / 2)
  have hg : AntitoneOn g (Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt g (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
      have := (Real.hasDerivAt_cos t).mul (((hasDerivAt_pow 2 t).div_const 2).exp)
      convert this using 1
      push_cast
      ring
    rw [hd.deriv]
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have htan := Real.lt_tan ht.1 ht.2
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have := hg ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Real.exp_zero, mul_one] at this
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact this

/-- The substitution `v = tan θ`: `∫_ℝ (1 + v²)^{-(n+2)/2} dv = ∫_{-π/2}^{π/2} cos^n θ dθ`. -/
theorem integral_one_add_sq_rpow_eq_integral_cos_pow (n : ℕ) :
    ∫ v : ℝ, (1 + v ^ 2) ^ (-((n : ℝ) + 2) / 2) =
      ∫ θ in Ioo (-(π / 2)) (π / 2), Real.cos θ ^ n := by
  rw [← Real.range_arctan, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_arctan' x).hasDerivWithinAt) Real.arctan_injective.injOn,
    setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hu := one_add_sq_pos v
  simp only [smul_eq_mul, Real.cos_arctan]
  rw [abs_of_pos (inv_pos.mpr hu), Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hu.le,
    ← Real.rpow_mul_natCast hu.le, ← Real.rpow_neg_one, ← Real.rpow_add hu]
  congr 1
  ring

/-- `∫_ℝ (1 + v²)^{-d/2} dv ≤ √(2π/(d - 2))` for `d ≥ 3` [KKOY, Lemma 8.2]. -/
theorem integral_one_add_sq_rpow_neg_le {d : ℕ} (hd : 3 ≤ d) :
    ∫ v : ℝ, (1 + v ^ 2) ^ (-(d : ℝ) / 2) ≤ Real.sqrt (2 * π / (d - 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcast : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast, integral_one_add_sq_rpow_eq_integral_cos_pow, add_sub_cancel_right]
  have hb : 0 < (n : ℝ) / 2 := by positivity
  have hgauss := integrable_exp_neg_mul_sq hb
  calc ∫ θ in Ioo (-(π / 2)) (π / 2), Real.cos θ ^ n
      ≤ ∫ θ in Ioo (-(π / 2)) (π / 2), Real.exp (-((n : ℝ) / 2) * θ ^ 2) := by
        refine setIntegral_mono_on ?_ hgauss.integrableOn measurableSet_Ioo fun θ hθ => ?_
        · exact ((by fun_prop : Continuous fun θ => Real.cos θ ^ n).integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        · have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩
          calc Real.cos θ ^ n ≤ Real.exp (-(θ ^ 2 / 2)) ^ n :=
                pow_le_pow_left₀ hc (cos_le_exp_neg_sq_div_two hθ.1.le hθ.2.le) n
            _ = Real.exp (-((n : ℝ) / 2) * θ ^ 2) := by
                rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ ∫ θ, Real.exp (-((n : ℝ) / 2) * θ ^ 2) :=
        setIntegral_le_integral hgauss (ae_of_all _ fun θ => (Real.exp_pos _).le)
    _ = Real.sqrt (2 * π / n) := by
        rw [integral_gaussian]; congr 1; field_simp

/-- `G_d(ρ) ≤ ρ / √(2π (d - 2))` for `d ≥ 3` and `ρ ≥ 0` [KKOY, Lemma 8.2]. -/
theorem mellinBoundFactor_le {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mellinBoundFactor d ρ ≤ ρ / Real.sqrt (2 * π * (d - 2)) := by
  have hd' : (0 : ℝ) < d - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2pi : 0 < 2 * π := by positivity
  calc mellinBoundFactor d ρ ≤ ρ / (2 * π) * Real.sqrt (2 * π / (d - 2)) :=
        mul_le_mul_of_nonneg_left (integral_one_add_sq_rpow_neg_le hd) (by positivity)
    _ = ρ / Real.sqrt (2 * π * (d - 2)) := by
        rw [Real.sqrt_div h2pi.le, Real.sqrt_mul h2pi.le]
        have hs0 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr h2pi
        have hd0 : 0 < Real.sqrt (d - 2) := Real.sqrt_pos.mpr hd'
        set s := Real.sqrt (2 * π) with hsdef
        have hs : s * s = 2 * π := Real.mul_self_sqrt h2pi.le
        rw [← hs]
        field_simp

/-- `‖Γ((ρ + i w)/2)‖ ≤ ρ Γ(ρ/2) / |ρ + i w|` for `ρ > 0` (proof of [KKOY, Lemma 8.2]), from
`‖Γ(z)‖ ≤ Γ(Re z)` and `Γ(z) = Γ(z + 1)/z`. -/
theorem norm_Gamma_half_le {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ) :
    ‖Complex.Gamma (((ρ : ℂ) + w * I) / 2)‖ ≤
      ρ * Real.Gamma (ρ / 2) / ‖(ρ : ℂ) + w * I‖ := by
  set z : ℂ := ((ρ : ℂ) + w * I) / 2
  have hzre : z.re = ρ / 2 := by simp [z]
  have hz : z ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hzre] at this; simp at this; linarith
  have hnz : ‖(ρ : ℂ) + w * I‖ = 2 * ‖z‖ := by
    simp only [z, norm_div, Complex.norm_two]; ring
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := Complex.Gamma_add_one z hz
  have hb : ‖Complex.Gamma (z + 1)‖ ≤ Real.Gamma (ρ / 2 + 1) := by
    have := norm_Gamma_le_Gamma_re (z := z + 1) (by simp [hzre]; linarith)
    simpa [hzre] using this
  rw [Real.Gamma_add_one (by positivity), h1, norm_mul] at hb
  rw [hnz, le_div_iff₀ (by positivity)]
  nlinarith [hb]

/-- `‖ρ + i w‖^{-d} = ρ^{-d} (1 + (w/ρ)²)^{-d/2}` for `ρ > 0`. -/
private theorem norm_rpow_neg_eq {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) (w : ℝ) :
    ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)) = ρ ^ (-(d : ℝ)) * (1 + (w / ρ) ^ 2) ^ (-(d : ℝ) / 2) := by
  have hu : 0 < 1 + (w / ρ) ^ 2 := one_add_sq_pos _
  have hsq : ρ ^ 2 + w ^ 2 = ρ ^ 2 * (1 + (w / ρ) ^ 2) := by field_simp
  rw [Complex.norm_add_mul_I, hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by positivity) hu.le, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  congr 2 <;> ring

/-- The integral `∫_ℝ ‖ρ + i w‖^{-d} dw = ρ^{1-d} ∫_ℝ (1 + v²)^{-d/2} dv`, by `w = ρ v`. -/
private theorem integral_norm_rpow_neg {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∫ w : ℝ, ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)) =
      ρ ^ (1 - (d : ℝ)) * ∫ v : ℝ, (1 + v ^ 2) ^ (-(d : ℝ) / 2) := by
  simp_rw [norm_rpow_neg_eq hρ d]
  rw [integral_const_mul,
    Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2) ^ (-(d : ℝ) / 2)) ρ,
    abs_of_pos hρ, smul_eq_mul, sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
  ring

private theorem integrable_norm_rpow_neg {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (hd : 2 ≤ d) :
    Integrable fun w : ℝ => ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)) := by
  simp_rw [norm_rpow_neg_eq hρ d]
  exact ((integrable_one_add_sq_rpow_neg hd).comp_div hρ.ne').const_mul _

/-- On the line `Re s = ρ` of absolute convergence, the Mellin transform is continuous in
`Im s`. -/
theorem continuous_mellin_vertical {f : ℝ → ℂ} {ρ : ℝ} (hf : MellinConvergent f ρ) :
    Continuous fun y : ℝ => mellin f (ρ + y * I) := by
  set G : ℝ → ℂ := fun t => (t : ℂ) ^ ((ρ : ℂ) - 1) • f t
  have hG : IntegrableOn G (Ioi 0) := hf
  have heq : ∀ y : ℝ, mellin f (ρ + y * I) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((y : ℂ) * I) • G t := by
    intro y
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [G, smul_eq_mul]
    rw [← mul_assoc, ← Complex.cpow_add _ _ ht0]
    congr 2
    ring
  simp_rw [heq]
  refine continuous_of_dominated (bound := fun t => ‖G t‖) (fun y => ?_) (fun y => ?_)
    hG.norm ?_
  · have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((y : ℂ) * I)) (Ioi 0) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_Ioi).smul hG.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    exact (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)))).smul continuous_const

/-- The Mellin inversion bound of [KKOY, Lemma 8.2], for an abstract real function `f`
(in the application, `f(X) = A_Λ(X^{1/d}) - 1` and `mellin f = Ξ_Λ`). If the Mellin transform
of `f` converges absolutely on the line `Re s = ρ > 0` and is bounded there by `C |s|^{-d}` with
`d ≥ 2`, then at every point `x > 0` of continuity of `f`,
`f(x) ≤ x^{-ρ} C ρ^{1-d} (2π)⁻¹ ∫_ℝ (1 + v²)^{-d/2} dv`. -/
theorem le_of_norm_mellin_le {f : ℝ → ℝ} {ρ C : ℝ} {d : ℕ} (hd : 2 ≤ d) (hρ : 0 < ρ)
    (hf : MellinConvergent (fun x => (f x : ℂ)) ρ)
    (hbound : ∀ w : ℝ, ‖mellin (fun x => (f x : ℂ)) (ρ + w * I)‖ ≤
      C * ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)))
    {x : ℝ} (hx : 0 < x) (hfx : ContinuousAt f x) :
    f x ≤ x ^ (-ρ) * C * ρ ^ (1 - (d : ℝ)) * (2 * π)⁻¹ *
      ∫ v : ℝ, (1 + v ^ 2) ^ (-(d : ℝ) / 2) := by
  set F : ℝ → ℂ := fun x => (f x : ℂ)
  have hint := integrable_norm_rpow_neg hρ hd
  have hVI : VerticalIntegrable (mellin F) ρ :=
    (hint.const_mul C).mono' (continuous_mellin_vertical hf).aestronglyMeasurable
      (ae_of_all _ hbound)
  have hinv := mellinInv_mellin_eq ρ F hx hf hVI (Complex.continuous_ofReal.continuousAt.comp hfx)
  rw [mellinInv] at hinv
  have hnorm : ‖F x‖ ≤ (2 * π)⁻¹ * (x ^ (-ρ) * (C * (ρ ^ (1 - (d : ℝ)) *
      ∫ v : ℝ, (1 + v ^ 2) ^ (-(d : ℝ) / 2)))) := by
    rw [← hinv, norm_smul, one_div, norm_inv,
      Real.norm_of_nonneg (by positivity), ← integral_norm_rpow_neg hρ d, ← integral_const_mul,
      ← integral_const_mul]
    gcongr
    refine norm_integral_le_of_norm_le ((hint.const_mul C).const_mul _)
      (ae_of_all _ fun w => ?_)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    exact mul_le_mul_of_nonneg_left (hbound w) (by positivity)
  calc f x ≤ ‖F x‖ := by simp only [F, Complex.norm_real]; exact le_abs_self _
    _ ≤ _ := hnorm
    _ = _ := by ring

/-- The bound of `le_of_norm_mellin_le` in terms of `G_d(ρ)`:
`f(x) ≤ C ρ^{-d} G_d(ρ) x^{-ρ}`. -/
theorem le_of_norm_mellin_le' {f : ℝ → ℝ} {ρ C : ℝ} {d : ℕ} (hd : 2 ≤ d) (hρ : 0 < ρ)
    (hf : MellinConvergent (fun x => (f x : ℂ)) ρ)
    (hbound : ∀ w : ℝ, ‖mellin (fun x => (f x : ℂ)) (ρ + w * I)‖ ≤
      C * ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)))
    {x : ℝ} (hx : 0 < x) (hfx : ContinuousAt f x) :
    f x ≤ C * ρ ^ (-(d : ℝ)) * mellinBoundFactor d ρ * x ^ (-ρ) := by
  refine (le_of_norm_mellin_le hd hρ hf hbound hx hfx).trans_eq ?_
  rw [mellinBoundFactor, sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
  field_simp

end Formalization
