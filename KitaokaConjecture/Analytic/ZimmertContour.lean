/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MellinContinuation
public import KitaokaConjecture.Analytic.GammaBounds
public import KitaokaConjecture.Analytic.ZimmertWeight
import KitaokaConjecture.Analytic.DualCovolume

/-!
# The Zimmert integrand on the contour strip

For [KKOY, Lemma 8.4], the integrand `J` is built from the dual completed Mellin transform,
the rational weight `R`, and the factor `E`. On the strip `-η ≤ Re s ≤ 2r`, it has at most
exponential growth in `|Im s|` for `|Im s| ≥ 1` and at most simple poles at `r` and `-β`.
The apparent pole at `0` is removable because of the zero of `R`.
-/

public section

noncomputable section

open NumberField Complex MeasureTheory Filter Topology Set

namespace Formalization

namespace ZimmertWeight

variable {r : ℕ} {β η Y : ℝ} {d : ℕ}

/-- The factor `E(s) = ((Y/√π)^s / Γ((r + s)/2 + η))^d` of `J` in the proof of [KKOY, Lemma 8.4]. -/
def shiftFactor (r : ℕ) (η Y : ℝ) (d : ℕ) (s : ℂ) : ℂ :=
  (((Y / Real.sqrt Real.pi : ℝ) : ℂ) ^ s * (Complex.Gamma ((r + s) / 2 + η))⁻¹) ^ d

theorem shiftFactor_def (s : ℂ) : shiftFactor r η Y d s =
    (((Y / Real.sqrt Real.pi : ℝ) : ℂ) ^ s * (Complex.Gamma ((r + s) / 2 + η))⁻¹) ^ d := (rfl)

theorem sqrtPi_div_pos (hY : 0 < Y) : 0 < Y / Real.sqrt Real.pi :=
  div_pos hY (Real.sqrt_pos.2 Real.pi_pos)

theorem differentiable_shiftFactor (hY : 0 < Y) : Differentiable ℂ (shiftFactor r η Y d) := by
  intro s
  have hy : ((Y / Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrtPi_div_pos hY).ne'
  refine ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl hy)).mul ?_).pow d
  exact DifferentiableAt.comp (g := fun z : ℂ => (Complex.Gamma z)⁻¹)
    (f := fun s : ℂ => (r + s) / 2 + η) s (Complex.differentiable_one_div_Gamma _)
    (by fun_prop)

theorem norm_shiftFactor (hY : 0 < Y) (s : ℂ) : ‖shiftFactor r η Y d s‖ =
    ((Y / Real.sqrt Real.pi) ^ s.re * ‖(Complex.Gamma ((r + s) / 2 + η))⁻¹‖) ^ d := by
  rw [shiftFactor, norm_pow, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sqrtPi_div_pos hY)]

/-- `R` is differentiable away from its poles `-β`, `-2η`, `β - 2η`. -/
theorem differentiableAt_weight {s : ℂ} (h1 : s + β ≠ 0) (h2 : s + 2 * η ≠ 0)
    (h3 : s + 2 * η - β ≠ 0) : DifferentiableAt ℂ (weight β η) s := by
  rw [show weight β η = _ from funext (weight_def β η)]
  exact differentiableAt_id.div (by fun_prop) (mul_ne_zero (mul_ne_zero h1 h2) h3)

/-- In the strip `-η ≤ Re s`, `s + 2η ≠ 0` and `s + 2η - β ≠ 0` for `0 < β < η`. -/
theorem add_two_mul_ne_zero (hβ : 0 < β) (hβη : β < η) {s : ℂ} (hs : -η ≤ s.re) :
    s + 2 * η ≠ 0 ∧ s + 2 * η - β ≠ 0 := by
  constructor <;> intro h <;> have := congrArg Complex.re h <;> simp at this <;> linarith

/-- `|R(s)| ≤ |s|` when `|Im s| ≥ 1`. -/
theorem norm_weight_le_norm {s : ℂ} (hs : 1 ≤ |s.im|) : ‖weight β η s‖ ≤ ‖s‖ := by
  have hge : ∀ c : ℝ, 1 ≤ ‖s + c‖ := fun c =>
    hs.trans (by simpa using Complex.abs_im_le_norm (s + c))
  have h1 := hge β
  have h2 : 1 ≤ ‖s + 2 * η‖ := by simpa using hge (2 * η)
  have h3 : 1 ≤ ‖s + 2 * η - β‖ := by
    have := hge (2 * η - β)
    rwa [show s + ((2 * η - β : ℝ) : ℂ) = s + 2 * η - β by push_cast; ring] at this
  rw [weight_def, norm_div, norm_mul, norm_mul]
  refine div_le_self (norm_nonneg _) ?_
  nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]

/-- `|R(s)| = 1/((η - β)² + t²)` on the line `s = -η + it` [KKOY, proof of Lemma 8.4]: there
`|s + 2η| = |s|` and `|s + 2η - β| = |s + β|`. -/
theorem norm_weight_left (hβ : 0 < β) (hβη : β < η) (t : ℝ) :
    ‖weight β η ((-η : ℝ) + t * I)‖ = ((η - β) ^ 2 + t ^ 2)⁻¹ := by
  have hη : 0 < η := hβ.trans hβη
  set s : ℂ := ((-η : ℝ) : ℂ) + t * I
  have e0 : ‖s‖ = Real.sqrt (η ^ 2 + t ^ 2) := by
    simp only [s]; rw [Complex.norm_add_mul_I]; ring_nf
  have e1 : ‖s + β‖ = Real.sqrt ((η - β) ^ 2 + t ^ 2) := by
    rw [show s + β = ((β - η : ℝ) : ℂ) + t * I by simp only [s]; push_cast; ring,
      Complex.norm_add_mul_I]
    ring_nf
  have e2 : ‖s + 2 * η‖ = Real.sqrt (η ^ 2 + t ^ 2) := by
    rw [show s + 2 * η = ((η : ℝ) : ℂ) + t * I by simp only [s]; push_cast; ring,
      Complex.norm_add_mul_I]
  have e3 : ‖s + 2 * η - β‖ = Real.sqrt ((η - β) ^ 2 + t ^ 2) := by
    rw [show s + 2 * η - β = ((η - β : ℝ) : ℂ) + t * I by simp only [s]; push_cast; ring,
      Complex.norm_add_mul_I]
  have hA : 0 < η ^ 2 + t ^ 2 := by positivity
  have hB : 0 < (η - β) ^ 2 + t ^ 2 := by
    have : 0 < η - β := by linarith
    positivity
  have hsA := Real.sqrt_pos.2 hA
  have hsB := Real.sqrt_pos.2 hB
  rw [weight_def, norm_div, norm_mul, norm_mul, e0, e1, e2, e3]
  have hBB := Real.mul_self_sqrt hB.le
  field_simp
  nlinarith [hBB]

/-- `∫_ℝ (a² + t²)⁻¹ dt = π/a` for `a > 0`. -/
theorem integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹ := by
  have e : (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) = fun t => (a ^ 2)⁻¹ * (1 + (t / a) ^ 2)⁻¹ := by
    funext t; field_simp
  rw [e]
  exact (integrable_inv_one_add_sq.comp_div ha.ne').const_mul _

theorem integral_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹ = Real.pi / a := by
  have e : (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) = fun t => (a ^ 2)⁻¹ * (1 + (t / a) ^ 2)⁻¹ := by
    funext t; field_simp
  rw [e, integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  field_simp

end ZimmertWeight

namespace MetrizedLattice

open ZimmertWeight

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
theorem covolume_pos : 0 < Λ.covolume := by
  rw [Λ.covolume_eq_covolume_image]
  exact ZLattice.covolume_pos _ _

/-- `H(s) = Ξ_{Λ^∨}(s) - V/(s - r) + 1/s`, `V = vol(Λ)`: an entire function (proof of
[KKOY, Lemma 8.4]). -/
def dualXiReg (s : ℂ) : ℂ :=
  Λ.dual.xi s - Λ.covolume / (s - Module.finrank K W) + 1 / s

theorem dual_xi_eq (s : ℂ) :
    Λ.dual.xi s = Λ.dualXiReg s + Λ.covolume / (s - Module.finrank K W) - 1 / s := by
  unfold dualXiReg; ring

theorem dualXiReg_eq (s : ℂ) : Λ.dualXiReg s = Λ.dual.xi s -
    (Λ.dual.covolume : ℂ)⁻¹ / (s - Module.finrank K (Module.Dual K W)) + 1 / s := by
  rw [covolume_dual, Subspace.dual_finrank_eq, dualXiReg, Complex.ofReal_inv, inv_inv]

theorem differentiable_dualXiReg : Differentiable ℂ Λ.dualXiReg := by
  rw [show Λ.dualXiReg = _ from funext Λ.dualXiReg_eq]
  exact Λ.dual.differentiable_xi_sub_poles

theorem bounded_dualXiReg (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Λ.dualXiReg s‖ ≤ C := by
  obtain ⟨C, hC⟩ := Λ.dual.bounded_xi_sub_poles a b
  exact ⟨C, fun s h1 h2 => (Λ.dualXiReg_eq s).symm ▸ hC s h1 h2⟩

/-- The integrand `J(s) = Ξ_{Λ^∨}(s) R(s) ((Y/√π)^s / Γ((r + s)/2 + η))^d` of the proof of
[KKOY, Lemma 8.4]. -/
def zimmertIntegrand (β η Y : ℝ) (s : ℂ) : ℂ :=
  Λ.dual.xi s * weight β η s * shiftFactor (Module.finrank K W) η Y (Module.finrank ℚ K) s

theorem zimmertIntegrand_def (β η Y : ℝ) (s : ℂ) : Λ.zimmertIntegrand β η Y s =
    Λ.dual.xi s * weight β η s * shiftFactor (Module.finrank K W) η Y (Module.finrank ℚ K) s :=
  (rfl)

theorem zimmertIntegrand_eq (β η Y : ℝ) (s : ℂ) : Λ.zimmertIntegrand β η Y s =
    (Λ.dualXiReg s + Λ.covolume / (s - Module.finrank K W) - 1 / s) * weight β η s *
      shiftFactor (Module.finrank K W) η Y (Module.finrank ℚ K) s := by
  rw [zimmertIntegrand, dual_xi_eq]

variable {β η Y : ℝ}

/-- `J` is holomorphic on `Re s ≥ -η` away from `0`, `r` and `-β`. -/
theorem differentiableAt_zimmertIntegrand (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) {s : ℂ} (hs : -η ≤ s.re) (h0 : s ≠ 0) (hr : s ≠ Module.finrank K W)
    (hb : s ≠ -β) : DifferentiableAt ℂ (Λ.zimmertIntegrand β η Y) s := by
  rw [show Λ.zimmertIntegrand β η Y = _ from funext (Λ.zimmertIntegrand_eq β η Y)]
  obtain ⟨h2, h3⟩ := add_two_mul_ne_zero hβ hβη hs
  have h1 : s + β ≠ 0 := fun h => hb (eq_neg_of_add_eq_zero_left h)
  refine ((((Λ.differentiable_dualXiReg s).add ?_).sub ?_).mul
    (differentiableAt_weight h1 h2 h3)).mul (differentiable_shiftFactor hY s)
  · exact (differentiableAt_const _).div (by fun_prop) (sub_ne_zero.2 hr)
  · exact (differentiableAt_const _).div differentiableAt_id h0

/-- The simple pole of `J` at `r`, with residue `V R(r) E(r)`. -/
theorem zimmertIntegrand_pole_rank (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) (hr : 1 ≤ Module.finrank K W) :
    ∃ g : ℂ → ℂ, ContinuousAt g (Module.finrank K W) ∧
      ∀ᶠ s in 𝓝[≠] (Module.finrank K W : ℂ), Λ.zimmertIntegrand β η Y s =
        Λ.covolume * weight β η (Module.finrank K W) *
            shiftFactor (Module.finrank K W) η Y (Module.finrank ℚ K) (Module.finrank K W) /
          (s - Module.finrank K W) + g s := by
  set r := Module.finrank K W
  set E := shiftFactor r η Y (Module.finrank ℚ K)
  set F : ℂ → ℂ := fun s => weight β η s * E s
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hη : 0 < η := hβ.trans hβη
  have hrs : -η ≤ (r : ℂ).re := by simp; linarith
  obtain ⟨h2, h3⟩ := add_two_mul_ne_zero hβ hβη hrs
  have h1 : (r : ℂ) + β ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hF : DifferentiableAt ℂ F r :=
    (differentiableAt_weight h1 h2 h3).mul (differentiable_shiftFactor hY _)
  refine ⟨fun s => (Λ.dualXiReg s - 1 / s) * F s + Λ.covolume * dslope F r s, ?_, ?_⟩
  · refine ContinuousAt.add (ContinuousAt.mul ?_ hF.continuousAt)
      (continuousAt_const.mul (continuousAt_dslope_same.2 hF))
    exact (Λ.differentiable_dualXiReg ).continuous.continuousAt.sub
      (continuousAt_const.div continuousAt_id hr0)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hsr : s - r ≠ 0 := sub_ne_zero.2 hs
    rw [zimmertIntegrand_eq, dslope_of_ne _ hs, slope_def_field]
    simp only [F, E, r]
    field_simp
    ring

/-- The simple pole of `J` at `-β`: `J(s) = φ(s)/(s + β)` with `φ` holomorphic at `-β`. -/
theorem zimmertIntegrand_pole_neg (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) (hr : 1 ≤ Module.finrank K W) :
    ∃ g : ℂ → ℂ, ContinuousAt g (-β) ∧
      ∀ᶠ s in 𝓝[≠] (-(β : ℂ)), Λ.zimmertIntegrand β η Y s =
        Λ.dual.xi (-β) * (-β / ((-β + 2 * η) * (-β + 2 * η - β))) *
            shiftFactor (Module.finrank K W) η Y (Module.finrank ℚ K) (-β) /
          (s - -β) + g s := by
  set r := Module.finrank K W
  set E := shiftFactor r η Y (Module.finrank ℚ K)
  set φ : ℂ → ℂ := fun s => (Λ.dualXiReg s + Λ.covolume / (s - r) - 1 / s) *
    (s / ((s + 2 * η) * (s + 2 * η - β))) * E s
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hη : 0 < η := hβ.trans hβη
  have hb0 : (-(β : ℂ)) ≠ 0 := by simpa using hβ.ne'
  have hbr : (-(β : ℂ)) - r ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hbs : -η ≤ (-(β : ℂ)).re := by simp; linarith
  obtain ⟨h2, h3⟩ := add_two_mul_ne_zero hβ hβη hbs
  have hφ : DifferentiableAt ℂ φ (-β) := by
    refine ((((Λ.differentiable_dualXiReg _).add ?_).sub ?_).mul ?_).mul
      (differentiable_shiftFactor hY _)
    · exact (differentiableAt_const _).div (by fun_prop) hbr
    · exact (differentiableAt_const _).div differentiableAt_id hb0
    · exact differentiableAt_id.div (by fun_prop) (mul_ne_zero h2 h3)
  have hJ : ∀ s, Λ.zimmertIntegrand β η Y s = φ s / (s - -β) := by
    intro s
    have hw : weight β η s = s / ((s + 2 * η) * (s + 2 * η - β)) / (s - -β) := by
      rw [weight_def, sub_neg_eq_add, div_div]
      congr 1
      ring
    rw [zimmertIntegrand_eq, hw]
    simp only [φ, E, r]
    ring
  have hφb : φ (-β) = Λ.dual.xi (-β) * (-β / ((-β + 2 * η) * (-β + 2 * η - β))) * E (-β) := by
    simp only [φ]; rw [← dual_xi_eq]
  refine ⟨dslope φ (-β), continuousAt_dslope_same.2 hφ, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsb : s - -β ≠ 0 := sub_ne_zero.2 hs
  rw [hJ, ← hφb, dslope_of_ne _ hs, slope_def_field]
  field_simp
  ring

/-- `J` has a removable singularity at `0`: the zero of `R` cancels the pole of `Ξ_{Λ^∨}`. -/
theorem zimmertIntegrand_pole_zero (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) (hr : 1 ≤ Module.finrank K W) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), Λ.zimmertIntegrand β η Y s = 0 / (s - 0) + g s := by
  set r := Module.finrank K W
  set E := shiftFactor r η Y (Module.finrank ℚ K)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hη : 0 < η := hβ.trans hβη
  have h0r : (0 : ℂ) - r ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h0s : -η ≤ (0 : ℂ).re := by simp; linarith
  obtain ⟨h2, h3⟩ := add_two_mul_ne_zero hβ hβη h0s
  have h1 : (0 : ℂ) + β ≠ 0 := by simpa using hβ.ne'
  refine ⟨fun s => (Λ.dualXiReg s + Λ.covolume / (s - r)) * weight β η s * E s -
    E s / ((s + β) * (s + 2 * η) * (s + 2 * η - β)), ?_, ?_⟩
  · have hE := (differentiable_shiftFactor (r := r) (η := η) (d := Module.finrank ℚ K)
      hY).continuous.continuousAt (x := 0)
    refine ContinuousAt.sub (ContinuousAt.mul (ContinuousAt.mul ?_
      (differentiableAt_weight h1 h2 h3).continuousAt) hE) (hE.div (by fun_prop)
        (mul_ne_zero (mul_ne_zero h1 h2) h3))
    exact (Λ.differentiable_dualXiReg ).continuous.continuousAt.add
      (continuousAt_const.div (by fun_prop) h0r)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    rw [zimmertIntegrand_eq, weight_def, zero_div, zero_add]
    field_simp
    ring

/-- On the strip `-η ≤ Re s ≤ 2r`, `J` grows at most exponentially in `|Im s|` where
`|Im s| ≥ 1`: `H`, `V/(s - r)` and `1/s` are bounded there, `|R(s)| ≤ |s|`, `|(Y/√π)^s|` is
bounded, and `1/Γ` grows at most exponentially (`Formalization.exists_norm_inv_Gamma_le`). -/
theorem zimmertIntegrand_growth (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) :
    ∃ C c₀ : ℝ, ∀ s : ℂ, -η ≤ s.re → s.re ≤ 2 * (Module.finrank K W : ℝ) → 1 ≤ |s.im| →
      ‖Λ.zimmertIntegrand β η Y s‖ ≤ C * Real.exp (c₀ * |s.im|) := by
  set r := Module.finrank K W
  set d := Module.finrank ℚ K
  have hη : 0 < η := hβ.trans hβη
  obtain ⟨CH, hCH⟩ := Λ.bounded_dualXiReg (-η) (2 * r)
  obtain ⟨CΓ, cΓ, hΓ⟩ := exists_norm_inv_Gamma_le (((r : ℝ) - η) / 2 + η)
    (((r : ℝ) + 2 * r) / 2 + η)
  set y := Y / Real.sqrt Real.pi
  have hy : 0 < y := sqrtPi_div_pos hY
  set V := Λ.covolume
  have hV := Λ.covolume_pos
  set M : ℝ := 2 * r + η
  have hM : 0 ≤ M := by positivity
  set Cy : ℝ := y ^ (-η) + y ^ (2 * (r : ℝ))
  refine ⟨(|CH| + V + 1) * (M + 1) * (Cy * |CΓ|) ^ d, 1 + d * |cΓ| / 2,
    fun s hs1 hs2 him => ?_⟩
  have him0 : 0 ≤ |s.im| := abs_nonneg _
  -- the first factor
  have hX : ‖Λ.dualXiReg s + V / (s - r) - 1 / s‖ ≤ |CH| + V + 1 := by
    have h1 : 1 ≤ ‖s - r‖ := him.trans (by simpa using Complex.abs_im_le_norm (s - r))
    have h2 : 1 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
    have e1 : ‖(V : ℂ) / (s - r)‖ ≤ V := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hV.le]
      exact div_le_self hV.le h1
    have e2 : ‖(1 : ℂ) / s‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    calc ‖Λ.dualXiReg s + V / (s - r) - 1 / s‖
        ≤ ‖Λ.dualXiReg s‖ + ‖(V : ℂ) / (s - r)‖ + ‖(1 : ℂ) / s‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ |CH| + V + 1 := by
          gcongr
          exact (hCH s hs1 hs2).trans (le_abs_self _)
  -- the weight
  have hw : ‖weight β η s‖ ≤ (M + 1) * Real.exp |s.im| := by
    refine (norm_weight_le_norm him).trans ((Complex.norm_le_abs_re_add_abs_im s).trans ?_)
    have hre : |s.re| ≤ M := by
      rw [abs_le]; constructor <;> simp only [M] <;> linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have := Real.add_one_le_exp |s.im|
    nlinarith
  -- the factor `E`
  have hE : ‖shiftFactor r η Y d s‖ ≤ (Cy * |CΓ|) ^ d * Real.exp (d * |cΓ| / 2 * |s.im|) := by
    rw [norm_shiftFactor hY]
    have hyre : y ^ s.re ≤ Cy := by
      rcases le_total y 1 with h | h
      · exact (Real.rpow_le_rpow_of_exponent_ge hy h hs1).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))
      · exact (Real.rpow_le_rpow_of_exponent_le h hs2).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
    have hz := hΓ (((r : ℂ) + s) / 2 + η) (by simp; linarith) (by simp; linarith)
    have hzim : (((r : ℂ) + s) / 2 + η).im = s.im / 2 := by simp
    rw [hzim, abs_div, abs_two] at hz
    have hz' : ‖(Complex.Gamma (((r : ℂ) + s) / 2 + η))⁻¹‖ ≤
        |CΓ| * Real.exp (|cΓ| / 2 * |s.im|) := by
      refine hz.trans ?_
      calc CΓ * Real.exp (cΓ * (|s.im| / 2)) ≤ |CΓ| * Real.exp (cΓ * (|s.im| / 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |CΓ| * Real.exp (|cΓ| / 2 * |s.im|) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
            have := le_abs_self cΓ
            nlinarith
    calc (y ^ s.re * ‖(Complex.Gamma (((r : ℂ) + s) / 2 + η))⁻¹‖) ^ d
        ≤ (Cy * (|CΓ| * Real.exp (|cΓ| / 2 * |s.im|))) ^ d := by
          gcongr
      _ = (Cy * |CΓ|) ^ d * Real.exp (d * |cΓ| / 2 * |s.im|) := by
          rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]
          ring_nf
  rw [zimmertIntegrand_eq, norm_mul, norm_mul]
  calc ‖Λ.dualXiReg s + V / (s - r) - 1 / s‖ * ‖weight β η s‖ * ‖shiftFactor r η Y d s‖
      ≤ (|CH| + V + 1) * ((M + 1) * Real.exp |s.im|) *
          ((Cy * |CΓ|) ^ d * Real.exp (d * |cΓ| / 2 * |s.im|)) := by
        gcongr
    _ = (|CH| + V + 1) * (M + 1) * (Cy * |CΓ|) ^ d * Real.exp ((1 + d * |cΓ| / 2) * |s.im|) := by
        rw [show (1 + d * |cΓ| / 2) * |s.im| = |s.im| + d * |cΓ| / 2 * |s.im| by ring,
          Real.exp_add]
        ring

/-- `J` is continuous on vertical lines avoiding its poles. -/
theorem continuous_zimmertIntegrand_vertical (hβ : 0 < β)
    (hβη : β < η) (hY : 0 < Y) {x : ℝ} (hx : -η ≤ x) (hx0 : x ≠ 0)
    (hxr : x ≠ Module.finrank K W) (hxb : x ≠ -β) :
    Continuous fun t : ℝ => Λ.zimmertIntegrand β η Y (x + t * I) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hre : ((x : ℂ) + t * I).re = x := by simp
  refine ((Λ.differentiableAt_zimmertIntegrand hβ hβη hY (by rw [hre]; exact hx)
    ?_ ?_ ?_).continuousAt).comp (by fun_prop)
  · intro h; have := congrArg Complex.re h; rw [hre] at this; exact hx0 (by simpa using this)
  · intro h; have := congrArg Complex.re h; rw [hre] at this; exact hxr (by simpa using this)
  · intro h; have := congrArg Complex.re h; rw [hre] at this; exact hxb (by simpa using this)

end MetrizedLattice

end Formalization
