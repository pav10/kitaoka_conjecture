/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ZimmertContour
public import KitaokaConjecture.Analytic.ZetaMellin
public import KitaokaConjecture.Analytic.ZimmertPositivity
public import KitaokaConjecture.Analytic.ContourShift
public import KitaokaConjecture.Analytic.ThetaAverageProperties
-- `zimmertIntegrand_eq_tsum` needs the defining series of `MetrizedLattice.zeta`.
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Boundary estimates for the Zimmert contour shift

For [KKOY, Lemma 8.4], the complex identity (8.5) expresses `J(s)` in terms of `Z_Λ(r - s)`
for `Re s < 0`; the left-line estimates give integrability on `Re s = -η`. On `Re s = 2r`,
(8.1) and termwise integration give integrability and nonnegativity of the real part of the
integral, using [KKOY, Lemma 8.3]. The residue-sum computation gives the final bound.
-/

public section

noncomputable section

open NumberField Complex MeasureTheory Filter Topology Set

namespace Formalization

namespace ZimmertWeight

variable {r : ℕ} {β η Y : ℝ} {d : ℕ}

/-- `|R(s) (Γ(s/2)/Γ(s/2 + λ))^d X^s| = |R(s) (Γ(s/2)/Γ(s/2 + λ))^d| X^{Re s}`. -/
theorem norm_positivityIntegrand {X : ℝ} (hX : 0 < X) (s : ℂ) :
    ‖positivityIntegrand r β η d X s‖ = ‖positivityIntegrand r β η d 1 s‖ * X ^ s.re := by
  rw [positivityIntegrand_def, positivityIntegrand_def, Complex.ofReal_one, Complex.one_cpow,
    mul_one, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]

/-- For `a > 0`, `(a : ℂ)^s = exp(log a · s)`. -/
theorem ofReal_cpow_eq_exp {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (a : ℂ) ^ s = Complex.exp (Real.log a * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha.ne'), Complex.ofReal_log ha.le]

/-- `((Y/√π)^s / π^{s/2})^d p^{-s} = ((Y/π)^d / p)^s` for `Y, p > 0`. -/
theorem cpow_identity (hY : 0 < Y) {p : ℝ} (hp : 0 < p) (s : ℂ) :
    ((((Y / Real.sqrt Real.pi : ℝ) : ℂ) ^ s / (Real.pi : ℂ) ^ (s / 2)) ^ d) * (p : ℂ) ^ (-s) =
      ((((Y / Real.pi) ^ d / p : ℝ)) : ℂ) ^ s := by
  have hπ := Real.pi_pos
  have hy := sqrtPi_div_pos hY
  rw [ofReal_cpow_eq_exp hy, ofReal_cpow_eq_exp hπ, ofReal_cpow_eq_exp hp,
    ofReal_cpow_eq_exp (by positivity), ← Complex.exp_sub, ← Complex.exp_nat_mul,
    ← Complex.exp_add, Real.log_div (by positivity) hp.ne', Real.log_pow,
    Real.log_div hY.ne' hπ.ne', Real.log_div hY.ne' (Real.sqrt_pos.2 hπ).ne',
    Real.log_sqrt hπ.le]
  congr 1
  push_cast
  ring

/-- The final computation of the proof of [KKOY, Lemma 8.4]: if the sum of the residues
`V R(r) ((Y/√π)^r/Γ(r + η))^d` and
`-κ V (Γ((r+β)/2)/(2π^{(r+β)/2}))^d ((Y/√π)^{-β}/Γ((r-β)/2+η))^d Z` and of the bound
`V ((Y/√π)^{-η}/(2π^{(r+η)/2}))^d Z / (2(η - β))` for the integral over `Re s = -η` is
nonnegative, then `Z ≤ R(r)/((1 - τ_d) κ) (2 Y^{r+β}/(Γ(r + η) T(-β)))^d`. -/
theorem le_of_residue_sum_nonneg (hr : 1 ≤ r) (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y)
    {V Z : ℝ} (hV : 0 < V) (hτ : tau r β η Y d < 1)
    (h : 0 ≤ V * weightReal β η r *
          ((Y / Real.sqrt Real.pi) ^ (r : ℝ) * (Real.Gamma (r + η))⁻¹) ^ d +
        V * Z * (-β / ((2 * η - β) * (2 * η - 2 * β))) *
          ((Real.Gamma (((r : ℝ) + β) / 2) / (2 * Real.pi ^ (((r : ℝ) + β) / 2))) ^ d *
            ((Y / Real.sqrt Real.pi) ^ (-β) * (Real.Gamma (((r : ℝ) - β) / 2 + η))⁻¹) ^ d) +
        V * ((Y / Real.sqrt Real.pi) ^ (-η) / (2 * Real.pi ^ (((r : ℝ) + η) / 2))) ^ d * Z /
          (2 * (η - β))) :
    Z ≤ weightReal β η r / ((1 - tau r β η Y d) * residue β η) *
      (2 * Y ^ ((r : ℝ) + β) / (Real.Gamma (r + η) * gammaRatioAt r β η)) ^ d := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hη : 0 < η := hβ.trans hβη
  have hπ := Real.pi_pos
  have hs := Real.sqrt_pos.2 hπ
  have hu : 0 < ((r : ℝ) + β) / 2 := by positivity
  have hv : 0 < ((r : ℝ) - β) / 2 + η := by linarith
  have hw : 0 < (r : ℝ) + η := by positivity
  have hGu := Real.Gamma_pos_of_pos hu
  have hGv := Real.Gamma_pos_of_pos hv
  have hGw := Real.Gamma_pos_of_pos hw
  have hT : 0 < gammaRatioAt r β η := by
    rw [gammaRatioAt_def]
    exact div_pos hGu hGv
  have hκ : 0 < residue β η := by
    rw [residue_def]
    have : 0 < η - β := by linarith
    have : 0 < 2 * η - β := by linarith
    positivity
  set Q : ℝ := Real.pi ^ ((r : ℝ) / 2)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hπ _
  set A : ℝ := 2 * Q
  have hA : 0 < A := by positivity
  -- `(Y/√π)^x = Y^x / π^{x/2}` and `π^{(r+x)/2} = Q π^{x/2}`
  have hy : ∀ x : ℝ, (Y / Real.sqrt Real.pi) ^ x = Y ^ x / Real.pi ^ (x / 2) := fun x => by
    rw [Real.div_rpow hY.le hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hπ.le]
    ring_nf
  have hπadd : ∀ x : ℝ, Real.pi ^ (((r : ℝ) + x) / 2) = Q * Real.pi ^ (x / 2) := fun x => by
    rw [← Real.rpow_add hπ]; ring_nf
  have hYb := Real.rpow_pos_of_pos hY (-β)
  have hYr := Real.rpow_pos_of_pos hY (r : ℝ)
  have hYe := Real.rpow_pos_of_pos hY (-η)
  have hpb := Real.rpow_pos_of_pos hπ (-β / 2)
  have hpe := Real.rpow_pos_of_pos hπ (-η / 2)
  have hpb' := Real.rpow_pos_of_pos hπ (β / 2)
  have hpe' := Real.rpow_pos_of_pos hπ (η / 2)
  set B₁ : ℝ := (2 * Y ^ (r : ℝ) / Real.Gamma (r + η)) ^ d
  set C₂ : ℝ := (gammaRatioAt r β η * Y ^ (-β)) ^ d
  set D₃ : ℝ := (Y ^ (-η)) ^ d
  have hC₂ : 0 < C₂ := by positivity
  have e1 : ((Y / Real.sqrt Real.pi) ^ (r : ℝ) * (Real.Gamma (r + η))⁻¹) ^ d = B₁ / A ^ d := by
    rw [← div_pow, hy, show (r : ℝ) / 2 = (r : ℝ) / 2 from rfl]
    congr 1
    simp only [A, Q]
    field_simp
  have e2 : (Real.Gamma (((r : ℝ) + β) / 2) / (2 * Real.pi ^ (((r : ℝ) + β) / 2))) ^ d *
      ((Y / Real.sqrt Real.pi) ^ (-β) * (Real.Gamma (((r : ℝ) - β) / 2 + η))⁻¹) ^ d =
        C₂ / A ^ d := by
    rw [← mul_pow, ← div_pow, hy, hπadd, show -β / 2 = -(β / 2) by ring,
      Real.rpow_neg hπ.le]
    congr 1
    simp only [A, gammaRatioAt_def]
    field_simp
  have e3 : ((Y / Real.sqrt Real.pi) ^ (-η) / (2 * Real.pi ^ (((r : ℝ) + η) / 2))) ^ d =
      D₃ / A ^ d := by
    rw [← div_pow, hy, hπadd, show -η / 2 = -(η / 2) by ring, Real.rpow_neg hπ.le]
    congr 1
    simp only [A]
    field_simp
  have e4 : -β / ((2 * η - β) * (2 * η - 2 * β)) = -residue β η := by
    rw [residue_def]
    have : 0 < η - β := by linarith
    have : 0 < 2 * η - β := by linarith
    field_simp
  have e5 : tau r β η Y d * residue β η * C₂ = D₃ / (2 * (η - β)) := by
    rw [tau_def, residue_def]
    simp only [C₂, D₃]
    have h1 : 0 < η - β := by linarith
    have h2 : 0 < 2 * η - β := by linarith
    have hYbe : Y ^ (β - η) * Y ^ (-β) = Y ^ (-η) := by
      rw [← Real.rpow_add hY]; ring_nf
    rw [← hYbe, mul_pow, mul_pow, div_pow]
    field_simp
  have e6 : (2 * Y ^ ((r : ℝ) + β) / (Real.Gamma (r + η) * gammaRatioAt r β η)) ^ d = B₁ / C₂ := by
    simp only [B₁, C₂]
    rw [← div_pow]
    congr 1
    rw [Real.rpow_add hY, Real.rpow_neg hY.le]
    have := Real.rpow_pos_of_pos hY β
    field_simp
  rw [e1, e2, e3, e4] at h
  have h' : 0 ≤ V / A ^ d * (weightReal β η r * B₁ - residue β η * C₂ * Z +
      D₃ * Z / (2 * (η - β))) := by
    convert h using 1; ring
  have h'' := nonneg_of_mul_nonneg_right (by rwa [mul_comm] at h') (by positivity :
    0 < V / A ^ d)
  have key : (1 - tau r β η Y d) * residue β η * C₂ * Z ≤ weightReal β η r * B₁ := by
    have : D₃ * Z / (2 * (η - β)) = tau r β η Y d * residue β η * C₂ * Z := by
      rw [e5]; ring
    nlinarith
  have hpos : 0 < (1 - tau r β η Y d) * residue β η * C₂ := by
    have : 0 < 1 - tau r β η Y d := by linarith
    positivity
  rw [e6, div_mul_div_comm, le_div_iff₀ hpos]
  linarith [key]

end ZimmertWeight

namespace MetrizedLattice

open ZimmertWeight

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

variable {β η Y : ℝ}

/-- Equation (8.5) in [KKOY, proof of Lemma 8.4]: on `Re s < 0`,
`J(s) = (V / (2π^{r/2})^d) R(s) (Y^s T(s))^d Z_Λ(r - s)`.
At the poles of `R`, both expressions use Lean's totalized division. -/
theorem zimmertIntegrand_eq_left (hY : 0 < Y) {s : ℂ}
    (hs : s.re < 0) :
    Λ.zimmertIntegrand β η Y s =
      (Λ.covolume : ℂ) /
        (2 * ((Real.pi ^ ((Module.finrank K W : ℝ) / 2) : ℝ) : ℂ)) ^ Module.finrank ℚ K *
        weight β η s * ((Y : ℂ) ^ s * gammaRatio (Module.finrank K W) η s) ^ Module.finrank ℚ K *
        Λ.zeta (Module.finrank K W - s) := by
  set r := Module.finrank K W
  set d := Module.finrank ℚ K
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hr : s ≠ (r : ℂ) := by
    intro h
    exact (not_lt_of_ge hr0) (by simpa [h] using hs)
  have hre : (r : ℝ) < ((r : ℂ) - s).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hxi := Λ.xi_dual h0 hr
  rw [Λ.xi_eq_xiIntegral hre, (Λ.xiIntegral_eq_gamma_mul_zeta hre).2.2] at hxi
  have hπ := Real.pi_pos
  have hscale : ((Y / Real.sqrt Real.pi : ℝ) : ℂ) ^ s / (Real.pi : ℂ) ^ ((r - s) / 2) =
      (Y : ℂ) ^ s / ((Real.pi ^ ((r : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hπ.le, ofReal_cpow_eq_exp (sqrtPi_div_pos hY),
      ofReal_cpow_eq_exp hπ, ofReal_cpow_eq_exp hY, ofReal_cpow_eq_exp hπ,
      ← Complex.exp_sub, ← Complex.exp_sub,
      Real.log_div hY.ne' (Real.sqrt_pos.2 hπ).ne', Real.log_sqrt hπ.le]
    congr 1
    push_cast
    ring
  let a := Gamma (((r : ℂ) - s) / 2) / (2 * (Real.pi : ℂ) ^ (((r : ℂ) - s) / 2))
  let b := ((Y / Real.sqrt Real.pi : ℝ) : ℂ) ^ s * (Gamma (((r : ℂ) + s) / 2 + η))⁻¹
  have hab : a * b = ((Y : ℂ) ^ s * gammaRatio r η s) /
      (2 * ((Real.pi ^ ((r : ℝ) / 2) : ℝ) : ℂ)) := by
    have rearrange (G P X H : ℂ) : G / (2 * P) * (X * H⁻¹) = X / P * (G / H) / 2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      a * b = (((Y / Real.sqrt Real.pi : ℝ) : ℂ) ^ s / (Real.pi : ℂ) ^ ((r - s) / 2)) *
          gammaRatio r η s / 2 := by rw [gammaRatio_def]; exact rearrange _ _ _ _
      _ = _ := by rw [hscale, div_mul_eq_mul_div, div_div, mul_comm _ (2 : ℂ)]
  rw [zimmertIntegrand_def, hxi, shiftFactor_def]
  change (Λ.covolume : ℂ) * (a ^ d * Λ.zeta (r - s)) * weight β η s * b ^ d = _
  calc
    _ = (Λ.covolume : ℂ) * weight β η s * (a * b) ^ d * Λ.zeta (r - s) := by
      rw [mul_pow a b]
      ac_rfl
    _ = _ := by rw [hab, div_pow]; simp only [div_eq_mul_inv]; ac_rfl

/-- On the line `s = -η + it`, (8.2) and (8.1) give
`|J(s)| = V ((Y/√π)^{-η} / (2 π^{(r+η)/2}))^d |Z_Λ(r - s)| / ((η - β)² + t²)`: the two gamma
factors `Γ((r - s)/2)` and `Γ((r + s)/2 + η)` are complex conjugate, so `|T(s)| = 1`. -/
theorem norm_zimmertIntegrand_left (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) (t : ℝ) :
    ‖Λ.zimmertIntegrand β η Y ((-η : ℝ) + t * I)‖ = Λ.covolume *
      ((Y / Real.sqrt Real.pi) ^ (-η) /
        (2 * Real.pi ^ (((Module.finrank K W : ℝ) + η) / 2))) ^ Module.finrank ℚ K *
      ‖Λ.zeta (Module.finrank K W - ((-η : ℝ) + t * I))‖ * ((η - β) ^ 2 + t ^ 2)⁻¹ := by
  have hη : 0 < η := hβ.trans hβη
  have hr0 : (0 : ℝ) ≤ Module.finrank K W := Nat.cast_nonneg _
  set s : ℂ := ((-η : ℝ) : ℂ) + t * I with hs_def
  have hsre : s.re = -η := by simp [s]
  have h0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre; linarith
  have hr : s ≠ Module.finrank K W := fun h => by
    rw [h] at hsre; simp at hsre; linarith
  have hre : (Module.finrank K W : ℝ) < ((Module.finrank K W : ℂ) - s).re := by
    simp [hsre]; linarith
  have hxi := Λ.xi_dual h0 hr
  rw [Λ.xi_eq_xiIntegral hre, (Λ.xiIntegral_eq_gamma_mul_zeta hre).2.2] at hxi
  have hzval : ((Module.finrank K W : ℂ) + s) / 2 + η =
      ((((Module.finrank K W : ℝ) + η) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    simp only [s]; push_cast; ring
  have hz : ((Module.finrank K W : ℂ) - s) / 2 =
      (starRingEnd ℂ) (((Module.finrank K W : ℂ) + s) / 2 + η) := by
    rw [hzval, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    simp only [s]; push_cast; ring
  have hzre : 0 < (((Module.finrank K W : ℂ) + s) / 2 + η).re := by
    rw [hzval]; simp; linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hzre
  have hGn : ‖Complex.Gamma (((Module.finrank K W : ℂ) - s) / 2)‖ =
      ‖Complex.Gamma (((Module.finrank K W : ℂ) + s) / 2 + η)‖ := by
    rw [hz, Complex.Gamma_conj, Complex.norm_conj]
  have hGpos := norm_pos_iff.2 hG
  have hπre : (((Module.finrank K W : ℂ) - s) / 2).re = ((Module.finrank K W : ℝ) + η) / 2 := by
    simp [hsre]
  rw [zimmertIntegrand_def, hxi, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_div,
    norm_mul, Complex.norm_two, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hπre, hGn,
    Complex.norm_real, Real.norm_of_nonneg Λ.covolume_pos.le, norm_weight_left hβ hβη t,
    norm_shiftFactor hY, hsre, norm_inv]
  have hπ : 0 < Real.pi ^ (((Module.finrank K W : ℝ) + η) / 2) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  simp only [div_pow, mul_pow, inv_pow]
  generalize ‖Complex.Gamma (((Module.finrank K W : ℂ) + s) / 2 + η)‖ = g at hGpos ⊢
  field_simp

/-- The summability of `p(x)^{-s}` for real `s > r`, from [KKOY, Lemma 8.1]. -/
theorem summable_orbitProdNorm_rpow {s : ℝ}
    (hs : (Module.finrank K W : ℝ) < s) :
    Summable fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors =>
      Λ.orbitProdNorm o ^ (-s) := by
  have h := (Λ.xiIntegral_eq_gamma_mul_zeta (s := (s : ℂ)) (by simpa using hs)).2.1
  have hs0 : s ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg _) hs).ne'
  refine h.congr fun o => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg (Λ.orbitProdNorm_nonneg o) (by simpa using hs0)]
  simp

/-- On the line `Re s = -η`, `|J(s)| ≤ V ((Y/√π)^{-η} / (2 π^{(r+η)/2}))^d Z_Λ(r + β) /
((η - β)² + t²)` if `m(Λ) ≥ 1`, since `Z_Λ` is nonincreasing on `(r, ∞)`. -/
theorem norm_zimmertIntegrand_left_le (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) (hm : 1 ≤ Λ.minimum) (t : ℝ) :
    ‖Λ.zimmertIntegrand β η Y ((-η : ℝ) + t * I)‖ ≤ Λ.covolume *
      ((Y / Real.sqrt Real.pi) ^ (-η) /
        (2 * Real.pi ^ (((Module.finrank K W : ℝ) + η) / 2))) ^ Module.finrank ℚ K *
      Λ.zetaReal (Module.finrank K W + β) * ((η - β) ^ 2 + t ^ 2)⁻¹ := by
  have hη : 0 < η := hβ.trans hβη
  rw [Λ.norm_zimmertIntegrand_left hβ hβη hY t]
  set s : ℂ := (Module.finrank K W : ℂ) - ((-η : ℝ) + t * I)
  have hsre : s.re = Module.finrank K W + η := by simp [s]
  have hre : (Module.finrank K W : ℝ) < s.re := by rw [hsre]; linarith
  have hZ := Λ.norm_zeta_le (s := s) (by rw [hsre]; positivity)
    (Λ.xiIntegral_eq_gamma_mul_zeta hre).2.1
  rw [hsre] at hZ
  have hZ' := Λ.zetaReal_le_of_le hm (s := Module.finrank K W + β)
    (s' := Module.finrank K W + η) (by linarith)
    (Λ.summable_orbitProdNorm_rpow (by linarith))
  have hy := sqrtPi_div_pos hY
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZ.trans hZ') ?_)
    (by positivity)
  exact mul_nonneg Λ.covolume_pos.le
    (pow_nonneg (div_nonneg (Real.rpow_nonneg hy.le _) (by positivity)) _)

theorem integrable_zimmertIntegrand_left (hβ : 0 < β) (hβη : β < η)
    (hY : 0 < Y) (hm : 1 ≤ Λ.minimum) :
    Integrable fun t : ℝ => Λ.zimmertIntegrand β η Y ((-η : ℝ) + t * I) := by
  have hη : 0 < η := hβ.trans hβη
  have hcont := Λ.continuous_zimmertIntegrand_vertical hβ hβη hY (x := -η) le_rfl
    (by linarith) (by linarith [(Nat.cast_nonneg (Module.finrank K W) : (0 : ℝ) ≤ _)])
    (by linarith)
  refine ((integrable_inv_sq_add_sq (a := η - β) (by linarith)).const_mul
    (Λ.covolume * ((Y / Real.sqrt Real.pi) ^ (-η) /
      (2 * Real.pi ^ (((Module.finrank K W : ℝ) + η) / 2))) ^ Module.finrank ℚ K *
        Λ.zetaReal (Module.finrank K W + β))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  exact Λ.norm_zimmertIntegrand_left_le hβ hβη hY hm t

instance countable_orbitQuotient_dual :
    Countable (MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.dual.NonzeroVectors) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable (Module.Dual K W) :=
    (Module.finBasis K (Module.Dual K W)).equivFun.injective.countable
  exact inferInstanceAs (Countable (Quotient _))

/-- The term of `J` for the orbit of `ℓ ∈ Λ^∨ ∖ 0` (proof of [KKOY, Lemma 8.4]):
`(2^{1-d}/Reg_K) R(s) (Γ(s/2)/Γ(s/2 + λ))^d X_ℓ^s` with `X_ℓ = (Y/π)^d / p(ℓ)`, and `0` if
`p(ℓ) = 0`. -/
def zimmertTerm (β η Y : ℝ) (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.dual.NonzeroVectors)
    (s : ℂ) : ℂ :=
  ((2 / NumberField.Units.regulator K / 2 ^ Module.finrank ℚ K : ℝ) : ℂ) *
    if 0 < Λ.dual.orbitProdNorm o then
      positivityIntegrand (Module.finrank K W) β η (Module.finrank ℚ K)
        ((Y / Real.pi) ^ Module.finrank ℚ K / Λ.dual.orbitProdNorm o) s
    else 0

/-- (8.1) for `Λ^∨`: `J(s) = ∑_ℓ zimmertTerm ℓ s` for `Re s > r`. -/
theorem zimmertIntegrand_eq_tsum (hY : 0 < Y) {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) :
    Λ.zimmertIntegrand β η Y s = ∑' o, Λ.zimmertTerm β η Y o s := by
  have hs' : (Module.finrank K (Module.Dual K W) : ℝ) < s.re := by
    rw [Subspace.dual_finrank_eq]; exact hs
  have hs0 : -s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    linarith [(Nat.cast_nonneg (Module.finrank K W) : (0 : ℝ) ≤ _)]
  rw [zimmertIntegrand_def, Λ.dual.xi_eq_xiIntegral hs',
    (Λ.dual.xiIntegral_eq_gamma_mul_zeta hs').2.2, zeta, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun o => ?_
  rw [zimmertTerm]
  split_ifs with hp
  · rw [positivityIntegrand_def, ← cpow_identity hY hp, shiftFactor_def,
      show ((Module.finrank K W : ℂ) + s) / 2 + η =
        s / 2 + (((Module.finrank K W : ℝ) / 2 + η : ℝ) : ℂ) by push_cast; ring]
    have hR : (NumberField.Units.regulator K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (NumberField.Units.regulator_pos K).ne'
    have hπ : (Real.pi : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    push_cast
    simp only [div_pow, mul_pow, inv_pow]
    field_simp
  · have hp0 : Λ.dual.orbitProdNorm o = 0 :=
      le_antisymm (not_lt.1 hp) (Λ.dual.orbitProdNorm_nonneg o)
    rw [hp0, Complex.ofReal_zero, Complex.zero_cpow hs0]
    simp

/-- `∑_ℓ X_ℓ^{2r}` converges. -/
theorem summable_zimmertTerm_coeff (hY : 0 < Y)
    (hr : 1 ≤ Module.finrank K W) :
    Summable fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.dual.NonzeroVectors =>
      if 0 < Λ.dual.orbitProdNorm o then
        ((Y / Real.pi) ^ Module.finrank ℚ K / Λ.dual.orbitProdNorm o) ^
          (2 * (Module.finrank K W : ℝ))
      else 0 := by
  set X : ℝ := (Y / Real.pi) ^ Module.finrank ℚ K
  have hX : 0 < X := by have := Real.pi_pos; positivity
  have hr1 : (1 : ℝ) ≤ Module.finrank K W := by exact_mod_cast hr
  have hsum := Λ.dual.summable_orbitProdNorm_rpow (s := 2 * (Module.finrank K W : ℝ))
    (by rw [Subspace.dual_finrank_eq]; linarith)
  refine Summable.of_nonneg_of_le (fun o => ?_) (fun o => ?_) (hsum.mul_left (X ^ (2 *
    (Module.finrank K W : ℝ))))
  · split_ifs
    · exact Real.rpow_nonneg (div_nonneg hX.le (Λ.dual.orbitProdNorm_nonneg o)) _
    · exact le_rfl
  · split_ifs with hp
    · rw [Real.div_rpow hX.le hp.le, Real.rpow_neg hp.le, div_eq_mul_inv]
    · exact mul_nonneg (Real.rpow_nonneg hX.le _)
        (Real.rpow_nonneg (Λ.dual.orbitProdNorm_nonneg o) _)

/-- `‖zimmertTerm ℓ s‖` on the line `Re s = 2r`. -/
theorem norm_zimmertTerm (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.dual.NonzeroVectors)
    (hY : 0 < Y) {s : ℂ} (hs : s.re = 2 * (Module.finrank K W : ℝ)) :
    ‖Λ.zimmertTerm β η Y o s‖ = 2 / NumberField.Units.regulator K / 2 ^ Module.finrank ℚ K *
      (if 0 < Λ.dual.orbitProdNorm o then
        ((Y / Real.pi) ^ Module.finrank ℚ K / Λ.dual.orbitProdNorm o) ^
          (2 * (Module.finrank K W : ℝ))
      else 0) *
      ‖positivityIntegrand (Module.finrank K W) β η (Module.finrank ℚ K) 1 s‖ := by
  have hR := NumberField.Units.regulator_pos K
  rw [zimmertTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  split_ifs with hp
  · have hX : 0 < (Y / Real.pi) ^ Module.finrank ℚ K / Λ.dual.orbitProdNorm o := by
      have := Real.pi_pos; positivity
    rw [norm_positivityIntegrand hX, hs]
    ring
  · simp

/-- [KKOY, Lemma 8.4], first step: `Re ∫_ℝ J(2r + it) dt ≥ 0`, by termwise integration of (8.1)
for `Λ^∨` and [KKOY, Lemma 8.3]. Also, `J` is integrable on this line. -/
theorem integrable_zimmertIntegrand_right_and_re_nonneg
    (hZ : ZimmertPositivity) (hr : Module.finrank K W = 1 ∨ Module.finrank K W = 2)
    (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y) :
    Integrable (fun t : ℝ =>
        Λ.zimmertIntegrand β η Y (((2 * Module.finrank K W : ℝ) : ℂ) + t * I)) ∧
      0 ≤ (∫ t : ℝ, Λ.zimmertIntegrand β η Y
        (((2 * Module.finrank K W : ℝ) : ℂ) + t * I)).re := by
  have hr1 : 1 ≤ Module.finrank K W := by rcases hr with h | h <;> omega
  have hr1' : (1 : ℝ) ≤ Module.finrank K W := by exact_mod_cast hr1
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hR := NumberField.Units.regulator_pos K
  set c₀ : ℝ := 2 / NumberField.Units.regulator K / 2 ^ Module.finrank ℚ K
  have hc₀ : 0 ≤ c₀ := by positivity
  set a := fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.dual.NonzeroVectors =>
    if 0 < Λ.dual.orbitProdNorm o then
      ((Y / Real.pi) ^ Module.finrank ℚ K / Λ.dual.orbitProdNorm o) ^
        (2 * (Module.finrank K W : ℝ))
    else 0
  have ha := Λ.summable_zimmertTerm_coeff hY hr1
  have hline : ∀ t : ℝ, (((2 * Module.finrank K W : ℝ) : ℂ) + t * I) =
      2 * ((Module.finrank K W : ℕ) : ℂ) + t * I := fun t => by push_cast; ring
  have hre : ∀ t : ℝ, (((2 * Module.finrank K W : ℝ) : ℂ) + t * I).re =
      2 * (Module.finrank K W : ℝ) := fun t => by simp
  set g : ℝ → ℂ := fun t => positivityIntegrand (Module.finrank K W) β η (Module.finrank ℚ K) 1
    (((2 * Module.finrank K W : ℝ) : ℂ) + t * I)
  have hg : Integrable g := by
    simp only [g, hline]
    exact integrable_positivityIntegrand hr1 hβ hβη _ one_pos
  set F := fun (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.dual.NonzeroVectors) (t : ℝ) =>
    Λ.zimmertTerm β η Y o (((2 * Module.finrank K W : ℝ) : ℂ) + t * I)
  have hFnorm : ∀ o t, ‖F o t‖ = c₀ * a o * ‖g t‖ := fun o t =>
    Λ.norm_zimmertTerm o hY (hre t)
  have hFint : ∀ o, Integrable (F o) := by
    intro o
    simp only [F, zimmertTerm, hline]
    split_ifs with hp
    · exact (integrable_positivityIntegrand hr1 hβ hβη _
        (by have := Real.pi_pos; positivity)).const_mul _
    · simp
  have hFsum : Summable fun o => ∫ t, ‖F o t‖ := by
    simp_rw [hFnorm, integral_const_mul]
    exact (ha.mul_left c₀).mul_right _
  have hJ : ∀ t : ℝ, Λ.zimmertIntegrand β η Y (((2 * Module.finrank K W : ℝ) : ℂ) + t * I) =
      ∑' o, F o t := fun t =>
    Λ.zimmertIntegrand_eq_tsum hY (by rw [hre]; linarith)
  refine ⟨?_, ?_⟩
  · -- `|J| ≤ (c₀ ∑ a) |g|`
    have hcont := Λ.continuous_zimmertIntegrand_vertical hβ hβη hY
      (x := 2 * Module.finrank K W) (by linarith [hβ.trans hβη]) (by positivity) (by
        intro h; linarith) (by linarith)
    refine (hg.norm.const_mul (c₀ * ∑' o, a o)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [hJ]
    have hs : Summable fun o => ‖F o t‖ := by
      simp_rw [hFnorm]; exact (ha.mul_left c₀).mul_right _
    refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
    simp_rw [hFnorm]
    rw [tsum_mul_right, tsum_mul_left]
  · have hint := MeasureTheory.integral_tsum_of_summable_integral_norm hFint hFsum
    simp_rw [hJ]
    rw [← hint]
    have hsumI : Summable fun o => ∫ t, F o t :=
      Summable.of_norm_bounded hFsum fun o => norm_integral_le_integral_norm _
    rw [Complex.re_tsum hsumI]
    refine tsum_nonneg fun o => ?_
    simp only [F, zimmertTerm, hline]
    split_ifs with hp
    · rw [integral_const_mul, Complex.re_ofReal_mul]
      refine mul_nonneg hc₀ ?_
      have hX : 0 < (Y / Real.pi) ^ Module.finrank ℚ K / Λ.dual.orbitProdNorm o := by
        have := Real.pi_pos; positivity
      have h := positivityIntegral_nonneg hZ hr hβ hβη hd hX
      rw [Complex.le_def] at h
      have h1 := h.1
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul] at h1
      simp only [Complex.zero_re] at h1
      exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h1)
        (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))
    · simp

end MetrizedLattice

end Formalization
