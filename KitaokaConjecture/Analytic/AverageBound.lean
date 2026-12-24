/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ZetaMellin
public import KitaokaConjecture.Analytic.MellinBound
public import KitaokaConjecture.Analytic.ZimmertPositivity
public import KitaokaConjecture.Analytic.ContourShift
public import KitaokaConjecture.Numerics.ZimmertTable
public import KitaokaConjecture.Analytic.ThetaAverageProperties
public import KitaokaConjecture.Analytic.LatticeRescale
public import KitaokaConjecture.Analytic.ZimmertShift
import Mathlib.Topology.Algebra.Module.Cardinality
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.ZimmertWeight

/-!
# Bounds for `A_Λ` and `Z_Λ`

[KKOY, Lemma 8.2] bounds `A_Λ(q) - 1` by `Z_Λ(ρ)` via Mellin inversion; [KKOY, Lemma 8.4] bounds
`Z_Λ(r + β)` for `m(Λ) = 1` by Zimmert's positivity argument and a contour shift; and
[KKOY, Proposition 8.5] combines them with the table of its proof (`Numerics/ZimmertTable.lean`)
for `d ≥ 2000`.

* `MetrizedLattice.thetaAverage_sub_one_le`: (8.3). Mellin inversion
  (`Formalization.le_of_norm_mellin_le'`) gives the bound at points of continuity of `A_Λ`; as
  `A_Λ` is nonincreasing, these are dense, which suffices.
* `MetrizedLattice.zetaReal_le`: (8.4), from the contour shift of `MetrizedLattice.zimmertIntegrand`
  (`KitaokaConjecture.Analytic.ZimmertShift`).
* `MetrizedLattice.thetaAverage_sub_one_le_of_minimum_eq_one`: (8.6) for all `q > 0`;
  `thetaAverage_sub_one_le_rankOne` and `thetaAverage_sub_one_le_rankTwo` use the exact table rows.
* `MetrizedLattice.thetaAverage_lt`, `MetrizedLattice.zetaReal_lt`: [KKOY, Proposition 8.5],
  after reducing to `m(Λ) = 1` with `MetrizedLattice.rescale`.
-/

public section

noncomputable section

open NumberField Complex Formalization.ZimmertWeight Set Filter Topology

namespace Formalization

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-- A function that is nonincreasing on `(0, ∞)` and bounded by a nonincreasing function `B`,
continuous at `x₀ > 0`, at all of its own points of continuity, is bounded by `B` at `x₀`: its
points of discontinuity form a countable set. -/
theorem _root_.Formalization.le_of_antitoneOn_of_le_of_continuousAt {f B : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) (hB : AntitoneOn B (Ioi 0)) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hBc : ContinuousAt B x₀) (h : ∀ x, 0 < x → ContinuousAt f x → f x ≤ B x) :
    f x₀ ≤ B x₀ := by
  set c := x₀ / 2
  have hc : 0 < c := by positivity
  set F : ℝ → ℝ := fun x => f (max x c)
  have hF : Antitone F := fun a b hab =>
    hf (lt_of_lt_of_le hc (le_max_right a c)) (lt_of_lt_of_le hc (le_max_right b c))
      (max_le_max_right c hab)
  have hdense := hF.countable_not_continuousAt.dense_compl ℝ
  have key : ∀ x ∈ Ioo c x₀, f x₀ ≤ B x := by
    intro x hx
    obtain ⟨y, hyS, hxy, hyx₀⟩ := hdense.exists_between hx.2
    have hyc : c < y := hx.1.trans hxy
    have hcont : ContinuousAt f y := by
      have hFy : ContinuousAt F y := by simpa using hyS
      refine hFy.congr ?_
      filter_upwards [lt_mem_nhds hyc] with z hz
      simp [F, max_eq_left hz.le]
    calc f x₀ ≤ f y := hf (hc.trans hyc) hx₀ hyx₀.le
      _ ≤ B y := h y (hc.trans hyc) hcont
      _ ≤ B x := hB (hc.trans hx.1) (hc.trans hyc) hxy.le
  refine ge_of_tendsto (hBc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x₀))) ?_
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self hx₀)] with x hx using key x hx

/-- `G_d(ρ) ≥ 0` for `ρ ≥ 0`. -/
theorem _root_.Formalization.mellinBoundFactor_nonneg (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ mellinBoundFactor d ρ := by
  rw [mellinBoundFactor_def]
  exact mul_nonneg (by positivity)
    (MeasureTheory.integral_nonneg fun v => Real.rpow_nonneg (by positivity) _)

/-- The Mellin transform of `X ↦ A_Λ(X^{1/d}) - 1` is `Ξ_Λ` on `Re s > r`
(proof of [KKOY, Lemma 8.2]). -/
theorem mellin_thetaAverage_comp_rpow {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) :
    MellinConvergent (fun X : ℝ =>
        ((Λ.thetaAverage (X ^ (Module.finrank ℚ K : ℝ)⁻¹) - 1 : ℝ) : ℂ)) s ∧
      mellin (fun X : ℝ =>
        ((Λ.thetaAverage (X ^ (Module.finrank ℚ K : ℝ)⁻¹) - 1 : ℝ) : ℂ)) s = Λ.xiIntegral s := by
  have hd0 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨hconv, -, -⟩ := Λ.xiIntegral_eq_gamma_mul_zeta hs
  have ha : ((Module.finrank ℚ K : ℝ)⁻¹) ≠ 0 := inv_ne_zero hd0.ne'
  have hsa : s / (((Module.finrank ℚ K : ℝ)⁻¹ : ℝ) : ℂ) = (Module.finrank ℚ K : ℂ) * s := by
    have : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · have := (MellinConvergent.comp_rpow
      (f := fun t : ℝ => ((Λ.thetaAverage t - 1 : ℝ) : ℂ)) (s := s) ha).2
    rw [hsa] at this
    exact this hconv
  · rw [mellin_comp_rpow (fun t : ℝ => ((Λ.thetaAverage t - 1 : ℝ) : ℂ)), hsa, abs_inv,
      abs_of_pos hd0, inv_inv, xiIntegral, Complex.real_smul]
    push_cast
    rfl

/-- (8.3) [KKOY, Lemma 8.2]: for `d ≥ 2`, `ρ > r` and `q > 0`,
`A_Λ(q) - 1 ≤ G_d(ρ) (Γ(ρ/2) / (2 π^{ρ/2} q^ρ))^d Z_Λ(ρ)`. The bound
`G_d(ρ) ≤ ρ / √(2π(d - 2))` for `d ≥ 3` is `Formalization.mellinBoundFactor_le`.

The proof applies the Mellin inversion bound `Formalization.le_of_norm_mellin_le'` to
`X ↦ A_Λ(X^{1/d}) - 1`, whose Mellin transform is `Ξ_Λ` by (8.1). Mellin inversion holds at the
points of continuity; since `A_Λ` is nonincreasing, it has only countably many discontinuities,
and the bound extends to every `q > 0` (`Formalization.le_of_antitoneOn_of_le_of_continuousAt`). -/
theorem thetaAverage_sub_one_le (hd : 2 ≤ Module.finrank ℚ K)
    {ρ : ℝ} (hρ : (Module.finrank K W : ℝ) < ρ) {q : ℝ} (hq : 0 < q) :
    Λ.thetaAverage q - 1 ≤ mellinBoundFactor (Module.finrank ℚ K) ρ *
      (Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2) * q ^ ρ)) ^ Module.finrank ℚ K *
        Λ.zetaReal ρ := by
  set d := Module.finrank ℚ K with hd_def
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hρ0 : 0 < ρ := lt_of_le_of_lt (Nat.cast_nonneg _) hρ
  set f : ℝ → ℝ := fun X => Λ.thetaAverage (X ^ (d : ℝ)⁻¹) - 1 with hf_def
  set C : ℝ := (ρ * Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2))) ^ d * Λ.zetaReal ρ
  have hΓ : 0 < Real.Gamma (ρ / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Λ.zetaReal_nonneg ρ)
  have hbound : ∀ w : ℝ, ‖mellin (fun X => (f X : ℂ)) (ρ + w * I)‖ ≤
      C * ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)) := by
    intro w
    have hs : (Module.finrank K W : ℝ) < ((ρ : ℂ) + w * I).re := by simpa using hρ
    obtain ⟨-, hsum, hxi⟩ := Λ.xiIntegral_eq_gamma_mul_zeta hs
    have hZ := Λ.norm_zeta_le (s := (ρ : ℂ) + w * I) (by simpa using hρ0.ne') hsum
    have hre : ((ρ : ℂ) + w * I).re = ρ := by simp
    rw [hre] at hZ
    have hG := norm_Gamma_half_le hρ0 w
    have hn : 0 < ‖(ρ : ℂ) + w * I‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [(Λ.mellin_thetaAverage_comp_rpow hs).2, hxi, norm_mul, norm_pow, norm_div, norm_mul,
      Complex.norm_two, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Real.rpow_neg hn.le, Real.rpow_natCast]
    have hre2 : (((ρ : ℂ) + w * I) / 2).re = ρ / 2 := by simp
    rw [hre2]
    calc (‖Complex.Gamma (((ρ : ℂ) + w * I) / 2)‖ / (2 * Real.pi ^ (ρ / 2))) ^ d *
          ‖Λ.zeta ((ρ : ℂ) + w * I)‖
        ≤ (ρ * Real.Gamma (ρ / 2) / ‖(ρ : ℂ) + w * I‖ / (2 * Real.pi ^ (ρ / 2))) ^ d *
          Λ.zetaReal ρ := by gcongr
      _ = C * (‖(ρ : ℂ) + w * I‖ ^ d)⁻¹ := by
          simp only [C, div_pow, mul_pow]
          field_simp
  have hconv : MellinConvergent (fun X => (f X : ℂ)) (ρ : ℂ) :=
    (Λ.mellin_thetaAverage_comp_rpow (s := (ρ : ℂ)) (by simpa using hρ)).1
  set B : ℝ → ℝ := fun x => C * ρ ^ (-(d : ℝ)) * mellinBoundFactor d ρ * x ^ (-ρ)
  have hfanti : AntitoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos hx _
    have hy' : 0 < y ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos hy _
    have := Λ.thetaAverage_antitoneOn hx' hy'
      (Real.rpow_le_rpow (le_of_lt hx) hxy (inv_nonneg.2 hd0.le))
    simp only [f]
    linarith
  have hBanti : AntitoneOn B (Ioi 0) := by
    intro x hx y hy hxy
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) ?_
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hρ0.le _))
      (mellinBoundFactor_nonneg d hρ0.le)
  have hx₀ : 0 < q ^ (d : ℝ) := Real.rpow_pos_of_pos hq _
  have hmain := le_of_antitoneOn_of_le_of_continuousAt hfanti hBanti hx₀
    ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hx₀.ne'))))
    fun x hx hfx => le_of_norm_mellin_le' hd hρ0 hconv hbound hx hfx
  simp only [f, B, Real.rpow_rpow_inv hq.le hd0.ne'] at hmain
  refine hmain.trans_eq ?_
  rw [← Real.rpow_mul hq.le, show (d : ℝ) * -ρ = -(ρ * d) by ring, Real.rpow_neg hq.le,
    Real.rpow_mul hq.le, Real.rpow_natCast, Real.rpow_neg hρ0.le, Real.rpow_natCast]
  have hqρ : 0 < q ^ ρ := Real.rpow_pos_of_pos hq ρ
  have hπ : 0 < Real.pi ^ (ρ / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  simp only [C, div_pow, mul_pow]
  field_simp

/-- (8.4) [KKOY, Lemma 8.4].

Proof (following the manuscript): with `J = MetrizedLattice.zimmertIntegrand`, the real part of
`(2π)⁻¹ ∫ J(2r + it) dt` is nonnegative
(`MetrizedLattice.integrable_zimmertIntegrand_right_and_re_nonneg`); shifting the line of
integration to `Re s = -η` (`Formalization.integral_vertical_eq_sum_add_integral_vertical`)
picks up the residues at `r` and `-β` (the singularity at `0` is removable); the integral over
`Re s = -η` is bounded using `MetrizedLattice.norm_zimmertIntegrand_left_le`; and
`ZimmertWeight.le_of_residue_sum_nonneg` rearranges the resulting inequality. -/
theorem zetaReal_le (hZ : ZimmertPositivity)
    (hr : Module.finrank K W = 1 ∨ Module.finrank K W = 2) (hm : Λ.minimum = 1) {β η Y : ℝ}
    (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y)
    (hτ : tau (Module.finrank K W) β η Y (Module.finrank ℚ K) < 1) :
    Λ.zetaReal (Module.finrank K W + β) ≤
      weightReal β η (Module.finrank K W) /
          ((1 - tau (Module.finrank K W) β η Y (Module.finrank ℚ K)) * residue β η) *
        (2 * Y ^ ((Module.finrank K W : ℝ) + β) /
          (Real.Gamma (Module.finrank K W + η) * gammaRatioAt (Module.finrank K W) β η)) ^
            Module.finrank ℚ K := by
  have hr1 : 1 ≤ Module.finrank K W := by rcases hr with h | h <;> omega
  have hr1' : (1 : ℝ) ≤ Module.finrank K W := by exact_mod_cast hr1
  have hη : 0 < η := hβ.trans hβη
  have hV := Λ.covolume_pos
  have hy := sqrtPi_div_pos hY
  have hπ := Real.pi_pos
  set r := Module.finrank K W with hr_def
  set d := Module.finrank ℚ K with hd_def
  set V := Λ.covolume
  set y := Y / Real.sqrt Real.pi
  set Z := Λ.zetaReal (r + β)
  set J := Λ.zimmertIntegrand β η Y
  -- the residues
  set cr : ℂ := V * weight β η r * shiftFactor r η Y d r
  set cb : ℂ := Λ.dual.xi (-β) * (-β / ((-β + 2 * η) * (-β + 2 * η - β))) *
    shiftFactor r η Y d (-β)
  set crR : ℝ := V * weightReal β η r * (y ^ (r : ℝ) * (Real.Gamma (r + η))⁻¹) ^ d
  set cbR : ℝ := V * Z * (-β / ((2 * η - β) * (2 * η - 2 * β))) *
    ((Real.Gamma (((r : ℝ) + β) / 2) / (2 * Real.pi ^ (((r : ℝ) + β) / 2))) ^ d *
      (y ^ (-β) * (Real.Gamma (((r : ℝ) - β) / 2 + η))⁻¹) ^ d)
  have hcr : cr = crR := by
    simp only [cr, crR, shiftFactor_def]
    rw [← Complex.ofReal_natCast r, weight_ofReal,
      show ((r : ℝ) : ℂ) + ((r : ℝ) : ℂ) = 2 * (((r : ℝ) : ℂ)) by ring,
      show 2 * ((r : ℝ) : ℂ) / 2 + η = (((r : ℝ) + η : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← Complex.ofReal_cpow hy.le]
    push_cast
    ring
  have hcb : cb = cbR := by
    have h0 : (-(β : ℂ)) ≠ 0 := by simpa using hβ.ne'
    have hrb : (-(β : ℂ)) ≠ r := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsR : (r : ℂ) - -(β : ℂ) = (((r : ℝ) + β : ℝ) : ℂ) := by push_cast; ring
    have hre : (r : ℝ) < (((r : ℝ) + β : ℝ) : ℂ).re := by simp; linarith
    simp only [cb, cbR, shiftFactor_def]
    rw [Λ.xi_dual h0 hrb, hsR, Λ.xi_eq_xiIntegral hre,
      (Λ.xiIntegral_eq_gamma_mul_zeta hre).2.2, Λ.zeta_ofReal,
      show (((r : ℝ) + β : ℝ) : ℂ) / 2 = ((((r : ℝ) + β) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← Complex.ofReal_cpow hπ.le,
      show ((r : ℂ) + -(β : ℂ)) / 2 + η = (((r : ℝ) - β) / 2 + η : ℝ) by push_cast; ring,
      Complex.Gamma_ofReal, show -(β : ℂ) = ((-β : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hy.le]
    push_cast
    ring
  -- the contour shift
  set P : Finset ℂ := {(r : ℂ), -(β : ℂ), 0}
  set c : ℂ → ℂ := fun p => if p = r then cr else if p = -β then cb else 0
  have hrβ : (r : ℂ) ≠ -β := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hβ0 : (-(β : ℂ)) ≠ 0 := by simpa using hβ.ne'
  have hshift := integral_vertical_eq_sum_add_integral_vertical (f := J) (a := -η)
    (b := 2 * r) (by linarith) P c
    (by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp <;> constructor <;> linarith)
    (by
      intro s hs1 hs2 hsP
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hsP
      exact Λ.differentiableAt_zimmertIntegrand hβ hβη hY hs1 hsP.2.2 hsP.1 hsP.2.1)
    (by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [c] using Λ.zimmertIntegrand_pole_rank hβ hβη hY hr1
      · simpa [c, hrβ.symm] using Λ.zimmertIntegrand_pole_neg hβ hβη hY hr1
      · simpa [c, hr0.symm, hβ0.symm] using Λ.zimmertIntegrand_pole_zero hβ hβη hY hr1)
    (Λ.zimmertIntegrand_growth hβ hβη hY)
    (Λ.integrable_zimmertIntegrand_left hβ hβη hY hm.ge)
    (Λ.integrable_zimmertIntegrand_right_and_re_nonneg hZ hr hβ hβη hY).1
  have hsum : ∑ p ∈ P, c p = cr + cb := by
    rw [Finset.sum_insert (by simp [hrβ, hr0]), Finset.sum_insert (by simpa using hβ0),
      Finset.sum_singleton]
    simp [c, hrβ.symm, hr0.symm, hβ0.symm]
  rw [hsum, hcr, hcb] at hshift
  -- real parts
  have hinv : (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hL := congrArg Complex.re hshift
  rw [hinv, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.re_ofReal_mul] at hL
  have hpos := (Λ.integrable_zimmertIntegrand_right_and_re_nonneg hZ hr hβ hβη hY).2
  set C₁ : ℝ := V * (y ^ (-η) / (2 * Real.pi ^ (((r : ℝ) + η) / 2))) ^ d * Z
  have hleft : (∫ t : ℝ, J ((-η : ℝ) + t * I)).re ≤ C₁ * (Real.pi / (η - β)) := by
    refine (Complex.re_le_norm _).trans
      ((MeasureTheory.norm_integral_le_integral_norm _).trans ?_)
    rw [← integral_inv_sq_add_sq (a := η - β) (by linarith), ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono (Λ.integrable_zimmertIntegrand_left hβ hβη hY hm.ge).norm
      ((integrable_inv_sq_add_sq (by linarith)).const_mul _)
      fun t => Λ.norm_zimmertIntegrand_left_le hβ hβη hY hm.ge t
  have hmain : 0 ≤ crR + cbR + C₁ / (2 * (η - β)) := by
    have h2π : 0 < (2 * Real.pi)⁻¹ := by positivity
    have : (2 * Real.pi)⁻¹ * (C₁ * (Real.pi / (η - β))) = C₁ / (2 * (η - β)) := by
      field_simp
    nlinarith [mul_nonneg h2π.le hpos, mul_le_mul_of_nonneg_left hleft h2π.le]
  exact le_of_residue_sum_nonneg hr1 hβ hβη hY hV hτ hmain

/-- `Γ(ρ/2) H / (2 π^{ρ/2}) = ω_r^ρ`, `ρ = r + β` (proof of [KKOY, Proposition 8.5]): this uses
`Γ(ρ/2) / T(-β) = Γ((r - β)/2 + η)`. -/
theorem _root_.Formalization.ZimmertWeight.Gamma_mul_zetaBase_eq {r : ℕ} {β η Y : ℝ}
    (hY : 0 < Y) (hρ : 0 < (r : ℝ) + β) (hv : 0 < ((r : ℝ) - β) / 2 + η)
    (hw : 0 < (r : ℝ) + η) :
    Real.Gamma (((r : ℝ) + β) / 2) * zetaBase r β η Y / (2 * Real.pi ^ (((r : ℝ) + β) / 2)) =
      omega r β η Y ^ ((r : ℝ) + β) := by
  have hu : 0 < ((r : ℝ) + β) / 2 := by positivity
  have hGu := Real.Gamma_pos_of_pos hu
  have hGv := Real.Gamma_pos_of_pos hv
  have hGw := Real.Gamma_pos_of_pos hw
  have hq : 0 < Real.Gamma (((r : ℝ) - β) / 2 + η) / Real.Gamma ((r : ℝ) + η) := by positivity
  have hs := Real.sqrt_pos.2 Real.pi_pos
  have hπ : 0 < Real.pi ^ (((r : ℝ) + β) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hYρ : 0 < Y ^ ((r : ℝ) + β) := Real.rpow_pos_of_pos hY _
  rw [omega, Real.mul_rpow (div_pos hY hs).le (Real.rpow_nonneg hq.le _), one_div,
    Real.rpow_inv_rpow hq.le hρ.ne', Real.div_rpow hY.le hs.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_pos.le, zetaBase, gammaRatioAt]
  rw [show 1 / 2 * ((r : ℝ) + β) = ((r : ℝ) + β) / 2 by ring]
  field_simp

/-- The bound `Z_Λ(ρ) ≤ P H^d`, `ρ = r + β`, of the proof of [KKOY, Proposition 8.5] for
`m(Λ) = 1`, from Lemma 8.4 and `τ_d ≤ τ_2000 < 1`. -/
theorem zetaReal_le_zetaConst_mul (hZ : ZimmertPositivity)
    (hr : Module.finrank K W = 1 ∨ Module.finrank K W = 2) (hm : Λ.minimum = 1) {β η Y : ℝ}
    (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y)
    (hτ : tau (Module.finrank K W) β η Y 2000 < 1)
    (hτd : tau (Module.finrank K W) β η Y (Module.finrank ℚ K) ≤
      tau (Module.finrank K W) β η Y 2000) :
    Λ.zetaReal (Module.finrank K W + β) ≤
      zetaConst (Module.finrank K W) β η Y *
        zetaBase (Module.finrank K W) β η Y ^ Module.finrank ℚ K := by
  set r := Module.finrank K W
  have hr1 : (1 : ℝ) ≤ r := by rcases hr with h | h <;> simp [r, h]
  have hη : 0 < η := hβ.trans hβη
  have h := Λ.zetaReal_le hZ hr hm hβ hβη hY (hτd.trans_lt hτ)
  refine h.trans ?_
  rw [zetaConst, zetaBase]
  have hR : 0 ≤ weightReal β η r := by
    unfold weightReal
    have : 0 < (r : ℝ) + 2 * η - β := by linarith
    positivity
  have hκ : 0 < residue β η := by
    unfold residue
    have : 0 < η - β := by linarith
    have : 0 < 2 * η - β := by linarith
    positivity
  have hH : 0 ≤ (2 * Y ^ ((r : ℝ) + β) / (Real.Gamma (r + η) * gammaRatioAt r β η)) ^
      Module.finrank ℚ K := by
    have := gammaRatioAt_pos (r := r) (β := β) (η := η) (by positivity) (by linarith)
    have := Real.Gamma_pos_of_pos (show 0 < (r : ℝ) + η by positivity)
    have := Real.rpow_pos_of_pos hY ((r : ℝ) + β)
    positivity
  refine mul_le_mul_of_nonneg_right ?_ hH
  refine div_le_div_of_nonneg_left hR (mul_pos (by linarith) hκ) ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hκ.le

/-- (8.6) [KKOY, proof of Proposition 8.5]: for `m(Λ) = 1` and every `q > 0`,
`A_Λ(q) - 1 ≤ P G_d(ρ) (ω_r / q)^{dρ}`, with `ρ = r + β` and `τ_d ≤ τ_2000 < 1`. -/
theorem thetaAverage_sub_one_le_of_minimum_eq_one
    (hZ : ZimmertPositivity)
    (hd : 2 ≤ Module.finrank ℚ K) (hr : Module.finrank K W = 1 ∨ Module.finrank K W = 2)
    (hm : Λ.minimum = 1) {β η Y : ℝ} (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y)
    (hτ : tau (Module.finrank K W) β η Y 2000 < 1)
    (hτd : tau (Module.finrank K W) β η Y (Module.finrank ℚ K) ≤
      tau (Module.finrank K W) β η Y 2000) {q : ℝ} (hq : 0 < q) :
    Λ.thetaAverage q - 1 ≤ zetaConst (Module.finrank K W) β η Y *
      mellinBoundFactor (Module.finrank ℚ K) ((Module.finrank K W : ℝ) + β) *
      (omega (Module.finrank K W) β η Y / q) ^
        ((Module.finrank ℚ K : ℝ) * ((Module.finrank K W : ℝ) + β)) := by
  set r := Module.finrank K W
  set d := Module.finrank ℚ K
  set ρ : ℝ := (r : ℝ) + β
  have hη : 0 < η := hβ.trans hβη
  have hρ : 0 < ρ := by positivity
  have hv : 0 < ((r : ℝ) - β) / 2 + η := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hw : 0 < (r : ℝ) + η := by positivity
  have hω := omega_pos (r := r) hY hv hw
  have hZb := Λ.zetaReal_le_zetaConst_mul hZ hr hm hβ hβη hY hτ hτd
  have h82 := Λ.thetaAverage_sub_one_le hd (ρ := ρ) (by simp [ρ, r, hβ]) hq
  have hG0 := mellinBoundFactor_nonneg d hρ.le
  have hΓ := Real.Gamma_pos_of_pos (show 0 < ρ / 2 by positivity)
  have hπ : 0 < Real.pi ^ (ρ / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hqρ : 0 < q ^ ρ := Real.rpow_pos_of_pos hq ρ
  have hbase : Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2) * q ^ ρ) * zetaBase r β η Y =
      (omega r β η Y / q) ^ ρ := by
    rw [Real.div_rpow hω.le hq.le, ← Gamma_mul_zetaBase_eq hY hρ hv hw]
    simp only [ρ]
    field_simp
  rw [mul_comm (d : ℝ) ρ, Real.rpow_mul (div_nonneg hω.le hq.le), Real.rpow_natCast]
  calc Λ.thetaAverage q - 1
      ≤ mellinBoundFactor d ρ * (Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2) * q ^ ρ)) ^ d *
          (zetaConst r β η Y * zetaBase r β η Y ^ d) :=
        h82.trans (mul_le_mul_of_nonneg_left hZb (by positivity))
    _ = _ := by rw [← hbase, mul_pow]; ring

/-- (8.6) [KKOY, Proposition 8.5], instantiated with the exact rank-one row. -/
theorem thetaAverage_sub_one_le_rankOne (hZ : ZimmertPositivity)
    (hd : 2000 ≤ Module.finrank ℚ K)
    (hr : Module.finrank K W = 1) (hm : Λ.minimum = 1) {q : ℝ} (hq : 0 < q) :
    Λ.thetaAverage q - 1 ≤ zetaConst 1 0.018 0.029 0.15615 *
      mellinBoundFactor (Module.finrank ℚ K) 1.018 * (omega 1 0.018 0.029 0.15615 / q) ^
        ((Module.finrank ℚ K : ℝ) * 1.018) := by
  have h := Λ.thetaAverage_sub_one_le_of_minimum_eq_one hZ (by omega) (Or.inl hr) hm
    (β := 0.018) (η := 0.029) (Y := 0.15615) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hr]; exact tau_rankOne_lt.trans (by norm_num))
    (by rw [hr]; exact tau_rankOne_le hd) hq
  simpa [hr, show (1 : ℝ) + 0.018 = 1.018 by norm_num] using h

/-- (8.6) [KKOY, Proposition 8.5], instantiated with the exact rank-two row. -/
theorem thetaAverage_sub_one_le_rankTwo (hZ : ZimmertPositivity)
    (hd : 2000 ≤ Module.finrank ℚ K)
    (hr : Module.finrank K W = 2) (hm : Λ.minimum = 1) {q : ℝ} (hq : 0 < q) :
    Λ.thetaAverage q - 1 ≤ zetaConst 2 0.030 0.052 0.59780 *
      mellinBoundFactor (Module.finrank ℚ K) 2.030 * (omega 2 0.030 0.052 0.59780 / q) ^
        ((Module.finrank ℚ K : ℝ) * 2.030) := by
  have h := Λ.thetaAverage_sub_one_le_of_minimum_eq_one hZ (by omega) (Or.inr hr) hm
    (β := 0.030) (η := 0.052) (Y := 0.59780) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hr]; exact tau_rankTwo_lt.trans (by norm_num))
    (by rw [hr]; exact tau_rankTwo_le hd) hq
  simpa [hr, show (2 : ℝ) + 0.030 = 2.030 by norm_num] using h

/-- [KKOY, Proposition 8.5(a)] for one row `(r, β, η, Y)` of the table and `m(Λ) = 1`:
if `τ_2000 < 1`, `τ_d ≤ τ_2000`, `P ρ / √(2π · 1998) < 0.05` and `q ≥ ω_r`, then
`A_Λ(q) < 1.05`. -/
theorem thetaAverage_lt_of_minimum_eq_one (hZ : ZimmertPositivity)
    (hd : 2000 ≤ Module.finrank ℚ K) (hr : Module.finrank K W = 1 ∨ Module.finrank K W = 2)
    (hm : Λ.minimum = 1) {β η Y : ℝ} (hβ : 0 < β) (hβη : β < η) (hY : 0 < Y)
    (hτ : tau (Module.finrank K W) β η Y 2000 < 1)
    (hτd : tau (Module.finrank K W) β η Y (Module.finrank ℚ K) ≤
      tau (Module.finrank K W) β η Y 2000)
    (hPG : zetaConst (Module.finrank K W) β η Y * ((Module.finrank K W : ℝ) + β) /
      Real.sqrt (2 * Real.pi * 1998) < 0.05)
    {q : ℝ} (hq : omega (Module.finrank K W) β η Y ≤ q) :
    Λ.thetaAverage q < 1.05 := by
  set r := Module.finrank K W
  set d := Module.finrank ℚ K
  set ρ : ℝ := (r : ℝ) + β
  have hr1 : (1 : ℝ) ≤ r := by rcases hr with h | h <;> simp [r, h]
  have hη : 0 < η := hβ.trans hβη
  have hρ : 0 < ρ := by positivity
  have hv : 0 < ((r : ℝ) - β) / 2 + η := by linarith
  have hw : 0 < (r : ℝ) + η := by positivity
  have hω := omega_pos (r := r) hY hv hw
  have hq0 : 0 < q := hω.trans_le hq
  have hκ : 0 < residue β η := by
    unfold residue
    have : 0 < η - β := by linarith
    have : 0 < 2 * η - β := by linarith
    positivity
  have hPpos : 0 < zetaConst r β η Y := by
    unfold zetaConst weightReal
    have : 0 < (r : ℝ) + 2 * η - β := by linarith
    have : 0 < 1 - tau r β η Y 2000 := by linarith
    positivity
  have hH := zetaBase_pos (r := r) hY (by positivity) hv hw
  have hZb := Λ.zetaReal_le_zetaConst_mul hZ hr hm hβ hβη hY hτ hτd
  have h82 := Λ.thetaAverage_sub_one_le (by omega) (ρ := ρ) (by simp [ρ, r]; linarith) hq0
  have hG0 := mellinBoundFactor_nonneg d hρ.le
  have hGle := mellinBoundFactor_le (d := d) (by omega) hρ.le
  have hΓ := Real.Gamma_pos_of_pos (show 0 < ρ / 2 by positivity)
  have hπ : 0 < Real.pi ^ (ρ / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hqρ : 0 < q ^ ρ := Real.rpow_pos_of_pos hq0 ρ
  -- `A_Λ(q) - 1 ≤ P G_d(ρ) (ω_r / q)^{ρ d}`
  have hbase : Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2) * q ^ ρ) * zetaBase r β η Y =
      omega r β η Y ^ ρ / q ^ ρ := by
    rw [← Gamma_mul_zetaBase_eq hY hρ hv hw]
    simp only [ρ]
    field_simp
  have hle1 : omega r β η Y ^ ρ / q ^ ρ ≤ 1 :=
    (div_le_one hqρ).2 (Real.rpow_le_rpow hω.le hq hρ.le)
  have hstep : Λ.thetaAverage q - 1 ≤ zetaConst r β η Y * mellinBoundFactor d ρ := by
    calc Λ.thetaAverage q - 1
        ≤ mellinBoundFactor d ρ * (Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2) * q ^ ρ)) ^ d *
            (zetaConst r β η Y * zetaBase r β η Y ^ d) := by
          refine h82.trans (mul_le_mul_of_nonneg_left hZb ?_)
          positivity
      _ = zetaConst r β η Y * mellinBoundFactor d ρ * (omega r β η Y ^ ρ / q ^ ρ) ^ d := by
          rw [← hbase, mul_pow]
          ring
      _ ≤ zetaConst r β η Y * mellinBoundFactor d ρ * 1 := by
          refine mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hle1) ?_
          positivity
      _ = _ := mul_one _
  -- `P G_d(ρ) ≤ P ρ / √(2π (d - 2)) ≤ P ρ / √(2π · 1998) < 0.05`
  have hsqrt : Real.sqrt (2 * Real.pi * 1998) ≤ Real.sqrt (2 * Real.pi * ((d : ℝ) - 2)) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : (2000 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hs0 : 0 < Real.sqrt (2 * Real.pi * 1998) := Real.sqrt_pos.2 (by positivity)
  have hPG' : zetaConst r β η Y * mellinBoundFactor d ρ < 0.05 := by
    calc zetaConst r β η Y * mellinBoundFactor d ρ
        ≤ zetaConst r β η Y * (ρ / Real.sqrt (2 * Real.pi * ((d : ℝ) - 2))) :=
          mul_le_mul_of_nonneg_left hGle hPpos.le
      _ ≤ zetaConst r β η Y * (ρ / Real.sqrt (2 * Real.pi * 1998)) := by
          gcongr
      _ = zetaConst r β η Y * ((r : ℝ) + β) / Real.sqrt (2 * Real.pi * 1998) := by
          simp only [ρ]; ring
      _ < 0.05 := hPG
  linarith

/-- [KKOY, Proposition 8.5(a)].

Proof: put `m = m(Λ) > 0` and `Λ̃ = m⁻¹ Λ` (`MetrizedLattice.rescale`); then `m(Λ̃) = 1` and
`A_Λ(q) = A_{Λ̃}(q m)`, and `thetaAverage_lt_of_minimum_eq_one` applies with the row of the
table for `r`, since `ω_1 < 0.15125` and `ω_2 < 0.3302`. -/
theorem thetaAverage_lt (hZ : ZimmertPositivity)
    (hd : 2000 ≤ Module.finrank ℚ K) {q : ℝ} (hq : 0 < q)
    (h : (Module.finrank K W = 1 ∧ 0.15125 ≤ q * Λ.minimum) ∨
      (Module.finrank K W = 2 ∧ 0.3302 ≤ q * Λ.minimum)) :
    Λ.thetaAverage q < 1.05 := by
  have hr : Module.finrank K W = 1 ∨ Module.finrank K W = 2 := h.imp And.left And.left
  have hm0 : 0 < Λ.minimum := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      exact pos_of_mul_pos_right (show 0 < q * Λ.minimum by linarith) hq.le
  have hc : 0 < Λ.minimum⁻¹ := inv_pos.2 hm0
  set Λ' := Λ.rescale Λ.minimum⁻¹ hc.ne'
  have hm' : Λ'.minimum = 1 := by
    rw [minimum_rescale (by rcases hr with h | h <;> omega) hc, inv_mul_cancel₀ hm0.ne']
  have hA : Λ.thetaAverage q = Λ'.thetaAverage (q * Λ.minimum) := by
    rw [thetaAverage_rescale hc, mul_assoc, mul_inv_cancel₀ hm0.ne', mul_one]
  rw [hA]
  rcases h with ⟨h1, hqm⟩ | ⟨h2, hqm⟩
  · have e : Module.finrank K W = 1 := h1
    refine Λ'.thetaAverage_lt_of_minimum_eq_one hZ hd hr hm' (β := 0.018) (η := 0.029)
      (Y := 0.15615) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · rw [e]; exact tau_rankOne_lt.trans (by norm_num)
    · rw [e]; exact tau_rankOne_le hd
    · rw [e]; exact zetaConst_rankOne_mul_div_sqrt_lt
    · rw [e]; exact omega_rankOne_lt.le.trans hqm
  · have e : Module.finrank K W = 2 := h2
    refine Λ'.thetaAverage_lt_of_minimum_eq_one hZ hd hr hm' (β := 0.030) (η := 0.052)
      (Y := 0.59780) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · rw [e]; exact tau_rankTwo_lt.trans (by norm_num)
    · rw [e]; exact tau_rankTwo_le hd
    · rw [e]; exact zetaConst_rankTwo_mul_div_sqrt_lt
    · rw [e]; exact omega_rankTwo_lt.le.trans hqm

/-- [KKOY, Proposition 8.5(b)].

Proof: with `m = m(Λ) ≥ 1` and `Λ̃ = m⁻¹ Λ`, `Z_Λ(1.018) = m^{-1.018 d} Z_{Λ̃}(1.018) ≤
Z_{Λ̃}(1.018) ≤ P H^d < 4 · 0.301^d` by `zetaReal_le_zetaConst_mul` and the row `r = 1` of the
table. -/
theorem zetaReal_lt (hZ : ZimmertPositivity)
    (hd : 2000 ≤ Module.finrank ℚ K)
    (hr : Module.finrank K W = 1) (hm : 1 ≤ Λ.minimum) :
    Λ.zetaReal 1.018 < 4 * 0.301 ^ Module.finrank ℚ K := by
  have hm0 : 0 < Λ.minimum := one_pos.trans_le hm
  have hc : 0 < Λ.minimum⁻¹ := inv_pos.2 hm0
  set Λ' := Λ.rescale Λ.minimum⁻¹ hc.ne'
  have hm' : Λ'.minimum = 1 := by
    rw [minimum_rescale (by omega) hc, inv_mul_cancel₀ hm0.ne']
  have hZ' : Λ'.zetaReal 1.018 = Λ.minimum ^ (Module.finrank ℚ K * (1.018 : ℝ)) *
      Λ.zetaReal 1.018 := by
    rw [zetaReal_rescale hc, Real.inv_rpow hm0.le, ← Real.rpow_neg hm0.le, neg_neg]
  have hle : Λ.zetaReal 1.018 ≤ Λ'.zetaReal 1.018 := by
    rw [hZ']
    exact le_mul_of_one_le_left (Λ.zetaReal_nonneg _)
      (Real.one_le_rpow hm (by positivity))
  refine hle.trans_lt ?_
  have hb := Λ'.zetaReal_le_zetaConst_mul hZ (Or.inl hr) hm' (β := 0.018) (η := 0.029)
    (Y := 0.15615) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hr]; exact tau_rankOne_lt.trans (by norm_num))
    (by rw [hr]; exact tau_rankOne_le hd)
  rw [hr, show ((1 : ℕ) : ℝ) + 0.018 = 1.018 by norm_num] at hb
  refine hb.trans_lt ?_
  have hP4 := zetaConst_rankOne_lt
  have hP0 := zetaConst_rankOne_pos
  have hH := zetaBase_rankOne_lt
  have hH0 := zetaBase_rankOne_pos
  have hdpos : Module.finrank ℚ K ≠ 0 := by omega
  calc zetaConst 1 0.018 0.029 0.15615 * zetaBase 1 0.018 0.029 0.15615 ^ Module.finrank ℚ K
      < 4 * zetaBase 1 0.018 0.029 0.15615 ^ Module.finrank ℚ K :=
        mul_lt_mul_of_pos_right hP4 (pow_pos hH0 _)
    _ < 4 * 0.301 ^ Module.finrank ℚ K := by
        gcongr

end MetrizedLattice

end Formalization
