/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.AverageBound
import all KitaokaConjecture.Analytic.MetrizedLattice
import KitaokaConjecture.Analytic.Torus
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Continuity of the theta average and Mellin inversion at every positive point

[KKOY, proof of Lemma 8.2]: Gaussian domination first gives continuity of the theta series
for each torus point and then continuity of its torus average. Mellin inversion applies to
`X ↦ A_Λ(X^{1/d}) - 1` at every `X > 0`, in particular `X = q^d`.
-/

public section

noncomputable section

open NumberField Complex MeasureTheory Set Filter
open scoped Topology

namespace Formalization.MetrizedLattice

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type*} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W] [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
/-- For fixed positive torus coordinates, the theta series is continuous at `q > 0`.
Near `q` its Gaussian summands are dominated by the summands at `q / 2`. -/
theorem continuousAt_theta {q : ℝ} (hq : 0 < q) {u : InfinitePlace K → ℝ}
    (hu : ∀ w, 0 < u w) : ContinuousAt (fun t => Λ.theta t u) q := by
  unfold ContinuousAt theta
  refine tendsto_tsum_of_dominated_convergence (Λ.summable_theta (half_pos hq) hu)
    (fun x => (show Continuous (fun t : ℝ => Real.exp (-Real.pi * t ^ 2 *
      ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2)) by fun_prop).tendsto q) ?_
  filter_upwards [lt_mem_nhds (half_lt_self hq)] with t ht x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hsq := pow_le_pow_left₀ (half_pos hq).le ht.le 2
  have hS : 0 ≤ ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 :=
    Finset.sum_nonneg fun w _ => by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr
    Real.pi_pos.le)) hS

/-- `A_Λ` is continuous at every positive `q` [KKOY, proof of Lemma 8.2].
The compact torus representative bound in `integrableOn_theta` gives an integrable
majorant, namely the theta series at `q / 2`. -/
theorem continuousAt_thetaAverage {q : ℝ} (hq : 0 < q) :
    ContinuousAt Λ.thetaAverage q := by
  classical
  let c := q / 2
  have hc : 0 < c := half_pos hq
  have hct : ∀ t : ℝ, 0 < max t c := fun t => hc.trans_le (le_max_right t c)
  have hdom : Continuous fun t : ℝ =>
      ∫ z in unitFundamentalDomain K, Λ.theta (max t c) (torusPoint K z) := by
    refine continuous_of_dominated (bound := fun z => Λ.theta c (torusPoint K z))
      (fun t => (Λ.integrableOn_theta (hct t)).aestronglyMeasurable) (fun t => ?_)
      (Λ.integrableOn_theta hc) ?_
    · refine ae_of_all _ fun z => ?_
      have hz := (isTorusPoint_torusPoint K z).1
      rw [Real.norm_of_nonneg (zero_le_one.trans (Λ.one_le_theta (hct t) hz))]
      exact Λ.theta_anti hc (le_max_right t c) hz
    · refine ae_of_all _ fun z => continuous_iff_continuousAt.2 fun t => ?_
      have ht : ContinuousAt (fun v : ℝ => max v c) t :=
        (continuous_id.max continuous_const).continuousAt
      exact ContinuousAt.comp (f := fun v : ℝ => max v c) (x := t)
        (Λ.continuousAt_theta (hct t) (isTorusPoint_torusPoint K z).1) ht
  refine ((continuousAt_const (y := (NumberField.Units.regulator K)⁻¹)).mul
    (hdom.continuousAt (x := q))).congr ?_
  filter_upwards [lt_mem_nhds (half_lt_self hq)] with t ht
  simp [c, thetaAverage, torusAverage_def, max_eq_left ht.le]

/-- The transform `Ξ_Λ` is absolutely integrable on the inversion line in the proof of
[KKOY, Lemma 8.2], by the Gamma bound and the absolute convergence of the zeta series. -/
theorem verticalIntegrable_xiIntegral (hd : 2 ≤ Module.finrank ℚ K)
    {ρ : ℝ} (hρ : (Module.finrank K W : ℝ) < ρ) : VerticalIntegrable Λ.xiIntegral ρ := by
  set d := Module.finrank ℚ K
  have hρ0 : 0 < ρ := lt_of_le_of_lt (Nat.cast_nonneg _) hρ
  let f : ℝ → ℂ := fun X => ((Λ.thetaAverage (X ^ (d : ℝ)⁻¹) - 1 : ℝ) : ℂ)
  have hs (w : ℝ) : (Module.finrank K W : ℝ) < ((ρ : ℂ) + w * I).re := by simpa using hρ
  have hm : ∀ w : ℝ, mellin f (ρ + w * I) = Λ.xiIntegral (ρ + w * I) := fun w =>
    (Λ.mellin_thetaAverage_comp_rpow (hs w)).2
  have hf : MellinConvergent f ρ :=
    (Λ.mellin_thetaAverage_comp_rpow (by simpa using hρ)).1
  let C : ℝ := (ρ * Real.Gamma (ρ / 2) / (2 * Real.pi ^ (ρ / 2))) ^ d * Λ.zetaReal ρ
  have hmajor (w : ℝ) : ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)) =
      ρ ^ (-(d : ℝ)) * (1 + (w / ρ) ^ 2) ^ (-(d : ℝ) / 2) := by
    have hsq : ρ ^ 2 + w ^ 2 = ρ ^ 2 * (1 + (w / ρ) ^ 2) := by field_simp
    rw [Complex.norm_add_mul_I, hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hρ0.le]
    congr 2 <;> ring
  have hInt : Integrable fun w : ℝ => ‖(ρ : ℂ) + w * I‖ ^ (-(d : ℝ)) := by
    simp_rw [hmajor]
    exact ((integrable_one_add_sq_rpow_neg hd).comp_div hρ0.ne').const_mul _
  change Integrable (fun w : ℝ => Λ.xiIntegral (ρ + w * I))
  refine (hInt.const_mul C).mono' ((continuous_mellin_vertical hf).congr hm).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  obtain ⟨-, hsum, hxi⟩ := Λ.xiIntegral_eq_gamma_mul_zeta (hs w)
  have hZ := Λ.norm_zeta_le (s := (ρ : ℂ) + w * I) (by simpa using hρ0.ne') hsum
  have hn : 0 < ‖(ρ : ℂ) + w * I‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have h' := congrArg Complex.re h
    exact hρ0.ne' (by simpa using h')
  have hre : ((ρ : ℂ) + w * I).re = ρ := by simp
  have hre₂ : (((ρ : ℂ) + w * I) / 2).re = ρ / 2 := by simp
  rw [hre] at hZ
  rw [hxi, norm_mul, norm_pow, norm_div, norm_mul, Complex.norm_two,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre₂, Real.rpow_neg hn.le,
    Real.rpow_natCast]
  calc _ ≤ (ρ * Real.Gamma (ρ / 2) / ‖(ρ : ℂ) + w * I‖ / (2 * Real.pi ^ (ρ / 2))) ^ d *
          Λ.zetaReal ρ := by
        have := norm_Gamma_half_le hρ0 w
        gcongr
    _ = _ := by simp only [C, div_pow, mul_pow]; field_simp

/-- Mellin inversion at every `q > 0` in the proof of [KKOY, Lemma 8.2]. -/
theorem thetaAverage_sub_one_eq_mellinInv (hd : 2 ≤ Module.finrank ℚ K)
    {ρ : ℝ} (hρ : (Module.finrank K W : ℝ) < ρ) {q : ℝ} (hq : 0 < q) :
    ((Λ.thetaAverage q - 1 : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) • ∫ w : ℝ,
        Λ.xiIntegral (ρ + w * I) * (q : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * (ρ + w * I)) := by
  set d := Module.finrank ℚ K
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  let f : ℝ → ℂ := fun X => ((Λ.thetaAverage (X ^ (d : ℝ)⁻¹) - 1 : ℝ) : ℂ)
  have hm (w : ℝ) : mellin f (ρ + w * I) = Λ.xiIntegral (ρ + w * I) :=
    (Λ.mellin_thetaAverage_comp_rpow (by simpa using hρ)).2
  have hf : MellinConvergent f ρ :=
    (Λ.mellin_thetaAverage_comp_rpow (by simpa using hρ)).1
  have hv : VerticalIntegrable (mellin f) ρ := by
    change Integrable (fun w : ℝ => mellin f (ρ + w * I))
    simp_rw [hm]
    exact Λ.verticalIntegrable_xiIntegral hd hρ
  have hx : 0 < q ^ (d : ℝ) := Real.rpow_pos_of_pos hq _
  have hfx : ContinuousAt f (q ^ (d : ℝ)) := by
    have hpos := Real.rpow_pos_of_pos hx (d : ℝ)⁻¹
    have hp : ContinuousAt (fun X : ℝ => X ^ (d : ℝ)⁻¹) (q ^ (d : ℝ)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
    have hA := ContinuousAt.comp (f := fun X : ℝ => X ^ (d : ℝ)⁻¹) (x := q ^ (d : ℝ))
      (Λ.continuousAt_thetaAverage hpos) hp
    exact continuous_ofReal.continuousAt.comp (hA.sub continuousAt_const)
  have hi := mellinInv_mellin_eq ρ f hx hf hv hfx
  rw [mellinInv] at hi
  simp_rw [hm, smul_eq_mul, ← Complex.cpow_mul_ofReal_nonneg hq.le, Complex.ofReal_natCast,
    mul_neg, f, Real.rpow_rpow_inv hq.le hd0.ne'] at hi
  simpa only [neg_mul, mul_comm (Λ.xiIntegral _)] using hi.symm

end Formalization.MetrizedLattice
