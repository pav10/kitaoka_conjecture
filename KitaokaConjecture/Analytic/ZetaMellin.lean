/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MellinContinuation
public import KitaokaConjecture.Analytic.HeckeIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Absolute convergence and the complex Hecke integral formula

For [KKOY, Lemma 8.1], the zeta series converges absolutely on `Re s > r`. There the real
Hecke integral formula extends by holomorphic uniqueness to give (8.1):
`Ξ_Λ(s) = (Γ(s/2)/(2π^{s/2}))^d Z_Λ(s)`.
-/

public section

noncomputable section

open NumberField Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Formalization

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
/-- `Z_Λ` at real points is real. -/
theorem zeta_ofReal [FiniteDimensional K W] (Λ : MetrizedLattice K W) (s : ℝ) :
    Λ.zeta s = Λ.zetaReal s := by
  have h : ∀ o, ((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-(s : ℂ)) = ((Λ.orbitProdNorm o ^ (-s) : ℝ) : ℂ) :=
    fun o => by rw [Complex.ofReal_cpow (Λ.orbitProdNorm_nonneg o), Complex.ofReal_neg]
  simp only [zeta, zetaReal, h, ← Complex.ofReal_tsum]
  push_cast
  rfl

/-- In rank zero the zeta series is empty. -/
theorem zeta_eq_zero_of_finrank_zero (hr : Module.finrank K W = 0) (s : ℂ) : Λ.zeta s = 0 := by
  have : Subsingleton W := Module.finrank_zero_iff.1 hr
  have : IsEmpty Λ.NonzeroVectors := ⟨fun x => x.2 (Subsingleton.elim _ _)⟩
  simp [zeta, tsum_empty]

/-! ### Absolute convergence of `Z_Λ` and (8.1) -/

private theorem orbitProdNorm_pos (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors) :
    0 < Λ.orbitProdNorm o := by
  rw [Λ.orbitProdNorm_eq]
  refine Finset.prod_pos fun w _ => norm_pos_iff.2 (Λ.toSpace_ne_zero_of_ne_zero ?_ w)
  intro h
  exact o.out.2 (Subtype.ext h)

/-- For `Re s > r` the series `Z_Λ(s)` converges absolutely [KKOY, Lemma 8.1]. -/
theorem summable_norm_orbitProdNorm_cpow {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) :
    Summable (fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors =>
      ‖((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s)‖) := by
  refine (Λ.summable_and_integral_eq hs).1.congr fun o => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (Λ.orbitProdNorm_pos o), Complex.neg_re]

/-- The Gamma factor `(Γ(s/2) / (2 π^{s/2}))^d` of (8.1). -/
private def gammaFactor (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (Gamma (s / 2) / (2 * (Real.pi : ℂ) ^ (s / 2))) ^ Module.finrank ℚ K

/-- (8.1) for real `s > r`. -/
private theorem xiIntegral_ofReal_eq {σ : ℝ}
    (hσ : (Module.finrank K W : ℝ) < σ) : Λ.xiIntegral σ = gammaFactor K σ * Λ.zeta σ := by
  have h := (Λ.summable_and_integral_eq hσ).2
  have hm : mellin (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ))
      ((Module.finrank ℚ K : ℂ) * σ) = ((∫ q in Ioi 0,
        q ^ ((Module.finrank ℚ K : ℝ) * σ - 1) * (Λ.thetaAverage q - 1) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht.le]
    push_cast
    rfl
  rw [xiIntegral, hm, zeta_ofReal, gammaFactor, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, h]
  have hπ : (Real.pi : ℂ) ^ ((σ : ℂ) / 2) = ((Real.pi ^ (σ / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  rw [show ((σ / 2 : ℝ) : ℂ) = (σ : ℂ) / 2 by push_cast; rfl, hπ]
  push_cast
  rfl

private theorem differentiableOn_zeta :
    DifferentiableOn ℂ Λ.zeta {s : ℂ | (Module.finrank K W : ℝ) < s.re} := by
  intro s₀ (hs₀ : (Module.finrank K W : ℝ) < s₀.re)
  set a : ℝ := ((Module.finrank K W : ℝ) + s₀.re) / 2
  set b : ℝ := s₀.re + 1
  let V : Set ℂ := {s | a < s.re} ∩ {s | s.re < b}
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hs₀V : s₀ ∈ V := ⟨show a < s₀.re by simp only [a]; linarith,
    show s₀.re < b by simp only [b]; linarith⟩
  have ha := (Λ.summable_and_integral_eq (σ := a) (by simp only [a]; linarith)).1
  have hb := (Λ.summable_and_integral_eq (σ := b) (by simp only [b]; linarith)).1
  have hsum : DifferentiableOn ℂ (fun s => ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ
      Λ.NonzeroVectors, ((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s)) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm (ha.add hb) (fun o => ?_) hV
      (fun o s hs => ?_)
    · intro s _
      have hp : ((Λ.orbitProdNorm o : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Λ.orbitProdNorm_pos o).ne'
      exact (differentiableAt_id.neg.const_cpow (Or.inl hp)).differentiableWithinAt
    · have hp := Λ.orbitProdNorm_pos o
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
      have hsa : a < s.re := hs.1
      have hsb : s.re < b := hs.2
      have h1 := Real.rpow_nonneg hp.le (-a)
      have h2 := Real.rpow_nonneg hp.le (-b)
      rcases le_or_gt 1 (Λ.orbitProdNorm o) with h | h
      · have := Real.rpow_le_rpow_of_exponent_le h (show -s.re ≤ -a by linarith)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_ge hp h.le (show -b ≤ -s.re by linarith)
        linarith
  have hz : DifferentiableOn ℂ Λ.zeta V := by
    have : Λ.zeta = fun s => 2 / (NumberField.Units.regulator K : ℂ) *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          ((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s) := funext fun s => rfl
    rw [this]
    exact hsum.const_mul _
  exact (hz.differentiableAt (hV.mem_nhds hs₀V)).differentiableWithinAt

omit [IsTotallyReal K] in
private theorem differentiableOn_gammaFactor :
    DifferentiableOn ℂ (gammaFactor K) {s : ℂ | 0 < s.re} := by
  intro s (hs : 0 < s.re)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hG : DifferentiableAt ℂ (fun s : ℂ => Gamma (s / 2)) s := by
    refine (Complex.differentiableAt_Gamma _ fun m h => ?_).comp s
      (differentiableAt_id.div_const 2)
    have := congrArg Complex.re h
    simp only [Complex.div_re, Complex.neg_re, Complex.natCast_re] at this
    norm_num at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hPi : DifferentiableAt ℂ (fun s : ℂ => 2 * (Real.pi : ℂ) ^ (s / 2)) s :=
    (differentiableAt_const 2).mul ((differentiableAt_id.div_const 2).const_cpow (Or.inl hπ))
  have h0 : 2 * (Real.pi : ℂ) ^ (s / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff_of_exponent_ne_zero ?_ |>.2 hπ)
  · exact ((hG.div hPi h0).pow _).differentiableWithinAt
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith

private theorem differentiableOn_xi :
    DifferentiableOn ℂ Λ.xi {s : ℂ | (Module.finrank K W : ℝ) < s.re} := by
  intro s (hs : (Module.finrank K W : ℝ) < s.re)
  have hs0 : s ≠ 0 := fun h => by
    simp only [h, Complex.zero_re] at hs
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Module.finrank K W)]
  have hsr : s - Module.finrank K W ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have h1 := Λ.differentiable_xi_sub_poles s
  have h2a : DifferentiableAt ℂ (fun s : ℂ => (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W)) s :=
    (differentiableAt_const _).div ((differentiableAt_id (x := s)).sub_const _) hsr
  have h2b : DifferentiableAt ℂ (fun s : ℂ => 1 / s) s :=
    (differentiableAt_const (c := (1 : ℂ))).div (differentiableAt_id (x := s)) hs0
  have h2 := h2a.sub h2b
  convert (h1.add h2).differentiableWithinAt using 1
  funext s
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- [KKOY, Lemma 8.1], absolute convergence and (8.1). -/
theorem xiIntegral_eq_gamma_mul_zeta {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) :
    MellinConvergent (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ))
        ((Module.finrank ℚ K : ℂ) * s) ∧
      Summable (fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors =>
        ‖((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s)‖) ∧
      Λ.xiIntegral s = (Gamma (s / 2) / (2 * (Real.pi : ℂ) ^ (s / 2))) ^ Module.finrank ℚ K *
        Λ.zeta s := by
  refine ⟨Λ.mellinConvergent_thetaAverage_sub_one hs,
    Λ.summable_norm_orbitProdNorm_cpow hs, ?_⟩
  set r : ℝ := ((Module.finrank K W : ℕ) : ℝ)
  let U : Set ℂ := {s : ℂ | r < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hf : AnalyticOnNhd ℂ Λ.xi U := (Λ.differentiableOn_xi ).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s => gammaFactor K s * Λ.zeta s) U :=
    ((differentiableOn_gammaFactor.mono fun s (hs : r < s.re) => (show 0 < s.re by
      linarith)).mul (Λ.differentiableOn_zeta )).analyticOnNhd hU
  have hz₀ : (((r + 1 : ℝ)) : ℂ) ∈ U := by
    change r < ((r + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  have hreal : ∀ᶠ t : ℝ in 𝓝[≠] (r + 1), Λ.xi t = gammaFactor K t * Λ.zeta t := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by linarith : r < r + 1))] with t ht
    rw [Λ.xi_eq_xiIntegral (by rwa [Complex.ofReal_re]), Λ.xiIntegral_ofReal_eq ht]
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (r + 1)) (𝓝[≠] (((r + 1 : ℝ)) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.tendsto _ |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => fun h =>
        ht (Complex.ofReal_injective h))
  have hfg := hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt r).isPreconnected hz₀ (htend.frequently hreal.frequently)
  rw [← Λ.xi_eq_xiIntegral hs]
  exact hfg hs

end MetrizedLattice

end Formalization
