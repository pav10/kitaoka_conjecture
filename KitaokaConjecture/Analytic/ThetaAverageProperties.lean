/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.LatticeBasics
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.Torus

/-!
# Elementary properties of `A_Λ` and `Z_Λ`

Facts used in the proofs of [KKOY, Lemmas 8.2 and 8.4]:

* `MetrizedLattice.integrableOn_theta`: for `q > 0` the theta series `u ↦ Θ_Λ(q, u)` is
  integrable over `𝕋`; it is bounded there, since every class of `𝕋` has a representative with
  all coordinates at least `c > 0`;
* `MetrizedLattice.thetaAverage_antitoneOn`: `A_Λ` is nonincreasing on `(0, ∞)`;
* `MetrizedLattice.norm_zeta_le`: `|Z_Λ(s)| ≤ Z_Λ(Re s)` when the series converges absolutely;
* `MetrizedLattice.zetaReal_antitoneOn`: `Z_Λ` is nonincreasing where it converges if `m(Λ) ≥ 1`.
-/

public section

noncomputable section

open NumberField MeasureTheory Set

namespace Formalization

attribute [local instance] Classical.propDecidable

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
/-- `Θ_Λ(q, u)` is nonincreasing in `q > 0`. -/
theorem theta_anti {q q' : ℝ} (hq : 0 < q) (hqq' : q ≤ q') {u : InfinitePlace K → ℝ}
    (hu : ∀ w, 0 < u w) : Λ.theta q' u ≤ Λ.theta q u := by
  refine Summable.tsum_le_tsum (fun x => Real.exp_le_exp.2 ?_)
    (Λ.summable_theta (hq.trans_le hqq') hu) (Λ.summable_theta hq hu)
  have hS : 0 ≤ ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 :=
    Finset.sum_nonneg fun w _ => by positivity
  have hsq : q ^ 2 ≤ q' ^ 2 := pow_le_pow_left₀ hq.le hqq' 2
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hS) (sub_nonneg.2 hsq)]

omit [FiniteDimensional K W] in
/-- `Θ_Λ(q, u) ≤ Θ_Λ(c q, 1)` if all `u_w ≥ c > 0`. -/
theorem theta_le_theta_const {q c : ℝ} (hq : 0 < q) (hc : 0 < c) {u : InfinitePlace K → ℝ}
    (hu : ∀ w, c ≤ u w) : Λ.theta q u ≤ Λ.theta (q * c) (fun _ => 1) := by
  have hu0 : ∀ w, 0 < u w := fun w => hc.trans_le (hu w)
  refine Summable.tsum_le_tsum (fun x => Real.exp_le_exp.2 ?_) (Λ.summable_theta hq hu0)
    (Λ.summable_theta (mul_pos hq hc) fun _ => one_pos)
  have key : (q * c) ^ 2 * ∑ w, (1 : ℝ) ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 ≤
      q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 := by
    rw [mul_pow, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (sq_nonneg q)
    rw [one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hu w) 2) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left key Real.pi_pos.le
  linarith [this]

omit [FiniteDimensional K W] in
/-- For `q > 0`, `u ↦ Θ_Λ(q, u)` is integrable over `𝕋`. -/
theorem integrableOn_theta [FiniteDimensional K W] (Λ : MetrizedLattice K W)
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun z => Λ.theta q (torusPoint K z)) (unitFundamentalDomain K) := by
  obtain ⟨c, hc, hrep⟩ := exists_unitScale_mem_Icc K
  refine integrableOn_torusPoint_of_bounded (Λ.measurable_theta q)
    (C := Λ.theta (q * c) (fun _ => 1)) fun u hu => ?_
  obtain ⟨ε, hε⟩ := hrep u hu
  rw [abs_of_nonneg ((zero_le_one).trans (Λ.one_le_theta hq hu.1)),
    ← Λ.isUnitInvariant_theta q ε u]
  exact Λ.theta_le_theta_const hq hc fun w => (hε w).1

/-- `A_Λ` is nonincreasing on `(0, ∞)`. -/
theorem thetaAverage_antitoneOn : AntitoneOn Λ.thetaAverage (Ioi 0) := by
  intro q hq q' hq' hqq'
  exact torusAverage_mono (Λ.integrableOn_theta hq') (Λ.integrableOn_theta hq)
    fun u hu => Λ.theta_anti hq hqq' hu.1

omit [FiniteDimensional K W] in
theorem prodNorm_nonneg (x : W) : 0 ≤ Λ.prodNorm x :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [FiniteDimensional K W] in
theorem orbitProdNorm_nonneg (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors) :
    0 ≤ Λ.orbitProdNorm o := by
  induction o using Quotient.inductionOn with
  | h x => exact Λ.prodNorm_nonneg _

omit [FiniteDimensional K W] in
/-- If `m(Λ) ≥ 1`, then `p(x) ≥ 1` on every orbit. -/
theorem one_le_orbitProdNorm (hm : 1 ≤ Λ.minimum)
    (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors) : 1 ≤ Λ.orbitProdNorm o := by
  induction o using Quotient.inductionOn with
  | h x =>
    have hx0 : ((x.1 : Λ.lattice) : W) ≠ 0 := fun h => x.2 (Subtype.ext h)
    have hle := hm.trans (Λ.minimum_le (x.1 : Λ.lattice).2 hx0)
    have hp := Λ.prodNorm_nonneg ((x.1 : Λ.lattice) : W)
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast Module.finrank_pos)
    by_contra hlt
    push Not at hlt
    have := Real.rpow_lt_one hp hlt hd
    exact absurd hle (not_le.2 this)

omit [FiniteDimensional K W] in
/-- `|Z_Λ(s)| ≤ Z_Λ(Re s)` if the series defining `Z_Λ(s)` converges absolutely. -/
theorem norm_zeta_le [FiniteDimensional K W] (Λ : MetrizedLattice K W) {s : ℂ} (hs : s.re ≠ 0)
    (hsum : Summable fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors =>
      ‖((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s)‖) :
    ‖Λ.zeta s‖ ≤ Λ.zetaReal s.re := by
  have hR := NumberField.Units.regulator_pos K
  have hnorm : ∀ o, ‖((Λ.orbitProdNorm o : ℝ) : ℂ) ^ (-s)‖ = Λ.orbitProdNorm o ^ (-s.re) :=
    fun o => by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg (Λ.orbitProdNorm_nonneg o)
        (by simpa using hs), Complex.neg_re]
  rw [zeta, zetaReal, norm_mul]
  have h2 : ‖(2 : ℂ) / (NumberField.Units.regulator K : ℂ)‖ =
      2 / NumberField.Units.regulator K := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_two]
  rw [h2]
  refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum).trans_eq ?_) (by positivity)
  exact tsum_congr hnorm

omit [FiniteDimensional K W] in
/-- If `m(Λ) ≥ 1` and the series converges at `s`, then `Z_Λ(s') ≤ Z_Λ(s)` for `s ≤ s'`. -/
theorem zetaReal_le_of_le [FiniteDimensional K W] (Λ : MetrizedLattice K W)
    (hm : 1 ≤ Λ.minimum) {s s' : ℝ} (hss' : s ≤ s')
    (hsum : Summable fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors =>
      Λ.orbitProdNorm o ^ (-s)) :
    Λ.zetaReal s' ≤ Λ.zetaReal s := by
  have hR := NumberField.Units.regulator_pos K
  have hle : ∀ o, Λ.orbitProdNorm o ^ (-s') ≤ Λ.orbitProdNorm o ^ (-s) := fun o =>
    Real.rpow_le_rpow_of_exponent_le (Λ.one_le_orbitProdNorm hm o) (by linarith)
  have hsum' : Summable fun o => Λ.orbitProdNorm o ^ (-s') :=
    hsum.of_nonneg_of_le (fun o => Real.rpow_nonneg (Λ.orbitProdNorm_nonneg o) _) hle
  exact mul_le_mul_of_nonneg_left (hsum'.tsum_le_tsum hle hsum) (by positivity)

omit [FiniteDimensional K W] in
theorem zetaReal_nonneg [FiniteDimensional K W] (Λ : MetrizedLattice K W) (s : ℝ) :
    0 ≤ Λ.zetaReal s :=
  mul_nonneg (div_nonneg zero_le_two (NumberField.Units.regulator_pos K).le)
    (tsum_nonneg fun o => Real.rpow_nonneg (Λ.orbitProdNorm_nonneg o) _)

end MetrizedLattice

end Formalization
