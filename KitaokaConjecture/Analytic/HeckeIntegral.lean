/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ThetaAverageAsymptotics
public import KitaokaConjecture.Analytic.Unfolding
public import KitaokaConjecture.Analytic.HyperplaneIntegral
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.Torus

/-!
# Hecke's integral formula for metrized lattices, real exponents

The real case of [KKOY, Lemma 8.1]: for real `σ > r`, the series `∑_{x ∈ (Λ ∖ 0)/U} p(x)^{-σ}`
converges and
`d ∫_0^∞ (A_Λ(q) - 1) q^{dσ} dq/q = (Γ(σ/2) / (2 π^{σ/2}))^d Z_Λ(σ)`.

By Lemma 7.2 applied to `Φ(w) = exp(-π q² ∑_i w_i²)` and Tonelli's theorem, the left side is
`(2 / Reg_K) ∑_x d ∫_0^∞ ∫_{ℝ^d_0} exp(-π q² ∑_i e^{2 z_i} ‖x_i‖²) q^{dσ} dz dq/q`; the
substitution `w_i = z_i + log q` (Jacobian `d`) turns each double integral into
`∏_i ∫_ℝ exp(-π e^{2w} ‖x_i‖²) e^{σ w} dw = ∏_i Γ(σ/2) / (2 π^{σ/2}) ‖x_i‖^{-σ}`.
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory Set

namespace Formalization

attribute [local instance] Classical.propDecidable

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-- `x_w ≠ 0` for `x ≠ 0`: if `x_w = 0` then `σ_w(ℓ(x)) = ⟪ℓ_w, x_w⟫ = 0` for every `ℓ ∈ W^*`. -/
theorem toSpace_ne_zero_of_ne_zero {x : W} (hx : x ≠ 0) (w : InfinitePlace K) :
    Λ.toSpace w x ≠ 0 := by
  intro h
  apply hx
  refine (Module.forall_dual_apply_eq_zero_iff K x).1 fun ℓ => ?_
  have h1 := Λ.inner_dualVector_toSpace w ℓ x
  rw [h, inner_zero_right] at h1
  exact (realEmbedding K w).injective (by rw [← h1, map_zero])

/-- `A_Λ(q) - 1` unfolded by Lemma 7.2 [KKOY, proof of Lemma 8.1]. -/
theorem ofReal_thetaAverage_sub_one_eq {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (Λ.thetaAverage q - 1) = ENNReal.ofReal (2 / regulator K) *
      ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
        ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * q ^ 2 *
          ∑ w, (Real.exp (hyperplaneEmbed w₀ z w) * ‖Λ.toSpace w o.out.1‖) ^ 2)) := by
  have hΦ : Measurable fun y : InfinitePlace K → ℝ =>
      ENNReal.ofReal (Real.exp (-Real.pi * q ^ 2 * ∑ w, y w ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun y : InfinitePlace K → ℝ =>
      Real.exp (-Real.pi * q ^ 2 * ∑ w, y w ^ 2)).measurable
  have h := torusLAverage_tsum_nonzeroVectors Λ hΦ
  rw [← h]
  have hint : IntegrableOn (fun z => Λ.theta q (torusPoint K z) - 1) (unitFundamentalDomain K) :=
    (Λ.integrableOn_theta hq).sub (integrableOn_const (volume_unitFundamentalDomain_lt_top K).ne)
  rw [torusLAverage_congr (G := fun u => ENNReal.ofReal (Λ.theta q u - 1)) ?_,
    torusLAverage_ofReal hint fun u hu => sub_nonneg.2 (Λ.one_le_theta hq hu.1),
    torusAverage_sub (Λ.integrableOn_theta hq)
      (integrableOn_const (volume_unitFundamentalDomain_lt_top K).ne), torusAverage_const]
  · rfl
  intro u hu
  set g : Λ.lattice → ℝ := fun x =>
    Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2) with hg
  have hsum : Summable g := Λ.summable_theta hq hu.1
  have h1 : Λ.theta q u - 1 = ∑' x : Λ.NonzeroVectors, g x.1 := by
    rw [theta, hsum.tsum_eq_add_tsum_ite 0]
    have h0 : g 0 = 1 := by simp [hg]
    rw [h0, add_sub_cancel_left]
    rw [show (∑' x : Λ.NonzeroVectors, g x.1) = ∑' x : ({x | x ≠ 0} : Set Λ.lattice), g x from
      rfl, tsum_subtype]
    refine tsum_congr fun x => ?_
    by_cases hx : x = 0 <;> simp [hx]
  rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun x => (Real.exp_pos _).le) (hsum.subtype _)]
  refine tsum_congr fun x => ?_
  simp only [mul_pow, Finset.mul_sum]

/-- The double integral attached to one orbit [KKOY, proof of Lemma 8.1]:
`∫_0^∞ ∫_{ℝ^d_0} exp(-π q² ∑_w e^{2 z_w} a_w²) q^{dσ} dz dq/q = d⁻¹ (Γ(σ/2)/(2π^{σ/2}))^d
(∏_w a_w)^{-σ}`. -/
theorem lintegral_lintegral_orbit_eq {σ : ℝ} (hσ : 0 < σ) {a : InfinitePlace K → ℝ}
    (ha : ∀ w, 0 < a w) :
    ∫⁻ q in Ioi 0, ∫⁻ z : logSpace K,
        ENNReal.ofReal (q ^ ((Module.finrank ℚ K : ℝ) * σ - 1)) *
          ENNReal.ofReal (Real.exp (-Real.pi * q ^ 2 *
            ∑ w, (Real.exp (hyperplaneEmbed w₀ z w) * a w) ^ 2)) =
      (Module.finrank ℚ K : ENNReal)⁻¹ * ENNReal.ofReal
        ((Real.Gamma (σ / 2) / (2 * Real.pi ^ (σ / 2))) ^ Module.finrank ℚ K *
          (∏ w, a w) ^ (-σ)) := by
  set d : ℕ := Module.finrank ℚ K with hd
  let φ : InfinitePlace K → ℝ → ℝ := fun w v =>
    Real.exp (σ * v) * Real.exp (-Real.pi * Real.exp (2 * v) * a w ^ 2)
  have hcard : (Fintype.card (InfinitePlace K) : ℝ) = d := by
    rw [card_infinitePlace K]
  have hpt : ∀ (t : ℝ) (z : logSpace K), Real.exp t * (Real.exp t ^ ((d : ℝ) * σ - 1) *
      Real.exp (-Real.pi * Real.exp t ^ 2 *
        ∑ w, (Real.exp (hyperplaneEmbed w₀ z w) * a w) ^ 2)) =
      ∏ w, φ w (hyperplaneEmbed w₀ z w + t) := by
    intro t z
    simp only [φ, Finset.prod_mul_distrib, ← Real.exp_sum]
    have e1 : Real.exp t * Real.exp t ^ ((d : ℝ) * σ - 1) =
        Real.exp (∑ w, σ * (hyperplaneEmbed w₀ z w + t)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hyperplaneEmbed, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    have e2 : -Real.pi * Real.exp t ^ 2 *
        ∑ w, (Real.exp (hyperplaneEmbed w₀ z w) * a w) ^ 2 =
        ∑ w, -Real.pi * Real.exp (2 * (hyperplaneEmbed w₀ z w + t)) * a w ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [show 2 * (hyperplaneEmbed w₀ z w + t) =
          (hyperplaneEmbed w₀ z w + t) + (hyperplaneEmbed w₀ z w + t) by ring,
        Real.exp_add, Real.exp_add]
      ring
    rw [← mul_assoc, e1, e2]
  have hφint : ∀ w, ∫⁻ v, ENNReal.ofReal (φ w v) =
      ENNReal.ofReal (Real.Gamma (σ / 2) / (2 * Real.pi ^ (σ / 2)) * a w ^ (-σ)) :=
    fun w => lintegral_exp_mul_exp_neg_pi_exp_mul (ha w) hσ
  have hφ0 : ∀ w v, 0 ≤ φ w v := fun w v => by positivity
  have hφc : ∀ w, Continuous (φ w) := fun w => by fun_prop
  have hφi : ∀ w, Integrable (φ w) := fun w =>
    ⟨(hφc w).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hφ0 w)), hφint w]
      exact ENNReal.ofReal_lt_top⟩
  have hφI : ∀ w, ∫ v, φ w v = Real.Gamma (σ / 2) / (2 * Real.pi ^ (σ / 2)) * a w ^ (-σ) := by
    intro w
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hφ0 w))
      (hφc w).aestronglyMeasurable, hφint w, ENNReal.toReal_ofReal]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < σ / 2)
    have := (ha w)
    positivity
  have hF : Measurable fun v : InfinitePlace K → ℝ => ENNReal.ofReal (∏ w, φ w (v w)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_Ioi_zero_eq_lintegral_exp]
  have hstep : ∀ t : ℝ, ENNReal.ofReal (Real.exp t) * ∫⁻ z : logSpace K,
      ENNReal.ofReal (Real.exp t ^ ((d : ℝ) * σ - 1)) * ENNReal.ofReal (Real.exp
        (-Real.pi * Real.exp t ^ 2 * ∑ w, (Real.exp (hyperplaneEmbed w₀ z w) * a w) ^ 2)) =
      ∫⁻ z : logSpace K, ENNReal.ofReal (∏ w, φ w (hyperplaneEmbed w₀ z w + t)) := by
    intro t
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hpt]
  simp_rw [hstep]
  rw [lintegral_lintegral_hyperplaneEmbed_add w₀ hF, lintegral_ofReal_prod_eq hφi hφ0,
    card_infinitePlace K]
  simp_rw [hφI]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_infinitePlace K,
    Real.finsetProd_rpow _ _ fun w _ => (ha w).le]

omit [FiniteDimensional K W] in
/-- `p` on an orbit is `p` of its representative. -/
theorem orbitProdNorm_eq (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors) :
    Λ.orbitProdNorm o = ∏ w, ‖Λ.toSpace w o.out.1‖ := by
  conv_lhs => rw [← Quotient.out_eq o]
  rfl

/-- The real case of [KKOY, Lemma 8.1]: for real `σ > r`, `Z_Λ(σ)` converges and
`d ∫_0^∞ (A_Λ(q) - 1) q^{dσ} dq/q = (Γ(σ/2) / (2 π^{σ/2}))^d Z_Λ(σ)`. -/
theorem summable_and_integral_eq {σ : ℝ}
    (hσ : (Module.finrank K W : ℝ) < σ) :
    Summable (fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors =>
        Λ.orbitProdNorm o ^ (-σ)) ∧
      (Module.finrank ℚ K : ℝ) * ∫ q in Ioi 0,
          q ^ ((Module.finrank ℚ K : ℝ) * σ - 1) * (Λ.thetaAverage q - 1) =
        (Real.Gamma (σ / 2) / (2 * Real.pi ^ (σ / 2))) ^ Module.finrank ℚ K * Λ.zetaReal σ := by
  set d : ℕ := Module.finrank ℚ K with hd
  have hσ0 : 0 < σ := lt_of_le_of_lt (Nat.cast_nonneg _) hσ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set γ : ℝ := Real.Gamma (σ / 2) / (2 * Real.pi ^ (σ / 2)) with hγ
  have hγ0 : 0 < γ := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < σ / 2)
    positivity
  set f : ℝ → ℝ := fun q => q ^ ((d : ℝ) * σ - 1) * (Λ.thetaAverage q - 1) with hf
  -- integrability, from the Mellin convergence of `A_Λ - 1`
  have hconv := Λ.mellinConvergent_thetaAverage_sub_one (s := (σ : ℂ)) (by simpa using hσ)
  have hInt : IntegrableOn f (Ioi 0) := by
    refine (hconv.re).congr_fun (fun q (hq : 0 < q) => ?_) measurableSet_Ioi
    simp only [hf, smul_eq_mul]
    rw [show ((d : ℂ) * (σ : ℂ) - 1) = (((d : ℝ) * σ - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hq.le, ← Complex.ofReal_mul]
    exact RCLike.ofReal_re (K := ℂ) _
  have hf0 : ∀ q ∈ Ioi (0 : ℝ), 0 ≤ f q := fun q (hq : 0 < q) =>
    mul_nonneg (Real.rpow_nonneg hq.le _) (sub_nonneg.2 (Λ.one_le_thetaAverage hq))
  have h1 : ENNReal.ofReal (∫ q in Ioi 0, f q) = ∫⁻ q in Ioi 0, ENNReal.ofReal (f q) :=
    ofReal_integral_eq_lintegral_ofReal hInt
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hf0))
  -- unfolding and Tonelli
  set E : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors → ℝ → logSpace K → ENNReal :=
    fun o q z => ENNReal.ofReal (Real.exp (-Real.pi * q ^ 2 *
      ∑ w, (Real.exp (hyperplaneEmbed w₀ z w) * ‖Λ.toSpace w o.out.1‖) ^ 2)) with hE
  have hEm : ∀ o, Measurable fun p : ℝ × logSpace K => E o p.1 p.2 := fun o =>
    ENNReal.measurable_ofReal.comp (by
      have hc : Continuous (hyperplaneEmbed (w₀ : InfinitePlace K)) := continuous_hyperplaneEmbed
      have hc' : ∀ w, Continuous fun p : ℝ × logSpace K => hyperplaneEmbed w₀ p.2 w :=
        fun w => (continuous_apply w).comp (hc.comp continuous_snd)
      exact (by fun_prop : Continuous fun p : ℝ × logSpace K => Real.exp (-Real.pi * p.1 ^ 2 *
        ∑ w, (Real.exp (hyperplaneEmbed w₀ p.2 w) * ‖Λ.toSpace w o.out.1‖) ^ 2)).measurable)
  have h2 : ∫⁻ q in Ioi 0, ENNReal.ofReal (f q) = ENNReal.ofReal (2 / regulator K) *
      ∑' o, ∫⁻ q in Ioi 0, ∫⁻ z, ENNReal.ofReal (q ^ ((d : ℝ) * σ - 1)) * E o q z := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun q =>
        ENNReal.ofReal (2 / regulator K) * ∑' o, ENNReal.ofReal (q ^ ((d : ℝ) * σ - 1)) *
          ∫⁻ z, E o q z) fun q (hq : 0 < q) => by
        simp only [hf]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _), Λ.ofReal_thetaAverage_sub_one_eq hq,
          mul_left_comm, ENNReal.tsum_mul_left]]
    have hm : ∀ o, AEMeasurable (fun q : ℝ => ENNReal.ofReal (q ^ ((d : ℝ) * σ - 1)) *
        ∫⁻ z, E o q z) (volume.restrict (Ioi 0)) := fun o =>
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (hEm o).lintegral_prod_right').aemeasurable
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hm]
    congr 1
    refine tsum_congr fun o => lintegral_congr fun q => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h3 : ∀ o, ∫⁻ q in Ioi 0, ∫⁻ z, ENNReal.ofReal (q ^ ((d : ℝ) * σ - 1)) * E o q z =
      (d : ENNReal)⁻¹ * ENNReal.ofReal (γ ^ d * Λ.orbitProdNorm o ^ (-σ)) := by
    intro o
    rw [Λ.orbitProdNorm_eq o]
    exact lintegral_lintegral_orbit_eq hσ0 fun w =>
      norm_pos_iff.2 (Λ.toSpace_ne_zero_of_ne_zero (fun h => o.out.2 (Subtype.ext h)) w)
  simp_rw [h3] at h2
  rw [ENNReal.tsum_mul_left] at h2
  have hg0 : ∀ o, 0 ≤ γ ^ d * Λ.orbitProdNorm o ^ (-σ) := fun o =>
    mul_nonneg (pow_nonneg hγ0.le _) (Real.rpow_nonneg (Λ.orbitProdNorm_nonneg o) _)
  have hReg : 0 < 2 / regulator K := div_pos two_pos (regulator_pos K)
  have hfin : ∑' o, ENNReal.ofReal (γ ^ d * Λ.orbitProdNorm o ^ (-σ)) ≠ ⊤ := by
    intro htop
    have : ENNReal.ofReal (∫ q in Ioi 0, f q) = ⊤ := by
      rw [h1, h2, htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top d)),
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hReg).ne']
    exact ENNReal.ofReal_ne_top this
  have hsum' : Summable fun o => γ ^ d * Λ.orbitProdNorm o ^ (-σ) :=
    (ENNReal.summable_toReal hfin).congr fun o => ENNReal.toReal_ofReal (hg0 o)
  have hγd : γ ^ d ≠ 0 := pow_ne_zero _ hγ0.ne'
  have hsum : Summable fun o => Λ.orbitProdNorm o ^ (-σ) :=
    (hsum'.mul_left (γ ^ d)⁻¹).congr fun o => by rw [← mul_assoc, inv_mul_cancel₀ hγd, one_mul]
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum'] at h2
  have key : ENNReal.ofReal (∫ q in Ioi 0, f q) = ENNReal.ofReal
      (2 / regulator K * ((d : ℝ)⁻¹ * ∑' o, γ ^ d * Λ.orbitProdNorm o ^ (-σ))) := by
    rw [h1, h2, ENNReal.ofReal_mul hReg.le, ENNReal.ofReal_mul (inv_nonneg.2 hd0.le),
      ENNReal.ofReal_inv_of_pos hd0, ENNReal.ofReal_natCast]
  have hT : 0 ≤ ∑' o, γ ^ d * Λ.orbitProdNorm o ^ (-σ) := tsum_nonneg hg0
  have hM := (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hf0)
    (by positivity)).1 key
  rw [hM, zetaReal, tsum_mul_left]
  field_simp

end MetrizedLattice

end Formalization
