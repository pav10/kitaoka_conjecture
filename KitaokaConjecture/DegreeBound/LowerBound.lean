/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.AverageBound
public import KitaokaConjecture.Analytic.SmoothedExponential
public import KitaokaConjecture.Analytic.MinkowskiLattice
public import KitaokaConjecture.Analytic.Unfolding
public import KitaokaConjecture.Analytic.ThetaAverageProperties
public import KitaokaConjecture.DegreeBound.Comparison
public import KitaokaConjecture.Numerics.DegreeBoundNumerics
public import Mathlib.MeasureTheory.Function.EssSup
import all KitaokaConjecture.Analytic.SmoothedExponential
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.MinkowskiLattice
import all KitaokaConjecture.DegreeBound.Comparison

/-!
# A lower bound for the smoothed count of totally positive integers

[KKOY, Lemma 9.3]: for `d ≥ 2000`, `t ≥ 0.1581` and `y = 1/(Dt)` there is a measurable
`ℰ : 𝕋 → [0, ∞)` with `av ℰ < 0.01` such that
`∑_{α ∈ 𝓞} ∏_w f(π y² u_w² σ_w(α)) ≥ (1 - ℰ(u)) ((1 - 1/a)/(π y² √D))^d` for every `u ∈ 𝕋`,
where `f = smoothedExp a` with `a = 180`.

The proof follows the manuscript. Poisson summation over `σ(𝓞) ⊂ ℝ^d`, whose dual lattice is
`σ(𝔡⁻¹)` and whose covolume is `D^{d/2}`, bounds the sum below by the term at `ξ = 0` minus the
absolute values of the other terms, which gives the inequality with
`ℰ(u) = ∑_{ξ ∈ 𝔡⁻¹ ∖ 0} ∏_w g(c u_w^{-2} ‖ξ_w‖)`, where `Λ = 𝔡⁻¹` carries the norms
`‖ξ_w‖ = D |σ_w(ξ)|` and `c = 2 D t²` (`le_tsum_prod_smoothedExp`). We define `ℰ(u) = ℰ'(u⁻²)`
with `ℰ'(v) = ∑_{ξ ∈ Λ ∖ 0} ∏_w g(c v_w ‖ξ_w‖)` (`errorSum`), so that Lemma 7.2 applies to
`ℰ'`, and bound `av ℰ = av ℰ'` by the hyperplane integral bound and Proposition 8.5(b)
(`torusLAverage_errorSum_le`). Since `av` is a Bochner integral, we also record that `ℰ` is
integrable over `𝕋`, which the manuscript's `av ℰ < 0.01` for the nonnegative function `ℰ`
contains.
-/

public section

noncomputable section

open NumberField MeasureTheory NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped FourierTransform

namespace Formalization

attribute [local instance] Classical.propDecidable

universe u

theorem smoothedExpProfile_abs (a x : ℝ) : smoothedExpProfile a |x| = smoothedExpProfile a x := by
  unfold smoothedExpProfile
  rw [sq_abs]

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

section Odlyzko

/-- `D > 43.5` for `d ≥ 2000`, from Odlyzko's bound `D^d ≥ 60.1^d e^{-254}` [KKOY, proof of
Lemma 9.3]. -/
theorem lt_rootDiscriminant (hOd : OdlyzkoDiscriminantBound.{u})
    (hd : 2000 ≤ Module.finrank ℚ K) : 43.5 < rootDiscriminant K := by
  have hr : InfinitePlace.nrRealPlaces K = Module.finrank ℚ K := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, add_zero] at this
    exact this
  have h := hOd K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, pow_zero, mul_one, hr,
    ← rootDiscriminant_pow_finrank] at h
  set d := Module.finrank ℚ K
  by_contra hle
  push Not at hle
  have h1 : rootDiscriminant K ^ d ≤ 43.5 ^ d := pow_le_pow_left₀ (rootDiscriminant_pos K).le hle d
  have h2 : (43.5 : ℝ) ^ d < (60.1 * Real.exp (-0.127)) ^ d :=
    pow_lt_pow_left₀ Numerics.lt_mul_exp_neg (by norm_num) (by omega)
  have h3 : (60.1 * Real.exp (-0.127)) ^ d ≤ 60.1 ^ d * Real.exp (-254) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    gcongr
    have : (2000 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  linarith

end Odlyzko

section Comparison

/-- `0 ≤ f ≤ f₀`: the sum of `Lemma 9.3` is at most the left-hand side of (9.1)
[KKOY, proof of Theorem 1.3]. -/
theorem tsum_prod_smoothedExp_le_positiveThetaSum {y : ℝ} (hy : 0 < y)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    ∑' α : 𝓞 K, ∏ w, smoothedExp 180 (Real.pi * y ^ 2 * u w ^ 2 * realEmbedding K w (α : K)) ≤
      QuadLattice.positiveThetaSum y u := by
  set c : InfinitePlace K → ℝ := fun w => Real.pi * y ^ 2 * u w ^ 2 with hc_def
  have hc : ∀ w, 0 < c w := fun w => by have := hu.1 w; positivity
  set h : 𝓞 K → ℝ := fun α => ∏ w, smoothedExp 180 (c w * realEmbedding K w (α : K)) with hh
  have h0 : ∀ α, 0 ≤ h α := fun α =>
    Finset.prod_nonneg fun w _ => smoothedExp_nonneg (by norm_num) _
  have hsupp : Function.support h ⊆ {α | Pos α} := by
    intro α hα
    rw [Set.mem_ofPred_eq, Pos, totallyPositive_iff]
    intro w
    by_contra hneg
    push Not at hneg
    exact hα (Finset.prod_eq_zero (Finset.mem_univ w)
      (smoothedExp_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hc w).le hneg)))
  have hsum : Summable h := by
    have := summable_norm_prod_smoothedExp (a := 180) (by norm_num) hc (integerLattice K)
    rw [← integerLatticeEquiv.summable_iff] at this
    refine this.congr fun α => ?_
    simp only [Function.comp_apply, norm_prod, Complex.norm_real, coe_integerLatticeEquiv,
      minkowski_apply, h]
    exact Finset.prod_congr rfl fun w _ =>
      Real.norm_of_nonneg (smoothedExp_nonneg (by norm_num) _)
  set c₀ := Finset.univ.inf' Finset.univ_nonempty c
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun w _ => hc w
  have hc₀w : ∀ w, c₀ ≤ c w := fun w => Finset.inf'_le _ (Finset.mem_univ w)
  obtain ⟨C, hC⟩ := exists_exp_neg_mul_le hc₀ (Module.finrank ℚ K + 1)
  have hk : Summable fun α : 𝓞 K =>
      C * (1 + ‖minkowski K α‖) ^ (-((Module.finrank ℚ K + 1 : ℕ) : ℝ)) := by
    have := summable_one_add_norm_rpow_neg (integerLattice K)
      (p := ((Module.finrank ℚ K + 1 : ℕ) : ℝ))
      (by rw [finrank_euclideanSpace, card_infinitePlace]; push_cast; linarith)
    rw [← integerLatticeEquiv.summable_iff] at this
    exact this.mul_left C
  have hθ : Summable fun α : {α : 𝓞 K // Pos α} =>
      Real.exp (-Real.pi * y ^ 2 * ∑ w, u w ^ 2 * realEmbedding K w ((α : 𝓞 K) : K)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun α => ?_) (hk.subtype _)
    have hpos : ∀ w, 0 < realEmbedding K w ((α : 𝓞 K) : K) := (totallyPositive_iff _).1 α.2
    refine le_trans (Real.exp_le_exp.2 ?_) (hC _ (norm_nonneg _))
    have h1 := norm_le_sum_ofLp_of_nonneg (x := minkowski K ((α : 𝓞 K) : K))
      fun w => (hpos w).le
    simp only [minkowski_apply] at h1
    have h2 : ∑ w, c₀ * realEmbedding K w ((α : 𝓞 K) : K) ≤
        ∑ w, c w * realEmbedding K w ((α : 𝓞 K) : K) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hc₀w w) (hpos w).le
    have h3 : Real.pi * y ^ 2 * ∑ w, u w ^ 2 * realEmbedding K w ((α : 𝓞 K) : K) =
        ∑ w, c w * realEmbedding K w ((α : 𝓞 K) : K) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by simp only [c]; ring
    rw [← Finset.mul_sum] at h2
    nlinarith
  rw [QuadLattice.positiveThetaSum, ← tsum_subtype_eq_of_support_subset hsupp]
  refine Summable.tsum_le_tsum (fun α => ?_) (hsum.subtype _) hθ
  have hpos : ∀ w, 0 < realEmbedding K w ((α : 𝓞 K) : K) := (totallyPositive_iff _).1 α.2
  calc h α ≤ ∏ w, Real.exp (-(c w * realEmbedding K w ((α : 𝓞 K) : K))) :=
        Finset.prod_le_prod₀ (fun w _ => smoothedExp_nonneg (by norm_num) _)
          fun w _ => smoothedExp_le_exp_neg (mul_pos (hc w) (hpos w))
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by simp only [c]; ring

end Comparison

section Truncation

/-- If `F ≥ 0` is integrable over `𝕋`, so is `u ↦ F(u⁻²)`: the averages of the truncations
`min(F, n)` agree for `F` and `F(·⁻²)` (`torusAverage_comp_inv_sq`), and monotone convergence. -/
theorem integrableOn_comp_inv_sq {F : (InfinitePlace K → ℝ) → ℝ} (hF : IsUnitInvariant K F)
    (hm : Measurable F) (h0 : ∀ u, 0 ≤ F u)
    (hi : IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K)) :
    IntegrableOn (fun z => F (fun w => (torusPoint K z w ^ 2)⁻¹)) (unitFundamentalDomain K) := by
  set G : (InfinitePlace K → ℝ) → ℝ := fun u => F (fun w => (u w ^ 2)⁻¹) with hG
  have hGm : Measurable G :=
    hm.comp (Measurable.of_eval fun w => ((measurable_pi_apply w).pow_const 2).inv)
  have hmin : ∀ n : ℕ, IntegrableOn (fun z => min (G (torusPoint K z)) n)
      (unitFundamentalDomain K) := fun n =>
    integrableOn_torusPoint_of_bounded (F := fun u => min (G u) n) (hGm.min measurable_const)
      (C := n) fun v _ => by
        rw [abs_of_nonneg (le_min (h0 _) n.cast_nonneg)]
        exact min_le_right _ _
  have htr : ∀ n : ℕ, ∫ z in unitFundamentalDomain K, min (G (torusPoint K z)) n ≤
      ∫ z in unitFundamentalDomain K, F (torusPoint K z) := by
    intro n
    set Fn : (InfinitePlace K → ℝ) → ℝ := fun v => min (F v) n
    have hFn : IsUnitInvariant K Fn := fun ε v => by simp only [Fn, hF ε v]
    have hFnm : Measurable Fn := hm.min measurable_const
    have hFni : IntegrableOn (fun z => Fn (torusPoint K z)) (unitFundamentalDomain K) :=
      integrableOn_torusPoint_of_bounded hFnm (C := n) fun v _ => by
        rw [abs_of_nonneg (le_min (h0 v) n.cast_nonneg)]
        exact min_le_right _ _
    have h2 : torusAverage K Fn ≤ torusAverage K F :=
      torusAverage_mono hFni hi fun v _ => min_le_left _ _
    rw [← torusAverage_comp_inv_sq K hFn hFnm] at h2
    simp only [torusAverage] at h2
    exact le_of_mul_le_mul_left h2 (inv_pos.2 (regulator_pos K))
  refine ⟨(hGm.comp (measurable_torusPoint K)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => h0 _)]
  have hsup : ∀ z, ENNReal.ofReal (G (torusPoint K z)) =
      ⨆ n : ℕ, ENNReal.ofReal (min (G (torusPoint K z)) n) := by
    intro z
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    refine le_iSup_of_le ⌈G (torusPoint K z)⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil _)]
  change ∫⁻ z in unitFundamentalDomain K, ENNReal.ofReal (G (torusPoint K z)) < ⊤
  simp_rw [hsup]
  rw [lintegral_iSup (f := fun (n : ℕ) z => ENNReal.ofReal (min (G (torusPoint K z)) n))
    (fun n => ENNReal.measurable_ofReal.comp
      (((hGm.comp (measurable_torusPoint K)).min measurable_const)))
    (fun n m hnm z => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hnm)))]
  refine lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := ∫ z in unitFundamentalDomain K, F (torusPoint K z)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hmin n)
    (Filter.Eventually.of_forall fun z => le_min (h0 _) n.cast_nonneg)]
  exact ENNReal.ofReal_le_ofReal (htr n)

end Truncation

section ErrorSum

variable (K) in
/-- `ℰ'(v) = ∑_{ξ ∈ Λ ∖ 0} ∏_w g(c v_w ‖ξ_w‖)` for the rank-one lattice `Λ = 𝔡⁻¹` with norms
`D |σ_w(·)|` and `g = smoothedExpProfile 180` [KKOY, proof of Lemma 9.3]; the error term of
Lemma 9.3 is `ℰ(u) = ℰ'(u⁻²)`. -/
def errorSum (c : ℝ) (v : InfinitePlace K → ℝ) : ENNReal :=
  ∑' x : (codifferentLattice K).NonzeroVectors, ENNReal.ofReal
    (∏ w, smoothedExpProfile 180 (c * (v w * ‖(codifferentLattice K).toSpace w x.1‖)))

theorem measurable_errorSum (c : ℝ) : Measurable (errorSum K c) := by
  refine Measurable.tsum fun x => ENNReal.measurable_ofReal.comp ?_
  refine Continuous.measurable (continuous_finsetProd _ fun w _ => ?_)
  exact (continuous_smoothedExpProfile 180).comp
    (continuous_const.mul ((continuous_apply w).mul continuous_const))

theorem errorSum_unitScale (c : ℝ) (ε : (𝓞 K)ˣ) (v : InfinitePlace K → ℝ) :
    errorSum K c (unitScale K ε v) = errorSum K c v := by
  set Λ := codifferentLattice K
  set f : Λ.NonzeroVectors → ENNReal := fun x => ENNReal.ofReal
    (∏ w, smoothedExpProfile 180 (c * (v w * ‖Λ.toSpace w x.1‖)))
  have h : ∀ x : Λ.NonzeroVectors, f (ε • x) = ENNReal.ofReal
      (∏ w, smoothedExpProfile 180 (c * (unitScale K ε v w * ‖Λ.toSpace w x.1‖))) := by
    intro x
    simp only [f, MetrizedLattice.norm_toSpace_smul, unitScale_apply, mul_assoc]
  rw [errorSum, errorSum]
  conv_rhs => rw [← (MulAction.toPerm ε : Equiv.Perm Λ.NonzeroVectors).tsum_eq f]
  exact tsum_congr fun x => (h x).symm

theorem isUnitInvariant_toReal_errorSum (c : ℝ) :
    IsUnitInvariant K fun v => (errorSum K c v).toReal := fun ε v => by
  change (errorSum K c (unitScale K ε v)).toReal = _
  rw [errorSum_unitScale]

theorem isUnitInvariant_toReal_errorSum_inv_sq (c : ℝ) :
    IsUnitInvariant K fun u => (errorSum K c fun w => (u w ^ 2)⁻¹).toReal := by
  intro ε u
  have : (fun w => (unitScale K ε u w ^ 2)⁻¹) =
      unitScale K (ε⁻¹ ^ 2) (fun w => (u w ^ 2)⁻¹) := by
    funext w
    rw [unitScale_apply, unitScale_apply, Units.val_pow_eq_pow_val]
    push_cast
    rw [map_pow, place_inv_unit]
    ring
  change (errorSum K c fun w => (unitScale K ε u w ^ 2)⁻¹).toReal = _
  rw [this, errorSum_unitScale]

/-- The convolution estimate in the proof of [KKOY, Lemma 9.3, p. 21] with an arbitrary
pointwise bound `M` for `k`. Bound the factor at `i₀` by `M` and integrate the remaining
translated factors in the independent coordinates. -/
theorem integral_prod_smoothedExpProfile_le_of_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) {a β c M : ℝ}
    (ha : 1 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hM : ∀ t, profileWeight a β t ≤ M) :
    ∫ z : {i // i ≠ i₀} → ℝ,
        ∏ i, smoothedExpProfile a (c * Real.exp (hyperplaneEmbed i₀ z i) * x i) ≤
      (c ^ Fintype.card ι * ∏ i, x i) ^ (-(1 + β)) * M *
        (∫ t, profileWeight a β t) ^ (Fintype.card ι - 1) := by
  let f (j : {i // i ≠ i₀}) (t : ℝ) := profileWeight a β (t + Real.log (c * x j))
  have hG : Integrable fun z : {i // i ≠ i₀} → ℝ => ∏ j, f j (z j) :=
    Integrable.fintype_prod fun _ => (integrable_profileWeight ha hβ0 hβ1).comp_add_right _
  have hint : ∫ z : {i // i ≠ i₀} → ℝ, ∏ j, f j (z j) =
      (∫ t, profileWeight a β t) ^ (Fintype.card ι - 1) := by
    rw [volume_pi, integral_fintype_prod_eq_prod (f := f)]
    simp_rw [f, integral_add_right_eq_self (profileWeight a β)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← hint, ← integral_const_mul]
  refine integral_mono (integrable_prod_smoothedExpProfile i₀ ha hβ0 hβ1 hc hx)
    (hG.const_mul _) fun z => ?_
  rw [prod_smoothedExpProfile_eq i₀ a β hc hx, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hx i)).le _)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  have hz (j : {i // i ≠ i₀}) : hyperplaneEmbed i₀ z j = z j :=
    hyperplaneEmbed_of_ne i₀ z j.2
  simp_rw [hz, f]
  exact mul_le_mul_of_nonneg_right (hM _) (Finset.prod_nonneg fun j _ => (profileWeight_pos _).le)

/-- The orbit integral before (9.2) [KKOY, p. 21], for any nonnegative pointwise bound `M` on
`k`. Replacing `c^{-ds}` by `c^{-d}` uses `1 ≤ c`. -/
theorem lintegral_prod_smoothedExpProfile_le_of_bound {c M : ℝ} (hc : 1 ≤ c)
    (hM0 : 0 ≤ M) (hM : ∀ t, profileWeight 180 0.018 t ≤ M)
    (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ (codifferentLattice K).NonzeroVectors) :
    ∫⁻ z : logSpace K, ENNReal.ofReal (∏ w, smoothedExpProfile 180
        (c * (Real.exp (hyperplaneEmbed w₀ z w) * ‖(codifferentLattice K).toSpace w o.out.1‖))) ≤
      ENNReal.ofReal ((c ^ Module.finrank ℚ K)⁻¹ * M *
        (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
          (codifferentLattice K).orbitProdNorm o ^ (-(1.018 : ℝ))) := by
  set x : InfinitePlace K → ℝ := fun w => ‖(codifferentLattice K).toSpace w o.out.1‖
    with hx_def
  have hc0 : 0 < c := by linarith
  have hx : ∀ w, 0 < x w := by
    intro w
    change 0 < ‖(codifferentLattice K).toSpace w _‖
    rw [norm_codifferentLattice_toSpace]
    refine mul_pos (rootDiscriminant_pos K) (abs_pos.2 ?_)
    rw [map_ne_zero]
    intro h
    exact o.out.2 (Subtype.ext h)
  have hint := integrable_prod_smoothedExpProfile w₀ (a := 180) (β := 0.018) (by norm_num)
    (by norm_num) (by norm_num) hc0 hx
  have heq : (fun z : logSpace K => ∏ w, smoothedExpProfile 180
      (c * (Real.exp (hyperplaneEmbed w₀ z w) * x w))) =
      fun z => ∏ w, smoothedExpProfile 180 (c * Real.exp (hyperplaneEmbed w₀ z w) * x w) := by
    funext z
    simp only [mul_assoc]
  change ∫⁻ z : logSpace K, ENNReal.ofReal ((fun z : logSpace K => ∏ w, smoothedExpProfile 180
      (c * (Real.exp (hyperplaneEmbed w₀ z w) * x w))) z) ≤ _
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z =>
    Finset.prod_nonneg fun w _ => (smoothedExpProfile_pos _ _).le)]
  refine ENNReal.ofReal_le_ofReal ((integral_prod_smoothedExpProfile_le_of_bound w₀
    (by norm_num) (by norm_num) (by norm_num) hc0 hx hM).trans ?_)
  have hp : (codifferentLattice K).orbitProdNorm o = ∏ w, x w := by
    conv_lhs => rw [← Quotient.out_eq o]
    rfl
  rw [card_infinitePlace, hp, show (1 : ℝ) + 0.018 = 1.018 by norm_num]
  have hP0 : 0 < ∏ w, x w := Finset.prod_pos fun w _ => hx w
  have hcd : 1 ≤ c ^ Module.finrank ℚ K := one_le_pow₀ hc
  rw [Real.mul_rpow (by positivity) hP0.le]
  have h1 : (c ^ Module.finrank ℚ K) ^ (-(1.018 : ℝ)) ≤ (c ^ Module.finrank ℚ K)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hcd (by norm_num)
  have h2 : 0 ≤ M * (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) :=
    mul_nonneg hM0 (pow_nonneg (integral_nonneg fun t => (profileWeight_pos t).le) _)
  have h3 : 0 ≤ (∏ w, x w) ^ (-(1.018 : ℝ)) := by positivity
  calc (c ^ Module.finrank ℚ K) ^ (-(1.018 : ℝ)) * (∏ w, x w) ^ (-(1.018 : ℝ)) *
        M * (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1)
      = (c ^ Module.finrank ℚ K) ^ (-(1.018 : ℝ)) * ((∏ w, x w) ^ (-(1.018 : ℝ)) *
        (M * (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1))) := by ring
    _ ≤ (c ^ Module.finrank ℚ K)⁻¹ * ((∏ w, x w) ^ (-(1.018 : ℝ)) *
        (M * (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1))) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 h2)
    _ = _ := by ring

/-- The orbit integral bound with the explicit majorant `M = 180^0.018`. -/
theorem lintegral_prod_smoothedExpProfile_le {c : ℝ} (hc : 1 ≤ c)
    (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ (codifferentLattice K).NonzeroVectors) :
    ∫⁻ z : logSpace K, ENNReal.ofReal (∏ w, smoothedExpProfile 180
        (c * (Real.exp (hyperplaneEmbed w₀ z w) * ‖(codifferentLattice K).toSpace w o.out.1‖))) ≤
      ENNReal.ofReal ((c ^ Module.finrank ℚ K)⁻¹ * 180 ^ (0.018 : ℝ) *
        (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
          (codifferentLattice K).orbitProdNorm o ^ (-(1.018 : ℝ))) :=
  lintegral_prod_smoothedExpProfile_le_of_bound hc (by positivity)
    (profileWeight_le (by norm_num) (by norm_num) (by norm_num)) o

theorem summable_orbitProdNorm_codifferentLattice :
    Summable fun o : MulAction.orbitRel.Quotient (𝓞 K)ˣ (codifferentLattice K).NonzeroVectors =>
      (codifferentLattice K).orbitProdNorm o ^ (-(1.018 : ℝ)) := by
  have h := ((codifferentLattice K).xiIntegral_eq_gamma_mul_zeta (s := (1.018 : ℝ))
    (by rw [Module.finrank_self]; norm_num)).2.1
  refine h.congr fun o => ?_
  have hp : 0 < (codifferentLattice K).orbitProdNorm o := by
    conv_rhs => rw [← Quotient.out_eq o]
    change 0 < (codifferentLattice K).prodNorm _
    rw [prodNorm_codifferentLattice]
    exact lt_of_lt_of_le one_pos (one_le_abs_discr_mul_abs_norm o.out.1.2
      fun h => o.out.2 (Subtype.ext h))
  rw [show (-((1.018 : ℝ) : ℂ)) = ((-(1.018 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.ofReal_re]

theorem one_le_orbitProdNorm_codifferentLattice
    (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ (codifferentLattice K).NonzeroVectors) :
    1 ≤ (codifferentLattice K).orbitProdNorm o := by
  conv_rhs => rw [← Quotient.out_eq o]
  change 1 ≤ (codifferentLattice K).prodNorm _
  rw [prodNorm_codifferentLattice]
  exact one_le_abs_discr_mul_abs_norm o.out.1.2 fun h => o.out.2 (Subtype.ext h)

/-- The unfolded mean bound of [KKOY, p. 21] for an arbitrary pointwise majorant `M` of `k`. -/
theorem torusLAverage_errorSum_le_of_bound {c M : ℝ} (hc : 1 ≤ c)
    (hM0 : 0 ≤ M) (hM : ∀ t, profileWeight 180 0.018 t ≤ M) :
    torusLAverage K (errorSum K c) ≤ ENNReal.ofReal ((c ^ Module.finrank ℚ K)⁻¹ *
      M * (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
        (codifferentLattice K).zetaReal 1.018) := by
  have hk0 : 0 ≤ ∫ t, profileWeight 180 0.018 t :=
    integral_nonneg fun t => (profileWeight_pos (a := 180) (β := 0.018) t).le
  have hA : 0 ≤ (c ^ Module.finrank ℚ K)⁻¹ * M *
      (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) := by
    have : 0 < c := by linarith
    positivity
  have hΦ : Measurable fun v : InfinitePlace K → ℝ =>
      ENNReal.ofReal (∏ w, smoothedExpProfile 180 (c * v w)) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (continuous_finsetProd _ fun w _ =>
      (continuous_smoothedExpProfile 180).comp (continuous_const.mul (continuous_apply w))))
  rw [show errorSum K c = fun u => ∑' x : (codifferentLattice K).NonzeroVectors,
      (fun v : InfinitePlace K → ℝ => ENNReal.ofReal (∏ w, smoothedExpProfile 180 (c * v w)))
        (fun w => u w * ‖(codifferentLattice K).toSpace w x.1‖) from rfl,
    torusLAverage_tsum_nonzeroVectors _ hΦ]
  refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun o =>
    lintegral_prod_smoothedExpProfile_le_of_bound hc hM0 hM o)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun o => mul_nonneg hA (Real.rpow_nonneg
      (zero_le_one.trans (one_le_orbitProdNorm_codifferentLattice o)) _))
      (summable_orbitProdNorm_codifferentLattice.mul_left _),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_two (regulator_pos K).le), tsum_mul_left,
    MetrizedLattice.zetaReal]
  congr 1
  ring

/-- Numerical form of the mean bound, using `‖k‖∞ ≤ 180^0.018` after (9.2) [KKOY, p. 21]. -/
theorem torusLAverage_errorSum_le {c : ℝ} (hc : 1 ≤ c) :
    torusLAverage K (errorSum K c) ≤ ENNReal.ofReal ((c ^ Module.finrank ℚ K)⁻¹ *
      180 ^ (0.018 : ℝ) * (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
        (codifferentLattice K).zetaReal 1.018) :=
  torusLAverage_errorSum_le_of_bound hc (by positivity)
    (profileWeight_le (by norm_num) (by norm_num) (by norm_num))

private theorem bddAbove_range_errorProfile : BddAbove (Set.range (profileWeight 180 0.018)) :=
  ⟨(180 : ℝ) ^ (0.018 : ℝ), Set.forall_mem_range.mpr
    (profileWeight_le (by norm_num) (by norm_num) (by norm_num))⟩

private theorem errorProfile_le_sSup (t : ℝ) :
    profileWeight 180 0.018 t ≤ sSup (Set.range (profileWeight 180 0.018)) :=
  le_csSup bddAbove_range_errorProfile (Set.mem_range_self t)

private theorem errorProfile_sSup_nonneg : 0 ≤ sSup (Set.range (profileWeight 180 0.018)) :=
  (profileWeight_pos 0).le.trans (errorProfile_le_sSup 0)

/-- The supremum of the continuous profile in (9.2) is also its Lebesgue essential supremum. -/
theorem sSup_range_errorProfile_eq_essSup :
    sSup (Set.range (profileWeight 180 0.018)) = essSup (profileWeight 180 0.018) volume := by
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) (ae volume) (profileWeight 180 0.018) :=
    ⟨sSup (Set.range (profileWeight 180 0.018)),
      Filter.eventually_map.mpr (Filter.Eventually.of_forall errorProfile_le_sSup)⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨t, rfl⟩
    by_contra! ht
    have hOpen : IsOpen {x | essSup (profileWeight 180 0.018) volume < profileWeight 180 0.018 x} :=
      isOpen_lt continuous_const continuous_profileWeight
    exact hOpen.measure_ne_zero volume ⟨t, ht⟩
      (by simpa only [not_le] using ae_iff.mp (ae_le_essSup hbounded))
  · exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall errorProfile_le_sSup)
      (Filter.isCoboundedUnder_le_of_le _ fun t => (profileWeight_pos t).le)

/-- Exact bound (9.2) [KKOY, Lemma 9.3, p. 21] for the unfolded error `ℰ'`.
Here `k = profileWeight 180 0.018` is nonnegative and continuous, so its supremum is `‖k‖∞`
and its integral is `‖k‖₁`. The torus average is normalized by the regulator as in Lemma 7.2. -/
theorem torusLAverage_errorSum_le_sup {c : ℝ} (hc : 1 ≤ c) :
    torusLAverage K (errorSum K c) ≤ ENNReal.ofReal ((c ^ Module.finrank ℚ K)⁻¹ *
      sSup (Set.range (profileWeight 180 0.018)) *
      (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
        (codifferentLattice K).zetaReal 1.018) :=
  torusLAverage_errorSum_le_of_bound hc errorProfile_sSup_nonneg errorProfile_le_sSup

private theorem lintegral_errorSum_ne_top {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ z in unitFundamentalDomain K, errorSum K c (torusPoint K z) ≠ ⊤ := by
  intro htop
  have hL := torusLAverage_errorSum_le_sup (K := K) hc
  rw [torusLAverage_def, htop,
    ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at hL
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hL)

/-- The error `ℰ(u) = ℰ'(u⁻²)` of [KKOY, Lemma 9.3] is integrable on the torus. -/
theorem integrableOn_errorSum_inv_sq {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun z => (errorSum K c fun w => (torusPoint K z w ^ 2)⁻¹).toReal)
      (unitFundamentalDomain K) :=
  integrableOn_comp_inv_sq (isUnitInvariant_toReal_errorSum c)
    (measurable_errorSum c).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (integrable_toReal_of_lintegral_ne_top
      ((measurable_errorSum c).comp (measurable_torusPoint K)).aemeasurable
      (lintegral_errorSum_ne_top hc))

/-- Exact (9.2) [KKOY, Lemma 9.3, p. 21] for `ℰ(u) = ℰ'(u⁻²)`, with `c = 2Dt²` in the
manuscript. The torus probability mean is unchanged by `u ↦ u⁻²`. -/
theorem torusAverage_errorSum_inv_sq_le_sup {c : ℝ} (hc : 1 ≤ c) :
    torusAverage K (fun u => (errorSum K c fun w => (u w ^ 2)⁻¹).toReal) ≤
      (c ^ Module.finrank ℚ K)⁻¹ * sSup (Set.range (profileWeight 180 0.018)) *
      (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
        (codifferentLattice K).zetaReal 1.018 := by
  rw [torusAverage_comp_inv_sq K (isUnitInvariant_toReal_errorSum c)
    (measurable_errorSum c).ennreal_toReal]
  have hL := torusLAverage_errorSum_le_sup (K := K) hc
  have hlin := lintegral_errorSum_ne_top (K := K) hc
  have hSm : Measurable fun z => errorSum K c (torusPoint K z) :=
    (measurable_errorSum c).comp (measurable_torusPoint K)
  have hB0 : 0 ≤ (c ^ Module.finrank ℚ K)⁻¹ * sSup (Set.range (profileWeight 180 0.018)) *
      (∫ t, profileWeight 180 0.018 t) ^ (Module.finrank ℚ K - 1) *
        (codifferentLattice K).zetaReal 1.018 := by
    have := errorProfile_sSup_nonneg
    have : 0 ≤ ∫ t, profileWeight 180 0.018 t :=
      integral_nonneg fun t => (profileWeight_pos t).le
    have := (codifferentLattice K).zetaReal_nonneg 1.018
    have : 0 < c := by linarith
    positivity
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [torusLAverage_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (regulator_pos K).le, ENNReal.toReal_ofReal hB0] at h
  simpa only [torusAverage_def, integral_toReal hSm.aemeasurable (ae_lt_top hSm hlin)] using h

end ErrorSum

section Poisson

/-- The Poisson summation step of [KKOY, proof of Lemma 9.3]: for `y > 0` and `u ∈ 𝕋`,
`∑_{α ∈ 𝓞} ∏_w f(π y² u_w² σ_w(α)) ≥ (1 - ℰ(u)) ((1 - 1/a)/(π y² √D))^d` with
`ℰ(u) = ℰ'(u⁻²)` for `c = 2/(y² D)`. -/
theorem le_tsum_prod_smoothedExp {y : ℝ} (hy : 0 < y)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    (1 - (errorSum K (2 / (y ^ 2 * rootDiscriminant K)) fun w => (u w ^ 2)⁻¹).toReal) *
        ((1 - 1 / 180) / (Real.pi * y ^ 2 * Real.sqrt (rootDiscriminant K))) ^
          Module.finrank ℚ K ≤
      ∑' α : 𝓞 K, ∏ w, smoothedExp 180
        (Real.pi * y ^ 2 * u w ^ 2 * realEmbedding K w (α : K)) := by
  set D := rootDiscriminant K with hD_def
  have hD0 : 0 < D := rootDiscriminant_pos K
  set d := Module.finrank ℚ K with hd_def
  set c : InfinitePlace K → ℝ := fun w => Real.pi * y ^ 2 * u w ^ 2 with hc_def
  have hc : ∀ w, 0 < c w := fun w => by have := hu.1 w; positivity
  set L := integerLattice K
  set Fh : EuclideanSpace ℝ (InfinitePlace K) → ℂ := fun ξ =>
    ∏ w, (((c w)⁻¹ : ℝ) : ℂ) * 𝓕 (fun t => (smoothedExp 180 t : ℂ)) (ξ.ofLp w / c w) with hFh
  set g : EuclideanSpace ℝ (InfinitePlace K) → ℝ := fun ξ =>
    ∏ w, smoothedExpProfile 180 (2 * Real.pi * (ξ.ofLp w / c w)) with hg
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ => Finset.prod_nonneg fun w _ => (smoothedExpProfile_pos _ _).le
  set T0 : ℝ := ∏ w, ((c w)⁻¹ * (1 - 1 / 180)) with hT0_def
  have hT0 : 0 < T0 := Finset.prod_pos fun w _ => mul_pos (inv_pos.2 (hc w)) (by norm_num)
  have hcn : ∀ w, ‖(((c w)⁻¹ : ℝ) : ℂ)‖ = (c w)⁻¹ := fun w => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hc w)).le]
  have hnorm : ∀ ξ, ‖Fh ξ‖ = T0 * g ξ := by
    intro ξ
    simp only [Fh, norm_prod, norm_mul, hcn, norm_fourier_smoothedExp (show (1 : ℝ) < 180 by norm_num)]
    rw [hT0_def, hg, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => by ring
  have hsumF : Summable fun ξ : dualLattice L => ‖Fh ξ‖ := by
    have := summable_norm_fourier_prod_smoothedExp (a := 180) (by norm_num) hc (dualLattice L)
    simpa only [fourier_prod_smoothedExp hc] using this
  have hsumg : Summable fun ξ : dualLattice L => g ξ := by
    refine (hsumF.mul_left T0⁻¹).congr fun ξ => ?_
    rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hT0.ne', one_mul]
  have hsumg' : Summable fun ξ : dualLattice L => if ξ = 0 then 0 else g ξ :=
    Summable.of_nonneg_of_le (fun ξ => by split_ifs; exacts [le_rfl, hg0 _])
      (fun ξ => by split_ifs; exacts [hg0 _, le_rfl]) hsumg
  -- Poisson summation
  have hPois := tsum_prod_smoothedExp_eq (a := 180) (by norm_num) hc L
  set S := ∑' α : 𝓞 K, ∏ w, smoothedExp 180
    (Real.pi * y ^ 2 * u w ^ 2 * realEmbedding K w (α : K)) with hS_def
  have hS : (S : ℂ) = (ZLattice.covolume L : ℂ)⁻¹ * ∑' ξ : dualLattice L, Fh ξ := by
    rw [← hPois, hS_def, Complex.ofReal_tsum, ← integerLatticeEquiv.tsum_eq]
    refine tsum_congr fun α => ?_
    rw [Complex.ofReal_prod]
    rfl
  -- the term at `ξ = 0` and the other terms
  have hsplit : ∑' ξ : dualLattice L, Fh ξ =
      Fh ((0 : dualLattice L) : EuclideanSpace ℝ (InfinitePlace K)) +
        ∑' ξ : dualLattice L, if ξ = 0 then 0 else Fh ξ :=
    hsumF.of_norm.tsum_eq_add_tsum_ite 0
  have hF0 : Fh ((0 : dualLattice L) : EuclideanSpace ℝ (InfinitePlace K)) = (T0 : ℂ) := by
    simp only [Fh, hT0_def, ZeroMemClass.coe_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_div,
      fourier_smoothedExp_zero (show (0 : ℝ) < 180 by norm_num)]
    push_cast
    rfl
  have hle : ∀ ξ : dualLattice L,
      ‖(if ξ = 0 then 0 else Fh ξ)‖ = T0 * (if ξ = 0 then 0 else g ξ) := by
    intro ξ
    split_ifs
    · simp
    · exact hnorm _
  have hrest : ‖∑' ξ : dualLattice L, (if ξ = 0 then 0 else Fh ξ)‖ ≤
      T0 * ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ) := by
    have hs : Summable fun ξ : dualLattice L => ‖(if ξ = 0 then 0 else Fh ξ)‖ := by
      simp_rw [hle]
      exact hsumg'.mul_left T0
    refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
    simp_rw [hle]
    exact tsum_mul_left
  -- the error term
  have hE : (errorSum K (2 / (y ^ 2 * D)) fun w => (u w ^ 2)⁻¹).toReal =
      ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ) := by
    have hterm : ∀ x : codifferent K, ∏ w, smoothedExpProfile 180 (2 / (y ^ 2 * D) *
        ((u w ^ 2)⁻¹ * ‖(codifferentLattice K).toSpace w (x : K)‖)) = g (minkowski K x) := by
      intro x
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← smoothedExpProfile_abs 180 (2 * Real.pi * _), norm_codifferentLattice_toSpace,
        ← hD_def, minkowski_apply, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos (hc w)]
      congr 1
      have := hu.1 w
      simp only [c]
      field_simp
    have hz : ∀ ξ : codifferent K, codifferentEquiv ξ = 0 ↔ ξ = 0 := by
      intro ξ
      have h0 : codifferentEquiv (0 : codifferent K) = 0 :=
        Subtype.ext (by rw [coe_codifferentEquiv, ZeroMemClass.coe_zero, map_zero]; rfl)
      rw [← h0, (codifferentEquiv (K := K)).injective.eq_iff]
    have hcd : ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ) =
        ∑' ξ : codifferent K, (if ξ = 0 then 0 else g (minkowski K ξ)) := by
      rw [← codifferentEquiv.tsum_eq]
      refine tsum_congr fun ξ => ?_
      simp only [hz, coe_codifferentEquiv]
    have hsum' : Summable fun ξ : codifferent K => if ξ = 0 then 0 else g (minkowski K ξ) := by
      rw [← codifferentEquiv.summable_iff] at hsumg'
      refine hsumg'.congr fun ξ => ?_
      simp only [Function.comp_apply, hz, coe_codifferentEquiv]
    have hsub : Summable fun x : ↥{ξ : codifferent K | ξ ≠ 0} =>
        g (minkowski K ((x : codifferent K) : K)) := by
      refine (hsum'.subtype {ξ : codifferent K | ξ ≠ 0}).congr fun x => ?_
      simp only [Function.comp_apply, ite_eq_right_iff.2 fun h => absurd h x.2]
    have hval : ∑' ξ : codifferent K, (if ξ = 0 then 0 else g (minkowski K ξ)) =
        ∑' x : ↥{ξ : codifferent K | ξ ≠ 0}, g (minkowski K ((x : codifferent K) : K)) := by
      rw [← tsum_subtype_eq_of_support_subset (s := {ξ : codifferent K | ξ ≠ 0})
        (f := fun ξ : codifferent K => if ξ = 0 then 0 else g (minkowski K ξ)) ?_]
      · exact tsum_congr fun x => ite_eq_right_iff.2 fun h => absurd h x.2
      · intro ξ hξ h
        exact hξ (by simp [h])
    rw [hcd, hval]
    change (∑' x : ↥{ξ : codifferent K | ξ ≠ 0}, ENNReal.ofReal (∏ w, smoothedExpProfile 180
      (2 / (y ^ 2 * D) * ((u w ^ 2)⁻¹ *
        ‖(codifferentLattice K).toSpace w ((x : codifferent K) : K)‖)))).toReal = _
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => hg0 _) hsub,
      ENNReal.toReal_ofReal (tsum_nonneg fun x => hg0 _)]
  -- conclusion
  have hsq : rootDiscriminant K ^ d = (Real.sqrt (rootDiscriminant K) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (rootDiscriminant_pos K).le]
  have hcov : ZLattice.covolume L = Real.sqrt D ^ d := by
    rw [covolume_integerLattice, ← rootDiscriminant_pow_finrank K, hsq,
      Real.sqrt_sq (by positivity)]
  have hprod : ∏ w, c w = (Real.pi * y ^ 2) ^ d := by
    simp only [c]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_infinitePlace,
      Finset.prod_pow, hu.2, one_pow, mul_one]
  have hT0' : T0 = (1 - 1 / 180) ^ d / (Real.pi * y ^ 2) ^ d := by
    rw [hT0_def, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hprod, Finset.prod_const,
      Finset.card_univ, card_infinitePlace]
    ring
  set R := ∑' ξ : dualLattice L, if ξ = 0 then 0 else Fh ξ with hR
  have hre : S = (ZLattice.covolume L)⁻¹ * (T0 + R.re) := by
    have := congrArg Complex.re hS
    rw [Complex.ofReal_re, hsplit, hF0, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.add_re, Complex.ofReal_re] at this
    exact this
  have hRre : -(T0 * ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ)) ≤ R.re :=
    (neg_le_neg hrest).trans (neg_le_of_abs_le (Complex.abs_re_le_norm R))
  have hcov0 : 0 < (ZLattice.covolume L)⁻¹ := by rw [hcov]; positivity
  have hX : (ZLattice.covolume L)⁻¹ * T0 =
      ((1 - 1 / 180) / (Real.pi * y ^ 2 * Real.sqrt D)) ^ d := by
    rw [hcov, hT0', div_pow, mul_pow]
    field_simp
    ring
  rw [hE]
  calc (1 - ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ)) *
        ((1 - 1 / 180) / (Real.pi * y ^ 2 * Real.sqrt D)) ^ d
      = (1 - ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ)) *
          ((ZLattice.covolume L)⁻¹ * T0) := by rw [hX]
    _ = (ZLattice.covolume L)⁻¹ *
          (T0 - T0 * ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ)) := by ring
    _ ≤ (ZLattice.covolume L)⁻¹ * (T0 + R.re) := by
        have hfin : T0 - T0 * ∑' ξ : dualLattice L, (if ξ = 0 then 0 else g ξ) ≤ T0 + R.re := by
          linarith
        exact mul_le_mul_of_nonneg_left hfin hcov0.le
    _ = S := hre.symm

end Poisson

/-- The final numerical step of [KKOY, proof of Lemma 9.3]:
`c^{-d} · 1.1 · 7^{d-1} · 4 · 0.301^d < 4 (7 · 0.301 / 2.17)^d < 0.01`. -/
theorem error_bound_lt {d : ℕ} (hd : 2000 ≤ d) {c k a Z : ℝ} (hc : 2.17 < c) (hk0 : 0 ≤ k)
    (hk : k < 7) (ha : a < 1.1) (hZ0 : 0 ≤ Z) (hZ : Z < 4 * 0.301 ^ d) :
    (c ^ d)⁻¹ * a * k ^ (d - 1) * Z < 0.01 := by
  have hc0 : 0 < c := by linarith
  have h7 : (7 : ℝ) ^ (d - 1) * 7 = 7 ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow : k ^ (d - 1) ≤ 7 ^ (d - 1) := pow_le_pow_left₀ hk0 hk.le _
  calc (c ^ d)⁻¹ * a * k ^ (d - 1) * Z ≤ (c ^ d)⁻¹ * 1.1 * 7 ^ (d - 1) * (4 * 0.301 ^ d) := by
        gcongr
    _ = 4 * (1.1 / 7) * ((7 * 0.301) / c) ^ d := by
        rw [div_pow, mul_pow, ← h7]
        field_simp
    _ ≤ 4 * ((7 * 0.301) / 2.17) ^ d := by
        have : ((7 * 0.301) / c) ^ d ≤ ((7 * 0.301) / 2.17) ^ d := by
          gcongr
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (7 * 0.301) / c by positivity) d]
    _ < 0.01 := Numerics.four_mul_pow_lt hd

/-- [KKOY, Lemma 9.3]. The integrability of `ℰ` over `𝕋` is part of `av ℰ < 0.01` for the
nonnegative function `ℰ`, `av` being the Bochner integral here. -/
theorem exists_error_smoothedCount (hZ : ZimmertPositivity)
    (hOd : OdlyzkoDiscriminantBound.{u})
    (hd : 2000 ≤ Module.finrank ℚ K) {t : ℝ} (ht : 0.1581 ≤ t) :
    let y := 1 / (rootDiscriminant K * t)
    ∃ E : (InfinitePlace K → ℝ) → ℝ, (∀ u, 0 ≤ E u) ∧ IsUnitInvariant K E ∧
      Measurable E ∧
      MeasureTheory.IntegrableOn (fun z => E (torusPoint K z)) (unitFundamentalDomain K) ∧
      torusAverage K E < 0.01 ∧
      ∀ u, IsTorusPoint K u →
        (1 - E u) * ((1 - 1 / 180) / (Real.pi * y ^ 2 * Real.sqrt (rootDiscriminant K))) ^
            Module.finrank ℚ K ≤
          ∑' α : 𝓞 K, ∏ w, smoothedExp 180
            (Real.pi * y ^ 2 * u w ^ 2 * realEmbedding K w (α : K)) := by
  intro y
  set D := rootDiscriminant K with hD_def
  set d := Module.finrank ℚ K with hd_def
  have hD := lt_rootDiscriminant hOd hd
  have hD0 : 0 < D := rootDiscriminant_pos K
  have ht0 : 0 < t := by linarith
  have hy : 0 < y := by positivity
  set c := 2 / (y ^ 2 * D) with hc_def
  have hc_eq : c = 2 * D * t ^ 2 := by
    simp only [c, y, D]
    field_simp
  have hc : 2.17 < c := by
    rw [hc_eq]
    have h1 : 2 * 43.5 * 0.1581 ^ 2 ≤ 2 * D * t ^ 2 := by gcongr
    linarith [Numerics.lt_two_mul_mul_sq]
  have hc1 : 1 ≤ c := by linarith
  set E' : (InfinitePlace K → ℝ) → ℝ := fun v => (errorSum K c v).toReal with hE'
  set E : (InfinitePlace K → ℝ) → ℝ := fun u => E' fun w => (u w ^ 2)⁻¹ with hE
  have hE'm : Measurable E' := (measurable_errorSum c).ennreal_toReal
  have hE'inv : IsUnitInvariant K E' := isUnitInvariant_toReal_errorSum c
  -- the bound for `av ℰ'`
  set B := (c ^ d)⁻¹ * 180 ^ (0.018 : ℝ) * (∫ t, profileWeight 180 0.018 t) ^ (d - 1) *
    (codifferentLattice K).zetaReal 1.018 with hB
  have hL := torusLAverage_errorSum_le (K := K) hc1
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∫ t, profileWeight 180 0.018 t :=
      integral_nonneg fun t => (profileWeight_pos (a := 180) (β := 0.018) t).le
    have := (codifferentLattice K).zetaReal_nonneg 1.018
    have : 0 < c := by linarith
    positivity
  have hB1 : B < 0.01 := by
    have hk := integral_profileWeight_le (a := 180) (β := 0.018) (by norm_num) (by norm_num)
      (by norm_num)
    have hk0 : 0 ≤ ∫ t, profileWeight 180 0.018 t :=
      integral_nonneg fun t => (profileWeight_pos (a := 180) (β := 0.018) t).le
    exact error_bound_lt hd hc hk0 (lt_of_le_of_lt hk Numerics.arsinh_bound_lt_seven)
      Numerics.rpow_180_lt_1_1 ((codifferentLattice K).zetaReal_nonneg _)
      ((codifferentLattice K).zetaReal_lt hZ hd (Module.finrank_self K)
        one_le_minimum_codifferentLattice)
  -- `ℰ'` is integrable with `av ℰ' ≤ B`
  have hlin : ∫⁻ z in unitFundamentalDomain K, errorSum K c (torusPoint K z) ≠ ⊤ := by
    intro htop
    have h := hL
    rw [torusLAverage_def, htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)]
      at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  have hSm : Measurable fun z => errorSum K c (torusPoint K z) :=
    (measurable_errorSum c).comp (measurable_torusPoint K)
  have hE'int : IntegrableOn (fun z => E' (torusPoint K z)) (unitFundamentalDomain K) :=
    integrable_toReal_of_lintegral_ne_top hSm.aemeasurable hlin
  have hE'av : torusAverage K E' ≤ B := by
    have hR := regulator_pos K
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
    rw [torusLAverage_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hB0] at h
    rw [torusAverage_def]
    change (regulator K)⁻¹ * ∫ z in unitFundamentalDomain K,
      (errorSum K c (torusPoint K z)).toReal ≤ B
    rwa [integral_toReal hSm.aemeasurable (ae_lt_top hSm hlin)]
  have hEm : Measurable E :=
    hE'm.comp (Measurable.of_eval fun w => ((measurable_pi_apply w).pow_const 2).inv)
  refine ⟨E, fun u => ENNReal.toReal_nonneg, isUnitInvariant_toReal_errorSum_inv_sq c, hEm,
    integrableOn_comp_inv_sq hE'inv hE'm (fun _ => ENNReal.toReal_nonneg) hE'int, ?_,
    fun u hu => le_tsum_prod_smoothedExp hy hu⟩
  rw [torusAverage_comp_inv_sq K hE'inv hE'm]
  linarith

end Formalization
