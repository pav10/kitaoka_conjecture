/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.Hyperplane
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrals over `ℝ^d_0 × (0, ∞)` and the Gamma integral

Two computations from the proof of [KKOY, Lemma 8.1].

* For `w_i = z_i + log q`, as `z` runs over the hyperplane `ℝ^d_0` and `q` over `(0, ∞)` the
  vector `w` runs over `ℝ^d`, and the change of variables from `(log q, z)` to `w` has Jacobian
  determinant `± d` (`lintegral_lintegral_hyperplaneEmbed_add`).
* `∫_ℝ exp(-π e^{2w} a²) e^{σ w} dw = Γ(σ/2) / (2 π^{σ/2}) a^{-σ}` for `a, σ > 0`, by the
  substitution `v = π e^{2w} a²` in `Γ(σ/2) = ∫_0^∞ e^{-v} v^{σ/2} dv/v`
  (`lintegral_exp_mul_exp_neg_pi_exp_mul`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Formalization

/-! ### The change of variables `(log q, z) ↦ w` -/

section Hyperplane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point of `ℝ^ι` with coordinates `z_i` for `i ≠ i₀` and `y` at `i₀`. -/
private def joinCoord (i₀ : ι) (z : {i // i ≠ i₀} → ℝ) (y : ℝ) : ι → ℝ :=
  fun i => if h : i ≠ i₀ then z ⟨i, h⟩ else y

omit [Fintype ι] in
private theorem continuous_joinCoord (i₀ : ι) :
    Continuous fun p : ({i // i ≠ i₀} → ℝ) × ℝ => joinCoord i₀ p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases h : i ≠ i₀
  · have e : (fun p : ({i // i ≠ i₀} → ℝ) × ℝ => joinCoord i₀ p.1 p.2 i) =
        fun p => p.1 ⟨i, h⟩ := funext fun p => by simp [joinCoord, h]
    rw [e]
    exact (continuous_apply _).comp continuous_fst
  · have e : (fun p : ({i // i ≠ i₀} → ℝ) × ℝ => joinCoord i₀ p.1 p.2 i) =
        fun p => p.2 := funext fun p => by simp [joinCoord, h]
    rw [e]
    exact continuous_snd

private theorem card_ne_add_one (i₀ : ι) :
    (Fintype.card {i // i ≠ i₀} : ℝ) + 1 = Fintype.card ι := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩)]
  ring

private theorem hyperplaneEmbed_sub_add (i₀ : ι) (z : {i // i ≠ i₀} → ℝ) (t : ℝ) :
    (fun i => hyperplaneEmbed i₀ (z - fun _ => t) i + t) =
      joinCoord i₀ z (-∑ j, z j + Fintype.card ι * t) := by
  funext i
  by_cases h : i = i₀
  · subst h
    simp only [hyperplaneEmbed_self, joinCoord, ne_eq, not_true_eq_false, dite_false,
      Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← card_ne_add_one i]
    ring
  · simp [hyperplaneEmbed_of_ne _ _ h, joinCoord, h]

private instance uniqueComplementSingleton (i₀ : ι) : Unique {i // ¬i ≠ i₀} :=
  ⟨⟨⟨i₀, by simp⟩⟩, fun j => Subtype.ext (not_not.1 j.2)⟩

/-- The measure-preserving identification `ℝ^ι ≃ ℝ^{ι ∖ i₀} × ℝ`. -/
private def splitCoord (i₀ : ι) : (ι → ℝ) ≃ᵐ ({i // i ≠ i₀} → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) fun i => i ≠ i₀).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.funUnique _ ℝ))

private theorem measurePreserving_splitCoord (i₀ : ι) :
    MeasurePreserving (splitCoord i₀) volume (volume.prod volume) := by
  have hU : MeasurePreserving (MeasurableEquiv.funUnique {i // ¬i ≠ i₀} ℝ) volume volume := by
    convert volume_preserving_funUnique {i // ¬i ≠ i₀} ℝ
  exact (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) fun i => i ≠ i₀).trans
    ((MeasurePreserving.id volume).prod hU)

omit [Fintype ι] in
private theorem joinCoord_splitCoord (i₀ : ι) (v : ι → ℝ) :
    joinCoord i₀ (splitCoord i₀ v).1 (splitCoord i₀ v).2 = v := by
  funext i
  by_cases h : i ≠ i₀
  · simp [joinCoord, h]
    rfl
  · simp only [joinCoord, h, dite_false]
    rw [not_not] at h
    subst h
    rfl

/-- `∫_ℝ ∫_{ℝ^d_0} F(z + t) dz dt = d⁻¹ ∫_{ℝ^d} F`, where `ℝ^d_0` is parametrized by the
coordinates `z_i`, `i ≠ i₀` (`hyperplaneEmbed`) and `d = |ι|`. -/
theorem lintegral_lintegral_hyperplaneEmbed_add (i₀ : ι) {F : (ι → ℝ) → ENNReal}
    (hF : Measurable F) :
    ∫⁻ t : ℝ, ∫⁻ z : {i // i ≠ i₀} → ℝ, F (fun i => hyperplaneEmbed i₀ z i + t) =
      (Fintype.card ι : ENNReal)⁻¹ * ∫⁻ v, F v := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hJ : Measurable fun p : ({i // i ≠ i₀} → ℝ) × ℝ => F (joinCoord i₀ p.1 p.2) :=
    hF.comp (continuous_joinCoord i₀).measurable
  -- translate `z` by `t`
  have h1 : ∀ t : ℝ, ∫⁻ z : {i // i ≠ i₀} → ℝ, F (fun i => hyperplaneEmbed i₀ z i + t) =
      ∫⁻ z : {i // i ≠ i₀} → ℝ, F (joinCoord i₀ z (-∑ j, z j + Fintype.card ι * t)) := by
    intro t
    rw [← lintegral_sub_right_eq_self (fun z => F (fun i => hyperplaneEmbed i₀ z i + t))
      (fun _ => t)]
    simp only [hyperplaneEmbed_sub_add]
  simp_rw [h1]
  have hmeas : Measurable fun p : ({i // i ≠ i₀} → ℝ) × ℝ =>
      F (joinCoord i₀ p.1 (-∑ j, p.1 j + Fintype.card ι * p.2)) := by
    refine hJ.comp (measurable_fst.prodMk ?_)
    exact ((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst).neg.add
      (measurable_snd.const_mul _))
  rw [lintegral_lintegral_swap (show Measurable (Function.uncurry fun (t : ℝ)
      (z : {i // i ≠ i₀} → ℝ) => F (joinCoord i₀ z (-∑ j, z j + Fintype.card ι * t))) from
    hmeas.comp measurable_swap).aemeasurable]
  -- the substitution `y = -∑ z + d t`
  have h2 : ∀ z : {i // i ≠ i₀} → ℝ,
      ∫⁻ t : ℝ, F (joinCoord i₀ z (-∑ j, z j + Fintype.card ι * t)) =
        (Fintype.card ι : ENNReal)⁻¹ * ∫⁻ y : ℝ, F (joinCoord i₀ z y) := by
    intro z
    have hg : Measurable fun y : ℝ => F (joinCoord i₀ z (-∑ j, z j + y)) :=
      hJ.comp (measurable_const.prodMk (measurable_const_add _))
    have := lintegral_map (μ := volume) hg (measurable_const_mul (Fintype.card ι : ℝ))
    rw [Real.map_volume_mul_left hn.ne', lintegral_smul_measure] at this
    rw [← this, lintegral_add_left_eq_self (fun y => F (joinCoord i₀ z y)), abs_inv,
      abs_of_pos hn, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast, smul_eq_mul]
  simp_rw [h2]
  rw [lintegral_const_mul _ (hJ.lintegral_prod_right'), ← lintegral_prod _ hJ.aemeasurable,
    ← (measurePreserving_splitCoord i₀).lintegral_comp_emb
      (splitCoord i₀).measurableEmbedding]
  simp only [joinCoord_splitCoord]

end Hyperplane

/-- `∫_{ℝ^ι} ∏_i φ_i(v_i) dv = ∏_i ∫_ℝ φ_i` for nonnegative integrable `φ_i`. -/
theorem lintegral_ofReal_prod_eq {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) (h0 : ∀ i x, 0 ≤ φ i x) :
    ∫⁻ v : ι → ℝ, ENNReal.ofReal (∏ i, φ i (v i)) = ENNReal.ofReal (∏ i, ∫ x, φ i x) := by
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hφ)
    (Filter.Eventually.of_forall fun v => Finset.prod_nonneg fun i _ => h0 i (v i))]
  congr 1
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) φ

/-! ### The substitution `q = e^t` and the Gamma integral -/

/-- `∫_0^∞ f(q) dq = ∫_ℝ e^t f(e^t) dt`. -/
theorem lintegral_Ioi_zero_eq_lintegral_exp (f : ℝ → ENNReal) :
    ∫⁻ q in Ioi 0, f q = ∫⁻ t, ENNReal.ofReal (Real.exp t) * f (Real.exp t) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn f
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  simpa only [abs_of_pos (Real.exp_pos _)] using h

/-- `∫_ℝ e^{σ w} exp(-π e^{2w} a²) dw = Γ(σ/2) / (2 π^{σ/2}) a^{-σ}` for `a, σ > 0`. -/
theorem lintegral_exp_mul_exp_neg_pi_exp_mul {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (σ * w) * Real.exp (-Real.pi * Real.exp (2 * w) * a ^ 2)) =
      ENNReal.ofReal (Real.Gamma (σ / 2) / (2 * Real.pi ^ (σ / 2)) * a ^ (-σ)) := by
  have hb : 0 < Real.pi * a ^ 2 := by positivity
  have hpt : ∀ w : ℝ, ENNReal.ofReal (Real.exp (σ * w) *
      Real.exp (-Real.pi * Real.exp (2 * w) * a ^ 2)) =
      ENNReal.ofReal (Real.exp w) * ENNReal.ofReal (Real.exp w ^ (σ - 1) *
        Real.exp (-(Real.pi * a ^ 2) * Real.exp w ^ (2 : ℝ))) := by
    intro w
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul, mul_comm w 2,
      ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [← lintegral_Ioi_zero_eq_lintegral_exp (fun q => ENNReal.ofReal (q ^ (σ - 1) *
      Real.exp (-(Real.pi * a ^ 2) * q ^ (2 : ℝ)))),
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hb]
    congr 1
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg a), ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le]
    have : (σ - 1 + 1) / 2 = σ / 2 := by ring
    rw [this, show -(σ - 1 + 1) / 2 = -(σ / 2) by ring, Real.rpow_neg Real.pi_pos.le]
    rw [show ((2 : ℕ) : ℝ) * -(σ / 2) = -σ by push_cast; ring]
    field_simp
  · exact integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) two_pos hb
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun q hq =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hq) _) (Real.exp_pos _).le)

end Formalization
