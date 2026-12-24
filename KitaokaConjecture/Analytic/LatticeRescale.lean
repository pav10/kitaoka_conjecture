/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ThetaAverageProperties
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Rescaling the norms of a metrized lattice

For `c > 0`, `Λ.rescale c` is the metrized lattice `Λ` with all norms multiplied by `c`. It is
used in the proof of [KKOY, Proposition 8.5] (with `c = m(Λ)⁻¹`) to reduce to `m(Λ) = 1`:
`Θ_{cΛ}(q, u) = Θ_Λ(qc, u)`, `A_{cΛ}(q) = A_Λ(qc)`, `p_{cΛ}(x) = c^d p_Λ(x)`,
`Z_{cΛ}(s) = c^{-ds} Z_Λ(s)` and `m(cΛ) = c m(Λ)`.
-/

public section

noncomputable section

open NumberField

namespace Formalization

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-- The metrized lattice `Λ` with all norms multiplied by `c ≠ 0`. -/
def rescale (c : ℝ) (hc : c ≠ 0) : MetrizedLattice K W where
  space := Λ.space
  toSpace w := c • Λ.toSpace w
  span_range w := by
    rw [eq_top_iff, ← Λ.span_range w, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have : Λ.toSpace w x = c⁻¹ • (c • Λ.toSpace w) x := by
      simp [smul_smul, inv_mul_cancel₀ hc]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  finrank_eq := Λ.finrank_eq
  lattice := Λ.lattice
  fg := Λ.fg
  span_lattice := Λ.span_lattice

variable {Λ}

omit [NumberField K] [FiniteDimensional K W] in
theorem norm_rescale_toSpace {c : ℝ} (hc : 0 < c) (w : InfinitePlace K) (x : W) :
    ‖(Λ.rescale c hc.ne').toSpace w x‖ = c * ‖Λ.toSpace w x‖ := by
  change ‖c • Λ.toSpace w x‖ = _
  rw [norm_smul, Real.norm_of_nonneg hc.le]

omit [NumberField K] [FiniteDimensional K W] in
theorem mem_rescale_lattice {c : ℝ} (hc : c ≠ 0) {x : W} :
    x ∈ (Λ.rescale c hc).lattice ↔ x ∈ Λ.lattice := Iff.rfl

omit [FiniteDimensional K W] in
/-- `Θ_{cΛ}(q, u) = Θ_Λ(qc, u)`. -/
theorem theta_rescale {c : ℝ} (hc : 0 < c) (q : ℝ) :
    (Λ.rescale c hc.ne').theta q = Λ.theta (q * c) := by
  funext u
  refine tsum_congr fun x => ?_
  congr 1
  simp only [norm_rescale_toSpace hc, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

omit [FiniteDimensional K W] in
/-- `A_{cΛ}(q) = A_Λ(qc)`. -/
theorem thetaAverage_rescale {c : ℝ} (hc : 0 < c) (q : ℝ) :
    (Λ.rescale c hc.ne').thetaAverage q = Λ.thetaAverage (q * c) := by
  rw [thetaAverage, thetaAverage, theta_rescale hc]

omit [FiniteDimensional K W] in
variable (K) in
theorem _root_.Formalization.card_infinitePlace :
    Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [IsTotallyReal.finrank, InfinitePlace.nrRealPlaces, Fintype.card_eq_nat_card,
    Fintype.card_eq_nat_card]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun w => IsTotallyReal.isReal w)).symm

omit [FiniteDimensional K W] in
/-- `p_{cΛ}(x) = c^d p_Λ(x)`. -/
theorem prodNorm_rescale {c : ℝ} (hc : 0 < c) (x : W) :
    (Λ.rescale c hc.ne').prodNorm x = c ^ Module.finrank ℚ K * Λ.prodNorm x := by
  simp only [EuclideanStructure.prodNorm, norm_rescale_toSpace hc, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, card_infinitePlace K]

omit [FiniteDimensional K W] in
/-- Complex zeta rescaling in [KKOY, proof of Proposition 8.5]: `Z_{cΛ}(s) = c^{-ds} Z_Λ(s)`
with the positive real base `c` (so the power uses the real logarithm of `c`). The identity
holds on `Re s > r`, and in fact for all `s` for Lean's totalized `tsum` definition of `zeta`. -/
theorem zeta_rescale {c : ℝ} (hc : 0 < c) (s : ℂ) :
    (Λ.rescale c hc.ne').zeta s = (c : ℂ) ^ (-(Module.finrank ℚ K * s)) * Λ.zeta s := by
  have ho : ∀ o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
      ((Λ.rescale c hc.ne').orbitProdNorm o : ℂ) ^ (-s) =
        (c : ℂ) ^ (-(Module.finrank ℚ K * s)) * (Λ.orbitProdNorm o : ℂ) ^ (-s) := fun o => by
    have h1 : (Λ.rescale c hc.ne').orbitProdNorm o =
        c ^ Module.finrank ℚ K * Λ.orbitProdNorm o := by
      induction o using Quotient.inductionOn with
      | h x => exact prodNorm_rescale hc _
    rw [h1, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (pow_nonneg hc.le _) (Λ.orbitProdNorm_nonneg o),
      ← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg hc.le, Complex.ofReal_natCast, mul_neg]
  calc (Λ.rescale c hc.ne').zeta s = 2 / (NumberField.Units.regulator K : ℂ) *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          ((Λ.rescale c hc.ne').orbitProdNorm o : ℂ) ^ (-s) := rfl
    _ = 2 / (NumberField.Units.regulator K : ℂ) *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          (c : ℂ) ^ (-(Module.finrank ℚ K * s)) * (Λ.orbitProdNorm o : ℂ) ^ (-s) := by
        rw [tsum_congr ho]
    _ = _ := by rw [tsum_mul_left, zeta]; ring

omit [FiniteDimensional K W] in
/-- `Z_Λ(s) = m^{-ds} Z_{Λ̃}(s)` for `Λ̃ = m⁻¹Λ` and `m = m(Λ) > 0`, as in
[KKOY, proof of Proposition 8.5]. As in `zeta_rescale`, this holds for every `s : ℂ`
for the totalized zeta definition. -/
theorem zeta_eq_mul_zeta_rescale_minimum (hm : 0 < Λ.minimum) (s : ℂ) :
    Λ.zeta s = (Λ.minimum : ℂ) ^ (-(Module.finrank ℚ K * s)) *
      (Λ.rescale Λ.minimum⁻¹ (inv_pos.2 hm).ne').zeta s := by
  have hc := inv_pos.2 hm
  set t : ℂ := Module.finrank ℚ K * s
  have hpow : ((Λ.minimum⁻¹ : ℝ) : ℂ) ^ (-t) = (Λ.minimum : ℂ) ^ t := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hc.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hm.ne'),
      ← Complex.ofReal_log hc.le, ← Complex.ofReal_log hm.le, Real.log_inv,
      Complex.ofReal_neg, neg_mul_neg]
  rw [zeta_rescale hc, ← show t = Module.finrank ℚ K * s from rfl, hpow,
    Complex.cpow_neg, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Complex.cpow_ne_zero_iff.2 (.inl (Complex.ofReal_ne_zero.2 hm.ne'))

omit [FiniteDimensional K W] in
/-- `Z_{cΛ}(s) = c^{-ds} Z_Λ(s)`. -/
theorem zetaReal_rescale [FiniteDimensional K W] {Λ : MetrizedLattice K W}
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (Λ.rescale c hc.ne').zetaReal s = c ^ (-(Module.finrank ℚ K * s)) * Λ.zetaReal s := by
  have ho : ∀ o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
      (Λ.rescale c hc.ne').orbitProdNorm o ^ (-s) =
        c ^ (-(Module.finrank ℚ K * s)) * Λ.orbitProdNorm o ^ (-s) := fun o => by
    have h1 : (Λ.rescale c hc.ne').orbitProdNorm o =
        c ^ Module.finrank ℚ K * Λ.orbitProdNorm o := by
      induction o using Quotient.inductionOn with
      | h x => exact prodNorm_rescale hc _
    rw [h1, Real.mul_rpow (pow_nonneg hc.le _) (Λ.orbitProdNorm_nonneg o),
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 2
    ring
  calc (Λ.rescale c hc.ne').zetaReal s = 2 / NumberField.Units.regulator K *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          (Λ.rescale c hc.ne').orbitProdNorm o ^ (-s) := rfl
    _ = 2 / NumberField.Units.regulator K *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          c ^ (-(Module.finrank ℚ K * s)) * Λ.orbitProdNorm o ^ (-s) := by
        rw [tsum_congr ho]
    _ = _ := by rw [tsum_mul_left, zetaReal]; ring

/-- `m(cΛ) = c m(Λ)`. -/
theorem minimum_rescale (hr : Module.finrank K W ≠ 0) {c : ℝ} (hc : 0 < c) :
    (Λ.rescale c hc.ne').minimum = c * Λ.minimum := by
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have key : ∀ x : W, (Λ.rescale c hc.ne').prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹) =
      c * Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹) := fun x => by
    rw [prodNorm_rescale hc, Real.mul_rpow (pow_nonneg hc.le _) (Λ.prodNorm_nonneg x),
      Real.pow_rpow_inv_natCast hc.le hd]
  obtain ⟨x, hx, hx0, hxm⟩ := Λ.exists_prodNorm_rpow_eq_minimum hr
  obtain ⟨y, hy, hy0, hym⟩ := (Λ.rescale c hc.ne').exists_prodNorm_rpow_eq_minimum hr
  refine le_antisymm ?_ ?_
  · calc (Λ.rescale c hc.ne').minimum
        ≤ (Λ.rescale c hc.ne').prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹) :=
          (Λ.rescale c hc.ne').minimum_le hx hx0
      _ = c * Λ.minimum := by rw [key, hxm]
  · rw [← hym, key]
    exact mul_le_mul_of_nonneg_left (Λ.minimum_le hy hy0) hc.le

end MetrizedLattice

end Formalization
