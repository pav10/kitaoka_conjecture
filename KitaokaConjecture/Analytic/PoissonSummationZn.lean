/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Dynamics.Ergodic.Action.Regular

/-!
# Poisson summation over `ℤⁿ`

We prove the Poisson summation formula on `ℝⁿ = EuclideanSpace ℝ (Fin n)`
([Grafakos, Theorem 3.2.8]): for continuous `f` with `|f(x)| ≤ C (1 + |x|)^(-n-ε)` and
`∑_{k ∈ ℤⁿ} |f̂(k)| < ∞`,
`∑_{k ∈ ℤⁿ} f(x + k) = ∑_{k ∈ ℤⁿ} f̂(k) e^{2πi k·x}`.

The proof follows the one-dimensional `Real.tsum_eq_tsum_fourier`: the periodization
`∑_k f(· + k)` converges locally uniformly, descends to a continuous function on the torus
`UnitAddTorus (Fin n)`, its Fourier coefficients are `f̂(m)` (unfolding the integral over the
unit cube along the fundamental domain of `ℤⁿ`), and since these are summable its Fourier series
converges to it pointwise (`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`).

## Main statement

* `Formalization.tsum_add_intPoint_eq_tsum_fourier`: the Poisson summation formula over `ℤⁿ`.
-/

public section

namespace Formalization

open MeasureTheory Submodule Topology
open scoped FourierTransform

namespace PoissonZn

variable {n : ℕ}

/-- The point of `ℝⁿ` with integer coordinates `k`. -/
@[expose] def intPoint (k : Fin n → ℤ) : Fin n → ℝ := fun i => (k i : ℝ)

/-- The coordinates of `intPoint k`. -/
@[simp] theorem intPoint_apply (k : Fin n → ℤ) (i : Fin n) : intPoint k i = k i := rfl

/-- `intPoint` is additive. -/
theorem intPoint_add (k l : Fin n → ℤ) : intPoint (k + l) = intPoint k + intPoint l := by
  ext i; simp

/-- The lattice `ℤⁿ ⊆ ℝⁿ`, the `ℤ`-span of the standard basis. -/
abbrev intLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) := span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

/-- The integer combination `∑ kᵢ eᵢ` of the standard basis is `intPoint k`. -/
theorem sum_zsmul_basisFun (k : Fin n → ℤ) :
    ∑ i, k i • Pi.basisFun ℝ (Fin n) i = intPoint k := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Integer points lie in `intLattice n`. -/
theorem intPoint_mem (k : Fin n → ℤ) : intPoint k ∈ intLattice n := by
  rw [mem_span_range_iff_exists_fun]
  exact ⟨k, sum_zsmul_basisFun k⟩

/-- `ℤⁿ` as the lattice `intLattice n`. -/
@[expose] noncomputable def intLatticeEquiv : (Fin n → ℤ) ≃ (intLattice n).toAddSubgroup :=
  Equiv.ofBijective (fun k => ⟨intPoint k, intPoint_mem k⟩)
    ⟨fun k l h => by
      ext i
      have := congrFun (congrArg Subtype.val h) i
      simpa using this,
    fun ⟨x, hx⟩ => by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
      exact ⟨c, Subtype.ext ((sum_zsmul_basisFun c).symm.trans hc)⟩⟩

/-- `intLatticeEquiv k` is the point `intPoint k`. -/
@[simp] theorem coe_intLatticeEquiv (k : Fin n → ℤ) :
    ((intLatticeEquiv k : (intLattice n).toAddSubgroup) : Fin n → ℝ) = intPoint k := rfl

/-- The lattice `ℤⁿ` is countable. -/
instance instCountableIntLattice : Countable (intLattice n).toAddSubgroup := Countable.of_equiv _ intLatticeEquiv

/-- `∑_{k ∈ ℤⁿ} (1 + ‖k‖)^(-p)` converges for `p > n` (sup norm on `ℝⁿ`). -/
theorem summable_one_add_norm_intPoint {p : ℝ} (hp : (n : ℝ) < p) :
    Summable fun k : Fin n → ℤ => (1 + ‖intPoint k‖) ^ (-p) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hrank : Module.finrank ℤ (intLattice n) = n := by
    rw [ZLattice.rank ℝ (intLattice n), Module.finrank_fin_fun]
  have h := ZLattice.summable_norm_rpow (intLattice n) (-p) (by rw [hrank]; linarith)
  have h' : Summable fun k : Fin n → ℤ => ‖intPoint k‖ ^ (-p) := by
    have := (intLatticeEquiv (n := n)).summable_iff.2
      (h : Summable fun z : (intLattice n).toAddSubgroup => ‖(z : Fin n → ℝ)‖ ^ (-p))
    simpa [Function.comp_def] using this
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h'.add (hasSum_ite_eq (0 : Fin n → ℤ) (1 : ℝ)).summable)
  by_cases hk : k = 0
  · subst hk
    have h0 : intPoint (0 : Fin n → ℤ) = 0 := by ext; simp
    simp [h0, Real.zero_rpow (neg_ne_zero.2 hp0.ne')]
  · simp only [hk, ite_false, add_zero]
    have : 0 < ‖intPoint k‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hk (funext fun i => by simpa using congrFun h0 i)
    exact Real.rpow_le_rpow_of_nonpos this (by linarith) (by linarith)

/-! ### Periodization -/

/-- Peetre-type inequality: for `‖y‖ ≤ R` and `p ≥ 0`,
`(1 + ‖y + v‖)^(-p) ≤ (1 + R)^p (1 + ‖v‖)^(-p)`. -/
theorem one_add_norm_add_rpow_neg_le {E : Type*} [SeminormedAddCommGroup E] {p R : ℝ}
    (hp : 0 ≤ p) (hR : 0 ≤ R) {y : E} (hy : ‖y‖ ≤ R) (v : E) :
    (1 + ‖y + v‖) ^ (-p) ≤ (1 + R) ^ p * (1 + ‖v‖) ^ (-p) := by
  have h1 : (1 + ‖v‖) / (1 + R) ≤ 1 + ‖y + v‖ := by
    rw [div_le_iff₀ (by positivity)]
    have : ‖v‖ ≤ ‖y + v‖ + ‖y‖ := by
      calc ‖v‖ = ‖(y + v) - y‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖y + v‖ + ‖y‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (y + v), norm_nonneg y]
  calc (1 + ‖y + v‖) ^ (-p) ≤ ((1 + ‖v‖) / (1 + R)) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = (1 + R) ^ p * (1 + ‖v‖) ^ (-p) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.rpow_neg (x := 1 + R) (by positivity) p, div_inv_eq_mul, mul_comm]

variable (g : C(Fin n → ℝ, ℂ)) {C p : ℝ}

/-- For `g` decaying like `(1 + ‖y‖)^(-p)` with `p > n`, the translates `y ↦ g (y + k)`,
`k ∈ ℤⁿ`, are absolutely summable in sup norm on every compact set. -/
theorem summable_norm_restrict_comp_addRight (hp : (n : ℝ) < p)
    (hC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-p)) (K : TopologicalSpace.Compacts (Fin n → ℝ)) :
    Summable fun k : Fin n → ℤ =>
      ‖(g.comp (ContinuousMap.addRight (intPoint k))).restrict (K : Set (Fin n → ℝ))‖ := by
  have hp0 : 0 ≤ p := le_trans (Nat.cast_nonneg _) hp.le
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_one_add_norm_intPoint hp).mul_left (C * (1 + R') ^ p))
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
  have hy : ‖(y : Fin n → ℝ)‖ ≤ R' := by
    have := hR y.2
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_addRight]
  calc ‖g (y + intPoint k)‖ ≤ C * (1 + ‖(y : Fin n → ℝ) + intPoint k‖) ^ (-p) := hC _
    _ ≤ C * ((1 + R') ^ p * (1 + ‖intPoint k‖) ^ (-p)) := by
        gcongr; exact one_add_norm_add_rpow_neg_le hp0 hR' hy _
    _ = C * (1 + R') ^ p * (1 + ‖intPoint k‖) ^ (-p) := by ring

/-- The periodization `y ↦ ∑_{k ∈ ℤⁿ} g (y + k)`. -/
@[expose] noncomputable def periodize : C(Fin n → ℝ, ℂ) :=
  ∑' k : Fin n → ℤ, g.comp (ContinuousMap.addRight (intPoint k))

/-- The periodization is the pointwise sum `∑_{k ∈ ℤⁿ} g (y + k)`. -/
theorem periodize_apply (hp : (n : ℝ) < p) (hC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-p))
    (y : Fin n → ℝ) : periodize g y = ∑' k : Fin n → ℤ, g (y + intPoint k) := by
  rw [periodize, ← ContinuousMap.tsum_apply
    (ContinuousMap.summable_of_locally_summable_norm
      (summable_norm_restrict_comp_addRight g hp hC))]
  rfl

/-- The periodization is `ℤⁿ`-periodic. -/
theorem periodize_add_intPoint (hp : (n : ℝ) < p) (hC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-p))
    (y : Fin n → ℝ) (m : Fin n → ℤ) : periodize g (y + intPoint m) = periodize g y := by
  rw [periodize_apply g hp hC, periodize_apply g hp hC,
    ← (Equiv.addRight m).tsum_eq (fun k => g (y + intPoint k))]
  simp only [Equiv.coe_addRight, intPoint_add]
  congr 1 with k
  rw [add_assoc, add_comm (intPoint m)]

/-! ### Descent to the torus -/

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ`. -/
@[expose] noncomputable def torusMk : C(Fin n → ℝ, UnitAddTorus (Fin n)) :=
  ⟨fun y i => (y i : UnitAddCircle), continuous_pi fun i =>
    continuous_quotient_mk'.comp (continuous_apply i)⟩

/-- `ℝⁿ → (ℝ/ℤ)ⁿ` is a quotient map. -/
theorem isQuotientMap_torusMk : IsQuotientMap (torusMk (n := n)) :=
  (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

/-- Two points with the same image in `(ℝ/ℤ)ⁿ` differ by an integer point. -/
theorem exists_eq_add_intPoint_of_torusMk_eq {y y' : Fin n → ℝ} (h : torusMk y = torusMk y') :
    ∃ m : Fin n → ℤ, y' = y + intPoint m := by
  have hi : ∀ i, ∃ m : ℤ, m • (1 : ℝ) = -y i + y' i := fun i =>
    AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun h i))
  choose m hm using hi
  refine ⟨m, funext fun i => ?_⟩
  have := hm i
  simp only [zsmul_eq_mul, mul_one] at this
  simp only [Pi.add_apply, intPoint_apply]
  linarith

/-- Translating by an integer point does not change the image in `(ℝ/ℤ)ⁿ`. -/
theorem torusMk_add_intPoint (y : Fin n → ℝ) (k : Fin n → ℤ) :
    torusMk (y + intPoint k) = torusMk y := by
  funext i
  refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k i, ?_⟩)).symm
  simp

/-- Translating by an integer point does not change the image in `(ℝ/ℤ)ⁿ`. -/
theorem torusMk_intPoint_add (y : Fin n → ℝ) (k : Fin n → ℤ) :
    torusMk (intPoint k + y) = torusMk y := by
  rw [add_comm, torusMk_add_intPoint]

/-- The character `mFourier m` at the image of `y` is `e^{2πi m·y}`. -/
theorem mFourier_torusMk (m : Fin n → ℤ) (y : Fin n → ℝ) :
    UnitAddTorus.mFourier m (torusMk y) =
      Complex.exp (2 * Real.pi * Complex.I * ↑(∑ i, (m i : ℝ) * y i)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusMk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `∫_{ℝⁿ} e^{-2πi m·y} f(y) dy` is the Fourier transform `f̂(m)`. -/
theorem integral_mFourier_mul_eq_fourier (f : EuclideanSpace ℝ (Fin n) → ℂ) (m : Fin n → ℤ) :
    ∫ y, UnitAddTorus.mFourier (-m) (torusMk y) * f (WithLp.toLp 2 y) =
      𝓕 f (WithLp.toLp 2 (intPoint m)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp _
  rw [Real.fourier_eq, ← hmp.integral_comp']
  congr 1 with y
  simp only [MeasurableEquiv.toLp_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    PiLp.inner_apply, mFourier_torusMk]
  congr 2
  push_cast
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

variable (hp : (n : ℝ) < p) (hC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-p))
include hp hC

/-- The periodization factors through `ℝⁿ → (ℝ/ℤ)ⁿ`. -/
theorem periodize_factorsThrough : Function.FactorsThrough (periodize g) (torusMk (n := n)) := by
  intro y y' h
  obtain ⟨m, rfl⟩ := exists_eq_add_intPoint_of_torusMk_eq h
  exact (periodize_add_intPoint g hp hC y m).symm

/-- The periodization of `g`, descended to the torus `(ℝ/ℤ)ⁿ`. -/
@[expose] noncomputable def torusPeriodize : C(UnitAddTorus (Fin n), ℂ) :=
  isQuotientMap_torusMk.lift (periodize g) (periodize_factorsThrough g hp hC)

/-- The descended periodization at the image of `y` is `∑_{k ∈ ℤⁿ} g (y + k)`. -/
theorem torusPeriodize_torusMk (y : Fin n → ℝ) :
    torusPeriodize g hp hC (torusMk y) = ∑' k : Fin n → ℤ, g (y + intPoint k) := by
  rw [← periodize_apply g hp hC]
  exact DFunLike.congr_fun
    (isQuotientMap_torusMk.lift_comp (periodize g) (periodize_factorsThrough g hp hC)) y

/-- The `m`-th Fourier coefficient of the periodization of `g` is
`∫_{ℝⁿ} e^{-2πi m·y} g(y) dy`: unfold the integral over the unit cube along the
fundamental domain of `ℤⁿ`. -/
theorem mFourierCoeff_torusPeriodize (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPeriodize g hp hC) m =
      ∫ y, UnitAddTorus.mFourier (-m) (torusMk y) * g y := by
  set D : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 with hD
  set ψ : (Fin n → ℝ) → ℂ := fun y => UnitAddTorus.mFourier (-m) (torusMk y) with hψ
  have hψ_cont : Continuous ψ := (UnitAddTorus.mFourier (-m)).continuous.comp torusMk.continuous
  have hψ_norm : ∀ y, ‖ψ y‖ = 1 := fun y => by simp [ψ, mFourier_torusMk, Complex.norm_exp]
  have hK : IsCompact (Set.Icc (0 : Fin n → ℝ) 1) := isCompact_Icc
  have hDK : D ⊆ Set.Icc 0 1 := fun x hx => by
    rw [hD, Set.mem_univ_pi] at hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩
  have hDfin : volume D < ⊤ := (measure_mono hDK).trans_lt hK.measure_lt_top
  -- the coefficient as an integral over the half-open unit cube
  have h1 : UnitAddTorus.mFourierCoeff (torusPeriodize g hp hC) m =
      ∫ y in D, ψ y * ∑' k : Fin n → ℤ, g (y + intPoint k) := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ m 0]
    have hae : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)}
        =ᵐ[volume] D := by
      have h1 := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := 0) (g := 1)
      have h2 := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := 0) (g := 1)
      rw [← volume_pi] at h1 h2
      convert h1.trans h2.symm using 1
      ext x
      simp
    rw [setIntegral_congr_set hae]
    congr 1 with y
    change ψ y • torusPeriodize g hp hC (torusMk y) = _
    rw [torusPeriodize_torusMk, smul_eq_mul]
  -- exchange of sum and integral
  have h2 : ∫ y in D, ψ y * ∑' k : Fin n → ℤ, g (y + intPoint k) =
      ∑' k : Fin n → ℤ, ∫ y in D, ψ y * g (y + intPoint k) := by
    simp_rw [← tsum_mul_left]
    refine (integral_tsum_of_summable_integral_norm (fun k => ?_) ?_).symm
    · exact ((hψ_cont.mul (g.continuous.comp (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        hK).mono_set hDK
    · set K : TopologicalSpace.Compacts (Fin n → ℝ) := ⟨Set.Icc 0 1, hK⟩
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) ((summable_norm_restrict_comp_addRight g hp hC K).mul_right (volume.real D))
      have hb : ∀ y ∈ D, ‖‖ψ y * g (y + intPoint k)‖‖ ≤
          ‖(g.comp (ContinuousMap.addRight (intPoint k))).restrict (K : Set (Fin n → ℝ))‖ := by
        intro y hy
        rw [norm_norm, norm_mul, hψ_norm, one_mul]
        exact ((g.comp (ContinuousMap.addRight (intPoint k))).restrict
          (K : Set (Fin n → ℝ))).norm_coe_le_norm ⟨y, hDK hy⟩
      exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hDfin hb)
  -- unfolding over the fundamental domain
  have hH : Integrable (fun y => ψ y * g y) := by
    refine Integrable.mono' ((integrable_one_add_norm (μ := volume) (E := Fin n → ℝ) (r := p)
      ?_).const_mul C) (hψ_cont.mul g.continuous).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    · rwa [Module.finrank_fin_fun]
    · rw [norm_mul, hψ_norm, one_mul]
      exact hC y
  have h3 := (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n)) volume).integral_eq_tsum'' _ hH
  rw [ZSpan.fundamentalDomain_pi_basisFun] at h3
  rw [h1, h2, h3, ← (intLatticeEquiv (n := n)).tsum_eq]
  congr 1 with k
  congr 1 with y
  have hv : (intLatticeEquiv k : (intLattice n).toAddSubgroup) +ᵥ y = intPoint k + y := rfl
  simp only [hv, ψ, torusMk_intPoint_add, add_comm y]

end PoissonZn

open PoissonZn in
/-- **Poisson summation formula over `ℤⁿ`.** Let `f` be a continuous complex function on `ℝⁿ`
with `|f(x)| ≤ C (1 + |x|)^(-n-ε)` for some `C` and `ε > 0`, and with
`∑_{k ∈ ℤⁿ} |f̂(k)| < ∞`. Then `∑_{k ∈ ℤⁿ} f(x + k) = ∑_{k ∈ ℤⁿ} f̂(k) e^{2πi k·x}` for all `x`. -/
theorem tsum_add_intPoint_eq_tsum_fourier (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Continuous f)
    (hdecay : ∃ C ε : ℝ, 0 < ε ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) - ε))
    (hsum : Summable (fun k : Fin n → ℤ => ‖𝓕 f (WithLp.toLp 2 fun i => (k i : ℝ))‖))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑' k : Fin n → ℤ, f (x + WithLp.toLp 2 fun i => (k i : ℝ)) =
      ∑' k : Fin n → ℤ, 𝓕 f (WithLp.toLp 2 fun i => (k i : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i, (k i : ℝ) * x.ofLp i) := by
  obtain ⟨C, ε, hε, hC⟩ := hdecay
  set p := (n : ℝ) + ε with hpdef
  have hp : (n : ℝ) < p := by linarith
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) _)
  let g : C(Fin n → ℝ, ℂ) := ⟨fun y => f (WithLp.toLp 2 y), hf.comp (PiLp.continuous_toLp 2 _)⟩
  have hg : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-p) := by
    intro y
    refine (hC _).trans ?_
    rw [show -(n : ℝ) - ε = -p by rw [hpdef]; ring]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_
      (by linarith)) hC0
    have : ‖y‖ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        PiLp.norm_apply_le (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) i
    linarith
  have hcoef : ∀ m, UnitAddTorus.mFourierCoeff (torusPeriodize g hp hg) m =
      𝓕 f (WithLp.toLp 2 (intPoint m)) := fun m => by
    rw [mFourierCoeff_torusPeriodize]
    exact integral_mFourier_mul_eq_fourier f m
  have hs : Summable (UnitAddTorus.mFourierCoeff (torusPeriodize g hp hg)) := by
    rw [funext hcoef]
    exact hsum.of_norm
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (torusMk x.ofLp)).tsum_eq
  rw [torusPeriodize_torusMk] at h
  simp only [hcoef, smul_eq_mul, mFourier_torusMk] at h
  refine Eq.trans ?_ h.symm
  congr 1

end Formalization
