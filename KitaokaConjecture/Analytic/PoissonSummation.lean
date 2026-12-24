/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.PoissonSummationZn
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Poisson summation over lattices

From the Poisson summation formula over `ℤⁿ` ([BOZ, Lemma 2.2, p. 5], proved as
`tsum_add_intPoint_eq_tsum_fourier` in `KitaokaConjecture.Analytic.PoissonSummationZn`) we
derive its form for a full lattice `L` in a finite-dimensional real inner product space `E`:
`∑_{x ∈ L} f(x) = vol(L)⁻¹ ∑_{y ∈ L*} f̂(y)`, where `L*` is the dual lattice. We apply it to the
Gaussian `e^{-π‖x‖²}`, which is its own Fourier transform; this is the identity used in the
proof of [KKOY, Lemma 7.1(a)].
-/

public section

namespace Formalization

open MeasureTheory Module Submodule
open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inner product of `E` as a bilinear form. -/
noncomputable abbrev innerBilin : LinearMap.BilinForm ℝ E := innerₗ E

theorem innerBilin_nondegenerate : (innerBilin (E := E)).Nondegenerate :=
  .ofSeparatingLeft fun x hx => by simpa using hx x

/-- The dual lattice `L* = {y ∈ E | ⟪y, x⟫ ∈ ℤ for all x ∈ L}` of a `ℤ`-submodule `L` of `E`. -/
noncomputable def dualLattice (L : Submodule ℤ E) : Submodule ℤ E :=
  (innerBilin (E := E)).dualSubmodule L

omit [FiniteDimensional ℝ E] in
theorem mem_dualLattice {L : Submodule ℤ E} {y : E} :
    y ∈ dualLattice L ↔ ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫ = m := by
  simp [dualLattice, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one, eq_comm]

namespace ZLatticePoisson

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A `ℤ`-basis of `L` indexed by `Fin (finrank ℝ E)`. -/
noncomputable def basis : Basis (Fin (finrank ℝ E)) ℤ L :=
  (Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]))

/-- The basis of `L` as an `ℝ`-basis of `E`. -/
noncomputable def realBasis : Basis (Fin (finrank ℝ E)) ℝ E :=
  (basis L).ofZLatticeBasis ℝ L

/-- The dual basis of `realBasis L` with respect to the inner product. -/
noncomputable def dualBasis : Basis (Fin (finrank ℝ E)) ℝ E :=
  (innerBilin (E := E)).dualBasis innerBilin_nondegenerate (realBasis L)

theorem inner_dualBasis (i j : Fin (finrank ℝ E)) :
    ⟪dualBasis L i, realBasis L j⟫ = if j = i then 1 else 0 := by
  simpa [dualBasis] using
    LinearMap.BilinForm.apply_dualBasis_left innerBilin_nondegenerate (realBasis L) i j

theorem dualLattice_eq_span : dualLattice L = span ℤ (Set.range (dualBasis L)) := by
  have h := Module.Basis.ofZLatticeBasis_span ℝ L (basis L)
  unfold dualLattice
  nth_rewrite 1 [← h]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis _ _ _

end ZLatticePoisson

open ZLatticePoisson in
instance instDiscreteTopologySubtypeMemSubmoduleIntDualLatticeOfIsZLatticeReal
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dualLattice L) := by
  rw [dualLattice_eq_span]; infer_instance

open ZLatticePoisson in
instance instIsZLatticeRealDualLattice (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (dualLattice L) :=
  ⟨by rw [dualLattice_eq_span, Submodule.span_span_of_tower, Module.Basis.span_eq]⟩

namespace ZLatticePoisson

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The coordinates of `L` with respect to `basis L`. -/
noncomputable def latticeEquiv : (Fin (finrank ℝ E) → ℤ) ≃ L :=
  (basis L).equivFun.symm.toEquiv

theorem coe_latticeEquiv (k : Fin (finrank ℝ E) → ℤ) :
    (latticeEquiv L k : E) = ∑ i, (k i : ℝ) • realBasis L i := by
  simp [latticeEquiv, realBasis, Module.Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]

/-- The basis `dualBasis L` as a `ℤ`-basis of its span. -/
noncomputable def dualSpanBasis :
    Basis (Fin (finrank ℝ E)) ℤ (span ℤ (Set.range (dualBasis L))) :=
  Basis.span ((dualBasis L).linearIndependent.restrict_scalars' ℤ)

/-- The coordinates of `L*` with respect to `dualBasis L`. -/
noncomputable def dualEquiv : (Fin (finrank ℝ E) → ℤ) ≃ dualLattice L :=
  (dualSpanBasis L).equivFun.symm.toEquiv.trans
    (LinearEquiv.ofEq _ _ (dualLattice_eq_span L).symm).toEquiv

theorem coe_dualEquiv (k : Fin (finrank ℝ E) → ℤ) :
    (dualEquiv L k : E) = ∑ i, (k i : ℝ) • dualBasis L i := by
  simp [dualEquiv, dualSpanBasis, Module.Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]

theorem inner_realBasis_dualBasis (i j : Fin (finrank ℝ E)) :
    ⟪realBasis L j, dualBasis L i⟫ = if j = i then 1 else 0 := by
  rw [real_inner_comm, inner_dualBasis]

theorem inner_equivFun_symm_sum_dualBasis (y ξ : Fin (finrank ℝ E) → ℝ) :
    ⟪(realBasis L).equivFun.symm y, ∑ i, ξ i • dualBasis L i⟫ = ∑ i, y i * ξ i := by
  simp only [Module.Basis.equivFun_symm_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, inner_realBasis_dualBasis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The linear isomorphism `ℝⁿ ≃ E` sending the standard basis to `realBasis L`; it maps `ℤⁿ`
onto `L`. -/
noncomputable def coordEquiv : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
  (EuclideanSpace.equiv (Fin (finrank ℝ E)) ℝ).trans (realBasis L).equivFunL.symm

theorem coordEquiv_apply (x : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    coordEquiv L x = (realBasis L).equivFun.symm x.ofLp := (rfl)

theorem coordEquiv_intPoint (k : Fin (finrank ℝ E) → ℤ) :
    coordEquiv L (WithLp.toLp 2 fun i => (k i : ℝ)) = latticeEquiv L k := by
  rw [coordEquiv_apply, coe_latticeEquiv, Module.Basis.equivFun_symm_apply]

theorem sum_dualBasis_intPoint (k : Fin (finrank ℝ E) → ℤ) :
    ∑ i, (WithLp.toLp 2 fun i => (k i : ℝ) : EuclideanSpace ℝ _).ofLp i • dualBasis L i =
      dualEquiv L k := by
  rw [coe_dualEquiv]

theorem decay_comp_coordEquiv (f : E → ℂ) {C p : ℝ} (hp : p ≤ 0)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ p) :
    ∃ C' : ℝ, ∀ x, ‖f (coordEquiv L x)‖ ≤ C' * (1 + ‖x‖) ^ p := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hf 0)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨K, hK, hKx⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ x, ‖x‖ ≤ K * ‖coordEquiv L x‖ := by
    refine ⟨max 1 ‖((coordEquiv L).symm : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))‖,
      le_max_left _ _, fun x => ?_⟩
    calc ‖x‖ = ‖((coordEquiv L).symm : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
          (coordEquiv L x)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨C * K ^ (-p), fun x => (hf _).trans ?_⟩
  have h1 : 1 + ‖x‖ ≤ K * (1 + ‖coordEquiv L x‖) := by
    have := hKx x
    nlinarith
  have h2 : (1 + ‖coordEquiv L x‖) ^ p ≤ (K⁻¹ * (1 + ‖x‖)) ^ p := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)] at h2
  calc C * (1 + ‖coordEquiv L x‖) ^ p ≤ C * (K ^ (-p) * (1 + ‖x‖) ^ p) := by gcongr
    _ = C * K ^ (-p) * (1 + ‖x‖) ^ p := by ring

variable [MeasurableSpace E] [BorelSpace E]

theorem map_equivFun_volume :
    Measure.map (realBasis L).equivFunL volume =
      ENNReal.ofReal (ZLattice.covolume L) • volume := by
  set e := (realBasis L).equivFunL
  ext t ht
  have hm : MeasurableSet (e.symm '' t) :=
    e.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr ht
  have h := ZLattice.volume_image_eq_volume_div_covolume' L (basis L) hm.nullMeasurableSet
  have himg : ((basis L).ofZLatticeBasis ℝ L).equivFun '' (e.symm '' t) = t := by
    change e '' (e.symm '' t) = t
    rw [Set.image_image]
    simp
  rw [himg] at h
  have hpre : e ⁻¹' t = e.symm '' t := (e.toEquiv.image_symm_eq_preimage t).symm
  rw [Measure.map_apply e.continuous.measurable ht, Measure.smul_apply, smul_eq_mul, hpre]
  have hc : ENNReal.ofReal (ZLattice.covolume L) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (ZLattice.covolume_pos L volume)).ne'
  rw [h, ENNReal.mul_div_cancel hc ENNReal.ofReal_ne_top]

theorem integral_eq_covolume_mul (h : E → ℂ) :
    ∫ y, h y = ZLattice.covolume L * ∫ x, h ((realBasis L).equivFunL.symm x) := by
  set φ := (realBasis L).equivFunL.toHomeomorph.toMeasurableEquiv
  have h1 : ∫ x, h ((realBasis L).equivFunL.symm x) ∂(Measure.map φ volume) = ∫ y, h y := by
    rw [integral_map_equiv]
    congr 1
    ext y
    simp [φ]
  rw [← h1]
  have : (Measure.map φ volume : Measure (Fin (finrank ℝ E) → ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) • volume := map_equivFun_volume L
  rw [this, integral_smul_measure, ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le,
    Complex.real_smul]

theorem fourier_comp_coordEquiv (f : E → ℂ) (ξ : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    𝓕 (fun x => f (coordEquiv L x)) ξ =
      (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 f (∑ i, ξ.ofLp i • dualBasis L i) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (finrank ℝ E) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp _
  rw [Real.fourier_eq, Real.fourier_eq, integral_eq_covolume_mul L, ← hmp.integral_comp',
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast ZLattice.covolume_ne_zero L volume), one_mul]
  congr 1
  ext y
  simp only [MeasurableEquiv.toLp_apply, coordEquiv_apply]
  congr 3
  rw [show ((realBasis L).equivFunL.symm y) = (realBasis L).equivFun.symm y from rfl,
    inner_equivFun_symm_sum_dualBasis, PiLp.inner_apply]
  simp [mul_comm]

end ZLatticePoisson

open ZLatticePoisson

/-- **Poisson summation over a lattice.** For a full lattice `L` in `E` and a continuous
`f : E → ℂ` with `|f(x)| ≤ C (1 + ‖x‖)^(-n-ε)`, `n = dim E`, whose Fourier transform is
absolutely summable over the dual lattice `L*`, we have
`∑_{x ∈ L} f(x) = vol(L)⁻¹ ∑_{y ∈ L*} f̂(y)`. This follows from
`tsum_add_intPoint_eq_tsum_fourier` by the linear change of variables `ℝⁿ ≃ E` mapping `ℤⁿ`
onto `L`. -/
theorem tsum_eq_covolume_inv_mul_tsum_fourier [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : E → ℂ) (hf : Continuous f)
    (hdecay : ∃ C ε : ℝ, 0 < ε ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ E : ℝ) - ε))
    (hsum : Summable fun y : dualLattice L => ‖𝓕 f y‖) :
    ∑' x : L, f x = (ZLattice.covolume L : ℂ)⁻¹ * ∑' y : dualLattice L, 𝓕 f y := by
  obtain ⟨C, ε, hε, hC⟩ := hdecay
  obtain ⟨C', hC'⟩ := decay_comp_coordEquiv L f (by linarith : -(finrank ℝ E : ℝ) - ε ≤ 0) hC
  have hsum' : Summable fun k : Fin (finrank ℝ E) → ℤ =>
      ‖𝓕 (fun x => f (coordEquiv L x)) (WithLp.toLp 2 fun i => (k i : ℝ))‖ := by
    simp_rw [fourier_comp_coordEquiv, sum_dualBasis_intPoint, norm_mul]
    exact ((dualEquiv L).summable_iff.mpr hsum).mul_left _
  have h := tsum_add_intPoint_eq_tsum_fourier (finrank ℝ E) (fun x => f (coordEquiv L x))
    (hf.comp (coordEquiv L).continuous)
    ⟨C', ε, hε, hC'⟩ hsum' 0
  simp only [zero_add, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, coordEquiv_intPoint,
    fourier_comp_coordEquiv, sum_dualBasis_intPoint, tsum_mul_left] at h
  rw [← (latticeEquiv L).tsum_eq, h, (dualEquiv L).tsum_eq (fun y => 𝓕 f (y : E))]

/-! ### Summability over lattices and the Gaussian -/

theorem exists_exp_neg_mul_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ C, ∀ t, 0 ≤ t → Real.exp (-(c * t)) ≤ C * (1 + t) ^ (-(m : ℝ)) := by
  refine ⟨Real.exp c * m.factorial / c ^ m, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * (1 + t)) (by positivity) m
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have he : Real.exp (-(c * t)) = Real.exp c * (Real.exp (c * (1 + t)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hpos : 0 < (c * (1 + t)) ^ m / m.factorial := by positivity
  rw [he]
  calc Real.exp c * (Real.exp (c * (1 + t)))⁻¹
      ≤ Real.exp c * ((c * (1 + t)) ^ m / m.factorial)⁻¹ := by gcongr
    _ = Real.exp c * m.factorial / c ^ m * ((1 + t) ^ m)⁻¹ := by
      rw [mul_pow]; field_simp

theorem exists_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ C, ∀ t, 0 ≤ t → Real.exp (-(c * t ^ 2)) ≤ C * (1 + t) ^ (-(m : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_exp_neg_mul_le (by positivity : 0 < 2 * c) m
  refine ⟨Real.exp c * C, fun t ht => ?_⟩
  calc Real.exp (-(c * t ^ 2)) ≤ Real.exp c * Real.exp (-(2 * c * t)) := by
        rw [← Real.exp_add]; gcongr; nlinarith [sq_nonneg (t - 1)]
    _ ≤ Real.exp c * (C * (1 + t) ^ (-(m : ℝ))) := by gcongr; exact hC t ht
    _ = Real.exp c * C * (1 + t) ^ (-(m : ℝ)) := by ring

theorem summable_one_add_norm_rpow_neg (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {p : ℝ} (hp : (finrank ℝ E : ℝ) < p) :
    Summable fun x : L => (1 + ‖(x : E)‖) ^ (-p) := by
  classical
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have h := ZLattice.summable_norm_rpow L (-p) (by rw [ZLattice.rank ℝ L]; linarith)
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    (h.add (hasSum_ite_eq (0 : L) (1 : ℝ)).summable)
  by_cases hx : x = 0
  · subst hx
    simp only [ZeroMemClass.coe_zero, norm_zero, add_zero, Real.one_rpow, ite_true,
      Real.zero_rpow (neg_ne_zero.2 hp0.ne'), zero_add, le_refl]
  · simp only [hx, ite_false, add_zero]
    have : 0 < ‖(x : E)‖ := norm_pos_iff.2 (by simpa using hx)
    change (1 + ‖(x : E)‖) ^ (-p) ≤ ‖(x : E)‖ ^ (-p)
    exact Real.rpow_le_rpow_of_nonpos this (by linarith) (by linarith)

/-- A function bounded by `C (1 + ‖x‖)^(-p)` with `p > dim E` is absolutely summable over
every full lattice. -/
theorem summable_norm_of_le_rpow (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {C p : ℝ} (hp : (finrank ℝ E : ℝ) < p)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-p)) :
    Summable fun x : L => ‖f x‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hf x)
    ((summable_one_add_norm_rpow_neg L hp).mul_left C)

/-- The Gaussian `e^{-c‖x‖²}`, `c > 0`, is summable over every full lattice. -/
theorem summable_exp_neg_mul_norm_sq (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {c : ℝ} (hc : 0 < c) :
    Summable fun x : L => Real.exp (-c * ‖(x : E)‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_exp_neg_mul_sq_le hc (finrank ℝ E + 1)
  have h := summable_norm_of_le_rpow L (f := fun x : E => Real.exp (-c * ‖x‖ ^ 2)) (C := C)
    (p := ((finrank ℝ E + 1 : ℕ) : ℝ)) (by push_cast; linarith) fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul]
      exact hC _ (norm_nonneg _)
  simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem norm_cexp_neg_pi_norm_sq (v : E) :
    ‖Complex.exp (-Real.pi * (‖v‖ : ℂ) ^ 2)‖ = Real.exp (-Real.pi * ‖v‖ ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  norm_cast

/-- The Gaussian `e^{-π‖x‖²}` is its own Fourier transform. -/
theorem fourier_cexp_neg_pi_norm_sq [MeasurableSpace E] [BorelSpace E] (w : E) :
    𝓕 (fun v : E => Complex.exp (-Real.pi * (‖v‖ : ℂ) ^ 2)) w =
      Complex.exp (-Real.pi * (‖w‖ : ℂ) ^ 2) := by
  have hπ : (0 : ℝ) < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  rw [fourier_gaussian_innerProductSpace hπ w,
    div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero), Complex.one_cpow, one_mul]
  congr 1
  field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]

/-- **Theta inversion** for the Gaussian over a full lattice and its dual:
`∑_{x ∈ L} e^{-π‖x‖²} = vol(L)⁻¹ ∑_{y ∈ L*} e^{-π‖y‖²}`, the identity used in the proof of
[KKOY, Lemma 7.1(a)]. -/
theorem tsum_exp_neg_pi_norm_sq_eq [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∑' x : L, Real.exp (-Real.pi * ‖(x : E)‖ ^ 2) =
      (ZLattice.covolume L)⁻¹ * ∑' y : dualLattice L, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_exp_neg_mul_sq_le Real.pi_pos (finrank ℝ E + 1)
  have h := tsum_eq_covolume_inv_mul_tsum_fourier L
    (fun v : E => Complex.exp (-Real.pi * (‖v‖ : ℂ) ^ 2)) (by fun_prop)
    ⟨C, 1, one_pos, fun x => by
      rw [norm_cexp_neg_pi_norm_sq, show -(finrank ℝ E : ℝ) - 1 = -((finrank ℝ E + 1 : ℕ) : ℝ)
        by push_cast; ring, neg_mul]
      exact hC _ (norm_nonneg _)⟩
    ((summable_exp_neg_mul_norm_sq (dualLattice L) Real.pi_pos).congr fun y => by
      rw [fourier_cexp_neg_pi_norm_sq, norm_cexp_neg_pi_norm_sq])
  simp only [fourier_cexp_neg_pi_norm_sq] at h
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_tsum]
  exact h

/-! ### Summability by comparison with an integral -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A discrete `ℤ`-submodule has a positive minimal norm. -/
theorem exists_le_norm_of_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ δ > 0, ∀ x : L, x ≠ 0 → δ ≤ ‖(x : E)‖ := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 rfl
  refine ⟨ε, hε, fun x hx => ?_⟩
  by_contra hlt
  exact hx (h (by rw [Metric.mem_ball, dist_zero_right]; exact not_le.1 hlt))

/-- **Integral comparison.** Let `φ ≥ 0` be integrable on `E` with `φ x ≤ C φ y` whenever
`‖x - y‖ < r`. Then `φ` is summable over every discrete subgroup `L`: comparing each term with
the integral of `φ` over a small ball around the lattice point, these balls being disjoint.
This is the argument of [KKOY, proof of Lemma 9.3] for the decay bound `∏ (1 + |ξ_i|)^{-2}`. -/
theorem summable_of_integrable_of_le_mul [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] {φ : E → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ : Integrable φ) {r C : ℝ}
    (hr : 0 < r) (hC : ∀ x y, ‖x - y‖ < r → φ x ≤ C * φ y) :
    Summable fun x : L => φ x := by
  obtain ⟨δ, hδ, hL⟩ := exists_le_norm_of_discrete L
  obtain ⟨ρ, hρ, hρr, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ρ + ρ ≤ δ :=
    ⟨min r (δ / 2), lt_min hr (by positivity), min_le_left _ _, by
      linarith [min_le_right r (δ / 2)]⟩
  set V := volume.real (Metric.ball (0 : E) ρ)
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hρ).ne'
    measure_ball_lt_top.ne
  set C' := max C 0
  have hdisj : Pairwise (Function.onFun Disjoint fun x : L => Metric.ball (x : E) ρ) := by
    intro x y hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
    have hlt : ‖((x - y : L) : E)‖ < δ := by
      calc ‖((x - y : L) : E)‖ = ‖((x : E) - z) + (z - y)‖ := by
            rw [Submodule.coe_sub]; congr 1; abel
        _ ≤ ‖(x : E) - z‖ + ‖z - y‖ := norm_add_le _ _
        _ < ρ + ρ := by rw [norm_sub_rev]; exact add_lt_add hzx hzy
        _ ≤ δ := hρδ
    exact absurd (hL (x - y) (sub_ne_zero.2 hxy)) (not_le.2 hlt)
  have hterm : ∀ x : L, φ x * V ≤ ∫ y in Metric.ball (x : E) ρ, C' * φ y := by
    intro x
    have hc : φ x * V = ∫ y in Metric.ball (x : E) ρ, φ x := by
      simp only [V, setIntegral_const, smul_eq_mul, measureReal_def, Measure.addHaar_ball_center,
        mul_comm]
    rw [hc]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hφ.const_mul C').integrableOn measurableSet_ball fun y hy => ?_
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    exact (hC _ _ (lt_of_lt_of_le hy hρr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hφ0 y))
  refine summable_of_sum_le (fun x => hφ0 x) (c := C' * (∫ y, φ y) / V) fun S => ?_
  rw [le_div_iff₀ hV]
  calc (∑ x ∈ S, φ x) * V = ∑ x ∈ S, φ x * V := Finset.sum_mul _ _ _
    _ ≤ ∑ x ∈ S, ∫ y in Metric.ball (x : E) ρ, C' * φ y := Finset.sum_le_sum fun x _ => hterm x
    _ = ∫ y in ⋃ x ∈ S, Metric.ball (x : E) ρ, C' * φ y :=
        (integral_biUnion_finset S (fun _ _ => measurableSet_ball)
          (fun x _ y _ hxy => hdisj hxy) fun _ _ => (hφ.const_mul C').integrableOn).symm
    _ ≤ ∫ y, C' * φ y := setIntegral_le_integral (hφ.const_mul C')
        (Filter.Eventually.of_forall fun y => mul_nonneg (le_max_right _ _) (hφ0 y))
    _ = C' * ∫ y, φ y := integral_const_mul _ _

/-! ### Fourier transforms of products -/

/-- Rescaling: `(t ↦ φ(c t))^(ξ) = c⁻¹ φ̂(ξ/c)` for `c > 0`. -/
theorem fourier_comp_mul_left (φ : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun t => φ (c * t)) ξ = ((c⁻¹ : ℝ) : ℂ) * 𝓕 φ (ξ / c) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => Real.fourierChar (-(u * (ξ / c))) • φ u) c
  rw [abs_of_pos (inv_pos.2 hc), Complex.real_smul] at h
  rw [← h]
  congr 1
  ext t
  congr 3
  field_simp

/-- The Fourier transform of a product `∏ φ_i(x_i)` on `EuclideanSpace ℝ ι` is the product of
the one-dimensional Fourier transforms. -/
theorem fourier_prod {ι : Type*} [Fintype ι] (φ : ι → ℝ → ℂ) (ξ : EuclideanSpace ℝ ι) :
    𝓕 (fun x : EuclideanSpace ℝ ι => ∏ i, φ i (x.ofLp i)) ξ = ∏ i, 𝓕 (φ i) (ξ.ofLp i) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp _
  rw [Real.fourier_eq, ← hmp.integral_comp',
    Finset.prod_congr rfl fun i _ => Real.fourier_real_eq (φ i) (ξ.ofLp i)]
  rw [← integral_fintype_prod_eq_prod (f := fun i v => Real.fourierChar (-(v * ξ.ofLp i)) • φ i v),
    ← volume_pi]
  congr 1
  ext y
  simp only [MeasurableEquiv.toLp_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    Finset.prod_mul_distrib, ← Complex.exp_sum, PiLp.inner_apply]
  congr 2
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

end Formalization
