/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
import KitaokaConjecture.Analytic.PseudobasisCovolume
public import KitaokaConjecture.Analytic.SubquotientCovolume
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.Torus

/-!
# Basic properties of metrized lattices

[KKOY, §7]: the existence of the minimum, the rank-one formulas (7.1) and (7.2), the volume part
of [KKOY, Lemma 7.1(b)], and the invariance and convergence of theta series. The duality
statements leading to (7.3) are in `KitaokaConjecture/Analytic/DualCovolume.lean`.
-/

public section

noncomputable section

open NumberField MeasureTheory

namespace Formalization

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
theorem prodNorm_pos {x : W} (hx : x ≠ 0) : 0 < Λ.prodNorm x := by
  have := Λ.finiteDimensional
  exact Finset.prod_pos fun w _ => norm_pos_iff.2 fun h =>
    hx (Λ.toSpace_injective w (h.trans (map_zero _).symm))

omit [FiniteDimensional K W] in
theorem norm_toAmbient_sq (x : W) : ‖Λ.toAmbient x‖ ^ 2 = ∑ w, ‖Λ.toSpace w x‖ ^ 2 := by
  change ‖(WithLp.toLp 2 fun w => Λ.toSpace w x : PiLp 2 Λ.space)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]

omit [FiniteDimensional K W] in
/-- Only finitely many vectors of `Λ` have all `‖x_w‖ ≤ M`. -/
theorem finite_setOf_norm_le (M : ℝ) :
    {x : W | x ∈ Λ.lattice ∧ ∀ w, ‖Λ.toSpace w x‖ ≤ M}.Finite := by
  have := Λ.finiteDimensional
  set R := (Fintype.card (InfinitePlace K) : ℝ) * |M|
  have hfin : (Metric.closedBall (0 : Λ.Ambient) R ∩ (Λ.image : Set Λ.Ambient)).Finite :=
    have : DiscreteTopology Λ.image.toAddSubgroup := (inferInstance : DiscreteTopology Λ.image)
    Metric.finite_isBounded_inter_isClosed
      (isDiscrete_iff_discreteTopology.2 (inferInstance : DiscreteTopology Λ.image))
      Metric.isBounded_closedBall (Λ.image.toAddSubgroup.isClosed_of_discreteTopology)
  refine (hfin.preimage Λ.toAmbient_injective.injOn).subset ?_
  rintro x ⟨hx, hM⟩
  refine ⟨?_, Λ.toAmbient_mem_image hx⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcard : (1 : ℝ) ≤ Fintype.card (InfinitePlace K) := by
    exact_mod_cast Fintype.card_pos
  have h1 : ‖Λ.toAmbient x‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_toAmbient_sq]
    calc ∑ w, ‖Λ.toSpace w x‖ ^ 2 ≤ ∑ _w : InfinitePlace K, |M| ^ 2 :=
          Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _)
            ((hM w).trans (le_abs_self M)) 2
      _ = Fintype.card (InfinitePlace K) * |M| ^ 2 := by simp
      _ ≤ R ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

omit [FiniteDimensional K W] in
/-- Every `x ∈ Λ ∖ 0` has a unit multiple `εx` with `‖(εx)_w‖ ≤ C p(x)^{1/d}` for all `w`,
where `C` depends only on `K` (compactness of `𝕋`) [KKOY, §7]. -/
theorem exists_unit_smul_norm_le :
    ∃ C : ℝ, ∀ x ∈ Λ.lattice, x ≠ 0 → ∃ ε : (𝓞 K)ˣ, ∀ w,
      ‖Λ.toSpace w (((ε : 𝓞 K) : K) • x)‖ ≤ C * Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨c, hc, hcu⟩ := exists_unitScale_mem_Icc K
  refine ⟨c⁻¹, fun x hx hx0 => ?_⟩
  set t := Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have hP := Λ.prodNorm_pos hx0
  have ht : 0 < t := Real.rpow_pos_of_pos hP _
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have htd : t ^ Fintype.card (InfinitePlace K) = Λ.prodNorm x := by
    rw [card_infinitePlace_aux, ← Real.rpow_natCast, ← Real.rpow_mul hP.le, inv_mul_cancel₀ hd,
      Real.rpow_one]
  set u : InfinitePlace K → ℝ := fun w => ‖Λ.toSpace w x‖ / t
  have hu : IsTorusPoint K u := by
    refine ⟨fun w => div_pos (norm_pos_iff.2 fun h => hx0 ?_) ht, ?_⟩
    · have := Λ.finiteDimensional
      exact Λ.toSpace_injective w (h.trans (map_zero _).symm)
    · simp only [u, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, htd]
      exact div_self hP.ne'
  obtain ⟨ε, hε⟩ := hcu u hu
  refine ⟨ε, fun w => ?_⟩
  have h := (hε w).2
  rw [unitScale_apply] at h
  rw [Λ.toSpace_smul, norm_smul, Real.norm_eq_abs, abs_realEmbedding]
  calc w ((ε : 𝓞 K) : K) * ‖Λ.toSpace w x‖ = t * (u w * w ((ε : 𝓞 K) : K)) := by
        simp only [u]; field_simp
    _ ≤ t * c⁻¹ := mul_le_mul_of_nonneg_left h ht.le
    _ = c⁻¹ * t := mul_comm _ _

omit [FiniteDimensional K W] in
theorem prodNorm_unit_smul (ε : (𝓞 K)ˣ) (x : W) :
    Λ.prodNorm (((ε : 𝓞 K) : K) • x) = Λ.prodNorm x := by
  rw [prodNorm_smul', prod_abs_realEmbedding_unit, one_mul]

omit [FiniteDimensional K W] in
/-- [KKOY, §7, minimum paragraph]: only finitely many distinct values of `p(x)` for
`x ∈ Λ ∖ {0}` lie below any given bound. -/
theorem finite_prodNorm_values_le (X : ℝ) :
    {t : ℝ | ∃ x ∈ Λ.lattice, x ≠ 0 ∧ Λ.prodNorm x = t ∧ t ≤ X}.Finite := by
  obtain ⟨C, hC⟩ := Λ.exists_unit_smul_norm_le
  let e : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  let M := max C 0 * X ^ e
  refine ((Λ.finite_setOf_norm_le M).image Λ.prodNorm).subset ?_
  rintro _ ⟨x, hx, hx0, rfl, hX⟩
  obtain ⟨ε, hε⟩ := hC x hx hx0
  have hp := (Λ.prodNorm_pos hx0).le
  refine ⟨((ε : 𝓞 K) : K) • x, ⟨Λ.unit_smul_mem hx ε, fun w => (hε w).trans ?_⟩,
    Λ.prodNorm_unit_smul ε x⟩
  calc C * Λ.prodNorm x ^ e ≤ max C 0 * Λ.prodNorm x ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp _)
    _ ≤ M := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp hX (inv_nonneg.2 (Nat.cast_nonneg _))) (le_max_right _ _)

omit [NumberField K] in
/-- Rank zero has no nonzero lattice vectors, so the minimum has no vector witness there. -/
theorem isEmpty_nonzeroVectors_of_finrank_eq_zero (h : Module.finrank K W = 0) :
    IsEmpty Λ.NonzeroVectors :=
  ⟨fun x => x.2 (Subtype.ext ((finrank_zero_iff_forall_zero.1 h) (x.1 : W)))⟩

/-- The minimum `m(Λ)` exists [KKOY, §7]. -/
theorem exists_prodNorm_rpow_eq_minimum (h : Module.finrank K W ≠ 0) :
    ∃ x ∈ Λ.lattice, x ≠ 0 ∧ Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Λ.minimum := by
  set f : W → ℝ := fun x => Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  obtain ⟨C, hC⟩ := Λ.exists_unit_smul_norm_le
  let i₀ : Fin (Module.finrank K W) := ⟨0, Nat.pos_of_ne_zero h⟩
  set x₀ := Λ.latticeBasis i₀
  have hx₀ : x₀ ∈ Λ.lattice := Λ.latticeBasis_mem i₀
  have hx₀0 : x₀ ≠ 0 := Λ.latticeBasis.ne_zero i₀
  set T := {x : W | x ∈ Λ.lattice ∧ ∀ w, ‖Λ.toSpace w x‖ ≤ C * f x₀} \ {0}
  have hT : T.Finite := (Λ.finite_setOf_norm_le _).sdiff
  -- every `x ∈ Λ ∖ 0` with `f x ≤ f x₀` has a unit multiple in `T` with the same value
  have key : ∀ x ∈ Λ.lattice, x ≠ 0 → f x ≤ f x₀ → ∃ y ∈ T, f y = f x := by
    intro x hx hx0 hfx
    obtain ⟨ε, hε⟩ := hC x hx hx0
    refine ⟨((ε : 𝓞 K) : K) • x, ⟨⟨Λ.unit_smul_mem hx ε, fun w => (hε w).trans ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨w₁⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have hC0 : 0 ≤ C := by
        have := (norm_nonneg _).trans (hε w₁)
        exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (Λ.prodNorm_pos hx0) _)
      exact mul_le_mul_of_nonneg_left hfx hC0
    · exact smul_ne_zero (coe_unit_ne_zero ε) hx0
    · simp only [f, prodNorm_unit_smul]
  obtain ⟨y₀, hy₀T, hy₀⟩ := key x₀ hx₀ hx₀0 le_rfl
  obtain ⟨y₁, hy₁T, hmin⟩ := Set.exists_min_image T f hT ⟨y₀, hy₀T⟩
  have hleast : IsLeast (f '' ((Λ.lattice : Set W) \ {0})) (f y₁) := by
    refine ⟨⟨y₁, ⟨hy₁T.1.1, hy₁T.2⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    by_cases hzx : f z ≤ f x₀
    · obtain ⟨y, hyT, hy⟩ := key z hz hz0 hzx
      exact hy ▸ hmin y hyT
    · exact (hmin y₀ hy₀T).trans (hy₀.symm ▸ (not_le.1 hzx).le)
  exact ⟨y₁, hy₁T.1.1, hy₁T.2, hleast.csInf_eq.symm⟩

omit [FiniteDimensional K W] in
theorem minimum_le {x : W} (hx : x ∈ Λ.lattice) (hx0 : x ≠ 0) :
    Λ.minimum ≤ Λ.prodNorm x ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, ⟨hx, hx0⟩, rfl⟩
  rintro _ ⟨y, -, rfl⟩
  exact Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) _

omit [FiniteDimensional K W] in
/-- Every metrized lattice of rank one has the form `𝔞 x` [KKOY, §7]. -/
theorem exists_fractionalIdeal_of_finrank_eq_one (h : Module.finrank K W = 1) {x : W}
    (hx : x ≠ 0) : ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K, I ≠ 0 ∧
      ∀ y, y ∈ Λ.lattice ↔ ∃ a ∈ I, y = a • x := by
  have hspan : ∀ y : W, ∃ a : K, a • x = y := (finrank_eq_one_iff_of_nonzero' x hx).1 h
  let φ : K →ₗ[𝓞 K] W := ((LinearMap.toSpanSingleton K W x).restrictScalars (𝓞 K))
  have hφ : Function.Injective φ := fun a b hab => smul_left_injective K hx hab
  let J : Submodule (𝓞 K) K := Λ.lattice.comap φ
  have hJ : J.FG := Submodule.fg_of_fg_map_injective φ hφ
    (Λ.fg.of_le (Submodule.map_comap_le _ _))
  let I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := ⟨J, FractionalIdeal.isFractional_of_fg hJ⟩
  have hmem : ∀ a : K, a ∈ I ↔ a • x ∈ Λ.lattice := fun a => Iff.rfl
  refine ⟨I, ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · intro hI0
    have hbot : ∀ y ∈ Λ.lattice, y = 0 := by
      intro y hy
      obtain ⟨a, rfl⟩ := hspan y
      have ha : a ∈ I := (hmem a).2 hy
      rw [hI0, FractionalIdeal.mem_zero_iff] at ha
      rw [ha, zero_smul]
    have : (⊤ : Submodule K W) = ⊥ := by
      rw [← Λ.span_lattice, Submodule.span_eq_bot]
      exact hbot
    exact hx (by simpa using (Submodule.eq_bot_iff _).1 this x Submodule.mem_top)
  · obtain ⟨a, rfl⟩ := hspan y
    exact ⟨a, (hmem a).2 hy, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (hmem a).1 ha

omit [FiniteDimensional K W] in
/-- (7.1): `vol(𝔞 x) = N(𝔞) D^{d/2} p(x)` [KKOY, §7]. -/
theorem covolume_eq_of_eq_smul {x : W} (hx : x ≠ 0)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (hI : ∀ y, y ∈ Λ.lattice ↔ ∃ a ∈ I, y = a • x) :
    Λ.covolume = (FractionalIdeal.absNorm I : ℝ) *
      rootDiscriminant K ^ ((Module.finrank ℚ K : ℝ) / 2) * Λ.prodNorm x := by
  have hli : LinearIndependent K fun _ : Fin 1 => x :=
    (linearIndependent_unique_iff (v := fun _ : Fin 1 => x)).2 hx
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun _ : Fin 1 => x) := by
    rw [← Λ.span_lattice, Submodule.span_le]
    intro y hy
    obtain ⟨a, -, rfl⟩ := (hI y).1 hy
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let b := Module.Basis.mk hli hsp
  have hb : ∀ j, b j = x := fun j => by simp [b]
  have hI0 : I ≠ 0 := by
    intro hI0
    have hbot : ∀ y ∈ Λ.lattice, y = 0 := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := (hI y).1 hy
      rw [hI0, FractionalIdeal.mem_zero_iff] at ha
      rw [ha, zero_smul]
    have : (⊤ : Submodule K W) = ⊥ := by
      rw [← Λ.span_lattice, Submodule.span_eq_bot]
      exact hbot
    exact hx (by simpa using (Submodule.eq_bot_iff _).1 this x Submodule.mem_top)
  have h := Λ.covolume_eq_of_pseudobasis b (fun _ => I) (fun _ => hI0) (fun v => by
    rw [hI v]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun _ => a, fun _ => ha, by simp [hb]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c 0, hc 0, by simp [hb]⟩)
  rw [h, Fin.prod_univ_one, Nat.cast_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.det_unique, gramAt_apply, hb, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

omit [IsTotallyReal K] in
theorem rootDiscriminant_pos' : 0 < rootDiscriminant K :=
  Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))) _

omit [FiniteDimensional K W] in
/-- (7.1): `ν(𝔞 x) = (N(𝔞) p(x))^{1/d}` [KKOY, §7]. -/
theorem normalizedCovolume_eq_of_eq_smul (h : Module.finrank K W = 1) {x : W} (hx : x ≠ 0)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (hI : ∀ y, y ∈ Λ.lattice ↔ ∃ a ∈ I, y = a • x) :
    Λ.normalizedCovolume = ((FractionalIdeal.absNorm I : ℝ) *
      Λ.prodNorm x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  have hD := rootDiscriminant_pos' (K := K)
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hN : (0 : ℝ) ≤ FractionalIdeal.absNorm I :=
    Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg I)
  have hp : 0 ≤ Λ.prodNorm x := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [normalizedCovolume, Λ.covolume_eq_of_eq_smul hx I hI, h, Nat.cast_one,
    mul_right_comm, Real.mul_rpow (mul_nonneg hN hp) (Real.rpow_nonneg hD.le _),
    ← Real.rpow_mul hD.le, mul_assoc, ← Real.rpow_add hD]
  have : (Module.finrank ℚ K : ℝ) / 2 * (Module.finrank ℚ K : ℝ)⁻¹ + -1 / 2 = 0 := by
    field_simp
    ring
  rw [this, Real.rpow_zero, mul_one]

omit [IsTotallyReal K] in
open scoped Pointwise in
/-- `N(𝔞) ≤ 1` for a nonzero fractional ideal containing `1`. -/
theorem absNorm_le_one_of_one_mem {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} (hI : I ≠ 0)
    (h1 : (1 : K) ∈ I) : (FractionalIdeal.absNorm I : ℝ) ≤ 1 := by
  have hle : 1 ≤ I := FractionalIdeal.one_le.2 h1
  have hinv : I⁻¹ ≤ 1 := by
    calc I⁻¹ = I⁻¹ * 1 := (mul_one _).symm
      _ ≤ I⁻¹ * I := by gcongr
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hinv
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot] at hJ
    exact hI (inv_eq_zero.1 hJ.symm)
  have hnormJ : FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      Ideal.absNorm J := by
    have h1J : (1 : nonZeroDivisors (𝓞 K)) •
        ((J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) =
          Submodule.map (Algebra.linearMap (𝓞 K) K) J := by
      rw [one_smul]
      rfl
    rw [FractionalIdeal.absNorm_eq' 1 J h1J, OneMemClass.coe_one, map_one, abs_one, Int.cast_one,
      div_one]
  have hmul := congrArg FractionalIdeal.absNorm (mul_inv_cancel₀ hI)
  rw [map_mul, FractionalIdeal.absNorm_one, ← hJ, hnormJ] at hmul
  have hJpos : (1 : ℚ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => hJ0 (Ideal.absNorm_eq_zero_iff.1 h0))
  have : FractionalIdeal.absNorm I ≤ 1 := by
    have hpos := FractionalIdeal.absNorm_nonneg I
    nlinarith
  exact_mod_cast this

/-- (7.2): `m(Λ) ≥ ν(Λ)` if `Λ` has rank one [KKOY, §7]. -/
theorem normalizedCovolume_le_minimum (h : Module.finrank K W = 1) :
    Λ.normalizedCovolume ≤ Λ.minimum := by
  obtain ⟨x, hx, hx0, hmin⟩ := Λ.exists_prodNorm_rpow_eq_minimum (by omega)
  obtain ⟨I, hI0, hI⟩ := Λ.exists_fractionalIdeal_of_finrank_eq_one h hx0
  have h1 : (1 : K) ∈ I := by
    obtain ⟨a, ha, hax⟩ := (hI x).1 hx
    have : a = 1 := by
      have := smul_left_injective K hx0 (hax.symm.trans (one_smul K x).symm)
      exact this
    exact this ▸ ha
  rw [Λ.normalizedCovolume_eq_of_eq_smul h hx0 I hI, ← hmin]
  have hp : 0 ≤ Λ.prodNorm x := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine Real.rpow_le_rpow (mul_nonneg (Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg I)) hp)
    ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  calc (FractionalIdeal.absNorm I : ℝ) * Λ.prodNorm x ≤ 1 * Λ.prodNorm x :=
        mul_le_mul_of_nonneg_right (absNorm_le_one_of_one_mem hI0 h1) hp
    _ = Λ.prodNorm x := one_mul _

omit [FiniteDimensional K W] in
/-- `x ↦ x_∞` identifies `Λ` with its image in `W_∞`. -/
theorem bijective_toAmbient_lattice :
    Function.Bijective fun x : Λ.lattice =>
      (⟨Λ.toAmbient x, Λ.toAmbient_mem_image x.2⟩ : Λ.image) := by
  have := Λ.finiteDimensional
  refine ⟨fun x y h => Subtype.ext (Λ.toAmbient_injective (congrArg Subtype.val h)), fun y => ?_⟩
  obtain ⟨x, hx, hxy⟩ := Λ.mem_image.1 y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The bijection `Λ ≃ image of Λ in W_∞`. -/
noncomputable def latticeImageEquiv : Λ.lattice ≃ Λ.image :=
  Equiv.ofBijective _ Λ.bijective_toAmbient_lattice

omit [FiniteDimensional K W] in
theorem coe_latticeImageEquiv (x : Λ.lattice) :
    (Λ.latticeImageEquiv x : Λ.Ambient) = Λ.toAmbient x := (rfl)

omit [FiniteDimensional K W] in
instance instCountableLattice : Countable Λ.lattice := by
  have : Countable Λ.image :=
    (Module.Free.chooseBasis ℤ Λ.image).equivFun.toEquiv.countable_iff.2 inferInstance
  exact Λ.latticeImageEquiv.countable_iff.2 this

/-- The unit `ε` acting on `Λ` by `x ↦ εx`. -/
noncomputable def unitEquiv (ε : (𝓞 K)ˣ) : Λ.lattice ≃ Λ.lattice where
  toFun x := ⟨((ε : 𝓞 K) : K) • (x : W), Λ.unit_smul_mem x.2 ε⟩
  invFun x := ⟨(((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) • (x : W), Λ.unit_smul_mem x.2 ε⁻¹⟩
  left_inv x := Subtype.ext (by
    simp only [smul_smul]
    rw [show (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 by
      exact_mod_cast congrArg (fun a : 𝓞 K => (a : K)) (Units.inv_mul ε), one_smul])
  right_inv x := Subtype.ext (by
    simp only [smul_smul]
    rw [show ((ε : 𝓞 K) : K) * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 by
      exact_mod_cast congrArg (fun a : 𝓞 K => (a : K)) (Units.mul_inv ε), one_smul])

omit [FiniteDimensional K W] in
/-- `Θ_Λ(q, u)` depends only on the class of `u` in `𝕋` [KKOY, §7]. -/
theorem isUnitInvariant_theta (q : ℝ) : IsUnitInvariant K (Λ.theta q) := by
  intro ε u
  simp only [theta]
  conv_rhs => rw [← (Λ.unitEquiv ε).tsum_eq]
  refine tsum_congr fun x => ?_
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [unitEquiv, Equiv.coe_fn_mk, unitScale_apply, Λ.toSpace_smul, norm_smul,
    Real.norm_eq_abs, abs_realEmbedding]
  ring

omit [FiniteDimensional K W] in
theorem measurable_theta (q : ℝ) : Measurable (Λ.theta q) := by
  have h : Λ.theta q = fun u => ∑' x : Λ.lattice,
      Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2) := by
    funext u
    rfl
  rw [h]
  exact Measurable.tsum fun x => by fun_prop

omit [FiniteDimensional K W] in
/-- `e^{-a t²} ≤ m! a^{-m} t^{-2m}` for `a, t > 0`. -/
theorem exp_neg_mul_sq_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (m : ℕ) :
    Real.exp (-(a * t ^ 2)) ≤ m.factorial / a ^ m * t ^ (-(2 * m : ℤ)) := by
  have hy : 0 < a * t ^ 2 := by positivity
  have h := Real.pow_div_factorial_le_exp (a * t ^ 2) hy.le m
  have hpos : 0 < (a * t ^ 2) ^ m / m.factorial := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (a * t ^ 2))⁻¹ ≤ ((a * t ^ 2) ^ m / m.factorial)⁻¹ := inv_anti₀ hpos h
    _ = m.factorial / a ^ m * t ^ (-(2 * m : ℤ)) := by
      rw [zpow_neg, show (2 * m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul, mul_pow, inv_div]
      field_simp

omit [FiniteDimensional K W] in
/-- The theta series converges for `q > 0` and `u_w > 0`. -/
theorem summable_theta {q : ℝ} (hq : 0 < q) {u : InfinitePlace K → ℝ} (hu : ∀ w, 0 < u w) :
    Summable fun x : Λ.lattice =>
      Real.exp (-Real.pi * q ^ 2 * ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2) := by
  have := Λ.finiteDimensional
  obtain ⟨w₁, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun w => u w ^ 2)
    Finset.univ_nonempty
  set a := Real.pi * q ^ 2 * u w₁ ^ 2
  have ha : 0 < a := by have := hu w₁; positivity
  set m := Module.finrank ℤ Λ.image + 1
  have hs := ZLattice.summable_norm_zpow Λ.image (-(2 * m : ℤ)) (by omega)
  have hg : Summable fun x : Λ.lattice =>
      (m.factorial / a ^ m) * ‖(Λ.latticeImageEquiv x : Λ.Ambient)‖ ^ (-(2 * m : ℤ)) :=
    (Λ.latticeImageEquiv.summable_iff.2 hs).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : {x : Λ.lattice | x = 0}.Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  have hx0 : (x : W) ≠ 0 := fun h => hx (Subtype.ext h)
  have hpos : 0 < ‖Λ.toAmbient x‖ := norm_pos_iff.2 fun h =>
    hx0 (Λ.toAmbient_injective (h.trans (map_zero _).symm))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), coe_latticeImageEquiv]
  refine (Real.exp_le_exp.2 ?_).trans (exp_neg_mul_sq_le ha hpos m)
  rw [norm_toAmbient_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 := hmin w (Finset.mem_univ _)
  have h2 : 0 ≤ ‖Λ.toSpace w (x : W)‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ Real.pi * q ^ 2 := by positivity
  simp only [a]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

omit [FiniteDimensional K W] in
theorem one_le_theta {q : ℝ} (hq : 0 < q) {u : InfinitePlace K → ℝ} (hu : ∀ w, 0 < u w) :
    1 ≤ Λ.theta q u := by
  have h := (Λ.summable_theta hq hu).le_tsum 0 fun _ _ => (Real.exp_pos _).le
  simpa [theta] using h

omit [NumberField K] [IsTotallyReal K] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] in
theorem finrank_restrict_add_finrank_quotient (W' : Submodule K W) :
    Module.finrank K W' + Module.finrank K (W ⧸ W') = Module.finrank K W := by
  rw [add_comm, Submodule.finrank_quotient_add_finrank]

omit [FiniteDimensional K W] in
theorem covolume_nonneg : 0 ≤ Λ.covolume := by
  have := Λ.finiteDimensional
  rw [covolume]
  exact (ZLattice.covolume_pos Λ.image).le

/-- [KKOY, Lemma 7.1(b)], volume part: `ν(Λ) = ν(Λ') ν(Λ'')`. -/
theorem normalizedCovolume_eq_mul (W' : Submodule K W) :
    Λ.normalizedCovolume =
      (Λ.restrict W').normalizedCovolume * (Λ.quotient W').normalizedCovolume := by
  have hr : (Module.finrank K W : ℝ) = Module.finrank K W' + Module.finrank K (W ⧸ W') := by
    exact_mod_cast (finrank_restrict_add_finrank_quotient W').symm
  have hD := rootDiscriminant_pos' (K := K)
  rw [normalizedCovolume, normalizedCovolume, normalizedCovolume, Λ.covolume_eq_mul W',
    Real.mul_rpow (Λ.restrict W').covolume_nonneg (Λ.quotient W').covolume_nonneg, hr,
    show -((Module.finrank K W' : ℝ) + Module.finrank K (W ⧸ W')) / 2 =
      -(Module.finrank K W' : ℝ) / 2 + -(Module.finrank K (W ⧸ W') : ℝ) / 2 by ring,
    Real.rpow_add hD]
  ring

end MetrizedLattice

end Formalization
