/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.Duality
public import KitaokaConjecture.Analytic.MinkowskiLattice

/-!
# The continuous comparison of Section 9

Integrate the kernels on the two sides of (9.1), then divide by the respective lattice
covolumes. These are exact integral evaluations, not estimates for the discrete sums.
-/

public section

noncomputable section

open NumberField MeasureTheory Set

namespace Formalization

universe u v

/-- The left-hand kernel of (9.1), integrated over the positive orthant [KKOY, §9, p. 19]. -/
def positiveExponentialIntegral {ι : Type*} [Fintype ι] (y : ℝ) (u : ι → ℝ) : ℝ :=
  ∫ x : ι → ℝ in univ.pi (fun _ => Ioi 0),
    ∏ i, Real.exp (-Real.pi * y ^ 2 * u i ^ 2 * x i)

theorem positiveExponentialIntegral_eq {ι : Type*} [Fintype ι] {y : ℝ} (hy : 0 < y)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hprod : ∏ i, u i = 1) :
    positiveExponentialIntegral y u = (1 / (Real.pi * y ^ 2)) ^ Fintype.card ι := by
  unfold positiveExponentialIntegral
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (-Real.pi * y ^ 2 * u i ^ 2 * x))]
  have h (i : ι) : (∫ x : ℝ in Ioi 0, Real.exp (-Real.pi * y ^ 2 * u i ^ 2 * x)) =
      1 / (Real.pi * y ^ 2 * u i ^ 2) := by
    have hi : -Real.pi * y ^ 2 * u i ^ 2 < 0 := by
      rw [neg_mul, neg_mul]
      exact neg_neg_of_pos (by have := hu i; positivity)
    rw [integral_exp_mul_Ioi hi, mul_zero, Real.exp_zero, neg_mul, neg_mul, neg_div_neg_eq]
  simp_rw [h]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, hprod, one_pow,
    mul_one, Finset.prod_const, Finset.prod_const, Finset.card_univ, ← div_pow]

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- The positive-orthant integral divided by the covolume of `𝓞 K` [KKOY, §9, p. 19]. -/
theorem positiveExponentialIntegral_div_covolume {y : ℝ} (hy : 0 < y)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    positiveExponentialIntegral y u / ZLattice.covolume (integerLattice K) =
      (1 / (Real.pi * y ^ 2 * Real.sqrt (rootDiscriminant K))) ^ Module.finrank ℚ K := by
  rw [positiveExponentialIntegral_eq hy hu.1 hu.2, card_infinitePlace K]
  have hsq : rootDiscriminant K ^ Module.finrank ℚ K =
      (Real.sqrt (rootDiscriminant K) ^ Module.finrank ℚ K) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (rootDiscriminant_pos K).le]
  rw [covolume_integerLattice, ← rootDiscriminant_pow_finrank K, hsq,
    Real.sqrt_sq (by positivity), ← div_pow, div_div]

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (Λ : MetrizedLattice K W)

/-- The right-hand kernel of (9.1), integrated over `W_∞` with its Euclidean volume
[KKOY, §9, p. 19]. -/
def gaussianBlockIntegral (y : ℝ) (u : InfinitePlace K → ℝ) : ℝ :=
  ∫ x : Λ.Ambient, Real.exp (-Real.pi * y ^ 2 * ∑ w, u w ^ 2 * ‖Λ.proj w x‖ ^ 2)

/-- The block Gaussian has mass `y^{-rd}`: the rescaling by `u` has determinant one. -/
theorem gaussianBlockIntegral_eq {y : ℝ} (hy : 0 < y)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    Λ.gaussianBlockIntegral y u = (1 / y) ^ (Module.finrank K W * Module.finrank ℚ K) := by
  let hc : ∀ w, u w ≠ 0 := fun w => (hu.1 w).ne'
  let φ := Λ.scale u hc
  have hdet : LinearMap.det (φ : Λ.Ambient →ₗ[ℝ] Λ.Ambient) = 1 := by
    rw [Λ.det_scale, Finset.prod_pow, hu.2, one_pow]
  have hne : LinearMap.det (φ : Λ.Ambient →ₗ[ℝ] Λ.Ambient) ≠ 0 := by
    rw [hdet]; exact one_ne_zero
  have hmap : Measure.map φ volume = volume := by
    simpa [hdet] using
      (Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hne)
  have hpres : MeasurePreserving φ := ⟨φ.continuous.measurable, hmap⟩
  have hnorm (x : Λ.Ambient) : ‖φ x‖ ^ 2 = ∑ w, u w ^ 2 * ‖Λ.proj w x‖ ^ 2 :=
    Λ.norm_sq_scale u hc x
  unfold gaussianBlockIntegral
  simp_rw [← hnorm, neg_mul Real.pi (y ^ 2)]
  rw [hpres.integral_comp φ.toHomeomorph.measurableEmbedding
      (fun x => Real.exp (-(Real.pi * y ^ 2) * ‖x‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (b := Real.pi * y ^ 2) (by positivity)]
  have hπ : Real.pi / (Real.pi * y ^ 2) = (1 / y) ^ 2 := by
    field_simp [Real.pi_ne_zero, hy.ne']
  rw [hπ, ← Real.rpow_natCast (1 / y) 2, ← Real.rpow_mul (by positivity), Λ.finrank_ambient]
  rw [show ((2 : ℕ) : ℝ) * (↑(Module.finrank ℚ K * Module.finrank K W) / 2) =
    ↑(Module.finrank K W * Module.finrank ℚ K) by
      push_cast
      ring, Real.rpow_natCast]

/-- In rank three, `vol(L) = (ν(L) D^{3/2})^d` [KKOY, §9, p. 19]. -/
theorem covolume_eq_pow_of_finrank_three (hr : Module.finrank K W = 3) :
    Λ.covolume = (Λ.normalizedCovolume * (rootDiscriminant K *
      Real.sqrt (rootDiscriminant K))) ^ Module.finrank ℚ K := by
  have hD := rootDiscriminant_pos K
  have hV : 0 < Λ.covolume :=
    Λ.covolume_eq_covolume_image.symm ▸ ZLattice.covolume_pos Λ.image volume
  have hd : Module.finrank ℚ K ≠ 0 := (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hD32 : rootDiscriminant K ^ ((3 : ℝ) / 2) =
      rootDiscriminant K * Real.sqrt (rootDiscriminant K) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [← hD32, Λ.normalizedCovolume_eq, hr, Nat.cast_ofNat, mul_assoc, ← Real.rpow_add hD,
    show -(3 : ℝ) / 2 + 3 / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
    Real.rpow_inv_natCast_pow hV.le hd]

/-- The rank-three Gaussian integral divided by the covolume of the lattice
[KKOY, §9, p. 19]. -/
theorem gaussianBlockIntegral_div_covolume (hr : Module.finrank K W = 3) {y : ℝ} (hy : 0 < y)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    Λ.gaussianBlockIntegral y u / Λ.covolume =
      (1 / (Λ.normalizedCovolume * y ^ 3 * (rootDiscriminant K *
        Real.sqrt (rootDiscriminant K)))) ^ Module.finrank ℚ K := by
  rw [Λ.gaussianBlockIntegral_eq hy hu, Λ.covolume_eq_pow_of_finrank_three hr,
    hr, pow_mul, ← div_pow, show (1 / y) ^ 3 = 1 / y ^ 3 by rw [div_pow, one_pow], div_div]
  congr 2
  ring

/-- The ratio of the normalized integrals in (9.1) at `y = (Dt)⁻¹`
[KKOY, §9, p. 19]. -/
theorem continuousComparison_ratio (hr : Module.finrank K W = 3) {t : ℝ} (ht : 0 < t)
    {u : InfinitePlace K → ℝ} (hu : IsTorusPoint K u) :
    let y := 1 / (rootDiscriminant K * t)
    (Λ.gaussianBlockIntegral y u / Λ.covolume) /
      (positiveExponentialIntegral y u / ZLattice.covolume (integerLattice K)) =
        (Real.pi * t / Λ.normalizedCovolume) ^ Module.finrank ℚ K := by
  dsimp only
  have hD := rootDiscriminant_pos K
  have hs := Real.sqrt_pos.2 hD
  have hy : 0 < 1 / (rootDiscriminant K * t) := by positivity
  have hν : 0 < Λ.normalizedCovolume := by
    rw [Λ.normalizedCovolume_eq, Λ.covolume_eq_covolume_image]
    exact mul_pos (Real.rpow_pos_of_pos (ZLattice.covolume_pos _ _) _)
      (Real.rpow_pos_of_pos hD _)
  rw [Λ.gaussianBlockIntegral_div_covolume hr hy hu,
    positiveExponentialIntegral_div_covolume hy hu, ← div_pow]
  congr 1
  field_simp [hD.ne', ht.ne', hs.ne', hν.ne', Real.pi_ne_zero]

end MetrizedLattice

end Formalization
