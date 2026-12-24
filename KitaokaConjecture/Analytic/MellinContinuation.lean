/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ThetaAverageAsymptotics
public import Mathlib.Analysis.Meromorphic.Basic
import KitaokaConjecture.Analytic.DualCovolume
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Continuation of the completed Mellin transform

For [KKOY, Lemma 8.1], the tail of the Mellin integral is entire and bounded in each left
half-plane. Splitting the integral at `q = 1` gives the continuation `MetrizedLattice.xi`:
its polar part is `V⁻¹/(s - r) - 1/s`, and its remaining part is entire and bounded on
vertical strips. The continuation satisfies the functional equation (8.2).
-/

public section

noncomputable section

open NumberField Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Formalization

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
section General

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  (Λ : MetrizedLattice K W)

private theorem covolume_pos : 0 < Λ.covolume := ZLattice.covolume_pos Λ.image volume

end General

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-! ### The function `A_Λ(q) - 1` and the entire function `I_Λ` -/

/-- `A_Λ(q) - 1` for `q > 1`, and `0` for `q ≤ 1`. -/
private def thetaTail (q : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ)) q

omit [FiniteDimensional K W] in
private theorem xiTail_eq_mellin (s : ℂ) :
    Λ.xiTail s = (Module.finrank ℚ K : ℂ) * mellin Λ.thetaTail ((Module.finrank ℚ K : ℂ) * s) := by
  rw [xiTail, mellin]
  congr 1
  have h : ∀ t : ℝ, (t : ℂ) ^ ((Module.finrank ℚ K : ℂ) * s - 1) • Λ.thetaTail t =
      (Ioi (1 : ℝ)).indicator (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ) *
        (q : ℂ) ^ ((Module.finrank ℚ K : ℂ) * s - 1)) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp [thetaTail, ht, mul_comm]
    · simp [thetaTail, ht]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_right zero_le_one]

private theorem locallyIntegrableOn_thetaTail : LocallyIntegrableOn Λ.thetaTail (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun k hk hkc => ?_
  exact ((locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).1
    Λ.locallyIntegrableOn_thetaAverage_sub_one k hk hkc).indicator measurableSet_Ioi

omit [FiniteDimensional K W] in
private theorem isBigO_thetaTail_nhdsGT (b : ℝ) :
    Λ.thetaTail =O[𝓝[>] 0] fun q : ℝ => q ^ (-b) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq
  simp [thetaTail, not_lt.2 hq.2.le]

private theorem exists_isBigO_thetaTail_atTop : ∃ a : ℝ, 0 < a ∧
    Λ.thetaTail =O[atTop] fun t => Real.exp (-a * t) := by
  obtain ⟨a, ha, htop⟩ := Λ.exists_isBigO_thetaAverage_sub_one_atTop
  refine ⟨a, ha, htop.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop 1] with q hq
  simp [thetaTail, hq]

private theorem mellinConvergent_thetaTail (s : ℂ) : MellinConvergent Λ.thetaTail s := by
  obtain ⟨a, ha, htop⟩ := Λ.exists_isBigO_thetaTail_atTop
  exact mellinConvergent_of_isBigO_rpow_exp ha Λ.locallyIntegrableOn_thetaTail htop
    (Λ.isBigO_thetaTail_nhdsGT (s.re - 1)) (by linarith)

/-- `I_Λ` is entire [KKOY, proof of Lemma 8.1]. -/
theorem differentiable_xiTail : Differentiable ℂ Λ.xiTail := by
  obtain ⟨a, ha, htop⟩ := Λ.exists_isBigO_thetaTail_atTop
  have hm : Differentiable ℂ (mellin Λ.thetaTail) := fun s =>
    mellin_differentiableAt_of_isBigO_rpow_exp ha Λ.locallyIntegrableOn_thetaTail htop
      (Λ.isBigO_thetaTail_nhdsGT (s.re - 1)) (by linarith)
  rw [show Λ.xiTail = fun s => (Module.finrank ℚ K : ℂ) *
    mellin Λ.thetaTail ((Module.finrank ℚ K : ℂ) * s) from funext Λ.xiTail_eq_mellin]
  exact (differentiable_const _).mul (hm.comp ((differentiable_const _).mul differentiable_id))

/-- `I_Λ` is bounded on every half-plane `Re s ≤ b` [KKOY, proof of Lemma 8.1]. -/
theorem exists_norm_xiTail_le (b : ℝ) : ∃ C, ∀ s : ℂ, s.re ≤ b → ‖Λ.xiTail s‖ ≤ C := by
  set d : ℕ := Module.finrank ℚ K
  have hconv := Λ.mellinConvergent_thetaTail ((d : ℂ) * b)
  refine ⟨d * ∫ t : ℝ in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((d : ℂ) * b - 1) • Λ.thetaTail t‖,
    fun s hs => ?_⟩
  rw [Λ.xiTail_eq_mellin, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine norm_integral_le_of_norm_le hconv.norm ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun t ht => ?_))
  by_cases ht1 : t ∈ Ioi (1 : ℝ)
  · rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) ?_)
      (norm_nonneg _)
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.one_re, Complex.ofReal_re]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  · simp [thetaTail, ht1]

private theorem xi_sub_poles_eq (s : ℂ) :
    Λ.xi s - (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W) + 1 / s =
      Λ.xiTail s + (Λ.covolume : ℂ)⁻¹ * Λ.dual.xiTail (Module.finrank K W - s) := by
  rw [xi]
  ring

/-! ### The continuation formula -/

/-- The substitution `q ↦ q⁻¹` on `(0, 1]`, using `A_Λ(q) = A_{Λ^∨}(q⁻¹) / (q^{rd} V)`:
`d ∫_0^1 (A_Λ(q) - 1) q^{ds} dq/q = V⁻¹ I_{Λ^∨}(r - s) + V⁻¹/(s - r) - 1/s` for `Re s > r`
[KKOY, proof of Lemma 8.1]. -/
private theorem integral_Ioc_eq {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) :
    (Module.finrank ℚ K : ℂ) * ∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ ((Module.finrank ℚ K : ℂ) * s - 1) • ((Λ.thetaAverage t - 1 : ℝ) : ℂ) =
      (Λ.covolume : ℂ)⁻¹ * Λ.dual.xiTail (Module.finrank K W - s) +
        (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W) - 1 / s := by
  set d : ℕ := Module.finrank ℚ K with hd_def
  set r : ℕ := Module.finrank K W with hr_def
  set F : ℝ → ℂ := fun q => ((Λ.thetaAverage q - 1 : ℝ) : ℂ) with hF
  set F' : ℝ → ℂ := fun q => ((Λ.dual.thetaAverage q - 1 : ℝ) : ℂ) with hF'
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hs0 : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  have hsC : s ≠ 0 := fun h => by simp [h] at hs0
  have hrs : (r : ℂ) - s ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hsr : s - (r : ℂ) ≠ 0 := fun h => hrs (by rw [← neg_sub, h, neg_zero])
  have hV : (Λ.covolume : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Λ.covolume_pos.ne'
  -- the integral over `(0, 1]` as a Mellin transform, and the substitution `t ↦ t⁻¹`
  have h1 : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ ((d : ℂ) * s - 1) • F t =
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-((d : ℂ) * s) - 1) • F t⁻¹ := by
    have e1 : mellin ((Ioc (0 : ℝ) 1).indicator F) ((d : ℂ) * s) =
        ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ ((d : ℂ) * s - 1) • F t := by
      have hpt : ∀ t : ℝ, (t : ℂ) ^ ((d : ℂ) * s - 1) • (Ioc (0 : ℝ) 1).indicator F t =
          (Ioc (0 : ℝ) 1).indicator (fun t => (t : ℂ) ^ ((d : ℂ) * s - 1) • F t) t := by
        intro t
        by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
      rw [mellin]
      simp_rw [hpt]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
    have e2 : mellin (fun t => (Ioc (0 : ℝ) 1).indicator F t⁻¹) (-((d : ℂ) * s)) =
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-((d : ℂ) * s) - 1) • F t⁻¹ := by
      rw [mellin, ← integral_Ici_eq_integral_Ioi (x := (1 : ℝ))]
      have hpt : EqOn (fun t : ℝ => (t : ℂ) ^ (-((d : ℂ) * s) - 1) •
            (Ioc (0 : ℝ) 1).indicator F t⁻¹)
          ((Ici (1 : ℝ)).indicator fun t => (t : ℂ) ^ (-((d : ℂ) * s) - 1) • F t⁻¹)
          (Ioi 0) := by
        intro t (ht : 0 < t)
        have hiff : t⁻¹ ∈ Ioc (0 : ℝ) 1 ↔ t ∈ Ici (1 : ℝ) := by
          simp only [mem_Ioc, mem_Ici, inv_pos, ht, true_and, inv_le_one₀ ht]
        by_cases ht1 : t ∈ Ici (1 : ℝ)
        · simp [ht1, hiff.2 ht1]
        · simp [ht1, mt hiff.1 ht1]
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ici,
        inter_eq_right.2 (Ici_subset_Ioi.2 one_pos)]
    rw [← e1, ← neg_neg ((d : ℂ) * s), ← mellin_comp_inv, neg_neg, e2]
  -- the integrand on `(1, ∞)`
  have h2 : EqOn (fun t : ℝ => (t : ℂ) ^ (-((d : ℂ) * s) - 1) • F t⁻¹)
      (fun t : ℝ => (Λ.covolume : ℂ)⁻¹ * (F' t * (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1)) +
        ((Λ.covolume : ℂ)⁻¹ * (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1) -
          (t : ℂ) ^ (-((d : ℂ) * s) - 1))) (Ioi 1) := by
    intro t (ht : 1 < t)
    have ht0 : 0 < t := one_pos.trans ht
    have hrel : Λ.thetaAverage t⁻¹ = Λ.dual.thetaAverage t * t ^ (r * d) / Λ.covolume := by
      rw [Λ.thetaAverage_eq_thetaAverage_dual (inv_pos.2 ht0), inv_inv, inv_pow]
      field_simp
      rfl
    have hpow : (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1) =
        (t : ℂ) ^ (-((d : ℂ) * s) - 1) * (t : ℂ) ^ (r * d) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (by exact_mod_cast ht0.ne')]
      congr 1
      push_cast
      ring
    simp only [hF, hF', hrel, smul_eq_mul, hpow]
    push_cast
    field_simp
    ring
  have hre1 : ((d : ℂ) * ((r : ℂ) - s) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.one_re]
    nlinarith
  have hre2 : (-((d : ℂ) * s) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.one_re]
    nlinarith
  have hint1 : IntegrableOn (fun t : ℝ => F' t * (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1))
      (Ioi 1) := by
    have h := (Λ.dual.mellinConvergent_thetaTail ((d : ℂ) * ((r : ℂ) - s))).mono_set
      (Ioi_subset_Ioi zero_le_one)
    refine h.congr_fun (fun t (ht : 1 < t) => ?_) measurableSet_Ioi
    simp [thetaTail, ht, hF', mul_comm]
  have hint2 := integrableOn_Ioi_cpow_of_lt hre1 one_pos
  have hint3 := integrableOn_Ioi_cpow_of_lt hre2 one_pos
  have hA : IntegrableOn (fun t : ℝ => (Λ.covolume : ℂ)⁻¹ *
      (F' t * (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1))) (Ioi 1) := hint1.const_mul _
  have hB : IntegrableOn (fun t : ℝ => (Λ.covolume : ℂ)⁻¹ *
      (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1) - (t : ℂ) ^ (-((d : ℂ) * s) - 1)) (Ioi 1) :=
    (hint2.const_mul _).sub hint3
  have hB' : IntegrableOn (fun t : ℝ => (Λ.covolume : ℂ)⁻¹ *
      (t : ℂ) ^ ((d : ℂ) * ((r : ℂ) - s) - 1)) (Ioi 1) := hint2.const_mul _
  rw [h1, setIntegral_congr_fun measurableSet_Ioi h2, integral_add hA hB,
    integral_sub hB' hint3,
    integral_const_mul, integral_const_mul, integral_Ioi_cpow_of_lt hre1 one_pos,
    integral_Ioi_cpow_of_lt hre2 one_pos, xiTail]
  simp only [Complex.ofReal_one, Complex.one_cpow, sub_add_cancel, hF']
  rw [← hd_def]
  field_simp
  ring

/-- [KKOY, Lemma 8.1]: `xi` continues `Ξ_Λ` from `Re s > r`. -/
theorem xi_eq_xiIntegral {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) : Λ.xi s = Λ.xiIntegral s := by
  have hconv := Λ.mellinConvergent_thetaAverage_sub_one hs
  rw [xiIntegral, mellin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hconv.mono_set Ioc_subset_Ioi_self) (hconv.mono_set (Ioi_subset_Ioi zero_le_one)),
    mul_add, Λ.integral_Ioc_eq hs, xi, xiTail]
  simp only [smul_eq_mul, mul_comm ((_ : ℝ) : ℂ)]
  ring

/-- [KKOY, Lemma 8.1]: `Ξ_Λ(s) - V⁻¹/(s - r) + 1/s` is entire. -/
theorem differentiable_xi_sub_poles :
    Differentiable ℂ (fun s => Λ.xi s - (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W) + 1 / s) := by
  simp_rw [Λ.xi_sub_poles_eq]
  exact Λ.differentiable_xiTail.add ((differentiable_const _).mul
    (Λ.dual.differentiable_xiTail.comp ((differentiable_const _).sub differentiable_id)))

/-- [KKOY, Lemma 8.1]: `Ξ_Λ(s) - V⁻¹/(s - r) + 1/s` is bounded on every vertical strip. -/
theorem bounded_xi_sub_poles (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖Λ.xi s - (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W) + 1 / s‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Λ.exists_norm_xiTail_le b
  obtain ⟨C₂, hC₂⟩ := Λ.dual.exists_norm_xiTail_le (Module.finrank K W - a)
  refine ⟨C₁ + ‖(Λ.covolume : ℂ)⁻¹‖ * C₂, fun s ha hb => ?_⟩
  rw [Λ.xi_sub_poles_eq]
  refine (norm_add_le _ _).trans (add_le_add (hC₁ s hb) ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (hC₂ _ ?_) (norm_nonneg _)
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith

/-- The continuation `Ξ_Λ` is meromorphic, given by an entire function plus the two
explicit rational terms of [KKOY, Lemma 8.1]. -/
theorem meromorphic_xi : Meromorphic Λ.xi := by
  have ht : Differentiable ℂ (fun s => Λ.xiTail s + (Λ.covolume : ℂ)⁻¹ *
      Λ.dual.xiTail (Module.finrank K W - s)) :=
    Λ.differentiable_xiTail.add ((differentiable_const _).mul
      (Λ.dual.differentiable_xiTail.comp ((differentiable_const _).sub differentiable_id)))
  have htail : Meromorphic _ := fun s => (ht.analyticAt s).meromorphicAt
  have hdiv₁ : Meromorphic (fun s : ℂ => (Λ.covolume : ℂ)⁻¹ / (s - Module.finrank K W)) :=
    (Meromorphic.const _).div (Meromorphic.id.sub (Meromorphic.const _))
  have hdiv₂ : Meromorphic (fun s : ℂ => 1 / s) := (Meromorphic.const _).div Meromorphic.id
  exact (htail.add hdiv₁).sub hdiv₂

/-- (8.2), the functional equation `Ξ_{Λ^∨}(s) = V Ξ_Λ(r - s)` [KKOY, Lemma 8.1]. -/
theorem xi_dual {s : ℂ} (h0 : s ≠ 0) (hr : s ≠ Module.finrank K W) :
    Λ.dual.xi s = Λ.covolume * Λ.xi (Module.finrank K W - s) := by
  have hV : (Λ.covolume : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Λ.covolume_pos.ne'
  have hrs : (Module.finrank K W : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  have hsr : s - (Module.finrank K W : ℂ) ≠ 0 := sub_ne_zero.2 hr
  have htail : Λ.dual.dual.xiTail = Λ.xiTail := by
    funext t
    simp only [xiTail, thetaAverage, theta_dual_dual]
  simp only [xi, htail, covolume_dual, Subspace.dual_finrank_eq, sub_sub_cancel,
    sub_sub_cancel_left, div_neg]
  push_cast
  field_simp
  ring

/-! ### Rank zero -/

/-- In rank zero the lattice consists of the zero vector, so its theta average is `1`
[KKOY, Lemma 8.1]. -/
theorem thetaAverage_eq_one_of_finrank_zero (hr : Module.finrank K W = 0) (q : ℝ) :
    Λ.thetaAverage q = 1 := by
  have : Subsingleton W := Module.finrank_zero_iff.1 hr
  have htheta : Λ.theta q = fun _ => 1 := by
    funext u
    rw [theta, tsum_eq_single (0 : Λ.lattice)]
    · simp
    · intro x hx
      exact (hx (Subsingleton.elim x 0)).elim
  rw [thetaAverage, htheta, torusAverage_const]

omit [FiniteDimensional K W] in
/-- In rank zero the ambient lattice has covolume `1`: the fundamental domain has no
coordinate restrictions and is the unit-volume empty-basis parallelepiped. -/
theorem covolume_eq_one_of_finrank_zero (hr : Module.finrank K W = 0) : Λ.covolume = 1 := by
  classical
  have ha : Module.finrank ℝ Λ.Ambient = 0 := by rw [Λ.finrank_ambient, hr]; simp
  let b := Module.Free.chooseBasis ℤ Λ.image
  have : IsEmpty (Module.Free.ChooseBasisIndex ℤ Λ.image) := by
    rw [Module.finrank_zero_iff] at ha
    exact ⟨fun i => (b.ofZLatticeBasis ℝ Λ.image).ne_zero i (Subsingleton.elim _ _)⟩
  let b₀ := stdOrthonormalBasis ℝ Λ.Ambient
  have : IsEmpty (Fin (Module.finrank ℝ Λ.Ambient)) := by rw [ha]; infer_instance
  have hb : ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ.image) = univ := by
    ext x
    simp [ZSpan.fundamentalDomain]
  have hb₀ : ZSpan.fundamentalDomain b₀.toBasis = univ := by
    ext x
    simp [ZSpan.fundamentalDomain]
  rw [covolume, ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZLattice.isAddFundamentalDomain b volume), hb, ← hb₀, measureReal_def,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume),
    OrthonormalBasis.coe_toBasis, b₀.volume_parallelepiped, ENNReal.toReal_one]

/-- In rank zero the Mellin integral vanishes and its continuation is identically zero:
there is no pole at the coincident locations `0` and `r` [KKOY, Lemma 8.1]. -/
theorem xi_eq_zero_of_finrank_zero (hr : Module.finrank K W = 0) (s : ℂ) :
    Λ.xiIntegral s = 0 ∧ Λ.xi s = 0 := by
  have hd : Module.finrank K (Module.Dual K W) = 0 := Subspace.dual_finrank_eq.trans hr
  constructor
  · simp [xiIntegral, mellin, Λ.thetaAverage_eq_one_of_finrank_zero hr]
  · simp [xi, xiTail, Λ.thetaAverage_eq_one_of_finrank_zero hr,
      Λ.dual.thetaAverage_eq_one_of_finrank_zero hd, Λ.covolume_eq_one_of_finrank_zero hr, hr]

end MetrizedLattice

end Formalization
