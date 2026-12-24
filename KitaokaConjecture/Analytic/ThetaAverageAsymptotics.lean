/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.ThetaSeries
public import KitaokaConjecture.Analytic.ThetaAverageProperties

/-!
# Asymptotics of `A_Λ(q)` at `0` and `∞`

From the proof of [KKOY, Lemma 8.1]. As `𝕋` is compact, there is `c > 0` such that every class
of `𝕋` has a representative `u` with `u_w ≥ c` for all `w`; for such `u`,
`0 ≤ Θ_Λ(q, u) - 1 ≤ ∑_{x ∈ Λ ∖ 0} e^{-π c² q² ‖x‖²}`, and so `A_Λ(q) - 1 = O(e^{-c' q²})` as
`q → ∞` (`exists_thetaAverage_sub_one_le_exp`). For `q ≤ 1`, Lemma 7.1(a) gives
`Θ_Λ(q, u) ≤ Θ_{Λ^∨}(1, u⁻¹) / (q^{rd} V)`, and so `A_Λ(q) = O(q^{-rd})` as `q → 0`
(`exists_thetaAverage_le_rpow`). Averaging Lemma 7.1(a) over `𝕋`, using the invariance of the
average under `u ↦ u⁻¹`, gives `A_Λ(q) = A_{Λ^∨}(q⁻¹) / (q^{rd} V)`
(`thetaAverage_eq_thetaAverage_dual`).
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory Set Filter
  Asymptotics
open scoped Topology

namespace Formalization

attribute [local instance] Classical.propDecidable

/-- Constants are integrable over the fundamental domain of `𝕋`. -/
private theorem integrableOn_const_unitFundamentalDomain (K : Type*) [Field K] [NumberField K]
    (c : ℝ) : IntegrableOn (fun _ : logSpace K => c) (unitFundamentalDomain K) :=
  integrableOn_const (volume_unitFundamentalDomain_lt_top K).ne

namespace MetrizedLattice

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
/-- There is `c > 0` with `Θ_Λ(q, u) ≤ Θ_Λ(c q, 1)` for all `q > 0` and `u ∈ 𝕋`. -/
theorem exists_theta_le_theta_one [FiniteDimensional K W] (Λ : MetrizedLattice K W) :
    ∃ c : ℝ, 0 < c ∧ ∀ q, 0 < q → ∀ u, IsTorusPoint K u →
    Λ.theta q u ≤ Λ.theta (q * c) (fun _ => 1) := by
  obtain ⟨c, hc, hrep⟩ := exists_unitScale_mem_Icc K
  refine ⟨c, hc, fun q hq u hu => ?_⟩
  obtain ⟨ε, hε⟩ := hrep u hu
  rw [← Λ.isUnitInvariant_theta q ε u]
  exact Λ.theta_le_theta_const hq hc fun w => (hε w).1

theorem one_le_thetaAverage {q : ℝ} (hq : 0 < q) : 1 ≤ Λ.thetaAverage q := by
  rw [← torusAverage_const K 1, thetaAverage_eq]
  exact torusAverage_mono (integrableOn_const_unitFundamentalDomain K _)
    (Λ.integrableOn_theta hq) fun u hu => Λ.one_le_theta hq hu.1

/-- For `t ≥ t₀ > 0`, `Θ_Λ(t, 1) - 1 ≤ C e^{-a t²}` with `a > 0`. -/
private theorem exists_theta_one_sub_one_le {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C a : ℝ, 0 < a ∧ ∀ t, t₀ ≤ t →
      Λ.theta t (fun _ => 1) - 1 ≤ C * Real.exp (-a * t ^ 2) := by
  obtain ⟨δ, hδ, hδle⟩ := exists_le_norm_of_discrete Λ.image
  have hN : ∀ x : Λ.lattice,
      ∑ w, (1 : ℝ) ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 = ‖Λ.toAmbient x‖ ^ 2 := by
    intro x
    rw [Λ.norm_toAmbient_sq]
    simp
  have hδx : ∀ x : Λ.lattice, x ≠ 0 → δ ^ 2 ≤ ‖Λ.toAmbient x‖ ^ 2 := by
    intro x hx
    have hx' : Λ.latticeEquivImage x ≠ 0 := fun h0 => hx (Subtype.ext (Λ.injective_toAmbient (by
      rw [← coe_latticeEquivImage, h0]; simp)))
    have h1 := hδle _ hx'
    rw [coe_latticeEquivImage] at h1
    exact pow_le_pow_left₀ hδ.le h1 2
  set g : ℝ → Λ.lattice → ℝ := fun t x =>
    Real.exp (-Real.pi * t ^ 2 * ∑ w, (1 : ℝ) ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2) with hg
  have hsum : ∀ t, 0 < t → Summable (g t) := fun t ht => Λ.summable_theta ht fun _ => one_pos
  have hg0 : ∀ t x, 0 ≤ g t x := fun t x => (Real.exp_pos _).le
  have hite : ∀ t, 0 < t → Summable fun x => if x = 0 then 0 else g t x := fun t ht =>
    (hsum t ht).of_nonneg_of_le (fun x => by split_ifs; exacts [le_rfl, hg0 t x])
      (fun x => by split_ifs; exacts [hg0 t x, le_rfl])
  have hsplit : ∀ t, 0 < t →
      Λ.theta t (fun _ => 1) - 1 = ∑' x, if x = 0 then 0 else g t x := by
    intro t ht
    rw [theta_eq_tsum, (hsum t ht).tsum_eq_add_tsum_ite 0]
    simp [hg]
  refine ⟨Real.exp (Real.pi * δ ^ 2 * t₀ ^ 2) * (Λ.theta t₀ (fun _ => 1) - 1),
    Real.pi * δ ^ 2, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := ht₀.trans_le ht
  rw [hsplit t ht0, hsplit t₀ ht₀, mul_comm (Real.exp _), mul_assoc, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun x => ?_) (hite t ht0) ((hite t₀ ht₀).mul_right _)
  split_ifs with hx
  · simp
  · simp only [hg, hN]
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hδx x hx
    have h2 : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht₀.le ht 2
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h2)]

/-- `A_Λ(q) - 1 = O(e^{-a q²})` as `q → ∞` [KKOY, proof of Lemma 8.1]. -/
theorem exists_thetaAverage_sub_one_le_exp : ∃ C a : ℝ, 0 < a ∧ ∀ q, 1 ≤ q →
    Λ.thetaAverage q - 1 ≤ C * Real.exp (-a * q ^ 2) := by
  obtain ⟨c, hc, hle⟩ := Λ.exists_theta_le_theta_one
  obtain ⟨C, a, ha, hCa⟩ := Λ.exists_theta_one_sub_one_le hc
  refine ⟨C, a * c ^ 2, by positivity, fun q hq => ?_⟩
  have hq0 : 0 < q := one_pos.trans_le hq
  have h1 : Λ.thetaAverage q ≤ Λ.theta (q * c) (fun _ => 1) := by
    rw [← torusAverage_const K (Λ.theta (q * c) (fun _ => 1)), thetaAverage_eq]
    exact torusAverage_mono (Λ.integrableOn_theta hq0)
      (integrableOn_const_unitFundamentalDomain K _) fun u hu => hle q hq0 u hu
  have h2 := hCa (q * c) (by nlinarith)
  rw [show -(a * c ^ 2) * q ^ 2 = -a * (q * c) ^ 2 by ring]
  linarith

/-- [KKOY, Lemma 7.1(a)] averaged over `𝕋`: `A_Λ(q) = A_{Λ^∨}(q⁻¹) / (q^{rd} V)`. -/
theorem thetaAverage_eq_thetaAverage_dual {q : ℝ} (hq : 0 < q) :
    Λ.thetaAverage q = Λ.dual.thetaAverage q⁻¹ /
      (q ^ (Module.finrank K W * Module.finrank ℚ K) * Λ.covolume) := by
  rw [thetaAverage_eq, torusAverage_congr fun u hu => Λ.theta_eq_theta_dual hq hu,
    div_eq_inv_mul]
  simp_rw [div_eq_inv_mul]
  rw [torusAverage_const_mul, thetaAverage_eq,
    torusAverage_comp_inv K (Λ.dual.isUnitInvariant_theta q⁻¹) (Λ.dual.measurable_theta q⁻¹)]

/-- `A_Λ(q) = O(q^{-rd})` as `q → 0` [KKOY, proof of Lemma 8.1]. -/
theorem exists_thetaAverage_le_rpow : ∃ C : ℝ, ∀ q, 0 < q → q ≤ 1 →
    Λ.thetaAverage q ≤ C * q ^ (-((Module.finrank K W * Module.finrank ℚ K : ℕ) : ℝ)) := by
  obtain ⟨c, hc, hle⟩ := Λ.dual.exists_theta_le_theta_one
  have hV : 0 < Λ.covolume := by
    rw [covolume_eq_covolume_image]
    exact ZLattice.covolume_pos Λ.image volume
  refine ⟨Λ.dual.theta c (fun _ => 1) / Λ.covolume, fun q hq hq1 => ?_⟩
  rw [Λ.thetaAverage_eq_thetaAverage_dual hq, Real.rpow_neg hq.le, Real.rpow_natCast]
  have h1 : Λ.dual.thetaAverage q⁻¹ ≤ Λ.dual.theta c (fun _ => 1) := by
    have hq' : 0 < q⁻¹ := inv_pos.2 hq
    calc Λ.dual.thetaAverage q⁻¹ ≤ Λ.dual.thetaAverage 1 :=
          Λ.dual.thetaAverage_antitoneOn (mem_Ioi.2 one_pos) (mem_Ioi.2 hq')
            (one_le_inv₀ hq |>.2 hq1)
      _ ≤ Λ.dual.theta c (fun _ => 1) := by
          rw [← torusAverage_const K (Λ.dual.theta c (fun _ => 1)), thetaAverage_eq]
          exact torusAverage_mono (Λ.dual.integrableOn_theta one_pos)
            (integrableOn_const_unitFundamentalDomain K _)
            fun u hu => by simpa using hle 1 one_pos u hu
  have hpos : 0 < q ^ (Module.finrank K W * Module.finrank ℚ K) := by positivity
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  calc Λ.dual.thetaAverage q⁻¹ * ((q ^ (Module.finrank K W * Module.finrank ℚ K))⁻¹ *
        Λ.covolume⁻¹) ≤ Λ.dual.theta c (fun _ => 1) *
        ((q ^ (Module.finrank K W * Module.finrank ℚ K))⁻¹ * Λ.covolume⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

theorem locallyIntegrableOn_thetaAverage_sub_one :
    LocallyIntegrableOn (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ)) (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun k hk hkc => ?_
  have hanti : AntitoneOn (fun q => Λ.thetaAverage q - 1) k := fun a ha b hb hab =>
    sub_le_sub_right (Λ.thetaAverage_antitoneOn (hk ha) (hk hb) hab) 1
  exact (hanti.integrableOn_isCompact hkc).ofReal

/-- `A_Λ(q) - 1` decays exponentially as `q → ∞`. -/
theorem exists_isBigO_thetaAverage_sub_one_atTop : ∃ a : ℝ, 0 < a ∧
    (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ)) =O[atTop] fun t => Real.exp (-a * t) := by
  obtain ⟨C, a, ha, h⟩ := Λ.exists_thetaAverage_sub_one_le_exp
  have hC : 0 ≤ C := by
    have h1 := h 1 le_rfl
    have h2 := Λ.one_le_thetaAverage one_pos
    have h3 := Real.exp_pos (-a * 1 ^ 2)
    nlinarith
  refine ⟨a, ha, IsBigO.of_bound C ?_⟩
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h0 := Λ.one_le_thetaAverage (one_pos.trans_le hq)
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Λ.thetaAverage q - 1 ≤ C * Real.exp (-a * q ^ 2) := h q hq
    _ ≤ C * Real.exp (-a * q) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          have hqq : q ≤ q ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hqq ha.le])) hC

/-- `A_Λ(q) - 1 = O(q^{-rd})` as `q → 0`. -/
theorem isBigO_thetaAverage_sub_one_nhdsGT :
    (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun q => q ^ (-((Module.finrank K W * Module.finrank ℚ K : ℕ) : ℝ)) := by
  obtain ⟨C, hC⟩ := Λ.exists_thetaAverage_le_rpow
  refine IsBigO.of_bound |C| ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq
  have h0 := Λ.one_le_thetaAverage hq.1
  have hp := Real.rpow_nonneg hq.1.le (-((Module.finrank K W * Module.finrank ℚ K : ℕ) : ℝ))
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp]
  calc Λ.thetaAverage q - 1 ≤ C * q ^ (-((Module.finrank K W * Module.finrank ℚ K : ℕ) : ℝ)) := by
        linarith [hC q hq.1 hq.2.le]
    _ ≤ |C| * q ^ (-((Module.finrank K W * Module.finrank ℚ K : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hp

/-- For `Re s > r`, the integral `Ξ_Λ(s)` converges absolutely [KKOY, Lemma 8.1]. -/
theorem mellinConvergent_thetaAverage_sub_one {s : ℂ}
    (hs : (Module.finrank K W : ℝ) < s.re) :
    MellinConvergent (fun q : ℝ => ((Λ.thetaAverage q - 1 : ℝ) : ℂ))
      ((Module.finrank ℚ K : ℂ) * s) := by
  obtain ⟨a, ha, htop⟩ := Λ.exists_isBigO_thetaAverage_sub_one_atTop
  refine mellinConvergent_of_isBigO_rpow_exp ha Λ.locallyIntegrableOn_thetaAverage_sub_one htop
    (Λ.isBigO_thetaAverage_sub_one_nhdsGT ) ?_
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  push_cast
  nlinarith

end MetrizedLattice

end Formalization
