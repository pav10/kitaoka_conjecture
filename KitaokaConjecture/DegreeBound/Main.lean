/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.DegreeBound.Comparison
public import KitaokaConjecture.DegreeBound.UpperBound
public import KitaokaConjecture.DegreeBound.LowerBound
import all KitaokaConjecture.Analytic.MetrizedLattice
import all KitaokaConjecture.Analytic.Torus

/-!
# The degree bound for universal ternary lattices

[KKOY, Theorem 1.3]: if `K` is a totally real number field of degree `d` and some ternary
quadratic lattice over `𝓞 K` (positive definite, not necessarily classical or free) is universal,
then `d < 2000`. Together with [KY23, Theorem 3], only finitely many totally real number fields
admit a universal ternary quadratic lattice [KKOY, after Theorem 1.3].
-/

public section

noncomputable section

open NumberField MeasureTheory TensorProduct

namespace Formalization

attribute [local instance] Classical.propDecidable

universe u v

section Auxiliary

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

omit [IsTotallyReal K] in
/-- The average over `𝕋` of a finite sum of integrable functions. -/
theorem integrableOn_list_sum_and_torusAverage {α : Type*} (l : List α)
    (F : α → (InfinitePlace K → ℝ) → ℝ)
    (hF : ∀ a ∈ l, IntegrableOn (fun z => F a (torusPoint K z)) (unitFundamentalDomain K)) :
    IntegrableOn (fun z => (l.map fun a => F a (torusPoint K z)).sum) (unitFundamentalDomain K) ∧
      torusAverage K (fun u => (l.map fun a => F a u).sum) =
        (l.map fun a => torusAverage K (F a)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨integrableOn_zero, torusAverage_const K 0⟩
  | cons a l ih =>
    have ha := hF a List.mem_cons_self
    obtain ⟨hi, hav⟩ := ih fun b hb => hF b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨ha.add hi, by
      rw [torusAverage_add (F := F a) (G := fun u => (l.map fun a => F a u).sum) ha hi, hav]⟩

/-- `∏ x_j ≤ exp(∑ (x_j - 1))` for `x_j ≥ 0`. -/
theorem list_prod_le_exp_sum {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ a ∈ l, 0 ≤ f a) :
    (l.map f).prod ≤ Real.exp (l.map fun a => f a - 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    have hl : ∀ b ∈ l, 0 ≤ f b := fun b hb => hf b (List.mem_cons_of_mem a hb)
    have h0 : 0 ≤ (l.map f).prod := List.prod_nonneg fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact hl b hb
    exact mul_le_mul (by linarith [Real.add_one_le_exp (f a - 1)]) (ih hl) h0 (Real.exp_pos _).le

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

omit [FiniteDimensional K W] in
/-- `Θ_Λ(q, ·)` decreases in each coordinate. -/
theorem theta_le_theta_of_le {q : ℝ} (hq : 0 < q) {u v : InfinitePlace K → ℝ}
    (hu : ∀ w, 0 < u w) (huv : ∀ w, u w ≤ v w) : Λ.theta q v ≤ Λ.theta q u := by
  have hv : ∀ w, 0 < v w := fun w => (hu w).trans_le (huv w)
  refine (Λ.summable_theta hq hv).tsum_le_tsum (fun x => Real.exp_le_exp.2 ?_)
    (Λ.summable_theta hq hu)
  have hS : ∑ w, u w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 ≤ ∑ w, v w ^ 2 * ‖Λ.toSpace w (x : W)‖ ^ 2 :=
    Finset.sum_le_sum fun w _ => by gcongr; exacts [(hu w).le, huv w]
  have hπ : 0 ≤ Real.pi * q ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hS hπ]

omit [FiniteDimensional K W] in
/-- `u ↦ Θ_Λ(q, u⁻¹)` is integrable over `𝕋`: it is bounded, as every class has a
representative with coordinates in `[c, c⁻¹]`. -/
theorem integrableOn_theta_inv [FiniteDimensional K W] (Λ : MetrizedLattice K W)
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun z => Λ.theta q (fun w => (torusPoint K z w)⁻¹))
      (unitFundamentalDomain K) := by
  obtain ⟨c, hc, hcu⟩ := exists_unitScale_mem_Icc K
  refine integrableOn_torusPoint_of_bounded (F := fun u => Λ.theta q fun w => (u w)⁻¹)
    ((Λ.measurable_theta q).comp (Measurable.of_eval fun w => (measurable_pi_apply w).inv))
    (C := Λ.theta q fun _ => c) fun u hu => ?_
  obtain ⟨ε, hε⟩ := hcu u hu
  have hinv := (Λ.isUnitInvariant_theta q).comp_inv K ε u
  change Λ.theta q (fun w => (unitScale K ε u w)⁻¹) = Λ.theta q (fun w => (u w)⁻¹) at hinv
  change |Λ.theta q (fun w => (u w)⁻¹)| ≤ _
  rw [← hinv]
  have hpos : ∀ w, 0 < (unitScale K ε u w)⁻¹ := fun w => inv_pos.2 (hc.trans_le (hε w).1)
  rw [abs_of_nonneg (zero_le_one.trans (Λ.one_le_theta hq hpos))]
  refine Λ.theta_le_theta_of_le hq (fun _ => hc) fun w => ?_
  rw [le_inv_comm₀ hc (hc.trans_le (hε w).1)]
  exact (hε w).2

end MetrizedLattice

end Auxiliary

/-- [KKOY, Theorem 1.3]. -/
theorem finrank_lt_2000_of_universal (hZ : ZimmertPositivity)
    (hOd : OdlyzkoDiscriminantBound.{u})
    (K : Type u) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : QuadLattice.ExistsUniversalTernaryLattice K) :
    Module.finrank ℚ K < 2000 := by
  obtain ⟨L, _, _, _, _, Q, hQ, h3, hU⟩ := hK
  by_contra hcon
  have hd : 2000 ≤ Module.finrank ℚ K := by omega
  have h1 : QuadLattice.Represents Q 1 := hU 1 fun σ => by simp
  obtain ⟨Λs, hlen, -, hA, hΘ⟩ :=
    QuadLattice.exists_theta_dual_le_prod hZ hd Q hQ h3 h1
  have hν := QuadLattice.one_half_le_normalizedCovolume Q hQ h3
  have ht : 0.1581 ≤ 0.3162 * (QuadLattice.toMetrized Q hQ).normalizedCovolume := by linarith
  obtain ⟨E, hE0, -, -, hEint, hEav, hElow⟩ := exists_error_smoothedCount hZ hOd hd ht
  set M := QuadLattice.toMetrized Q hQ with hM
  set d := Module.finrank ℚ K with hd_def
  set D := rootDiscriminant K with hD_def
  set ν := M.normalizedCovolume with hν_def
  set t := 0.3162 * ν with ht_def
  have hD : 0 < D := rootDiscriminant_pos K
  have hν0 : 0 < ν := by linarith
  have ht0 : 0 < t := by positivity
  set q := D * t with hq_def
  have hq : 0 < q := mul_pos hD ht0
  set y := 1 / (D * t) with hy_def
  have hy : 0 < y := by positivity
  -- averaging over `𝕋`
  set G : (InfinitePlace K → ℝ) → ℝ := fun u =>
    E u + (Λs.map fun Λ => Λ.lattice.theta q (fun w => (u w)⁻¹) - 1).sum with hG
  have hΛint : ∀ Λ ∈ Λs, IntegrableOn
      (fun z => Λ.lattice.theta q (fun w => (torusPoint K z w)⁻¹) - 1)
      (unitFundamentalDomain K) := fun Λ _ =>
    (Λ.lattice.integrableOn_theta_inv hq).sub
      (integrableOn_const (volume_unitFundamentalDomain_lt_top K).ne)
  obtain ⟨hsint, hsav⟩ := integrableOn_list_sum_and_torusAverage Λs
    (fun Λ u => Λ.lattice.theta q (fun w => (u w)⁻¹) - 1) hΛint
  have hav1 : ∀ Λ ∈ Λs, torusAverage K (fun u => Λ.lattice.theta q (fun w => (u w)⁻¹) - 1) ≤
      0.05 := fun Λ hΛ => by
    rw [torusAverage_sub (F := fun u => Λ.lattice.theta q fun w => (u w)⁻¹) (G := fun _ => 1)
      (Λ.lattice.integrableOn_theta_inv hq)
      (integrableOn_const (volume_unitFundamentalDomain_lt_top K).ne), torusAverage_const,
      torusAverage_comp_inv K (Λ.lattice.isUnitInvariant_theta q) (Λ.lattice.measurable_theta q)]
    have := hA Λ hΛ
    change Λ.lattice.thetaAverage q < 1.05 at this
    rw [MetrizedLattice.thetaAverage] at this
    linarith
  have hsum_le : (Λs.map fun Λ =>
      torusAverage K (fun u => Λ.lattice.theta q (fun w => (u w)⁻¹) - 1)).sum ≤ 0.15 := by
    refine (List.sum_le_length_nsmul _ 0.05 fun x hx => ?_).trans ?_
    · obtain ⟨Λ, hΛ, rfl⟩ := List.mem_map.1 hx
      exact hav1 Λ hΛ
    · rw [List.length_map, nsmul_eq_mul]
      have : (Λs.length : ℝ) ≤ 3 := by exact_mod_cast hlen
      linarith
  have hGint : IntegrableOn (fun z => G (torusPoint K z)) (unitFundamentalDomain K) :=
    hEint.add hsint
  have hGav : torusAverage K G < 0.2 := by
    rw [hG, torusAverage_add (F := E)
      (G := fun u => (Λs.map fun Λ => Λ.lattice.theta q (fun w => (u w)⁻¹) - 1).sum) hEint hsint,
      hsav]
    linarith
  obtain ⟨u, hu, hGu⟩ := exists_isTorusPoint_lt_of_torusAverage_lt K hGint hGav
  have hu' : IsTorusPoint K fun w => (u w)⁻¹ :=
    ⟨fun w => inv_pos.2 (hu.1 w), by rw [Finset.prod_inv_distrib, hu.2, inv_one]⟩
  set S := (Λs.map fun Λ => Λ.lattice.theta q (fun w => (u w)⁻¹) - 1).sum with hS_def
  have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
    obtain ⟨Λ, -, rfl⟩ := List.mem_map.1 hx
    linarith [Λ.lattice.one_le_theta hq hu'.1]
  have hEu : E u < 0.2 := by
    have := hE0 u
    change E u + S < 0.2 at hGu
    linarith
  have hSu : S < 0.2 := by
    have := hE0 u
    change E u + S < 0.2 at hGu
    linarith
  -- the upper bound for `Θ_L(y, u)`
  have hprod : (Λs.map fun Λ => Λ.lattice.theta q (fun w => (u w)⁻¹)).prod < Real.exp 0.2 :=
    (list_prod_le_exp_sum Λs (fun Λ => Λ.lattice.theta q fun w => (u w)⁻¹) fun Λ _ =>
      zero_le_one.trans (Λ.lattice.one_le_theta hq hu'.1)).trans_lt (Real.exp_lt_exp.2 hSu)
  have hr : Module.finrank K (K ⊗[𝓞 K] L) = 3 := by rw [QuadLattice.finrank_space Q, h3]
  have hyq : y⁻¹ = q := by rw [hy_def, one_div, inv_inv]
  have hθ := M.theta_eq_theta_dual hy hu
  rw [hr, hyq] at hθ
  have hV0 : 0 < M.covolume := by
    rw [MetrizedLattice.covolume]
    exact ZLattice.covolume_pos _ _
  have hθle : M.theta y u < Real.exp 0.2 / (y ^ (3 * d) * M.covolume) := by
    rw [hθ]
    exact (div_lt_div_iff_of_pos_right (mul_pos (pow_pos hy _) hV0)).2
      ((hΘ _ hu').trans_lt hprod)
  -- the lower bound
  set X := (1 - 1 / 180) / (Real.pi * y ^ 2 * Real.sqrt D) with hX_def
  have hX0 : 0 < X := by positivity
  have hlow := (hElow u hu).trans ((tsum_prod_smoothedExp_le_positiveThetaSum hy hu).trans
    (QuadLattice.positiveThetaSum_le_theta Q hQ hU hy hu))
  -- `vol(L) = (ν D^{3/2})^d`
  have hV : M.covolume = (ν * (D * Real.sqrt D)) ^ d := by
    have hν' : ν = M.covolume ^ ((d : ℝ)⁻¹) * D ^ (-(3 : ℝ) / 2) := by
      rw [hν_def, MetrizedLattice.normalizedCovolume, hr]
      norm_num
      rfl
    have hD32 : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [← hD32, hν', mul_assoc, ← Real.rpow_add hD, show -(3 : ℝ) / 2 + 3 / 2 = 0 by norm_num,
      Real.rpow_zero, mul_one, Real.rpow_inv_natCast_pow hV0.le (by omega)]
  have hkey : 1 / (y ^ (3 * d) * M.covolume) = (0.3162 * Real.pi * (180 / 179)) ^ d * X ^ d := by
    rw [hV, pow_mul, ← mul_pow, ← mul_pow, one_div, ← inv_pow]
    congr 1
    rw [hX_def, hy_def, ht_def]
    have hs : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
    field_simp
    ring
  have h08 : 0.8 * X ^ d < (1 - E u) * X ^ d :=
    mul_lt_mul_of_pos_right (by linarith) (pow_pos hX0 d)
  have hfin : 0.8 * X ^ d < Real.exp 0.2 * (0.3162 * Real.pi * (180 / 179)) ^ d * X ^ d := by
    calc 0.8 * X ^ d < (1 - E u) * X ^ d := h08
      _ ≤ M.theta y u := hlow
      _ < Real.exp 0.2 / (y ^ (3 * d) * M.covolume) := hθle
      _ = Real.exp 0.2 * (0.3162 * Real.pi * (180 / 179)) ^ d * X ^ d := by
        rw [div_eq_mul_one_div, hkey]
        ring
  have := lt_of_mul_lt_mul_right hfin (pow_pos hX0 d).le
  linarith [Numerics.exp_mul_pow_lt hd]

/-- [KKOY, consequence of Theorem 1.3 and [KY23, Theorem 3]]: up to isomorphism, only finitely
many totally real number fields admit a universal ternary quadratic lattice: any family of
pairwise non-isomorphic such fields is finite. -/
theorem finite_universal_ternary_lattice_fields
    (hZ : ZimmertPositivity)
    (hOd : OdlyzkoDiscriminantBound.{u})
    (hKY : FiniteUniversalTernaryLatticeFieldsOfDegree.{u, v})
    {ι : Type v} (F : ι → Type u) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, IsTotallyReal (F i)] (hF : ∀ i, QuadLattice.ExistsUniversalTernaryLattice (F i))
    (hinj : ∀ i j, Nonempty (F i ≃ₐ[ℚ] F j) → i = j) : Finite ι := by
  have hfib : ∀ k : Fin 2000, {i | Module.finrank ℚ (F i) = k}.Finite := fun k =>
    Set.finite_coe_iff.1 <| hKY k (fun i : {i // Module.finrank ℚ (F i) = k} => F i)
      (fun i => i.2) (fun i => hF i) fun i j h => Subtype.ext (hinj i j h)
  have huniv : (Set.univ : Set ι) = ⋃ k : Fin 2000, {i | Module.finrank ℚ (F i) = k} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⟨_, finrank_lt_2000_of_universal hZ hOd (F i) (hF i)⟩, rfl⟩
  rw [← Set.finite_univ_iff, huniv]
  exact Set.finite_iUnion hfib

end Formalization
