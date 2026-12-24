/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.Hyperplane
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Logarithmic coordinates and unit action

[KKOY, §7]. Completing the coordinate at the omitted infinite place `w₀` and
exponentiating gives a positive product-one tuple. Unit multiplication on these
tuples corresponds to translation by the logarithmic unit lattice. A bounded
fundamental domain gives representatives with all tuple coordinates bounded
away from zero and infinity.
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem

namespace Formalization

attribute [local instance] Classical.propDecidable

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The real embedding at a place `w` of a totally real field. -/
@[expose] def realEmbedding [IsTotallyReal K] (w : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)

omit [NumberField K] in
theorem abs_realEmbedding [IsTotallyReal K] (w : InfinitePlace K) (x : K) :
    |realEmbedding K w x| = w x := by
  rw [← Real.norm_eq_abs]
  exact InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w) x

/-- The point `u = exp z` of `{u ∈ ℝ^d_{>0} | ∏ u_w = 1}` with logarithmic coordinates `z_w`
(`w ≠ w₀`). -/
def torusPoint (z : logSpace K) : InfinitePlace K → ℝ :=
  fun w => Real.exp (hyperplaneEmbed w₀ z w)

theorem torusPoint_apply (z : logSpace K) (w : InfinitePlace K) :
    torusPoint K z w = Real.exp (hyperplaneEmbed w₀ z w) := (rfl)

/-- `u` lies in `{u ∈ ℝ^d_{>0} | u₁ ⋯ u_d = 1}`. -/
@[expose] def IsTorusPoint (u : InfinitePlace K → ℝ) : Prop :=
  (∀ w, 0 < u w) ∧ ∏ w, u w = 1

/-- The action `u ↦ (u_w |σ_w ε|)_w` of a unit. -/
@[expose] def unitScale (ε : (𝓞 K)ˣ) (u : InfinitePlace K → ℝ) : InfinitePlace K → ℝ :=
  fun w => u w * w ((ε : 𝓞 K) : K)

omit [NumberField K] in
theorem unitScale_apply (ε : (𝓞 K)ˣ) (u : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    unitScale K ε u w = u w * w ((ε : 𝓞 K) : K) := (rfl)

/-- `F` is a function on `𝕋`: invariant under the action of the units. -/
@[expose] def IsUnitInvariant (F : (InfinitePlace K → ℝ) → ℝ) : Prop :=
  ∀ (ε : (𝓞 K)ˣ) (u : InfinitePlace K → ℝ), F (unitScale K ε u) = F u

/-- The fundamental domain of the unit lattice used to integrate over `𝕋`. -/
@[expose] def unitFundamentalDomain : Set (logSpace K) :=
  ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K))

theorem isTorusPoint_torusPoint (z : logSpace K) : IsTorusPoint K (torusPoint K z) := by
  refine ⟨fun w => Real.exp_pos _, ?_⟩
  simp only [torusPoint]
  rw [← Real.exp_sum, sum_hyperplaneEmbed, Real.exp_zero]

section Hyperplane

variable {K}

theorem hyperplaneEmbed_add (z z' : logSpace K) :
    hyperplaneEmbed w₀ (z + z') = hyperplaneEmbed w₀ z + hyperplaneEmbed w₀ z' := by
  funext w
  by_cases hw : w = w₀
  · subst hw
    simp only [Pi.add_apply, hyperplaneEmbed_self, Finset.sum_add_distrib, neg_add]
  · simp only [Pi.add_apply, hyperplaneEmbed_of_ne _ _ hw]

theorem hyperplaneEmbed_smul (c : ℝ) (z : logSpace K) :
    hyperplaneEmbed w₀ (c • z) = c • hyperplaneEmbed w₀ z := by
  funext w
  by_cases hw : w = w₀
  · subst hw
    simp only [Pi.smul_apply, hyperplaneEmbed_self, smul_eq_mul, ← Finset.mul_sum, mul_neg]
  · simp only [Pi.smul_apply, hyperplaneEmbed_of_ne _ _ hw]

theorem hyperplaneEmbed_neg (z : logSpace K) :
    hyperplaneEmbed w₀ (-z) = -hyperplaneEmbed w₀ z := by
  simpa using hyperplaneEmbed_smul (-1 : ℝ) z

theorem continuous_hyperplaneEmbed : Continuous (hyperplaneEmbed (w₀ : InfinitePlace K)) := by
  refine continuous_pi fun w => ?_
  by_cases hw : w = w₀
  · subst hw
    simp only [hyperplaneEmbed_self]
    exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg
  · simp only [hyperplaneEmbed_of_ne _ _ hw]
    exact continuous_apply _

end Hyperplane

theorem continuous_torusPoint : Continuous (torusPoint K) :=
  continuous_pi fun w =>
    Real.continuous_exp.comp ((continuous_apply w).comp continuous_hyperplaneEmbed)

theorem measurable_torusPoint : Measurable (torusPoint K) :=
  (continuous_torusPoint K).measurable

theorem torusPoint_add (z z' : logSpace K) (w : InfinitePlace K) :
    torusPoint K (z + z') w = torusPoint K z w * torusPoint K z' w := by
  simp only [torusPoint, hyperplaneEmbed_add, Pi.add_apply, Real.exp_add]

theorem torusPoint_neg (z : logSpace K) (w : InfinitePlace K) :
    torusPoint K (-z) w = (torusPoint K z w)⁻¹ := by
  simp only [torusPoint, hyperplaneEmbed_neg, Pi.neg_apply, Real.exp_neg]

theorem torusPoint_two_smul (z : logSpace K) (w : InfinitePlace K) :
    torusPoint K ((2 : ℝ) • z) w = torusPoint K z w ^ 2 := by
  simp only [torusPoint, hyperplaneEmbed_smul, Pi.smul_apply, smul_eq_mul, ← Real.exp_nat_mul,
    Nat.cast_ofNat]

omit [NumberField K] in
theorem unitScale_mul (ε η : (𝓞 K)ˣ) (u : InfinitePlace K → ℝ) :
    unitScale K (ε * η) u = unitScale K ε (unitScale K η u) := by
  funext w
  simp only [unitScale, Units.val_mul, map_mul]
  ring

omit [NumberField K] in
theorem unitScale_one (u : InfinitePlace K → ℝ) : unitScale K 1 u = u := by
  funext w
  simp [unitScale]

omit [NumberField K] in
theorem unitScale_inv_unitScale (ε : (𝓞 K)ˣ) (u : InfinitePlace K → ℝ) :
    unitScale K ε⁻¹ (unitScale K ε u) = u := by
  rw [← unitScale_mul, inv_mul_cancel, unitScale_one]

/-- Translating the logarithmic coordinates by the unit lattice is the action of the units. -/
theorem torusPoint_add_logEmbedding [IsTotallyReal K] (z : logSpace K) (ε : (𝓞 K)ˣ) :
    torusPoint K (z + logEmbedding K (Additive.ofMul ε)) = unitScale K ε (torusPoint K z) := by
  funext w
  have hpos : 0 < w ((ε : 𝓞 K) : K) := Units.pos_at_place ε w
  have hmult : ∀ v : InfinitePlace K, (v.mult : ℝ) = 1 := fun v => by
    simp
  rw [torusPoint_add, unitScale_apply, torusPoint_apply K (logEmbedding K _)]
  congr 1
  by_cases hw : w = w₀
  · rw [hw, hyperplaneEmbed_self, sum_logEmbedding_component, hmult, ← hw]
    rw [neg_mul, one_mul, neg_neg, Real.exp_log hpos]
  · rw [hyperplaneEmbed_of_ne _ _ hw, logEmbedding_component, hmult, one_mul, Real.exp_log hpos]

/-- A unit-invariant function, written in logarithmic coordinates, is periodic under the unit
lattice. -/
theorem IsUnitInvariant.comp_torusPoint_add [IsTotallyReal K] {F : (InfinitePlace K → ℝ) → ℝ}
    (hF : IsUnitInvariant K F) (z : logSpace K) {g : logSpace K} (hg : g ∈ unitLattice K) :
    F (torusPoint K (g + z)) = F (torusPoint K z) := by
  obtain ⟨x, -, rfl⟩ := Submodule.mem_map.1 hg
  rw [add_comm]
  exact (congrArg F (torusPoint_add_logEmbedding K z x.toMul)).trans (hF _ _)

/-- Every point of `{u ∈ ℝ^d_{>0} | ∏ u_w = 1}` is a unit translate of `exp z` with `z` in the
fundamental domain. -/
theorem exists_mem_unitFundamentalDomain [IsTotallyReal K] {u : InfinitePlace K → ℝ}
    (hu : IsTorusPoint K u) :
    ∃ z ∈ unitFundamentalDomain K, ∃ ε : (𝓞 K)ˣ, u = unitScale K ε (torusPoint K z) := by
  set b := Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K)
  let y : logSpace K := fun w => Real.log (u w.1)
  have hy : torusPoint K y = u := by
    funext w
    rw [torusPoint_apply]
    by_cases hw : w = w₀
    · rw [hw, hyperplaneEmbed_self]
      have hsum : ∑ v, Real.log (u v) = 0 := by
        rw [← Real.log_prod (fun v _ => (hu.1 v).ne'), hu.2, Real.log_one]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
      have : -∑ j, y j = Real.log (u w₀) := by
        simp only [y]; linarith
      rw [this, Real.exp_log (hu.1 _)]
    · rw [hyperplaneEmbed_of_ne _ _ hw, Real.exp_log (hu.1 _)]
  have hmem : (ZSpan.floor b y : logSpace K) ∈ unitLattice K := by
    rw [← (basisUnitLattice K).ofZLatticeBasis_span ℝ]
    exact (ZSpan.floor b y).2
  obtain ⟨x, -, hx⟩ := Submodule.mem_map.1 hmem
  refine ⟨ZSpan.fract b y, ZSpan.fract_mem_fundamentalDomain b y, x.toMul, ?_⟩
  rw [← torusPoint_add_logEmbedding, ofMul_toMul]
  have hx' : logEmbedding K x = ZSpan.floor b y := hx
  rw [hx', ZSpan.fract_apply, sub_add_cancel, hy]

/-- Compactness of `𝕋` [KKOY, §7]: every class has a representative with all coordinates in
`[c, c⁻¹]`. -/
theorem exists_unitScale_mem_Icc [IsTotallyReal K] : ∃ c : ℝ, 0 < c ∧ ∀ u, IsTorusPoint K u →
    ∃ ε : (𝓞 K)ˣ, ∀ w, unitScale K ε u w ∈ Set.Icc c c⁻¹ := by
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded
    (Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K))).subset_closedBall 0
  set M : ℝ := Fintype.card {w : InfinitePlace K // w ≠ w₀} * R
  refine ⟨Real.exp (-M), Real.exp_pos _, fun u hu => ?_⟩
  obtain ⟨z, hz, ε, rfl⟩ := exists_mem_unitFundamentalDomain K hu
  refine ⟨ε⁻¹, fun w => ?_⟩
  rw [unitScale_inv_unitScale, torusPoint_apply, ← Real.exp_neg, neg_neg]
  have hzR : ‖z‖ ≤ R := by simpa using hR hz
  have hcoord : ∀ j, |z j| ≤ R := fun j => (norm_le_pi_norm z j).trans hzR
  have hsum : ∑ j, |z j| ≤ M := by
    simpa [M] using Finset.sum_le_card_nsmul Finset.univ (fun j => |z j|) R fun j _ => hcoord j
  have hbound : |hyperplaneEmbed w₀ z w| ≤ M := by
    by_cases hw : w = w₀
    · rw [hw, hyperplaneEmbed_self, abs_neg]
      exact (Finset.abs_sum_le_sum_abs _ _).trans hsum
    · rw [hyperplaneEmbed_of_ne _ _ hw]
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ _)).trans hsum
  rw [abs_le] at hbound
  exact ⟨Real.exp_le_exp.2 hbound.1, Real.exp_le_exp.2 hbound.2⟩

omit [NumberField K] in
theorem place_inv_unit (ε : (𝓞 K)ˣ) (w : InfinitePlace K) :
    w (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (w ((ε : 𝓞 K) : K))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]

omit [NumberField K] in
theorem IsUnitInvariant.comp_inv [IsTotallyReal K] {F : (InfinitePlace K → ℝ) → ℝ}
    (hF : IsUnitInvariant K F) : IsUnitInvariant K (fun u => F (fun w => (u w)⁻¹)) := by
  intro ε u
  have : (fun w => (unitScale K ε u w)⁻¹) = unitScale K ε⁻¹ (fun w => (u w)⁻¹) := by
    funext w
    rw [unitScale_apply, unitScale_apply, place_inv_unit, mul_inv]
  simp only [this]
  exact hF _ _

end Formalization
