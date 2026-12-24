/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.UnitTorusGeometry
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.NumberTheory.NumberField.Units.Regulator

/-!
# The compact torus `𝕋` and its Haar average

Section 7 of [KKOY]: for a totally real field `K` of degree `d`, the group
`𝕋 = {u ∈ ℝ^d_{>0} | u₁ ⋯ u_d = 1} / {(|σ₁ ε|, …, |σ_d ε|) | ε ∈ U}` is compact. In the
coordinates `z_i = log u_i` it is `ℝ^d_0` modulo the image of the units under the logarithmic
embedding, whose covolume is the regulator. We index the real embeddings by the infinite places
`w` of `K` (all real), write `realEmbedding K w` for the embedding at `w`, and use Mathlib's
logarithmic embedding `NumberField.Units.logEmbedding`, whose coordinates are the places `w ≠ w₀`.

A function on `𝕋` is a function `F : (InfinitePlace K → ℝ) → ℝ` of `u`, evaluated at points with
`u_w > 0` and `∏ u_w = 1` and invariant under `u ↦ (u_w |σ_w ε|)_w` (`IsUnitInvariant`). Its
average `torusAverage K F` is the integral against the Haar probability measure, i.e.
`Reg_K⁻¹ ∫ F(exp z) dz` over a fundamental domain of the unit lattice.
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory

namespace Formalization

attribute [local instance] Classical.propDecidable

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The average `av F` of a function on `𝕋` with respect to the Haar probability measure:
`Reg_K⁻¹ ∫ F(exp z) dz` over a fundamental domain of the unit lattice [KKOY, §7]. -/
def torusAverage (F : (InfinitePlace K → ℝ) → ℝ) : ℝ :=
  (regulator K)⁻¹ * ∫ z in unitFundamentalDomain K, F (torusPoint K z)

theorem torusAverage_def (F : (InfinitePlace K → ℝ) → ℝ) :
    torusAverage K F = (regulator K)⁻¹ * ∫ z in unitFundamentalDomain K, F (torusPoint K z) :=
  (rfl)

/-- The average `av F ∈ [0, ∞]` of a nonnegative function on `𝕋`; used for Tonelli-type
identities such as [KKOY, Lemma 7.2]. -/
def torusLAverage (F : (InfinitePlace K → ℝ) → ENNReal) : ENNReal :=
  (ENNReal.ofReal (regulator K))⁻¹ * ∫⁻ z in unitFundamentalDomain K, F (torusPoint K z)

theorem torusLAverage_def (F : (InfinitePlace K → ℝ) → ENNReal) :
    torusLAverage K F =
      (ENNReal.ofReal (regulator K))⁻¹ * ∫⁻ z in unitFundamentalDomain K, F (torusPoint K z) :=
  (rfl)

theorem measurableSet_unitFundamentalDomain : MeasurableSet (unitFundamentalDomain K) :=
  ZSpan.fundamentalDomain_measurableSet _

/-- The unit lattice acts on `logSpace K` by translations preserving Lebesgue measure. -/
instance instVAddInvariantMeasureSubtypeLogSpaceMemSubmoduleIntUnitLatticeVolume_kitaokaConjecture :
    VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
  inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)

theorem isAddFundamentalDomain_unitFundamentalDomain :
    IsAddFundamentalDomain (unitLattice K) (unitFundamentalDomain K) volume :=
  ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume

theorem volume_unitFundamentalDomain :
    volume.real (unitFundamentalDomain K) = regulator K := by
  rw [regulator, ZLattice.covolume_eq_measure_fundamentalDomain (unitLattice K) volume
    (isAddFundamentalDomain_unitFundamentalDomain K)]

theorem volume_unitFundamentalDomain_lt_top : volume (unitFundamentalDomain K) < ⊤ :=
  (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

theorem volume_unitFundamentalDomain_eq :
    volume (unitFundamentalDomain K) = ENNReal.ofReal (regulator K) := by
  rw [← volume_unitFundamentalDomain, measureReal_def,
    ENNReal.ofReal_toReal (volume_unitFundamentalDomain_lt_top K).ne]

theorem torusAverage_const (c : ℝ) : torusAverage K (fun _ => c) = c := by
  rw [torusAverage, setIntegral_const, volume_unitFundamentalDomain, smul_eq_mul,
    inv_mul_cancel_left₀ (regulator_ne_zero K)]

/-- A function whose average is less than `c` takes a value less than `c` on `𝕋`. -/
theorem exists_isTorusPoint_lt_of_torusAverage_lt {F : (InfinitePlace K → ℝ) → ℝ}
    (hF : MeasureTheory.IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K))
    {c : ℝ} (h : torusAverage K F < c) : ∃ u, IsTorusPoint K u ∧ F u < c := by
  by_contra hcon
  push Not at hcon
  have hle : c * regulator K ≤ ∫ z in unitFundamentalDomain K, F (torusPoint K z) := by
    rw [← volume_unitFundamentalDomain]
    exact setIntegral_ge_of_const_le_real (measurableSet_unitFundamentalDomain K)
      (volume_unitFundamentalDomain_lt_top K).ne
      (fun z _ => hcon _ (isTorusPoint_torusPoint K z)) hF
  have : c ≤ torusAverage K F := by
    rw [torusAverage, le_inv_mul_iff₀ (regulator_pos K), mul_comm]
    exact hle
  exact (lt_irrefl _ (h.trans_le this))

section Averages

variable {K}

theorem torusAverage_congr {F G : (InfinitePlace K → ℝ) → ℝ}
    (h : ∀ u, IsTorusPoint K u → F u = G u) : torusAverage K F = torusAverage K G := by
  simp only [torusAverage, fun z => h _ (isTorusPoint_torusPoint K z)]

theorem torusLAverage_congr {F G : (InfinitePlace K → ℝ) → ENNReal}
    (h : ∀ u, IsTorusPoint K u → F u = G u) : torusLAverage K F = torusLAverage K G := by
  simp only [torusLAverage, fun z => h _ (isTorusPoint_torusPoint K z)]

theorem torusAverage_add {F G : (InfinitePlace K → ℝ) → ℝ}
    (hF : IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K))
    (hG : IntegrableOn (fun z => G (torusPoint K z)) (unitFundamentalDomain K)) :
    torusAverage K (fun u => F u + G u) = torusAverage K F + torusAverage K G := by
  simp only [torusAverage, integral_add hF hG, mul_add]

theorem torusAverage_sub {F G : (InfinitePlace K → ℝ) → ℝ}
    (hF : IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K))
    (hG : IntegrableOn (fun z => G (torusPoint K z)) (unitFundamentalDomain K)) :
    torusAverage K (fun u => F u - G u) = torusAverage K F - torusAverage K G := by
  simp only [torusAverage, integral_sub hF hG, mul_sub]

theorem torusAverage_const_mul (c : ℝ) (F : (InfinitePlace K → ℝ) → ℝ) :
    torusAverage K (fun u => c * F u) = c * torusAverage K F := by
  simp only [torusAverage, integral_const_mul]
  ring

theorem torusAverage_mono {F G : (InfinitePlace K → ℝ) → ℝ}
    (hF : IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K))
    (hG : IntegrableOn (fun z => G (torusPoint K z)) (unitFundamentalDomain K))
    (h : ∀ u, IsTorusPoint K u → F u ≤ G u) : torusAverage K F ≤ torusAverage K G :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hF hG (measurableSet_unitFundamentalDomain K)
      fun z _ => h _ (isTorusPoint_torusPoint K z))
    (inv_nonneg.2 (regulator_pos K).le)

theorem torusAverage_nonneg {F : (InfinitePlace K → ℝ) → ℝ}
    (h : ∀ u, IsTorusPoint K u → 0 ≤ F u) : 0 ≤ torusAverage K F :=
  mul_nonneg (inv_nonneg.2 (regulator_pos K).le)
    (setIntegral_nonneg (measurableSet_unitFundamentalDomain K)
      fun z _ => h _ (isTorusPoint_torusPoint K z))

/-- A bounded measurable function is integrable over `𝕋`. -/
theorem integrableOn_torusPoint_of_bounded {F : (InfinitePlace K → ℝ) → ℝ} (hm : Measurable F)
    {C : ℝ} (hC : ∀ u, IsTorusPoint K u → |F u| ≤ C) :
    IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K) :=
  Measure.integrableOn_of_bounded (volume_unitFundamentalDomain_lt_top K).ne
    (hm.comp (measurable_torusPoint K)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using hC _ (isTorusPoint_torusPoint K z))

/-- For a nonnegative integrable function, the `[0, ∞]`-valued average is the real average. -/
theorem torusLAverage_ofReal {F : (InfinitePlace K → ℝ) → ℝ}
    (hF : IntegrableOn (fun z => F (torusPoint K z)) (unitFundamentalDomain K))
    (h0 : ∀ u, IsTorusPoint K u → 0 ≤ F u) :
    torusLAverage K (fun u => ENNReal.ofReal (F u)) = ENNReal.ofReal (torusAverage K F) := by
  rw [torusLAverage, torusAverage, ENNReal.ofReal_mul (inv_nonneg.2 (regulator_pos K).le),
    ENNReal.ofReal_inv_of_pos (regulator_pos K), ofReal_integral_eq_lintegral_ofReal hF
      (Filter.Eventually.of_forall fun z => h0 _ (isTorusPoint_torusPoint K z))]

end Averages

section Doubling

open scoped Pointwise

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Finite ι]

/-- If `G` is periodic under the lattice spanned by a basis `b`, then `∫_F G(2x) dx = ∫_F G(x) dx`
over the fundamental domain `F` of `b`: the doubled domain `2F` is the disjoint union of the
`2^n` translates of `F` by the lattice vectors `∑ v_i b_i` with `v_i ∈ {0, 1}`, and the dilation
`x ↦ 2x` multiplies volumes by `2^n`. -/
theorem setIntegral_fundamentalDomain_comp_two_smul (b : Module.Basis ι ℝ E) {G : E → ℝ}
    (hG : ∀ g ∈ Submodule.span ℤ (Set.range b), ∀ x, G (g + x) = G x) :
    ∫ x in ZSpan.fundamentalDomain b, G ((2 : ℝ) • x) ∂μ =
      ∫ x in ZSpan.fundamentalDomain b, G x ∂μ := by
  classical
  have := Fintype.ofFinite ι
  set F := ZSpan.fundamentalDomain b with hFdef
  let ℓ : (ι → Fin 2) → E := fun v => b.equivFun.symm fun i => ((v i : ℕ) : ℝ)
  have hℓ : ∀ v, ℓ v ∈ Submodule.span ℤ (Set.range b) := fun v => by
    simp only [ℓ, Module.Basis.equivFun_symm_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hrepr : ∀ v i, b.repr (ℓ v) i = ((v i : ℕ) : ℝ) := fun v i => by
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  let P : (ι → Fin 2) → Set E := fun v => (fun x => x - ℓ v) ⁻¹' F
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  have hP : ∀ v, MeasurableSet (P v) := fun v => measurable_sub_const _ hFm
  have hmemP : ∀ v y, y ∈ P v ↔ ∀ i, b.repr y i - (v i : ℕ) ∈ Set.Ico (0 : ℝ) 1 := fun v y => by
    simp only [P, Set.mem_preimage, hFdef, ZSpan.mem_fundamentalDomain, map_sub,
      Finsupp.coe_sub, Pi.sub_apply, hrepr]
  have hpre : ∀ v, (fun x => x + ℓ v) ⁻¹' P v = F := fun v => by
    ext x
    simp [P]
  have hper : ∀ v, G ∘ (fun x => x + ℓ v) = G := fun v => funext fun x => by
    simp only [Function.comp, add_comm x]
    exact hG _ (hℓ v) x
  have hint : ∀ v, ∫ x in P v, G x ∂μ = ∫ x in F, G x ∂μ := fun v => by
    rw [← (measurePreserving_add_right μ (ℓ v)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) G (P v), hpre]
    exact congrArg (fun f => ∫ x in F, f x ∂μ) (hper v)
  have hiff : ∀ v, IntegrableOn G (P v) μ ↔ IntegrableOn G F μ := fun v => by
    rw [← (measurePreserving_add_right μ (ℓ v)).integrableOn_comp_preimage
      (measurableEmbedding_addRight _), hpre, hper]
  have hv1 : ∀ (v : ι → Fin 2) i, ((v i : ℕ) : ℝ) ≤ 1 := fun v i => by
    exact_mod_cast Nat.lt_succ_iff.1 (v i).isLt
  have h2F : (2 : ℝ) • F = ⋃ v, P v := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero, Set.mem_iUnion]
    simp only [hFdef, ZSpan.mem_fundamentalDomain, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Set.mem_Ico, hmemP]
    constructor
    · intro h
      refine ⟨fun i => if b.repr y i < 1 then 0 else 1, fun i => ?_⟩
      have h1 := h i
      rcases lt_or_ge (b.repr y i) 1 with hlt | hlt
      · simp only [hlt, ↓reduceIte, Fin.val_zero, Nat.cast_zero, sub_zero, and_true]
        linarith
      · simp only [not_lt.2 hlt, ↓reduceIte, Fin.val_one, Nat.cast_one]
        constructor <;> linarith
    · rintro ⟨v, hv⟩ i
      have h1 := hv i
      have h2 := hv1 v i
      have h3 : (0 : ℝ) ≤ (v i : ℕ) := Nat.cast_nonneg _
      constructor <;> linarith
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro v v' hne
    refine Set.disjoint_left.2 fun y hy hy' => hne (funext fun i => Fin.ext ?_)
    have h1 := ((hmemP v y).1 hy) i
    have h2 := ((hmemP v' y).1 hy') i
    have ha : ((v i : ℕ) : ℝ) < (v' i : ℕ) + 1 := by linarith [h1.1, h2.2]
    have hb : ((v' i : ℕ) : ℝ) < (v i : ℕ) + 1 := by linarith [h2.1, h1.2]
    have ha' : (v i : ℕ) < (v' i : ℕ) + 1 := by exact_mod_cast ha
    have hb' : (v' i : ℕ) < (v i : ℕ) + 1 := by exact_mod_cast hb
    omega
  have hcard : (2 : ℝ) ^ Module.finrank ℝ E = Fintype.card (ι → Fin 2) := by
    simp [Module.finrank_eq_card_basis b]
  rw [Measure.setIntegral_comp_smul_of_pos μ G F two_pos, h2F]
  by_cases hGF : IntegrableOn G F μ
  · rw [integral_iUnion_fintype hP hdisj fun v => (hiff v).2 hGF]
    simp only [hint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, hcard]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · have hsub : F ⊆ ⋃ v, P v := by
      rw [← h2F]
      intro x hx
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
      simp only [hFdef, ZSpan.mem_fundamentalDomain, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Set.mem_Ico] at hx ⊢
      exact fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    rw [integral_undef hGF, integral_undef fun h => hGF (IntegrableOn.mono_set h hsub), smul_zero]

end Doubling

/-- `av_u F(u⁻¹) = av_u F(u)` [KKOY, §7]. -/
theorem torusAverage_comp_inv [IsTotallyReal K] {F : (InfinitePlace K → ℝ) → ℝ}
    (hF : IsUnitInvariant K F) (_hm : Measurable F) :
    torusAverage K (fun u => F (fun w => (u w)⁻¹)) = torusAverage K F := by
  simp only [torusAverage]
  congr 1
  have hneg : ∀ z, (fun w => (torusPoint K z w)⁻¹) = torusPoint K (-z) := fun z =>
    funext fun w => (torusPoint_neg K z w).symm
  simp only [hneg]
  set G : logSpace K → ℝ := fun z => F (torusPoint K z)
  have h1 :=
    (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      measurableEmbedding_neg G (Neg.neg ⁻¹' unitFundamentalDomain K)
  have hpp : (Neg.neg ⁻¹' (Neg.neg ⁻¹' unitFundamentalDomain K) : Set (logSpace K)) =
      unitFundamentalDomain K := by
    ext; simp
  rw [hpp] at h1
  change ∫ z in unitFundamentalDomain K, G (-z) = ∫ z in unitFundamentalDomain K, G z
  rw [h1]
  have h2 : IsAddFundamentalDomain (unitLattice K) (Neg.neg ⁻¹' unitFundamentalDomain K) volume :=
    (isAddFundamentalDomain_unitFundamentalDomain K).preimage_of_equiv
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving (e := Neg.neg)
      neg_bijective fun g x => by
        change -(((-g : unitLattice K) : logSpace K) + x) = (g : logSpace K) + -x
        rw [Submodule.coe_neg, neg_add, neg_neg]
  exact h2.setIntegral_eq (isAddFundamentalDomain_unitFundamentalDomain K)
    fun g x => hF.comp_torusPoint_add K x g.2

/-- `av_u F(u⁻²) = av_u F(u)` [KKOY, §7]. -/
theorem torusAverage_comp_inv_sq [IsTotallyReal K] {F : (InfinitePlace K → ℝ) → ℝ}
    (hF : IsUnitInvariant K F) (hm : Measurable F) :
    torusAverage K (fun u => F (fun w => (u w ^ 2)⁻¹)) = torusAverage K F := by
  set H : (InfinitePlace K → ℝ) → ℝ := fun u => F (fun w => (u w)⁻¹) with hH
  have hHinv : IsUnitInvariant K H := hF.comp_inv K
  rw [← torusAverage_comp_inv K hF hm]
  simp only [torusAverage]
  congr 1
  have hsq : ∀ z, (fun w => (torusPoint K z w ^ 2)⁻¹) =
      fun w => (torusPoint K ((2 : ℝ) • z) w)⁻¹ := fun z => funext fun w => by
    rw [torusPoint_two_smul]
  simp only [hsq]
  change ∫ z in unitFundamentalDomain K, H (torusPoint K ((2 : ℝ) • z)) =
    ∫ z in unitFundamentalDomain K, H (torusPoint K z)
  refine setIntegral_fundamentalDomain_comp_two_smul (volume : Measure (logSpace K))
    (Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K))
    (G := fun z => H (torusPoint K z)) fun g hg x => ?_
  rw [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at hg
  exact hHinv.comp_torusPoint_add K x hg

end Formalization
