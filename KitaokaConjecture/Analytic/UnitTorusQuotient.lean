/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.Torus
public import KitaokaConjecture.Analytic.UnitTorusTopology
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Haar probability on the unit torus

[KKOY, §7, p. 13]. We use the additive quotient in logarithmic coordinates. The
Haar comparison uses the same Lebesgue measure as `torusAverage`: the coordinates
at all infinite places except `w₀`, not the induced Euclidean hyperplane measure.
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory

namespace Formalization

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

private instance unitLattice_addSubgroup_countable :
    Countable ↥(unitLattice K).toAddSubgroup :=
  inferInstanceAs (Countable (unitLattice K))

/-- Haar measure normalized on the entire compact unit torus. -/
def unitTorusHaar : Measure (UnitTorus K) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (UnitTorus K))

instance unitTorusHaar_isAddHaarMeasure : (unitTorusHaar K).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

instance unitTorusHaar_isProbabilityMeasure : IsProbabilityMeasure (unitTorusHaar K) := by
  constructor
  rw [unitTorusHaar, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

private theorem isAddFundamentalDomain_unitTorus_op :
    IsAddFundamentalDomain (↥(unitLattice K).toAddSubgroup.op) (unitFundamentalDomain K)
      volume := by
  simpa only [Set.preimage_id] using
    (isAddFundamentalDomain_unitFundamentalDomain K).preimage_of_equiv
      (MeasurePreserving.id volume).quasiMeasurePreserving
      (unitLattice K).toAddSubgroup.equivOp.bijective
      (fun g z => add_comm z (g : logSpace K))

/-- The quotient map pushes the restricted Lebesgue measure to Haar measure of total mass
`regulator K`. -/
theorem unitTorus_map_restrict :
    Measure.map (unitTorusMk K) (volume.restrict (unitFundamentalDomain K)) =
      ENNReal.ofReal (regulator K) • unitTorusHaar K := by
  let μ := ENNReal.ofReal (regulator K) • unitTorusHaar K
  have : IsFiniteMeasure μ := (unitTorusHaar K).smul_finite ENNReal.ofReal_ne_top
  have : AddQuotientMeasureEqMeasurePreimage (volume : Measure (logSpace K)) μ := by
    apply IsFundamentalDomain.AddQuotientMeasureEqMeasurePreimage_AddHaarMeasure
      volume (isAddFundamentalDomain_unitTorus_op K) (V := Set.univ)
    · rw [interior_univ]
      exact Set.univ_nonempty
    · exact MeasurableSet.univ
    · simp [μ, volume_unitFundamentalDomain_eq]
    · exact (measure_lt_top μ _).ne
  exact (measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage
    volume (isAddFundamentalDomain_unitTorus_op K) μ).map_eq

/-- [KKOY, §7, p. 13]: normalized Lebesgue measure on the fundamental domain pushes forward
to Haar probability measure on the bundled unit torus. -/
theorem measurePreserving_unitTorusMk : MeasurePreserving (unitTorusMk K)
    ((ENNReal.ofReal (regulator K))⁻¹ • volume.restrict (unitFundamentalDomain K))
    (unitTorusHaar K) := by
  refine ⟨(continuous_unitTorusMk K).measurable, ?_⟩
  rw [Measure.map_smul _ (continuous_unitTorusMk K).measurable.aemeasurable,
    unitTorus_map_restrict, smul_smul, ENNReal.inv_mul_cancel,
    one_smul]
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (regulator_pos K))
  · exact ENNReal.ofReal_ne_top

/-- The Haar integral of a quotient function in the manuscript's logarithmic coordinates. -/
theorem integral_unitTorusHaar (f : UnitTorus K → ℝ)
    (hf : AEStronglyMeasurable f (unitTorusHaar K)) :
    (∫ q, f q ∂unitTorusHaar K) =
      (regulator K)⁻¹ * ∫ z in unitFundamentalDomain K, f (unitTorusMk K z) := by
  let ν := (ENNReal.ofReal (regulator K))⁻¹ • volume.restrict (unitFundamentalDomain K)
  have h := measurePreserving_unitTorusMk K
  have hmap := integral_map (μ := ν) h.measurable.aemeasurable (h.map_eq.symm ▸ hf)
  rw [h.map_eq] at hmap
  rw [hmap, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (regulator_pos K).le, smul_eq_mul]

/-- The same Haar comparison for nonnegative measurable functions. -/
theorem lintegral_unitTorusHaar (f : UnitTorus K → ENNReal)
    (hf : AEMeasurable f (unitTorusHaar K)) :
    (∫⁻ q, f q ∂unitTorusHaar K) =
      (ENNReal.ofReal (regulator K))⁻¹ *
        ∫⁻ z in unitFundamentalDomain K, f (unitTorusMk K z) := by
  let ν := (ENNReal.ofReal (regulator K))⁻¹ • volume.restrict (unitFundamentalDomain K)
  have h := measurePreserving_unitTorusMk K
  have hmap := lintegral_map' (μ := ν) (h.map_eq.symm ▸ hf) h.measurable.aemeasurable
  rw [h.map_eq] at hmap
  rw [hmap, lintegral_smul_measure, smul_eq_mul]

/-- The existing `torusAverage` integrates the descended function against Haar probability. -/
theorem torusAverage_eq_integral_unitTorusHaar [IsTotallyReal K]
    {F : (InfinitePlace K → ℝ) → ℝ} (hF : IsUnitInvariant K F)
    (hm : Measurable (F ∘ torusPoint K)) :
    torusAverage K F = ∫ q, unitTorusDescend K F hF q ∂unitTorusHaar K := by
  have hdesc : Measurable (unitTorusDescend K F hF) := measurable_unitTorusLift K _ hm
  rw [integral_unitTorusHaar K _ hdesc.aestronglyMeasurable, torusAverage_def]
  simp only [unitTorusDescend, unitTorusLift_mk, Function.comp_apply]

/-- The existing `torusLAverage` is the Haar integral of the descended nonnegative function. -/
theorem torusLAverage_eq_lintegral_unitTorusHaar {F : (InfinitePlace K → ℝ) → ENNReal}
    (hF : ∀ z g, g ∈ unitLattice K → F (torusPoint K (z + g)) = F (torusPoint K z))
    (hm : Measurable (F ∘ torusPoint K)) :
    torusLAverage K F = ∫⁻ q, unitTorusLift K (F ∘ torusPoint K) hF q ∂unitTorusHaar K := by
  rw [lintegral_unitTorusHaar K _ (measurable_unitTorusLift K hF hm).aemeasurable,
    torusLAverage_def]
  simp only [unitTorusLift_mk, Function.comp_apply]

theorem measurePreserving_unitTorusInv :
    MeasurePreserving (unitTorusInv K) (unitTorusHaar K) (unitTorusHaar K) :=
  AddMonoidHom.measurePreserving (continuous_unitTorusInv K) (surjective_unitTorusInv K) rfl

theorem measurePreserving_unitTorusNegDouble :
    MeasurePreserving (unitTorusNegDouble K) (unitTorusHaar K) (unitTorusHaar K) :=
  AddMonoidHom.measurePreserving (continuous_unitTorusNegDouble K)
    (surjective_unitTorusNegDouble K) rfl

end Formalization
