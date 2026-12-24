/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.UnitTorusGeometry
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The unit torus as a compact group

[KKOY, §7, p. 13]. The additive quotient by the logarithmic unit lattice is
compact. Periodic functions descend to this quotient, and the multiplicative
inversion and inverse square maps become surjective continuous endomorphisms.
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem

namespace Formalization

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-- The unit torus in logarithmic coordinates. -/
abbrev UnitTorus := logSpace K ⧸ (unitLattice K).toAddSubgroup

/-- The quotient homomorphism from the logarithmic coordinate space. -/
@[expose] def unitTorusMk : logSpace K →+ UnitTorus K := QuotientAddGroup.mk' _

theorem continuous_unitTorusMk : Continuous (unitTorusMk K) :=
  QuotientAddGroup.continuous_mk

theorem surjective_unitTorusMk : Function.Surjective (unitTorusMk K) :=
  QuotientAddGroup.mk'_surjective _

private instance unitLattice_addSubgroup_discrete :
    DiscreteTopology ↥(unitLattice K).toAddSubgroup :=
  inferInstanceAs (DiscreteTopology (unitLattice K))

instance unitLattice_isClosed :
    IsClosed ((unitLattice K).toAddSubgroup : Set (logSpace K)) :=
  AddSubgroup.isClosed_of_discreteTopology (U := (unitLattice K).toAddSubgroup)

private def unitTorusBasis :=
  Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K)

private theorem exists_basisDomain_unitTorusMk (q : UnitTorus K) :
    ∃ z ∈ ZSpan.fundamentalDomain (unitTorusBasis K), unitTorusMk K z = q := by
  obtain ⟨x, rfl⟩ := surjective_unitTorusMk K q
  let b := unitTorusBasis K
  refine ⟨ZSpan.fract b x, ZSpan.fract_mem_fundamentalDomain b x, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change ZSpan.fract b x - x ∈ unitLattice K
  rw [ZSpan.fract_apply, sub_right_comm, sub_self, zero_sub, neg_mem_iff,
    ← (basisUnitLattice K).ofZLatticeBasis_span ℝ]
  exact (ZSpan.floor b x).2

/-- [KKOY, §7, p. 13]: the logarithmic unit torus is compact. -/
instance unitTorus_compactSpace : CompactSpace (UnitTorus K) := by
  have hc := (ZSpan.fundamentalDomain_isBounded (unitTorusBasis K)).isCompact_closure.image
    (continuous_unitTorusMk K)
  have he : unitTorusMk K '' closure (ZSpan.fundamentalDomain (unitTorusBasis K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨z, hz, rfl⟩ := exists_basisDomain_unitTorusMk K q
    exact ⟨z, subset_closure hz, rfl⟩
  exact ⟨he ▸ hc⟩

/-- A unit-lattice-periodic function is constant on the logarithmic quotient classes. -/
theorem eq_of_unitLattice_leftRel {α : Type*} (f : logSpace K → α)
    (hf : ∀ z g, g ∈ unitLattice K → f (z + g) = f z)
    (x y : logSpace K) (h : QuotientAddGroup.leftRel (unitLattice K).toAddSubgroup x y) :
    f x = f y := by
  have hg : -x + y ∈ unitLattice K := QuotientAddGroup.leftRel_apply.mp h
  simpa only [← add_assoc, add_neg_cancel, zero_add] using (hf x (-x + y) hg).symm

/-- A periodic function of the logarithmic coordinates descends to the bundled torus. -/
@[expose] def unitTorusLift {α : Type*} (f : logSpace K → α)
    (hf : ∀ z g, g ∈ unitLattice K → f (z + g) = f z) : UnitTorus K → α :=
  fun q => Quotient.liftOn' q f (eq_of_unitLattice_leftRel K f hf)

@[simp] theorem unitTorusLift_mk {α : Type*} (f : logSpace K → α) (hf)
    (z : logSpace K) : unitTorusLift K f hf (unitTorusMk K z) = f z := by
  unfold unitTorusLift unitTorusMk
  exact QuotientAddGroup.quotient_liftOn_mk _ _ _

theorem measurable_unitTorusLift {α : Type*} [MeasurableSpace α] {f : logSpace K → α}
    (hf : ∀ z g, g ∈ unitLattice K → f (z + g) = f z) (hm : Measurable f) :
    Measurable (unitTorusLift K f hf) := by
  apply QuotientAddGroup.measurable_from_quotient.mpr
  change Measurable fun z => unitTorusLift K f hf (unitTorusMk K z)
  simpa only [unitTorusLift_mk] using hm

/-- For a totally real field the quotient relation is exactly the unit action on the
positive product-one tuples. -/
theorem unitTorusMk_eq_iff [IsTotallyReal K] (x y : logSpace K) :
    unitTorusMk K x = unitTorusMk K y ↔
      ∃ ε : (𝓞 K)ˣ, torusPoint K x = unitScale K ε (torusPoint K y) := by
  rw [show (unitTorusMk K x = unitTorusMk K y) ↔ x - y ∈ unitLattice K from
    QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := Submodule.mem_map.1 h
    change logEmbedding K u = x - y at hu
    refine ⟨u.toMul, ?_⟩
    rw [← torusPoint_add_logEmbedding, ofMul_toMul, hu, add_sub_cancel]
  · rintro ⟨ε, hε⟩
    rw [← torusPoint_add_logEmbedding] at hε
    have hx : x = y + logEmbedding K (Additive.ofMul ε) := by
      ext w
      have hw := congrFun hε w.1
      simpa only [torusPoint_apply, hyperplaneEmbed_of_ne _ _ w.2, Real.exp_eq_exp] using hw
    rw [hx, add_sub_cancel_left]
    exact Submodule.mem_map_of_mem Submodule.mem_top

/-- The logarithmic pullback of a unit-invariant function is periodic for the unit lattice. -/
theorem IsUnitInvariant.torusPoint_periodic [IsTotallyReal K]
    {F : (InfinitePlace K → ℝ) → ℝ} (hF : IsUnitInvariant K F)
    (z g : logSpace K) (hg : g ∈ unitLattice K) :
    (F ∘ torusPoint K) (z + g) = (F ∘ torusPoint K) z := by
  rw [add_comm]
  exact IsUnitInvariant.comp_torusPoint_add K hF z hg

/-- A unit-invariant tuple function viewed on the bundled torus. -/
@[expose] def unitTorusDescend [IsTotallyReal K] (F : (InfinitePlace K → ℝ) → ℝ)
    (hF : IsUnitInvariant K F) : UnitTorus K → ℝ :=
  unitTorusLift K (F ∘ torusPoint K) (IsUnitInvariant.torusPoint_periodic K hF)

/-- Inversion in multiplicative coordinates. -/
@[expose] def unitTorusInv : UnitTorus K →+ UnitTorus K := negAddMonoidHom

/-- The inverse square map in multiplicative coordinates. -/
@[expose] def unitTorusNegDouble : UnitTorus K →+ UnitTorus K :=
  -(AddMonoidHom.id _ + AddMonoidHom.id _)

@[simp] theorem unitTorusInv_mk (z : logSpace K) :
    unitTorusInv K (unitTorusMk K z) = unitTorusMk K (-z) :=
  (map_neg (unitTorusMk K) z).symm

@[simp] theorem unitTorusNegDouble_mk (z : logSpace K) :
    unitTorusNegDouble K (unitTorusMk K z) = unitTorusMk K (-((2 : ℝ) • z)) := by
  simp [unitTorusNegDouble, two_smul]

theorem continuous_unitTorusInv : Continuous (unitTorusInv K) := continuous_neg

theorem continuous_unitTorusNegDouble : Continuous (unitTorusNegDouble K) :=
  (continuous_id.add continuous_id).neg

theorem surjective_unitTorusInv : Function.Surjective (unitTorusInv K) :=
  fun q => ⟨-q, neg_neg q⟩

theorem surjective_unitTorusNegDouble : Function.Surjective (unitTorusNegDouble K) := by
  intro q
  obtain ⟨z, rfl⟩ := surjective_unitTorusMk K q
  refine ⟨unitTorusMk K ((-(1 / 2) : ℝ) • z), ?_⟩
  change -(unitTorusMk K _ + unitTorusMk K _) = unitTorusMk K z
  rw [← map_add, ← map_neg, ← add_smul, ← neg_smul]
  norm_num

end Formalization
