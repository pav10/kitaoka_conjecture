/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.External
public import KitaokaConjecture.BinaryForm

/-! # Splitting a classical ternary lattice representing one -/

public section

open NumberField

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace QuadLattice

section Transport

variable {L L' : Type*} [AddCommGroup L] [Module (𝓞 K) L] [AddCommGroup L'] [Module (𝓞 K) L']
  {Q : QuadraticForm (𝓞 K) L} {Q' : QuadraticForm (𝓞 K) L'}

omit [NumberField K] in
theorem Represents.of_equivalent (h : Q.Equivalent Q') {α : 𝓞 K} (hα : Represents Q α) :
    Represents Q' α := by
  obtain ⟨e⟩ := h
  obtain ⟨v, hv⟩ := hα
  exact ⟨e.toLinearEquiv v, (e.map_app v).trans hv⟩

omit [NumberField K] in
theorem PosDef.of_equivalent (h : Q.Equivalent Q') (hQ : PosDef Q) : PosDef Q' := by
  obtain ⟨e⟩ := h
  intro v hv
  have hne : e.toLinearEquiv.symm v ≠ 0 := by
    intro h0
    apply hv
    simpa using congrArg e.toLinearEquiv h0
  have := hQ _ hne
  have h2 : Q' v = Q (e.toLinearEquiv.symm v) := by
    simp
  rwa [h2]

omit [NumberField K] in
theorem polar_equivalent (e : Q.IsometryEquiv Q') (u v : L) :
    QuadraticMap.polar Q' (e.toLinearEquiv u) (e.toLinearEquiv v) = QuadraticMap.polar Q u v := by
  have h : ∀ x, Q' (e.toLinearEquiv x) = Q x := e.map_app
  unfold QuadraticMap.polar
  rw [← map_add e.toLinearEquiv u v, h, h, h]

omit [NumberField K] in
theorem IsClassical.of_equivalent (h : Q.Equivalent Q') (hQ : IsClassical Q) : IsClassical Q' := by
  obtain ⟨e⟩ := h
  intro u v
  have := polar_equivalent e (e.toLinearEquiv.symm u) (e.toLinearEquiv.symm v)
  simp only [LinearEquiv.apply_symm_apply] at this
  rw [this]
  exact hQ _ _

omit [NumberField K] in
theorem IsUniversal.of_equivalent (h : Q.Equivalent Q') (hQ : IsUniversal Q) : IsUniversal Q' :=
  fun α hα => Represents.of_equivalent h (hQ α hα)

end Transport

section Classical

variable {L : Type*} [AddCommGroup L] [Module (𝓞 K) L] {Q : QuadraticForm (𝓞 K) L}

/-- The integral bilinear form `B(u,v) = polar Q u v / 2` of a classical lattice. -/
noncomputable def bilin (hQ : IsClassical Q) : LinearMap.BilinForm (𝓞 K) L :=
  LinearMap.mk₂ (𝓞 K) (fun u v => Classical.choose (hQ u v))
    (fun u u' v => by
      apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
      rw [mul_add, ← Classical.choose_spec (hQ (u + u') v), ← Classical.choose_spec (hQ u v),
        ← Classical.choose_spec (hQ u' v)]
      exact QuadraticMap.polar_add_left Q _ _ _)
    (fun c u v => by
      apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
      rw [smul_eq_mul, mul_left_comm, ← Classical.choose_spec (hQ u v),
        ← Classical.choose_spec (hQ (c • u) v)]
      exact QuadraticMap.polar_smul_left Q _ _ _)
    (fun u v v' => by
      apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
      rw [mul_add, ← Classical.choose_spec (hQ u (v + v')), ← Classical.choose_spec (hQ u v),
        ← Classical.choose_spec (hQ u v')]
      exact QuadraticMap.polar_add_right Q _ _ _)
    (fun c u v => by
      apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
      rw [smul_eq_mul, mul_left_comm, ← Classical.choose_spec (hQ u v),
        ← Classical.choose_spec (hQ u (c • v))]
      exact QuadraticMap.polar_smul_right Q _ _ _)

theorem two_mul_bilin (hQ : IsClassical Q) (u v : L) :
    2 * bilin hQ u v = QuadraticMap.polar Q u v := by
  have := Classical.choose_spec (hQ u v)
  simpa [bilin] using this.symm

theorem bilin_self (hQ : IsClassical Q) (v : L) : bilin hQ v v = Q v := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
  rw [two_mul_bilin, QuadraticMap.polar_self, two_nsmul, two_mul]

theorem bilin_comm (hQ : IsClassical Q) (u v : L) : bilin hQ u v = bilin hQ v u := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
  rw [two_mul_bilin, two_mul_bilin, QuadraticMap.polar_comm]

end Classical

section Split

variable {L : Type*} [AddCommGroup L] [Module (𝓞 K) L] {Q : QuadraticForm (𝓞 K) L}

/-- `M = {w ∈ L : B(u,w) = 0}`. -/
noncomputable def orthComplement (hQ : IsClassical Q) (u : L) : Submodule (𝓞 K) L :=
  LinearMap.ker (bilin hQ u)

theorem mem_orthComplement (hQ : IsClassical Q) (u w : L) :
    w ∈ orthComplement hQ u ↔ bilin hQ u w = 0 := LinearMap.mem_ker

variable (hQ : IsClassical Q) {u : L} (hu : Q u = 1)
include hu

/-- `L ≃ O u ⊥ M` as modules. -/
noncomputable def splitEquiv : L ≃ₗ[𝓞 K] 𝓞 K × orthComplement hQ u :=
  LinearEquiv.ofLinearMap
    ((bilin hQ u).prod
      (LinearMap.codRestrict (orthComplement hQ u)
        (LinearMap.id - (bilin hQ u).smulRight u)
        (fun v => by
          rw [mem_orthComplement]
          simp [bilin_self hQ, hu])))
    ((LinearMap.toSpanSingleton (𝓞 K) L u).coprod (orthComplement hQ u).subtype)
    (by
      refine LinearMap.ext fun p => ?_
      obtain ⟨a, m, hm⟩ := p
      have hm' : bilin hQ u m = 0 := (mem_orthComplement hQ u m).mp hm
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp [bilin_self hQ, hu, hm']
      · simp [bilin_self hQ, hu, hm'])
    (by
      refine LinearMap.ext fun v => ?_
      simp)

theorem splitEquiv_apply (v : L) :
    splitEquiv hQ hu v = (bilin hQ u v, ⟨v - bilin hQ u v • u, by
      rw [mem_orthComplement]
      simp [bilin_self hQ, hu]⟩) := (rfl)

theorem splitEquiv_symm_apply (a : 𝓞 K) (m : orthComplement hQ u) :
    (splitEquiv hQ hu).symm (a, m) = a • u + (m : L) := (rfl)

theorem value_smul_add (a : 𝓞 K) (m : orthComplement hQ u) :
    Q (a • u + (m : L)) = a * a + Q (m : L) := by
  have hm : bilin hQ u m = 0 := (mem_orthComplement hQ u m).mp m.2
  have hp : QuadraticMap.polar Q u (m : L) = 0 := by
    rw [← two_mul_bilin hQ, hm, mul_zero]
  rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, hu, QuadraticMap.polar_smul_left, hp]
  simp

/-- A classical lattice representing `1` splits off `⟨1⟩`: `L ≅ ⟨1⟩ ⊥ M`. -/
noncomputable def isometryUnitProd :
    Q.IsometryEquiv (unit.prod (Q.comp (orthComplement hQ u).subtype)) where
  toLinearEquiv := splitEquiv hQ hu
  map_app' v := by
    obtain ⟨⟨a, m⟩, rfl⟩ := (splitEquiv hQ hu).symm.surjective v
    have h : splitEquiv hQ hu ((splitEquiv hQ hu).symm (a, m)) = (a, m) :=
      LinearEquiv.apply_symm_apply _ _
    change (unit.prod (Q.comp (orthComplement hQ u).subtype))
      (splitEquiv hQ hu ((splitEquiv hQ hu).symm (a, m))) = _
    rw [h, splitEquiv_symm_apply, value_smul_add hQ hu]
    simp [unit, QuadraticMap.prod_apply]

theorem equivalent_unit_prod :
    Q.Equivalent (unit.prod (Q.comp (orthComplement hQ u).subtype)) :=
  ⟨isometryUnitProd hQ hu⟩

omit hu in
theorem posDef_orthComplement (hpd : PosDef Q) (u : L) :
    PosDef (Q.comp (orthComplement hQ u).subtype) := by
  intro v hv
  exact hpd _ (by simpa using hv)

omit hu in
theorem isClassical_orthComplement (u : L) :
    IsClassical (Q.comp (orthComplement hQ u).subtype) := by
  intro v w
  exact hQ _ _

theorem finite_orthComplement [Module.Finite (𝓞 K) L] :
    Module.Finite (𝓞 K) (orthComplement hQ u) := by
  have : Module.Finite (𝓞 K) (𝓞 K × orthComplement hQ u) :=
    Module.Finite.equiv (splitEquiv hQ hu)
  exact Module.Finite.of_surjective (LinearMap.snd (𝓞 K) (𝓞 K) (orthComplement hQ u))
    Prod.snd_surjective

theorem finrank_eq_one_add [Module.Finite (𝓞 K) L]
    [Module.Free (𝓞 K) (orthComplement hQ u)] :
    Module.finrank (𝓞 K) L = 1 + Module.finrank (𝓞 K) (orthComplement hQ u) := by
  have := finite_orthComplement hQ hu
  rw [(splitEquiv hQ hu).finrank_eq, Module.finrank_prod, Module.finrank_self]

end Split

section Predicates

omit [NumberField K] in
theorem ExistsUniversalClassicalTernaryForm.freeLattice
    (h : ExistsUniversalClassicalTernaryForm K) : ExistsFreeUniversalClassicalTernaryLattice K := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  exact ⟨Fin 3 → 𝓞 K, inferInstance, inferInstance, inferInstance, inferInstance, Q, h1, h2,
    by simp, h3⟩

omit [NumberField K] in
theorem ExistsFreeUniversalClassicalTernaryLattice.lattice
    (h : ExistsFreeUniversalClassicalTernaryLattice K) :
    ExistsUniversalClassicalTernaryLattice K := by
  obtain ⟨L, _, _, _, _, Q, h1, h2, h3, h4⟩ := h
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Q, h1, h2, h3, h4⟩

omit [NumberField K] in
theorem ExistsUniversalClassicalTernaryForm.lattice
    (h : ExistsUniversalClassicalTernaryForm K) : ExistsUniversalClassicalTernaryLattice K :=
  h.freeLattice.lattice

omit [NumberField K] in
/-- A free universal classical ternary lattice gives a universal classical ternary form
(coordinates with respect to a basis). -/
theorem ExistsFreeUniversalClassicalTernaryLattice.form
    (h : ExistsFreeUniversalClassicalTernaryLattice K) :
    ExistsUniversalClassicalTernaryForm K := by
  obtain ⟨L, _, _, _, _, Q, h1, h2, h3, h4⟩ := h
  let b : Module.Basis (Fin 3) (𝓞 K) L := Module.finBasisOfFinrankEq (𝓞 K) L h3
  let e : L ≃ₗ[𝓞 K] (Fin 3 → 𝓞 K) := b.equivFun
  let Q' : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K) := Q.comp e.symm.toLinearMap
  have hQ : Q.Equivalent Q' := ⟨{ toLinearEquiv := e, map_app' := fun v => by simp [Q'] }⟩
  exact ⟨Q', h1.of_equivalent hQ |> fun h => h, h2.of_equivalent hQ, h4.of_equivalent hQ⟩

end Predicates

/-- A unit vector in a classical free ternary lattice has free orthogonal complement:
its complement is stably free of rank two, whereas the base has dimension at most one. -/
theorem free_orthComplement (hS : StableRangeFreeness.{u, u})
    {Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)} (hcl : IsClassical Q)
    {e : Fin 3 → 𝓞 K} (he : Q e = 1) : Module.Free (𝓞 K) (orthComplement hcl e) := by
  let M := orthComplement hcl e
  apply hS (𝓞 K) M 1 1 3 inferInstance (by decide)
  exact ⟨((LinearEquiv.refl (𝓞 K) M).prodCongr (LinearEquiv.funUnique (Fin 1) (𝓞 K) (𝓞 K))).trans
    ((LinearEquiv.prodComm (𝓞 K) M (𝓞 K)).trans (splitEquiv hcl he).symm)⟩

section Coordinates

/-- The binary quadratic polynomial `a x² + 2 b xy + d y²` with Gram matrix `[[a, b], [b, d]]`. -/
@[expose] def binaryQ (a b d x y : 𝓞 K) : 𝓞 K := a * x ^ 2 + 2 * b * x * y + d * y ^ 2

/-- The classical binary quadratic form with Gram matrix `[[a, b], [b, d]]` on `O²`. -/
@[expose] def binaryForm (a b d : 𝓞 K) : QuadraticForm (𝓞 K) (Fin 2 → 𝓞 K) :=
  Matrix.toQuadraticForm' !![a, b; b, d]

omit [NumberField K] in
theorem binaryForm_apply (a b d : 𝓞 K) (v : Fin 2 → 𝓞 K) :
    binaryForm a b d v = binaryQ a b d (v 0) (v 1) := by
  simp only [binaryForm, binaryQ, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  ring

omit [NumberField K] in
theorem isClassical_binaryForm (a b d : 𝓞 K) : IsClassical (binaryForm a b d) := by
  intro v w
  refine ⟨a * v 0 * w 0 + b * (v 0 * w 1 + v 1 * w 0) + d * v 1 * w 1, ?_⟩
  simp only [QuadraticMap.polar, binaryForm_apply, binaryQ, Pi.add_apply]
  ring

theorem exists_realEmbedding (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] :
    Nonempty (K →+* ℝ) := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  exact ⟨(IsTotallyReal.complexEmbedding_isReal φ).embedding⟩

theorem Pos.ne_zero [IsTotallyReal K] {x : 𝓞 K} (hx : Pos x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨σ⟩ := exists_realEmbedding K
  have := hx σ
  simp at this

omit [NumberField K] in
theorem pos_one : Pos (1 : 𝓞 K) := fun σ => by simp

omit [NumberField K] in
theorem Pos.of_mul_left {a x : 𝓞 K} (ha : Pos a) (h : Pos (a * x)) : Pos x := by
  intro σ
  have h1 := h σ
  have h2 := ha σ
  push_cast at h1
  rw [map_mul] at h1
  by_contra hx
  exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h2.le (not_lt.mp hx)))

omit [NumberField K] in
theorem Pos.mul {a x : 𝓞 K} (ha : Pos a) (hx : Pos x) : Pos (a * x) := by
  intro σ
  have h1 := ha σ
  have h2 := hx σ
  push_cast
  rw [map_mul]
  exact mul_pos h1 h2

/-- The determinant of a positive definite binary form is totally positive. -/
theorem pos_det_of_posDef [IsTotallyReal K] {a b d : 𝓞 K}
    (h : ∀ x y : 𝓞 K, (x ≠ 0 ∨ y ≠ 0) → Pos (binaryQ a b d x y)) : Pos (a * d - b ^ 2) := by
  have ha : Pos a := by simpa [binaryQ] using h 1 0 (Or.inl one_ne_zero)
  have h2 := h (-b) a (Or.inr (QuadLattice.Pos.ne_zero ha))
  have : binaryQ a b d (-b) a = a * (a * d - b ^ 2) := by simp only [binaryQ]; ring
  rw [this] at h2
  exact QuadLattice.Pos.of_mul_left ha h2

omit [NumberField K] in
theorem unit_prod_apply {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    (Q₀ : QuadraticForm (𝓞 K) M) (p : 𝓞 K × M) : (unit.prod Q₀) p = p.1 ^ 2 + Q₀ p.2 := by
  rw [QuadraticMap.prod_apply, unit, QuadraticMap.sq_apply, sq]

omit [NumberField K] in
theorem represents_unit_prod_iff {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    (Q₀ : QuadraticForm (𝓞 K) M) (α : 𝓞 K) :
    Represents (unit.prod Q₀) α ↔ ∃ (X : 𝓞 K) (v : M), α = X ^ 2 + Q₀ v := by
  constructor
  · rintro ⟨⟨X, v⟩, h⟩
    refine ⟨X, v, ?_⟩
    rw [unit_prod_apply] at h
    rw [← h]
  · rintro ⟨X, v, h⟩
    refine ⟨(X, v), ?_⟩
    rw [unit_prod_apply]
    exact h.symm

/-- **Split coordinates.**  If a classical positive definite ternary form over `O` represents
every totally positive integer then, after a change of variables, it is
`x² + a y² + 2 b yz + d z²` with `a, d, Δ = a d - b²` totally positive, the binary part is
positive definite, and `Δ = c² + Q₀(f)` for some `c ∈ O`, `f ∈ O²` (with `Q₀ = binaryQ a b d`).
Moreover every totally positive `α` is `X² + Q₀(f)`.  This uses `StableRangeFreeness` only to
see that the complement `M` of `⟨1⟩` is free. -/
theorem exists_split_coordinates [IsTotallyReal K] (hS : StableRangeFreeness.{u, u})
    {Q : QuadraticForm (𝓞 K) (Fin 3 → 𝓞 K)} (hpd : PosDef Q) (hcl : IsClassical Q)
    (huniv : IsUniversal Q) :
    ∃ a b d : 𝓞 K, Pos a ∧ Pos d ∧ Pos (a * d - b ^ 2) ∧
      (∀ x y : 𝓞 K, (x ≠ 0 ∨ y ≠ 0) → Pos (binaryQ a b d x y)) ∧
      Q.Equivalent (unit.prod (binaryForm a b d)) ∧
      (∀ α : 𝓞 K, Pos α → ∃ X x y : 𝓞 K, α = X ^ 2 + binaryQ a b d x y) ∧
      ∃ c f₀ f₁ : 𝓞 K, a * d - b ^ 2 = c ^ 2 + binaryQ a b d f₀ f₁ := by
  obtain ⟨u, hu⟩ := huniv 1 pos_one
  have : Module.Finite (𝓞 K) (orthComplement hcl u) := finite_orthComplement hcl hu
  have : Module.Free (𝓞 K) (orthComplement hcl u) := free_orthComplement hS hcl hu
  have hrank : Module.finrank (𝓞 K) (orthComplement hcl u) = 2 := by
    have := finrank_eq_one_add hcl hu
    simp at this
    omega
  let bM := Module.finBasisOfFinrankEq (𝓞 K) (orthComplement hcl u) hrank
  let Q₀ : QuadraticForm (𝓞 K) (orthComplement hcl u) := Q.comp (orthComplement hcl u).subtype
  let Q₂ : QuadraticForm (𝓞 K) (Fin 2 → 𝓞 K) := Q₀.comp bM.equivFun.symm.toLinearMap
  have e1 : Q.Equivalent (unit.prod Q₀) := equivalent_unit_prod hcl hu
  have e2 : (unit.prod Q₀).Equivalent (unit.prod Q₂) :=
    ⟨{ toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.refl (𝓞 K) (𝓞 K)) bM.equivFun
       map_app' := fun p => by
        obtain ⟨a, m⟩ := p
        simp [unit, Q₂, QuadraticMap.prod_apply] }⟩
  have e12 := e1.trans e2
  set v₀ : Fin 3 → 𝓞 K := (bM 0 : Fin 3 → 𝓞 K) with hv₀
  set v₁ : Fin 3 → 𝓞 K := (bM 1 : Fin 3 → 𝓞 K) with hv₁
  have hQ₂ : Q₂ = binaryForm (Q v₀) (bilin hcl v₀ v₁) (Q v₁) := by
    refine QuadraticMap.ext fun x => ?_
    rw [binaryForm_apply]
    have hx : ((bM.equivFun.symm x : orthComplement hcl u) : Fin 3 → 𝓞 K) =
        x 0 • v₀ + x 1 • v₁ := by
      simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hv₀, hv₁]
    change Q ((bM.equivFun.symm x : orthComplement hcl u) : Fin 3 → 𝓞 K) = _
    rw [hx, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, ← two_mul_bilin hcl]
    simp only [binaryQ, smul_eq_mul]
    ring
  have hposQ₂ : PosDef Q₂ := by
    intro v hv
    exact posDef_orthComplement hcl hpd u (bM.equivFun.symm v)
      (bM.equivFun.symm.map_ne_zero_iff.mpr hv)
  rw [hQ₂] at hposQ₂ e12
  have hpos : ∀ x y : 𝓞 K, (x ≠ 0 ∨ y ≠ 0) → Pos (binaryQ (Q v₀) (bilin hcl v₀ v₁) (Q v₁) x y) := by
    intro x y hxy
    have := hposQ₂ ![x, y] (by
      intro h0
      rcases hxy with hx | hy
      · exact hx (by simpa using congrFun h0 0)
      · exact hy (by simpa using congrFun h0 1))
    simpa [binaryForm_apply] using this
  have hΔ := pos_det_of_posDef hpos
  have hrep : ∀ α : 𝓞 K, Pos α → ∃ X x y : 𝓞 K,
      α = X ^ 2 + binaryQ (Q v₀) (bilin hcl v₀ v₁) (Q v₁) x y := by
    intro α hα
    obtain ⟨X, v, h⟩ := (represents_unit_prod_iff _ α).mp
      (Represents.of_equivalent e12 (huniv α hα))
    exact ⟨X, v 0, v 1, by rw [h, binaryForm_apply]⟩
  refine ⟨_, _, _, ?_, ?_, hΔ, hpos, e12, hrep, ?_⟩
  · simpa [binaryQ] using hpos 1 0 (Or.inl one_ne_zero)
  · simpa [binaryQ] using hpos 0 1 (Or.inr one_ne_zero)
  · obtain ⟨c, f₀, f₁, h⟩ := hrep _ hΔ
    exact ⟨c, f₀, f₁, h⟩

end Coordinates

end QuadLattice

end Formalization
