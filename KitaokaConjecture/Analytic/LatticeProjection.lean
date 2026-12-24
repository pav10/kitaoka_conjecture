/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.LatticeCovolume

/-!
# A lattice, its intersection with a subspace and its orthogonal projection

Let `L` be a full lattice in a finite-dimensional real inner product space `E` and let `V` be a
subspace such that `L ∩ V` spans `V`. Then `L ∩ V` is a full lattice in `V`, the orthogonal
projection `π(L)` of `L` onto `Vᗮ` is a full lattice in `Vᗮ`, and
`vol(L) = vol(L ∩ V) vol(π(L))` (`covolume_eq_covolume_inter_mul_covolume_proj`). This is the
covolume identity behind [KKOY, Lemma 7.1(b)].

The proof lifts a `ℤ`-basis of `π(L)` to `L` and adds a `ℤ`-basis of `L ∩ V`; in an orthonormal
basis adapted to `E = V ⊕ Vᗮ` the resulting basis of `L` has a block triangular matrix.
-/

public section

noncomputable section

open MeasureTheory Module

namespace Formalization

namespace EuclideanLattice

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) (V : Submodule ℝ E)

/-- `L ∩ V` as a `ℤ`-submodule of `V`. -/
def inter : Submodule ℤ V := L.comap ((V.subtype).restrictScalars ℤ)

/-- The orthogonal projection `π(L)` of `L` onto `Vᗮ`. -/
def proj : Submodule ℤ Vᗮ :=
  L.map ((Vᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Vᗮ).restrictScalars ℤ)

omit [FiniteDimensional ℝ E] in
theorem mem_inter {v : V} : v ∈ inter L V ↔ (v : E) ∈ L := Iff.rfl

theorem mem_proj {z : Vᗮ} : z ∈ proj L V ↔ ∃ x ∈ L, Vᗮ.orthogonalProjectionOnto x = z :=
  Iff.rfl

instance instDiscreteTopologySubtypeMemSubmoduleRealIntInter [DiscreteTopology L] :
    DiscreteTopology (inter L V) := by
  let f : inter L V → L := fun v => ⟨((v : V) : E), v.2⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine DiscreteTopology.of_continuous_injective hf fun v v' h => ?_
  have h' : ((v : V) : E) = ((v' : V) : E) := congrArg (fun z : L => (z : E)) h
  exact Subtype.ext (Subtype.ext h')

omit [FiniteDimensional ℝ E] in
theorem isZLattice_inter [DiscreteTopology L] (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V) :
    IsZLattice ℝ (inter L V) := by
  refine ⟨Submodule.map_injective_of_injective V.injective_subtype ?_⟩
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  convert hV using 2
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, v.2⟩
  · rintro ⟨hx, hxV⟩
    exact ⟨⟨x, hxV⟩, hx, rfl⟩

theorem orthogonalProjectionOnto_eq_zero_iff_mem {x : E} :
    Vᗮ.orthogonalProjectionOnto x = 0 ↔ x ∈ V := by
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

section Bases

variable [DiscreteTopology L] [IsZLattice ℝ L] (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V)

include hV

/-- A `ℤ`-basis of `L` made of a `ℤ`-basis of `L ∩ V` and lifts of a `ℤ`-basis of `π(L)`. -/
theorem exists_basis :
    ∃ (ι' ι'' : Type u) (_ : Fintype ι') (_ : Fintype ι'') (B' : Basis ι' ℝ V)
      (C : Basis ι'' ℝ Vᗮ) (B : Basis (ι' ⊕ ι'') ℝ E),
      Submodule.span ℤ (Set.range B') = inter L V ∧
      Submodule.span ℤ (Set.range C) = proj L V ∧
      Submodule.span ℤ (Set.range B) = L ∧
      (∀ i, B (Sum.inl i) = B' i) ∧ (∀ j, Vᗮ.orthogonalProjectionOnto (B (Sum.inr j)) = C j) := by
  classical
  have := isZLattice_inter L V hV
  set π : E →ₗ[ℤ] Vᗮ := (Vᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Vᗮ).restrictScalars ℤ
  have hπ : ∀ x, π x = Vᗮ.orthogonalProjectionOnto x := fun _ => rfl
  let b' := Free.chooseBasis ℤ (inter L V)
  let B' := b'.ofZLatticeBasis ℝ (inter L V)
  have : Module.Finite ℤ (proj L V) := Module.Finite.map _ _
  have : Module.IsTorsionFree ℤ (proj L V) := .of_smul_eq_zero fun r m h => by
    have h' : (r : ℝ) • ((m : Vᗮ) : E) = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      simpa using congrArg (fun z : proj L V => ((z : Vᗮ) : E)) h
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact Or.inl (by exact_mod_cast h0)
    · exact Or.inr (Subtype.ext (Subtype.ext h0))
  have : Module.Free ℤ (proj L V) := Module.free_of_finite_type_torsion_free'
  let c := Free.chooseBasis ℤ (proj L V)
  have hy : ∀ j, ∃ y ∈ L, π y = c j := fun j => (Submodule.mem_map.1 (c j).2)
  choose y hyL hyπ using hy
  let Bf : Free.ChooseBasisIndex ℤ (inter L V) ⊕ Free.ChooseBasisIndex ℤ (proj L V) → E :=
    Sum.elim (fun i => ((B' i : V) : E)) y
  have hB'i : ∀ i, ((B' i : V) : E) = ((b' i : V) : E) := fun i => by
    simp [B', Module.Basis.ofZLatticeBasis_apply]
  have hBfL : ∀ k, Bf k ∈ L := by
    rintro (i | j)
    · simp only [Bf, Sum.elim_inl, hB'i]
      exact (mem_inter L V).1 (b' i).2
    · exact hyL j
  have hπb' : ∀ i, π ((b' i : V) : E) = 0 := fun i =>
    (orthogonalProjectionOnto_eq_zero_iff_mem V).2 (b' i : V).2
  -- linear independence over `ℤ`
  have hli : LinearIndependent ℤ Bf := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have h1 := congrArg π hg
    simp only [map_add, map_sum, map_zsmul, Bf, Sum.elim_inl, Sum.elim_inr, hB'i, hπb',
      smul_zero, Finset.sum_const_zero, zero_add, hyπ, map_zero] at h1
    have hc := (c.linearIndependent.map' (proj L V).subtype (proj L V).ker_subtype)
    have hj : ∀ j, g (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.1 hc (fun j => g (Sum.inr j)) (by simpa using h1)
    simp only [hj, zero_smul, Finset.sum_const_zero, add_zero, Bf, Sum.elim_inl, hB'i] at hg
    have hb := (b'.linearIndependent.map' (inter L V).subtype (inter L V).ker_subtype).map'
      ((V.subtype).restrictScalars ℤ) (LinearMap.ker_eq_bot.2 V.injective_subtype)
    have hi : ∀ i, g (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.1 hb (fun i => g (Sum.inl i)) (by simpa using hg)
    rintro (i | j)
    · exact hi i
    · exact hj j
  -- spanning `L` over `ℤ`
  have hspan : Submodule.span ℤ (Set.range Bf) = L := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hBfL k
    · intro x hx
      have hπx : π x ∈ proj L V := Submodule.mem_map_of_mem hx
      set n := c.repr ⟨π x, hπx⟩
      have hπsum : π x = ∑ j, n j • ((c j : proj L V) : Vᗮ) := by
        have := congrArg (fun z : proj L V => (z : Vᗮ)) (c.sum_repr ⟨π x, hπx⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this.symm
      set z := x - ∑ j, n j • y j
      have hz : π z = 0 := by
        simp only [z, map_sub, map_sum, map_zsmul, hyπ, hπsum, sub_self]
      have hzV : z ∈ V := (orthogonalProjectionOnto_eq_zero_iff_mem V).1 hz
      have hzL : z ∈ L := L.sub_mem hx (Submodule.sum_mem _ fun j _ => L.smul_mem _ (hyL j))
      have hzI : (⟨z, hzV⟩ : V) ∈ inter L V := hzL
      have hzsum : ∑ i, b'.repr ⟨_, hzI⟩ i • ((b' i : V) : E) = z := by
        have := congrArg (fun v : inter L V => ((v : V) : E)) (b'.sum_repr ⟨_, hzI⟩)
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_smul_of_tower]
          using this
      have hx' : x = ∑ i, b'.repr ⟨_, hzI⟩ i • ((b' i : V) : E) + ∑ j, n j • y j := by
        rw [hzsum]
        simp [z]
      rw [hx']
      refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl i, by simp [Bf, hB'i]⟩))
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  -- a `ℤ`-basis of `L` and the corresponding `ℝ`-basis of `E`
  let BZ : Basis _ ℤ L := Basis.mk (v := fun k => (⟨Bf k, hBfL k⟩ : L))
    (LinearIndependent.of_comp L.subtype hli) (by
      rintro ⟨x, hx⟩ -
      rw [← hspan] at hx
      have := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hx
      obtain ⟨g, hg⟩ := this
      rw [show (⟨x, _⟩ : L) = ∑ k, g k • (⟨Bf k, hBfL k⟩ : L) from Subtype.ext (by
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        exact hg.symm)]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  let B := BZ.ofZLatticeBasis ℝ L
  have hB : ∀ k, B k = Bf k := fun k => by simp [B, BZ, Module.Basis.ofZLatticeBasis_apply]
  -- the projections of the lifts form an `ℝ`-basis of `Vᗮ`
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (proj L V)) = finrank ℝ Vᗮ := by
    have h1 := finrank_eq_card_basis B
    have h2 := finrank_eq_card_basis B'
    have h3 := Submodule.finrank_add_finrank_orthogonal V
    rw [Fintype.card_sum] at h1
    omega
  have hCspan : ⊤ ≤ Submodule.span ℝ (Set.range fun j => ((c j : proj L V) : Vᗮ)) := by
    rintro v -
    have hv : (v : E) ∈ Submodule.span ℝ (Set.range B) := by rw [B.span_eq]; trivial
    have hv' := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hv
    obtain ⟨r, hr⟩ := hv'
    have : v = Vᗮ.orthogonalProjectionOnto (v : E) :=
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v).symm
    rw [this, ← hr, map_sum, Fintype.sum_sum_type]
    refine add_mem (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
    · rw [map_smul, hB, show Vᗮ.orthogonalProjectionOnto (Bf (Sum.inl i)) = 0 by
        simp [Bf, hB'i, ← hπ, hπb' i], smul_zero]
      exact zero_mem _
    · rw [map_smul, hB]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
      simp [Bf, ← hπ, hyπ]
  let C := basisOfTopLeSpanOfCardEqFinrank _ hCspan hcard
  have hC : ∀ j, (C j : Vᗮ) = ((c j : proj L V) : Vᗮ) := fun j => by simp [C]
  refine ⟨_, _, inferInstance, inferInstance, B', C, B, ?_, ?_, ?_, ?_, ?_⟩
  · exact b'.ofZLatticeBasis_span ℝ (inter L V)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hC]
      exact (c j).2
    · intro z hz
      have := congrArg (fun z : proj L V => (z : Vᗮ)) (c.sum_repr ⟨z, hz⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, hC j⟩)
  · exact BZ.ofZLatticeBasis_span ℝ L
  · intro i
    rw [hB]
    rfl
  · intro j
    rw [hB, hC]
    simp [Bf, ← hπ, hyπ]

end Bases

omit [FiniteDimensional ℝ E] in
theorem orthonormal_sum {ι' ι'' : Type*} [Fintype ι'] [Fintype ι''] (e' : OrthonormalBasis ι' ℝ V)
    (e'' : OrthonormalBasis ι'' ℝ Vᗮ) :
    Orthonormal ℝ (Sum.elim (fun i => (e' i : E)) fun j => (e'' j : E)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | j) (k | l)
  · simp only [Sum.elim_inl, Sum.inl.injEq]
    rw [← Submodule.coe_inner]
    exact (orthonormal_iff_ite.1 e'.orthonormal) i k
  · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact Submodule.inner_right_of_mem_orthogonal (e' i).2 (e'' l).2
  · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact Submodule.inner_left_of_mem_orthogonal (e' k).2 (e'' j).2
  · simp only [Sum.elim_inr, Sum.inr.injEq]
    rw [← Submodule.coe_inner]
    exact (orthonormal_iff_ite.1 e''.orthonormal) j l

/-- The orthonormal basis of `E` obtained from orthonormal bases of `V` and `Vᗮ`. -/
def orthonormalBasisSum {ι' ι'' : Type*} [Fintype ι'] [Fintype ι''] (e' : OrthonormalBasis ι' ℝ V)
    (e'' : OrthonormalBasis ι'' ℝ Vᗮ) : OrthonormalBasis (ι' ⊕ ι'') ℝ E :=
  OrthonormalBasis.mk (orthonormal_sum V e' e'')
    ((orthonormal_sum V e' e'').linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_sum, ← finrank_eq_card_basis e'.toBasis,
        ← finrank_eq_card_basis e''.toBasis, Submodule.finrank_add_finrank_orthogonal])).ge

theorem coe_orthonormalBasisSum {ι' ι'' : Type*} [Fintype ι'] [Fintype ι'']
    (e' : OrthonormalBasis ι' ℝ V) (e'' : OrthonormalBasis ι'' ℝ Vᗮ) :
    ⇑(orthonormalBasisSum V e' e'') = Sum.elim (fun i => (e' i : E)) fun j => (e'' j : E) :=
  OrthonormalBasis.coe_mk _ _

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem proj_eq_span (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V) :
    ∃ (ι'' : Type u) (_ : Fintype ι'') (C : Basis ι'' ℝ Vᗮ),
      Submodule.span ℤ (Set.range C) = proj L V := by
  obtain ⟨_, ι'', _, h'', _, C, _, -, hC, -⟩ := exists_basis L V hV
  exact ⟨ι'', h'', C, hC⟩

theorem discreteTopology_proj (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V) :
    DiscreteTopology (proj L V) := by
  obtain ⟨ι'', _, C, hC⟩ := proj_eq_span L V hV
  rw [← hC]
  infer_instance

theorem isZLattice_proj (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V) :
    haveI := discreteTopology_proj L V hV
    IsZLattice ℝ (proj L V) := by
  obtain ⟨ι'', _, C, hC⟩ := proj_eq_span L V hV
  have := discreteTopology_proj L V hV
  exact ⟨by rw [← hC, Submodule.span_span_of_tower, C.span_eq]⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- `vol(L) = vol(L ∩ V) vol(π(L))` when `L ∩ V` spans `V`. -/
theorem covolume_eq_covolume_inter_mul_covolume_proj
    (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V) :
    ZLattice.covolume L = ZLattice.covolume (inter L V) * ZLattice.covolume (proj L V) := by
  classical
  obtain ⟨ι', ι'', _, _, B', C, B, hB'span, hCspan, hBspan, hBl, hBr⟩ := exists_basis L V hV
  let e' : OrthonormalBasis ι' ℝ V := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_eq_card_basis B']))
  let e'' : OrthonormalBasis ι'' ℝ Vᗮ := (stdOrthonormalBasis ℝ Vᗮ).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_eq_card_basis C]))
  let e := orthonormalBasisSum V e' e''
  rw [← hB'span, ← hCspan]
  conv_lhs => rw [← hBspan]
  rw [covolume_span_eq_abs_det B e,
    covolume_span_eq_abs_det B' e', covolume_span_eq_abs_det C e'', ← abs_mul,
    Basis.det_apply, Basis.det_apply, Basis.det_apply]
  congr 1
  have hM : e.toBasis.toMatrix B = Matrix.fromBlocks (e'.toBasis.toMatrix B')
      (Matrix.of fun i j => inner ℝ (e' i : E) (B (Sum.inr j))) 0 (e''.toBasis.toMatrix C) := by
    ext (i | j) (k | l) <;>
      simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, e, coe_orthonormalBasisSum, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
    · rw [hBl, Submodule.coe_inner]
    · rw [hBl]
      exact Submodule.inner_left_of_mem_orthogonal (B' k).2 (e'' j).2
    · rw [← hBr, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [hM, Matrix.det_fromBlocks_zero₂₁]

end EuclideanLattice

end Formalization
