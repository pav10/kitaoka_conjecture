/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import all KitaokaConjecture.Analytic.Torus
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# The covolume of a metrized lattice with a pseudobasis

If `Λ = 𝔞₁ x₁ ⊕ ⋯ ⊕ 𝔞_r x_r` for a `K`-basis `x` of `W` and fractional ideals `𝔞_j`, then
`vol(Λ) = N(𝔞₁ ⋯ 𝔞_r) D^{rd/2} ∏_w (det G_w)^{1/2}`, where `G_w = (⟪x_{j,w}, x_{k,w}⟫)_{j,k}` is the
Gram matrix at the place `w`. This generalizes (7.1) and is used in [KKOY, Lemma 9.1]: there
`fractional ideals with the norms |σ_w(·)| have covolume N(𝔞) D^{d/2}` and the Gram matrix of
`x` at `w` is `σ_w(G)`.
-/

public section

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace Formalization

universe u v

section Discriminant

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

variable (K) in
/-- For a totally real field, `w ↦ σ_w` is a bijection from the places to the `ℚ`-algebra
embeddings `K → ℂ`. -/
def placeEquivAlgHom : InfinitePlace K ≃ (K →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (fun w => (w.embedding).toRatAlgHom) ⟨fun w₁ w₂ h => by
      have h' : w₁.embedding = w₂.embedding := by
        ext x
        exact congrArg (fun f : K →ₐ[ℚ] ℂ => f x) h
      rw [← InfinitePlace.mk_embedding w₁, h', InfinitePlace.mk_embedding],
    fun φ => ⟨InfinitePlace.mk φ.toRingHom, by
      ext x
      simp [InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]⟩⟩

theorem placeEquivAlgHom_apply (w : InfinitePlace K) (x : K) :
    placeEquivAlgHom K w x = (realEmbedding K w x : ℂ) := by
  simp only [placeEquivAlgHom, realEmbedding, InfinitePlace.embedding_of_isReal_apply]
  rfl

open Classical in
/-- `det(σ_w(b_k))² = disc(b)` for a family `b` of elements of `K` indexed by the places. -/
theorem det_realEmbedding_sq (b : InfinitePlace K → K) :
    (Matrix.of fun w k => realEmbedding K w (b k)).det ^ 2 = (Algebra.discr ℚ b : ℝ) := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b (placeEquivAlgHom K)
  have hM : Algebra.embeddingsMatrixReindex ℚ ℂ b (placeEquivAlgHom K) =
      ((Matrix.of fun w k => realEmbedding K w (b k)).map (algebraMap ℝ ℂ)).transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, placeEquivAlgHom_apply]
  rw [hM, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  simpa using h.symm

open Classical in
/-- The covolume of a fractional ideal: `|det(σ_w(b_k))| = N(I) |disc K|^{1/2}` for a `ℤ`-basis
`b` of `I`. -/
theorem abs_det_realEmbedding_basisOfFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (e : InfinitePlace K ≃ Module.Free.ChooseBasisIndex ℤ I) :
    |(Matrix.of fun w k => realEmbedding K w (basisOfFractionalIdeal K I (e k))).det| =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * Real.sqrt |(discr K : ℝ)| := by
  classical
  let g : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Module.Free.ChooseBasisIndex ℤ I :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
        fractionalIdeal_rank])
  let f : InfinitePlace K ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) := e.trans g.symm
  let c := (integralBasis K).reindex f.symm
  let β : InfinitePlace K → K := fun k => basisOfFractionalIdeal K I (e k)
  let C : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
    Matrix.of fun w l => realEmbedding K w (c l)
  have hS : (Matrix.of fun w k => realEmbedding K w (β k)) =
      C * (c.toMatrix β).map (algebraMap ℚ ℝ) := by
    ext w k
    rw [Matrix.mul_apply, Matrix.of_apply, ← c.sum_toMatrix_smul_self β k, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [C, Algebra.smul_def, mul_comm]
  have hT : |(c.toMatrix β).det| = FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← Module.Basis.det_apply, Module.Basis.det_reindex,
      ← det_basisOfFractionalIdeal_eq_absNorm K I g]
    congr 2
    ext i
    simp [β, f]
  have hC : C.det ^ 2 = (discr K : ℝ) := by
    rw [det_realEmbedding_sq]
    simp only [c, Module.Basis.coe_reindex, Equiv.symm_symm]
    rw [← Equiv.symm_symm f, Algebra.discr_reindex, ← coe_discr]
    simp
  have hC' : |C.det| = Real.sqrt |(discr K : ℝ)| := by
    rw [← hC, abs_sq, Real.sqrt_sq_eq_abs]
  change |(Matrix.of fun w k => realEmbedding K w (β k)).det| = _
  rw [hS, Matrix.det_mul, abs_mul, hC', ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_ratCast,
    ← Rat.cast_abs, hT, mul_comm]

end Discriminant

section Gram

open MeasureTheory

/-- The covolume of a full lattice with `ℤ`-basis `b` in a Euclidean space is
`det(⟪b_i, b_j⟫)^{1/2}`. -/
theorem covolume_eq_sqrt_det_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ L) :
    ZLattice.covolume L = Real.sqrt (Matrix.gram ℝ fun i => (b i : E)).det := by
  have hcard : Fintype.card ι = Module.finrank ℝ E := by
    rw [← Module.finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)]
  let b₀ := (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b b₀.toBasis]
  have hvol : volume.real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
    rw [measureReal_def,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume),
      OrthonormalBasis.coe_toBasis, b₀.volume_parallelepiped, ENNReal.toReal_one]
  rw [hvol, mul_one]
  set M := b₀.toBasis.toMatrix (fun i => (b i : E))
  have hG : Matrix.gram ℝ (fun i => (b i : E)) = M.transpose * M := by
    ext j k
    simp only [Matrix.gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M,
      Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [← b₀.sum_inner_mul_inner]
    simp [real_inner_comm]
  rw [hG, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs, Module.Basis.det_apply]
  rfl

end Gram

namespace MetrizedLattice

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

/-- The Gram matrix `(⟪x_{j,w}, x_{k,w}⟫)` of a family of vectors at the place `w`. -/
def gramAt {ι : Type*} (x : ι → W) (w : InfinitePlace K) : Matrix ι ι ℝ :=
  fun j k => inner ℝ (Λ.toSpace w (x j)) (Λ.toSpace w (x k))

omit [NumberField K] [FiniteDimensional K W] in
theorem gramAt_apply {ι : Type*} (x : ι → W) (w : InfinitePlace K) (j k : ι) :
    Λ.gramAt x w j k = inner ℝ (Λ.toSpace w (x j)) (Λ.toSpace w (x k)) := (rfl)

omit [NumberField K] [FiniteDimensional K W] in
theorem gramAt_eq_gram {ι : Type*} (x : ι → W) (w : InfinitePlace K) :
    Λ.gramAt x w = Matrix.gram ℝ fun j => Λ.toSpace w (x j) := (rfl)

omit [NumberField K] [FiniteDimensional K W] in
theorem det_gramAt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → W)
    (w : InfinitePlace K) : 0 ≤ (Λ.gramAt x w).det := by
  rw [gramAt_eq_gram]
  exact (Matrix.posSemidef_gram ℝ _).det_nonneg

omit [NumberField K] [FiniteDimensional K W] in
theorem mem_image_iff {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (Λ : MetrizedLattice K W) (y : Λ.Ambient) :
    y ∈ Λ.image ↔ ∃ v ∈ Λ.lattice, Λ.toAmbient v = y := by
  change y ∈ (Λ.lattice.toAddSubgroup).map Λ.toAmbient ↔ _
  simp [AddSubgroup.mem_map]

omit [FiniteDimensional K W] in
theorem inner_toAmbient (y z : W) :
    inner ℝ (Λ.toAmbient y) (Λ.toAmbient z) = ∑ w, inner ℝ (Λ.toSpace w y) (Λ.toSpace w z) := by
  change inner ℝ (WithLp.toLp 2 fun w => Λ.toSpace w y) (WithLp.toLp 2 fun w => Λ.toSpace w z) = _
  rw [PiLp.inner_apply]

omit [FiniteDimensional K W] in
/-- The covolume of a metrized lattice with a pseudobasis. -/
theorem covolume_eq_of_pseudobasis {r : ℕ} (x : Module.Basis (Fin r) K W)
    (𝔞 : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (h𝔞 : ∀ j, 𝔞 j ≠ 0)
    (hΛ : ∀ v : W, v ∈ Λ.lattice ↔ ∃ c : Fin r → K, (∀ j, c j ∈ 𝔞 j) ∧ v = ∑ j, c j • x j) :
    Λ.covolume = (∏ j, (FractionalIdeal.absNorm (𝔞 j) : ℝ)) *
      rootDiscriminant K ^ ((r : ℝ) * Module.finrank ℚ K / 2) *
        ∏ w, Real.sqrt (Λ.gramAt x w).det := by
  classical
  set d := Module.finrank ℚ K with hd
  let P := InfinitePlace K
  have hcardP : Fintype.card P = d := by
    rw [hd, ← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyReal.nrComplexPlaces_eq_zero,
      mul_zero, add_zero, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  let I : Fin r → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun j => Units.mk0 (𝔞 j) (h𝔞 j)
  have hcardI : ∀ j, Fintype.card P = Fintype.card (Module.Free.ChooseBasisIndex ℤ (I j)) :=
    fun j => by
      rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank,
        hcardP]
  let e : ∀ j, P ≃ Module.Free.ChooseBasisIndex ℤ (I j) := fun j =>
    Fintype.equivOfCardEq (hcardI j)
  let β : Fin r → P → K := fun j k => basisOfFractionalIdeal K (I j) (e j k)
  have hβ : ∀ j k, β j k ∈ 𝔞 j := fun j k => by
    have := (mem_span_basisOfFractionalIdeal K (I := I j)).mp
      (Submodule.subset_span ⟨e j k, rfl⟩)
    simpa [I, β] using this
  let v : P × Fin r → Λ.Ambient := fun p => Λ.toAmbient (β p.2 p.1 • x p.2)
  have hmem : ∀ p : P × Fin r, β p.2 p.1 • x p.2 ∈ Λ.lattice := fun p => by
    rw [hΛ]
    refine ⟨Pi.single p.2 (β p.2 p.1), fun j => ?_, ?_⟩
    · by_cases h : j = p.2
      · rw [h, Pi.single_eq_same]
        exact hβ p.2 p.1
      · rw [Pi.single_eq_of_ne h]
        exact FractionalIdeal.zero_mem _
    · simp [Pi.single_apply]
  have hspan : Submodule.span ℤ (Set.range v) = Λ.image := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (Λ.mem_image_iff _).mpr ⟨_, hmem p, rfl⟩
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := (Λ.mem_image_iff y).mp hy
      obtain ⟨c, hc, rfl⟩ := (hΛ u).mp hu
      have hcj : ∀ j, ∃ n : P → ℤ, ∑ k, n k • β j k = c j := fun j => by
        have h1 := (mem_span_basisOfFractionalIdeal K (I := I j)).mpr (by simpa [I] using hc j)
        rw [← (e j).surjective.range_comp] at h1
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp h1
      choose n hn using hcj
      have hsum : Λ.toAmbient (∑ j, c j • x j) = ∑ p : P × Fin r, n p.2 p.1 • v p := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hn j, Finset.sum_smul, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_assoc, map_zsmul]
      rw [hsum]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hfin : Module.finrank ℝ Λ.Ambient = Fintype.card (P × Fin r) := by
    rw [show Module.finrank ℝ Λ.Ambient = Module.finrank ℝ (∀ w, Λ.space w) from
      (WithLp.linearEquiv 2 ℝ (∀ w, Λ.space w)).finrank_eq, Module.finrank_pi_fintype,
      Fintype.card_prod, Fintype.card_fin]
    simp [Λ.finrank_eq, Module.finrank_eq_card_basis x, P]
  have hliR : LinearIndependent ℝ v := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hfin.symm
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ.image), ← hspan]
    exact Submodule.span_le.mpr (Submodule.span_subset_span ℤ ℝ _)
  have hli : LinearIndependent ℤ v := hliR.restrict_scalars' ℤ
  let B : Module.Basis (P × Fin r) ℤ Λ.image :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hB : ∀ p, (B p : Λ.Ambient) = v p := fun p => by
    simp [B, Module.Basis.span_apply]
  rw [covolume, covolume_eq_sqrt_det_gram Λ.image B]
  let S : Fin r → Matrix P P ℝ := fun j => Matrix.of fun w k => realEmbedding K w (β j k)
  let D : Matrix (P × Fin r) (P × Fin r) ℝ :=
    (Matrix.blockDiagonal fun w => Λ.gramAt x w).submatrix (Equiv.prodComm _ _)
      (Equiv.prodComm _ _)
  have hgram : Matrix.gram ℝ (fun p => (B p : Λ.Ambient)) =
      (Matrix.blockDiagonal S).transpose * D * Matrix.blockDiagonal S := by
    ext ⟨k, j⟩ ⟨k', j'⟩
    simp only [Matrix.gram, Matrix.of_apply, hB, v, inner_toAmbient, map_smulₛₗ,
      real_inner_smul_left, real_inner_smul_right]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply, D, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, S, Matrix.of_apply, gramAt_apply]
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hS : ∀ j, |(S j).det| = FractionalIdeal.absNorm (𝔞 j) * Real.sqrt |(discr K : ℝ)| :=
    fun j => abs_det_realEmbedding_basisOfFractionalIdeal (I j) (e j)
  have hD : D.det = ∏ w, (Λ.gramAt x w).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  have hdisc : rootDiscriminant K ^ ((r : ℝ) * d / 2) = Real.sqrt |(discr K : ℝ)| ^ r := by
    have hd0 : (d : ℝ) ≠ 0 := by
      rw [hd]
      exact_mod_cast Module.finrank_pos.ne'
    rw [rootDiscriminant, ← Real.rpow_mul (abs_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    rw [← hd]
    field_simp
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hD, Matrix.det_blockDiagonal,
    mul_comm _ (∏ w, _), ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_prod _ fun w _ => Λ.det_gramAt_nonneg x w, Finset.abs_prod, hdisc]
  simp_rw [hS]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end MetrizedLattice

end Formalization
