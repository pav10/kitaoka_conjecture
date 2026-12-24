/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.PoissonSummation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import all KitaokaConjecture.Analytic.PoissonSummation

/-!
# Covolumes of lattices in Euclidean spaces

General facts about full lattices in a finite-dimensional real inner product space `E`, used for
the metrized lattices of [KKOY, §7]:

* the covolume of the `ℤ`-span of an `ℝ`-basis `B` is `|det_e B|` for any orthonormal basis `e`
  (`covolume_span_eq_abs_det`);
* for the dual lattice `L^* = {y | ∀ x ∈ L, ⟪x, y⟫ ∈ ℤ}` (`Formalization.dualLattice`) of a full
  lattice, `L^{**} = L` and `vol(L^*) = vol(L)⁻¹` (`covolume_dualLattice`).
-/

public section

noncomputable section

open MeasureTheory Module

namespace Formalization

namespace EuclideanLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Covolume

variable [MeasurableSpace E] [BorelSpace E]

/-- The covolume of the `ℤ`-span of an `ℝ`-basis `B` is `|det_e B|` for an orthonormal basis
`e`. -/
theorem covolume_span_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ E)
    (e : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range B)) = |e.toBasis.det B| := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain B volume),
    ZSpan.measureReal_fundamentalDomain B volume e.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
    OrthonormalBasis.coe_toBasis, measureReal_def, e.volume_parallelepiped]
  simp

end Covolume

/-- The `ℝ`-basis dual to `B` for the inner product: `⟪B^*_i, B_j⟫ = δ_{ij}`. -/
def dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ E) : Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerBilin (E := E)) innerBilin_nondegenerate B

theorem inner_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ E) (i j : ι) :
    inner ℝ (dualBasis B i) (B j) = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left innerBilin_nondegenerate B i j

theorem dualLattice_span {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ E) :
    dualLattice (Submodule.span ℤ (Set.range B)) = Submodule.span ℤ (Set.range (dualBasis B)) :=
  LinearMap.BilinForm.dualSubmodule_span_of_basis _ innerBilin_nondegenerate B

theorem dualLattice_dualLattice_span {ι : Type*} [Finite ι] (B : Basis ι ℝ E) :
    dualLattice (dualLattice (Submodule.span ℤ (Set.range B))) =
      Submodule.span ℤ (Set.range B) := by
  classical
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ innerBilin_nondegenerate
    ⟨fun x y => real_inner_comm y x⟩ B

theorem det_mul_det_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ E)
    (e : OrthonormalBasis ι ℝ E) : e.toBasis.det B * e.toBasis.det (dualBasis B) = 1 := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose, ← Matrix.det_mul]
  have : Matrix.transpose (e.toBasis.toMatrix B) * e.toBasis.toMatrix (dualBasis B) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [show (∑ k, inner ℝ (e k) (B i) * inner ℝ (e k) (dualBasis B j)) =
        ∑ k, inner ℝ (B i) (e k) * inner ℝ (e k) (dualBasis B j) from
      Finset.sum_congr rfl fun k _ => by rw [real_inner_comm], e.sum_inner_mul_inner,
      real_inner_comm, inner_dualBasis, Matrix.one_apply]
  rw [this, Matrix.det_one]

section FullLattice

theorem dualLattice_eq_span (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    dualLattice L = Submodule.span ℤ (Set.range (dualBasis
      ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L))) := by
  conv_lhs => rw [← (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]
  exact dualLattice_span _

/-- `L^{**} = L` for a full lattice. -/
theorem dualLattice_dualLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    dualLattice (dualLattice L) = L := by
  conv_lhs => rw [← (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]
  rw [dualLattice_dualLattice_span, (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]

variable [MeasurableSpace E] [BorelSpace E]

/-- `vol(L^*) = vol(L)⁻¹` for the `ℤ`-span of a basis. -/
theorem covolume_dualLattice_span {ι : Type*} [Finite ι] (B : Basis ι ℝ E) :
    ZLattice.covolume (dualLattice (Submodule.span ℤ (Set.range B))) =
      (ZLattice.covolume (Submodule.span ℤ (Set.range B)))⁻¹ := by
  classical
  have := Fintype.ofFinite ι
  let e : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_eq_card_basis B]))
  have h := det_mul_det_dualBasis B e
  rw [dualLattice_span, covolume_span_eq_abs_det _ e, covolume_span_eq_abs_det _ e,
    ← abs_inv]
  congr 1
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, h])

/-- `vol(L^*) = vol(L)⁻¹` for a full lattice `L`. -/
theorem covolume_dualLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (dualLattice L) = (ZLattice.covolume L)⁻¹ := by
  have h := covolume_dualLattice_span ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)
  rwa [(Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L] at h

end FullLattice

end EuclideanLattice

end Formalization
