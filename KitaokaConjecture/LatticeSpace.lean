/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.OrthogonalSplit
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # Gram matrices and the quadratic space of a lattice [KKOY, §2, p. 3] -/

public section

open NumberField TensorProduct
open scoped BigOperators Matrix

namespace Formalization.QuadLattice

variable {K : Type*} [Field K] [NumberField K]
variable {L : Type*} [AddCommGroup L] [Module (𝓞 K) L]
variable {Q : QuadraticForm (𝓞 K) L}

section ScalarExtension

variable (Q)

/-- The field-valued half-polar of any quadratic lattice [KKOY, §2, p. 3].
Extend the integral polar to the field before dividing by two. -/
noncomputable def extendedBilin : LinearMap.BilinForm K (K ⊗[𝓞 K] L) :=
  (2 : K)⁻¹ • LinearMap.BilinForm.baseChange K Q.polarBilin

/-- The quadratic form on the scalar extension of any quadratic lattice [KKOY, §2, p. 3]. -/
noncomputable def extendedForm : QuadraticForm K (K ⊗[𝓞 K] L) :=
  (extendedBilin Q).toQuadraticMap

theorem extendedBilin_tmul (a b : K) (u v : L) :
    extendedBilin Q (a ⊗ₜ[𝓞 K] u) (b ⊗ₜ[𝓞 K] v) =
      (algebraMap (𝓞 K) K (QuadraticMap.polar Q u v) / 2) * (a * b) := by
  rw [extendedBilin, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.BilinForm.baseChange_tmul, QuadraticMap.polarBilin_apply_apply, Algebra.smul_def,
    div_eq_mul_inv]
  ring

theorem extendedBilin_one_tmul (u v : L) :
    extendedBilin Q (1 ⊗ₜ[𝓞 K] u) (1 ⊗ₜ[𝓞 K] v) =
      algebraMap (𝓞 K) K (QuadraticMap.polar Q u v) / 2 := by
  simp [extendedBilin_tmul]

theorem extendedForm_tmul (a : K) (v : L) :
    extendedForm Q (a ⊗ₜ[𝓞 K] v) = algebraMap (𝓞 K) K (Q v) * (a * a) := by
  rw [extendedForm, LinearMap.BilinMap.toQuadraticMap_apply, extendedBilin_tmul,
    QuadraticMap.polar_self, two_nsmul, ← two_mul, map_mul, map_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

theorem extendedForm_one_tmul (v : L) :
    extendedForm Q (1 ⊗ₜ[𝓞 K] v) = algebraMap (𝓞 K) K (Q v) := by
  simp [extendedForm_tmul]

omit [NumberField K] in
theorem extendedBilin_isSymm : (extendedBilin Q).IsSymm := by
  have h : Q.polarBilin.IsSymm := ⟨fun u v => QuadraticMap.polar_comm Q u v⟩
  have hK := LinearMap.BilinForm.IsSymm.baseChange K h
  refine ⟨fun x y => ?_⟩
  simp only [extendedBilin, LinearMap.smul_apply]
  exact congrArg (fun t : K => (2 : K)⁻¹ • t) (hK.eq x y)

theorem extendedBilin_eq_half_polar (x y : K ⊗[𝓞 K] L) :
    extendedBilin Q x y = QuadraticMap.polar (extendedForm Q) x y / 2 :=
  (extendedBilin_isSymm Q).polarization x y

end ScalarExtension

/-- Scalar extension of the integral bilinear form of a classical lattice. -/
noncomputable def spaceBilin (hQ : IsClassical Q) :
    LinearMap.BilinForm K (K ⊗[𝓞 K] L) := (bilin hQ).baseChange K

/-- The induced quadratic form on the lattice's scalar extension to `K`. -/
noncomputable def spaceForm (hQ : IsClassical Q) :
    QuadraticForm K (K ⊗[𝓞 K] L) := (spaceBilin hQ).toQuadraticMap

theorem spaceBilin_isSymm (hQ : IsClassical Q) : (spaceBilin hQ).IsSymm := by
  have h := LinearMap.BilinForm.IsSymm.baseChange (A := K) (B₂ := bilin hQ) ⟨bilin_comm hQ⟩
  exact ⟨fun x y => h.eq x y⟩

theorem spaceBilin_tmul (hQ : IsClassical Q) (a b : K) (u v : L) :
    spaceBilin hQ (a ⊗ₜ[𝓞 K] u) (b ⊗ₜ[𝓞 K] v) =
      algebraMap (𝓞 K) K (bilin hQ u v) * (a * b) := by
  rw [spaceBilin, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

theorem spaceBilin_one_tmul (hQ : IsClassical Q) (u v : L) :
    spaceBilin hQ (1 ⊗ₜ[𝓞 K] u) (1 ⊗ₜ[𝓞 K] v) =
      algebraMap (𝓞 K) K (bilin hQ u v) := by
  simp [spaceBilin_tmul]

theorem spaceForm_tmul (hQ : IsClassical Q) (a : K) (v : L) :
    spaceForm hQ (a ⊗ₜ[𝓞 K] v) = algebraMap (𝓞 K) K (Q v) * (a * a) := by
  rw [spaceForm, LinearMap.BilinMap.toQuadraticMap_apply, spaceBilin_tmul, bilin_self]

theorem spaceForm_one_tmul (hQ : IsClassical Q) (v : L) :
    spaceForm hQ (1 ⊗ₜ[𝓞 K] v) = algebraMap (𝓞 K) K (Q v) := by
  simp [spaceForm_tmul]

/-- Over `K`, the extended bilinear form has the manuscript's half-polarization. -/
theorem spaceBilin_eq_half_polar (hQ : IsClassical Q) (x y : K ⊗[𝓞 K] L) :
    spaceBilin hQ x y = QuadraticMap.polar (spaceForm hQ) x y / 2 := by
  exact (spaceBilin_isSymm hQ).polarization x y

/-- For a classical lattice, extending its integral half-polar gives the same bilinear form. -/
theorem spaceBilin_eq_extendedBilin (hQ : IsClassical Q) : spaceBilin hQ = extendedBilin Q := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a u
  apply TensorProduct.AlgebraTensorModule.ext
  intro b v
  rw [spaceBilin_tmul, extendedBilin_tmul, ← two_mul_bilin hQ, map_mul, map_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

theorem spaceForm_eq_extendedForm (hQ : IsClassical Q) : spaceForm hQ = extendedForm Q := by
  rw [spaceForm, spaceBilin_eq_extendedBilin, extendedForm]

section Gram

variable {n : ℕ} (b : Module.Basis (Fin n) (𝓞 K) L)

/-- The coefficient of the square (`i = j`) or mixed monomial (`i < j`),
indexed symmetrically for convenience. -/
noncomputable def basisCoeff (Q : QuadraticForm (𝓞 K) L) (i j : Fin n) : 𝓞 K :=
  if i = j then Q (b i) else QuadraticMap.polar Q (b i) (b j)

/-- The field-valued Gram matrix, even when the quadratic form is not classical. -/
noncomputable def gramMatrix (Q : QuadraticForm (𝓞 K) L) : Matrix (Fin n) (Fin n) K :=
  fun i j => algebraMap (𝓞 K) K (QuadraticMap.polar Q (b i) (b j)) / 2

theorem gramMatrix_eq_extendedBilin (Q : QuadraticForm (𝓞 K) L) (i j : Fin n) :
    gramMatrix b Q i j = extendedBilin Q (1 ⊗ₜ[𝓞 K] b i) (1 ⊗ₜ[𝓞 K] b j) :=
  (extendedBilin_one_tmul Q (b i) (b j)).symm

theorem gramMatrix_diag (Q : QuadraticForm (𝓞 K) L) (i : Fin n) :
    gramMatrix b Q i i = algebraMap (𝓞 K) K (basisCoeff b Q i i) := by
  rw [gramMatrix, basisCoeff, ite_eq_left rfl, QuadraticMap.polar_self, two_nsmul,
    map_add, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

omit [NumberField K] in
theorem gramMatrix_offDiag (Q : QuadraticForm (𝓞 K) L) {i j : Fin n} (h : i ≠ j) :
    gramMatrix b Q i j = algebraMap (𝓞 K) K (basisCoeff b Q i j) / 2 := by
  simp [gramMatrix, basisCoeff, h]

theorem gramMatrix_eq_bilin (hQ : IsClassical Q) (i j : Fin n) :
    gramMatrix b Q i j = algebraMap (𝓞 K) K ((bilin hQ).toMatrix b i j) := by
  rw [gramMatrix, LinearMap.BilinForm.toMatrix_apply, ← two_mul_bilin hQ, map_mul, map_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

theorem basisCoeff_diag (hQ : IsClassical Q) (i : Fin n) :
    basisCoeff b Q i i = (bilin hQ).toMatrix b i i := by
  simp [basisCoeff, LinearMap.BilinForm.toMatrix_apply, bilin_self]

theorem basisCoeff_offDiag (hQ : IsClassical Q) {i j : Fin n} (h : i ≠ j) :
    basisCoeff b Q i j = 2 * (bilin hQ).toMatrix b i j := by
  simp [basisCoeff, h, LinearMap.BilinForm.toMatrix_apply, two_mul_bilin]

/-- `Q(x) = xᵀ G x` in basis coordinates for a classical form. -/
theorem eq_dotProduct_gram_mulVec (hQ : IsClassical Q) (v : L) :
    Q v = (b.repr v) ⬝ᵥ ((bilin hQ).toMatrix b) *ᵥ (b.repr v) := by
  rw [← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec, bilin_self]

omit [NumberField K] in
theorem gramMatrix_isSymm (Q : QuadraticForm (𝓞 K) L) : (gramMatrix b Q).IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun a => algebraMap (𝓞 K) K a / 2) (QuadraticMap.polar_comm Q (b j) (b i))

omit [NumberField K] in
private theorem two_mul_eq_sum_polar (Q : QuadraticForm (𝓞 K) L) (v : L) :
    2 * Q v = ∑ i, ∑ j, b.repr v i * (QuadraticMap.polar Q (b i) (b j) * b.repr v j) := by
  rw [two_mul, ← two_nsmul, ← QuadraticMap.polar_self]
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum,
    LinearMap.BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply] using
    (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b Q.polarBilin v v)

/-- `Q(x) = xᵀ G x` over the field, without any classicality hypothesis. -/
theorem coe_eq_dotProduct_gram_mulVec (Q : QuadraticForm (𝓞 K) L) (v : L) :
    algebraMap (𝓞 K) K (Q v) =
      (fun i => algebraMap (𝓞 K) K (b.repr v i)) ⬝ᵥ
        (gramMatrix b Q) *ᵥ (fun i => algebraMap (𝓞 K) K (b.repr v i)) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  calc
    2 * algebraMap (𝓞 K) K (Q v) = algebraMap (𝓞 K) K (2 * Q v) := by
      rw [map_mul, map_ofNat]
    _ = 2 * _ := by
      rw [two_mul_eq_sum_polar b Q v]
      simp only [map_sum, map_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold gramMatrix
      ring

/-- The homogeneous polynomial in the manuscript, written in coordinates of a free lattice. -/
theorem eq_sum_basisCoeff (Q : QuadraticForm (𝓞 K) L) (v : L) :
    Q v = (∑ i, basisCoeff b Q i i * b.repr v i ^ 2) +
      ∑ i, ∑ j ∈ Finset.Ioi i, basisCoeff b Q i j * b.repr v i * b.repr v j := by
  let f := fun i j => b.repr v i * (QuadraticMap.polar Q (b i) (b j) * b.repr v j)
  have hs (i j) : f j i = f i j := by
    dsimp [f]
    rw [QuadraticMap.polar_comm Q (b j) (b i)]
    ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
  calc
    2 * Q v = ∑ i, ∑ j, f i j := two_mul_eq_sum_polar b Q v
    _ = (∑ i, f i i) + ∑ i, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, f j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_eq_add_sum_compl i, add_right_inj]
      exact Finset.sum_congr rfl fun j _ => (hs i j).symm
    _ = (∑ i, f i i) + ∑ i, ∑ j ∈ Finset.Ioi i, (f j i + f i j) := by
      rw [Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag]
    _ = 2 * _ := by
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [f, basisCoeff]
        rw [ite_eq_left rfl, QuadraticMap.polar_self, two_nsmul]
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        rw [hs i j, basisCoeff, ite_eq_right (ne_of_lt (Finset.mem_Ioi.mp hj))]
        dsimp [f]
        ring

omit [NumberField K] in
/-- Classicality in arbitrary finite rank is exactly the evenness of the mixed coefficients. -/
theorem isClassical_iff_two_dvd_basisCoeff (Q : QuadraticForm (𝓞 K) L) :
    IsClassical Q ↔ ∀ i j, i ≠ j → (2 : 𝓞 K) ∣ basisCoeff b Q i j := by
  constructor
  · intro hQ i j hij
    simpa only [basisCoeff, ite_eq_right hij] using hQ (b i) (b j)
  · intro h
    have h' (i j : Fin n) : (2 : 𝓞 K) ∣ QuadraticMap.polar Q (b i) (b j) := by
      by_cases hij : i = j
      · subst j
        rw [QuadraticMap.polar_self, two_nsmul, ← two_mul]
        exact dvd_mul_right _ _
      · simpa only [basisCoeff, ite_eq_right hij] using h i j hij
    choose g hg using h'
    let B := Matrix.toBilin b (g : Matrix (Fin n) (Fin n) (𝓞 K))
    have he : Q.polarBilin = (2 : 𝓞 K) • B := by
      apply LinearMap.BilinForm.ext_basis b
      intro i j
      have hB : B (b i) (b j) = g i j := by
        rw [← LinearMap.BilinForm.toMatrix_apply b B]
        change (Matrix.toBilin b (g : Matrix (Fin n) (Fin n) (𝓞 K))).toMatrix b i j = _
        exact congrFun (congrFun (LinearMap.BilinForm.toMatrix_toBilin b g) i) j
      simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.smul_apply, smul_eq_mul, hB]
        using hg i j
    intro u v
    refine ⟨B u v, ?_⟩
    simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun C : LinearMap.BilinForm (𝓞 K) L => C u v) he

/-- Equivalently, classical forms are the ones with integral Gram entries. -/
theorem isClassical_iff_gramMatrix_integral (Q : QuadraticForm (𝓞 K) L) :
    IsClassical Q ↔ ∀ i j, ∃ a : 𝓞 K, gramMatrix b Q i j = algebraMap (𝓞 K) K a := by
  constructor
  · exact fun hQ i j => ⟨_, gramMatrix_eq_bilin b hQ i j⟩
  · intro h
    rw [isClassical_iff_two_dvd_basisCoeff b Q]
    intro i j hij
    obtain ⟨a, ha⟩ := h i j
    refine ⟨a, RingOfIntegers.coe_injective ?_⟩
    rw [gramMatrix_offDiag b Q hij] at ha
    rw [map_mul, map_ofNat, mul_comm (2 : K)]
    exact (div_eq_iff (two_ne_zero : (2 : K) ≠ 0)).mp ha

end Gram

end Formalization.QuadLattice
