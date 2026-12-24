/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.UnitSignatureIndexProof
public import Mathlib.RingTheory.Norm.Transitivity
import all KitaokaConjecture.TraceNorm

/-! # Monotonicity of the number of positive unit classes

Multiplying signs above each real embedding gives a surjection of signature groups.
On integral units it agrees with the relative norm. -/

public section
open NumberField
namespace Formalization
namespace SignatureTransfer

universe u
variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [IsTotallyReal F] [IsTotallyReal E] [Algebra F E]

private abbrev Fiber (σ : F →+* ℝ) := {τ : E →+* ℝ // τ.comp (algebraMap F E) = σ}

private noncomputable instance instFintypeFiber (σ : F →+* ℝ) : Fintype (Fiber (E := E) σ) :=
  Fintype.ofFinite _

private noncomputable def transfer :
    ((E →+* ℝ) → ℤˣ) →* ((F →+* ℝ) → ℤˣ) where
  toFun s σ := ∏ τ : Fiber (E := E) σ, s τ.1
  map_one' := by ext σ; simp
  map_mul' a b := by funext σ; simp [Finset.prod_mul_distrib]

private noncomputable def fiberEquiv (σ : F →+* ℝ) :
    letI : Algebra F ℂ := (Complex.ofRealHom.comp σ).toAlgebra
    Fiber (E := E) σ ≃ (E →ₐ[F] ℂ) := by
  letI : Algebra F ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let e := realEmbeddingEquivComplex (K := E)
  refine
    { toFun := fun τ => { (e τ.1) with
                           commutes' := fun x => congrArg Complex.ofReal (DFunLike.congr_fun τ.2 x) }
      invFun := fun φ => ⟨e.symm φ.toRingHom, ?_⟩
      left_inv := fun τ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun φ => AlgHom.ext fun x => DFunLike.congr_fun (e.apply_symm_apply _) x }
  ext x
  apply Complex.ofReal_injective
  exact (DFunLike.congr_fun (e.apply_symm_apply φ.toRingHom) (algebraMap F E x)).trans (φ.commutes x)

omit [IsTotallyReal F] in
private theorem fiber_nonempty (σ : F →+* ℝ) : Nonempty (Fiber (E := E) σ) := by
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let _ : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact ⟨(fiberEquiv σ).symm (IsAlgClosed.lift : E →ₐ[F] ℂ)⟩

omit [IsTotallyReal F] in
private theorem transfer_surjective : Function.Surjective (transfer (F := F) (E := E)) := by
  classical
  intro s
  let t (σ : F →+* ℝ) := Classical.choice (fiber_nonempty (E := E) σ)
  let chosen (σ : F →+* ℝ) : E →+* ℝ := (t σ).1
  refine ⟨fun τ => if τ = chosen (τ.comp (algebraMap F E)) then s (τ.comp (algebraMap F E)) else 1, ?_⟩
  funext σ
  change (∏ τ : Fiber (E := E) σ, if τ.1 = chosen (τ.1.comp (algebraMap F E))
    then s (τ.1.comp (algebraMap F E)) else 1) = s σ
  rw [Finset.prod_eq_single (t σ)]
  · rw [(t σ).2, ite_eq_left (show (t σ).1 = chosen σ from rfl)]
  · intro τ _ h
    rw [τ.2, ite_eq_right (fun he : τ.1 = chosen σ => h (Subtype.ext he))]
  · simp

private theorem signOf_prod {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    signOf (∏ i, f i) = ∏ i, signOf (f i) := by
  classical
  have aux (s : Finset ι) : signOf (∏ i ∈ s, f i) = ∏ i ∈ s, signOf (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [signOf]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, signOf_mul (hf a) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)), ih]
  exact aux _

omit [IsTotallyReal F] in
private theorem norm_fiber (σ : F →+* ℝ) (x : E) :
    σ (Algebra.norm F x) = ∏ τ : Fiber (E := E) σ, τ.1 x := by
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let _ : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  apply Complex.ofReal_injective
  change algebraMap F ℂ (Algebra.norm F x) = Complex.ofRealHom _
  rw [Algebra.norm_eq_prod_embeddings, map_prod]
  exact (Fintype.prod_equiv (fiberEquiv σ) _ _ fun _ => rfl).symm

omit [IsTotallyReal F] in
private theorem transfer_unit (u : (𝓞 E)ˣ) :
    transfer (F := F) (unitSignature E u) =
      unitSignature F (Units.map (RingOfIntegers.norm F) u) := by
  funext σ
  change (∏ τ : Fiber (E := E) σ, signOf (τ.1 ((u : 𝓞 E) : E))) =
    signOf (σ ((RingOfIntegers.norm F (u : 𝓞 E) : 𝓞 F) : F))
  rw [RingOfIntegers.coe_norm, norm_fiber, signOf_prod]
  exact fun τ => embedding_unit_ne_zero u τ.1

private theorem card_as_signature_index (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] :
    ENat.card (↥(posUnits K) ⧸ (unitSquares K).subgroupOf (posUnits K)) =
      ((unitSignature K).range.index : ℕ∞) := by
  have : ((unitSquares K).subgroupOf (posUnits K)).FiniteIndex :=
    ⟨by change (unitSquares K).relIndex (posUnits K) ≠ 0
        rw [← unitSignatureIndex_proved K]
        exact Subgroup.FiniteIndex.index_ne_zero⟩
  rw [ENat.card_eq_coe_natCard]
  exact congrArg (fun n : ℕ => (n : ℕ∞)) (unitSignatureIndex_proved K).symm

theorem _root_.Formalization.positiveUnitClassesMonotone_proved : PositiveUnitClassesMonotone.{u} := by
  intro F E _ _ _ _ _ _ _
  let t := transfer (F := F) (E := E)
  have h : (unitSignature E).range ≤ (unitSignature F).range.comap t := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, (transfer_unit u).symm⟩
  rw [card_as_signature_index, card_as_signature_index, ENat.natCast_le_natCast]
  rw [← (unitSignature F).range.index_comap_of_surjective (transfer_surjective (F := F) (E := E))]
  exact Subgroup.index_antitone h

end SignatureTransfer
end Formalization
