/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.QuadraticIntegerModel
public import KitaokaConjecture.QuadraticUnits
public import Mathlib.Data.ZMod.Basic
import KitaokaConjecture.QuadraticIntegralBasis

/-! # The dyadic prime of `ℚ(√2)`

In the integral basis `1,ω`, reduction at `(ω)` keeps the first coordinate modulo two.
We apply this map to the two families in [KK, Proposition 3.7] to verify the example after (Dy).
-/

public section

open NumberField

namespace Formalization
namespace SqrtTwo

/-- The quotient map `a + bω ↦ a mod 2` of `ℤ[√2]` onto `𝔽₂`, sending `ω` to `0`. -/
@[expose] def residueQA : QuadraticAlgebra ℤ (2 : ℤ) (0 : ℤ) →+* ZMod 2 where
  toFun z := (z.re : ZMod 2)
  map_one' := by
    change (((1 : QuadraticAlgebra ℤ (2 : ℤ) (0 : ℤ)).re : ℤ) : ZMod 2) = 1
    rw [QuadraticAlgebra.re_one]; exact Int.cast_one
  map_zero' := by change (((0 : QuadraticAlgebra ℤ (2 : ℤ) (0 : ℤ)).re : ℤ) : ZMod 2) = 0; simp
  map_add' z w := by change (((z + w).re : ℤ) : ZMod 2) = (z.re : ZMod 2) + (w.re : ZMod 2); simp
  map_mul' z w := by
    have : (2 : ZMod 2) = 0 := by decide
    change (((z * w).re : ℤ) : ZMod 2) = (z.re : ZMod 2) * (w.re : ZMod 2)
    simp [QuadraticAlgebra.re_mul, this]

theorem residueQA_omega : residueQA QuadraticAlgebra.omega = 0 := by
  simp [residueQA, QuadraticAlgebra.omega]

theorem residueQA_surjective : Function.Surjective residueQA := by
  intro x
  exact ⟨⟨(x.val : ℤ), 0⟩, by simp [residueQA]⟩

/-- The kernel of the residue map is `(ω)`, via integer-pair multiplication
`ω * (y₀ + y₁ ω) = 2 y₁ + y₀ ω`. -/
theorem residueQA_eq_zero_iff (z : QuadraticAlgebra ℤ (2 : ℤ) (0 : ℤ)) :
    residueQA z = 0 ↔ QuadraticAlgebra.omega ∣ z := by
  constructor
  · intro hz
    have hz' : (z.re : ZMod 2) = 0 := hz
    have h2 : ((2 : ℕ) : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp hz'
    obtain ⟨k, hk⟩ := h2
    push_cast at hk
    refine ⟨⟨z.im, k⟩, ?_⟩
    ext
    · simp [QuadraticAlgebra.omega, hk]
    · simp [QuadraticAlgebra.omega]
  · rintro ⟨y, rfl⟩
    rw [map_mul, residueQA_omega, zero_mul]

end SqrtTwo

namespace QuadUnits.IntModel

open SqrtTwo

variable {K : Type*} [Field K] [NumberField K] (h : IntModel K 2 0)

/-- The integral basis element corresponding to `√2`. -/
@[expose] def sqrtTwoGenerator : 𝓞 K := h.e QuadraticAlgebra.omega

theorem gen_mul_gen : h.sqrtTwoGenerator * h.sqrtTwoGenerator = 2 := by
  have hq : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ 2 0) * QuadraticAlgebra.omega = 1 + 1 := by
    apply QuadraticAlgebra.ext <;> decide
  unfold sqrtTwoGenerator
  rw [← map_mul, hq, map_add, map_one]
  norm_num

/-- The residue map `𝓞 K → 𝔽₂` of `ℚ(√2)`. -/
@[expose] noncomputable def residue : 𝓞 K →+* ZMod 2 :=
  residueQA.comp h.e.symm.toRingHom

theorem equiv_omega : h.e QuadraticAlgebra.omega = h.sqrtTwoGenerator := (rfl)

theorem residue_surjective : Function.Surjective h.residue := by
  intro x
  obtain ⟨z, hz⟩ := residueQA_surjective x
  exact ⟨h.e z, by simp [residue, hz]⟩

theorem residue_eq_zero_iff (x : 𝓞 K) : h.residue x = 0 ↔ h.sqrtTwoGenerator ∣ x := by
  have : h.residue x = residueQA (h.e.symm x) := rfl
  rw [this, residueQA_eq_zero_iff, ← h.equiv_omega]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨h.e y, by rw [← map_mul, ← hy]; simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨h.e.symm y, by simp⟩

theorem residue_gen : h.residue h.sqrtTwoGenerator = 0 :=
  (h.residue_eq_zero_iff _).mpr dvd_rfl

/-- The prime `P = (√2)`. -/
@[expose] def prime : Ideal (𝓞 K) := Ideal.span {h.sqrtTwoGenerator}

theorem prime_eq_ker : h.prime = RingHom.ker h.residue := by
  ext x
  rw [prime, Ideal.mem_span_singleton, RingHom.mem_ker, h.residue_eq_zero_iff]

instance prime_isPrime : h.prime.IsPrime := by
  rw [h.prime_eq_ker]
  exact RingHom.ker_isPrime _

theorem prime_isMaximal : h.prime.IsMaximal := by
  rw [h.prime_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _ h.residue_surjective

/-- `𝓞 K / (√2) ≅ 𝔽₂`. -/
@[expose] noncomputable def residueFieldEquiv : (𝓞 K ⧸ h.prime) ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq h.prime_eq_ker).trans
    (RingHom.quotientKerEquivOfSurjective h.residue_surjective)

theorem not_isUnit_gen : ¬ IsUnit h.sqrtTwoGenerator := by
  intro hu
  have := hu.map h.residue
  rw [h.residue_gen] at this
  exact not_isUnit_zero this

/-- Every unit of `𝓞 K` reduces to `1` modulo `(√2)`. -/
theorem residue_unit (u : (𝓞 K)ˣ) : h.residue (u : 𝓞 K) = 1 := by
  have hu : IsUnit (h.residue (u : 𝓞 K)) := u.isUnit.map _
  have hne : h.residue (u : 𝓞 K) ≠ 0 := hu.ne_zero
  revert hne
  generalize h.residue (u : 𝓞 K) = x
  revert x
  decide

theorem gen_dvd_unit_sub_one (u : (𝓞 K)ˣ) : h.sqrtTwoGenerator ∣ (u : 𝓞 K) - 1 := by
  rw [← h.residue_eq_zero_iff, map_sub, h.residue_unit, map_one, sub_self]

theorem dyadic_prime : Dyadic h.prime := by
  refine ⟨h.prime_isPrime, ?_⟩
  rw [prime, Ideal.mem_span_singleton]
  exact ⟨h.sqrtTwoGenerator, h.gen_mul_gen.symm⟩

theorem two_mem_prime_sq : (2 : 𝓞 K) ∈ h.prime ^ 2 := by
  rw [prime, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← h.gen_mul_gen]
  exact ⟨1, by ring⟩

theorem two_notMem_prime_cube : (2 : 𝓞 K) ∉ h.prime ^ 3 := by
  rw [prime, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h0 : h.sqrtTwoGenerator * h.sqrtTwoGenerator * (1 - h.sqrtTwoGenerator * c) = 0 := by
    linear_combination h.gen_mul_gen + hc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rw [h.gen_mul_gen] at h1
    exact two_ne_zero h1
  · exact h.not_isUnit_gen (IsUnit.of_mul_eq_one (a := h.sqrtTwoGenerator) c (by linear_combination -h1))

theorem ramifiedAtTwo : RamifiedAtTwo h.prime := ⟨h.dyadic_prime, h.two_mem_prime_sq⟩

end QuadUnits.IntModel

universe u

/-- The three clauses of (Dy) hold for the specific prime `(√2)` in `ℚ(√2)`
[KKOY, §5, paragraph after (Dy), p. 9]. -/
theorem exists_sqrt_two_dyadic_prime {K : Type u} [Field K] [NumberField K]
    (hb : QuadraticIntegralBasis.{u}) (hc : SqrtTwoIndecomposables.{u}) (hK : RootField K 2) :
    ∃ s : 𝓞 K, s ^ 2 = 2 ∧ PosUnitsSquare K ∧ (∀ x : 𝓞 K, Indecomp x → DoubleSumSq x) ∧
      RamifiedAtTwo (Ideal.span {s}) ∧
      ∀ x : 𝓞 K, Indecomp x → ¬ IsUnit x → x ∈ Ideal.span {s} := by
  obtain ⟨t, ht, hgen⟩ := hK
  obtain ⟨M, hω, hp, hm⟩ := QuadUnits.exists_intModel_two hb (t := t) (by simpa using ht) hgen
  let s := M.sqrtTwoGenerator
  have hsk : (s : K) = t := by
    change ((M.e QuadraticAlgebra.omega : 𝓞 K) : K) = t
    rw [M.coe_e, hω]; simp [QuadraticAlgebra.omega]
  obtain ⟨σ,hplus⟩ := M.emb_p
  have hroot : IsPositiveRootGenerator 2 σ s := by
    refine ⟨?_, ?_⟩
    · rw [hsk, ← hω, hplus, hp]; norm_num
    · rwa [hsk]
  have hposUnits : PosUnitsSquare K := by
    apply M.posUnitsSquare_iff.mpr
    intro v hv
    have hv' : QuadUnits.rd2.IsPos (v : QuadraticAlgebra ℤ 2 0) := by
      simpa [QuadUnits.IntModel.IsPos, QuadUnits.IntModel.evalP, QuadUnits.IntModel.evalM,
        QuadUnits.RealRootData.IsPos, QuadUnits.RealRootData.evalP_apply,
        QuadUnits.RealRootData.evalM_apply, hp, hm, QuadUnits.rd2_rp, QuadUnits.rd2_rm] using hv
    obtain ⟨k,hk⟩ := (QuadUnits.isPos_iff_units2 v).mp hv'
    exact ⟨QuadUnits.eps2 ^ k, by rw [hk,two_mul,zpow_add]⟩
  have he : s^2 = 2 := by rw [sq]; exact M.gen_mul_gen
  refine ⟨s, he, hposUnits, ?_, M.ramifiedAtTwo, ?_⟩
  · intro x hx
    rcases (hc K σ s hroot x).mp hx with ⟨v,hv|hv⟩
    · exact ⟨v,v,by rw [hv]; ring⟩
    · refine ⟨v, (1+s)*(v : 𝓞 K), ?_⟩
      rw [hv]; linear_combination (-(v : 𝓞 K)^2)*he
  · intro x hx hnu
    rcases (hc K σ s hroot x).mp hx with ⟨v,hv|hv⟩
    · exact (hnu (hv.symm ▸ v.isUnit.pow 2)).elim
    · rw [Ideal.mem_span_singleton, hv]
      refine ⟨(s+1)*(v : 𝓞 K)^2, ?_⟩
      change (2+s)*(v : 𝓞 K)^2 = s*((s+1)*(v : 𝓞 K)^2)
      linear_combination (-(v : 𝓞 K)^2)*he

/-- In `ℚ(√2)` the hypothesis (Dy) holds [KKOY, §5, paragraph after (Dy), p. 9]. -/
theorem dy_of_rootField_two {K : Type u} [Field K] [NumberField K]
    (hb : QuadraticIntegralBasis.{u}) (hc : SqrtTwoIndecomposables.{u})
    (hK : RootField K 2) : Dy K := by
  obtain ⟨s, _, hU, hsum, hP, hmem⟩ := exists_sqrt_two_dyadic_prime hb hc hK
  exact ⟨hU, hsum, Ideal.span {s}, hP, hmem⟩

/-- A number field generated by the square root of a natural number is totally real. -/
theorem isTotallyReal_of_rootField {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hK : RootField K m) : IsTotallyReal K := by
  obtain ⟨t, ht, hgen⟩ := hK
  let F := maximalRealSubfield K
  let E : IntermediateField ℚ K := F.toIntermediateField fun q => by
    change (q : K) ∈ F
    exact SubfieldClass.ratCast_mem F q
  have htF : t ∈ F := by
    rw [mem_maximalRealSubfield_iff]
    intro σ
    have hsq : (σ t) ^ 2 = (↑(Real.sqrt (m : ℝ)) : ℂ) ^ 2 := by
      rw [← map_pow, ht, map_natCast, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h <;> rw [h] <;> simp
  have htop : (⊤ : IntermediateField ℚ K) ≤ E := by
    rw [← hgen, IntermediateField.adjoin_simple_le_iff]
    exact htF
  apply maximalRealSubfield_eq_top_iff_isTotallyReal.mp
  exact top_unique fun x _ => htop (show x ∈ (⊤ : IntermediateField ℚ K) from by simp)

/-- The universal form `⟨1, 1, 2+√2⟩` of [CKR, Theorem 3.1] verifies the lifting
hypothesis of [KK, Proposition 3.7] over `ℚ(√2)` itself. -/
theorem sqrtTwoIndecomposables_of_universalForm
    (hCKR : RealQuadraticIsometryClasses.{u}) (hKK : IndecomposablesOfUniversalSqrtTwoForm.{u}) :
    SqrtTwoIndecomposables.{u} := by
  intro K _ _ σ s hs
  have hsK : (s : K) ^ 2 = 2 := by
    apply σ.injective
    rw [map_pow, hs.1, Real.sq_sqrt (Nat.cast_nonneg _), map_ofNat]
    norm_num
  have hK : RootField K 2 := ⟨(s : K), by exact_mod_cast hsK, hs.2⟩
  have := isTotallyReal_of_rootField hK
  have hsO : s ^ 2 = 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_ofNat]
    exact hsK
  let Q := unitBinaryForm (K := K) 1 0 (2 + s)
  have hQ : Q ∈ sqrtTwoForms s := Set.mem_insert _ _
  have hu := (hCKR.1 K σ s hs Q).mpr ⟨Q, hQ, QuadraticMap.Equivalent.refl Q⟩
  exact hKK K s hsO ⟨Q, hQ, hu.2.2⟩

/-- The example after (Dy) in [KKOY, §5, p. 9], derived from the general literature premises. -/
theorem dy_of_rootField_two_of_cited_results {K : Type u} [Field K] [NumberField K]
    (hb : QuadraticIntegralBasis.{u}) (hCKR : RealQuadraticIsometryClasses.{u})
    (hKK : IndecomposablesOfUniversalSqrtTwoForm.{u}) (hK : RootField K 2) : Dy K :=
  dy_of_rootField_two hb (sqrtTwoIndecomposables_of_universalForm hCKR hKK) hK

/-- For the example after (Dy) in [KKOY, §5, p. 9], the prime witnessing (Dy) can be
chosen as `(√2)`. The integral-basis input is discharged by its Lean proof. -/
theorem exists_sqrt_two_dyadic_prime_of_cited_results {K : Type u} [Field K] [NumberField K]
    (hCKR : RealQuadraticIsometryClasses.{u}) (hKK : IndecomposablesOfUniversalSqrtTwoForm.{u})
    (hK : RootField K 2) :
    ∃ s : 𝓞 K, s ^ 2 = 2 ∧ PosUnitsSquare K ∧ (∀ x : 𝓞 K, Indecomp x → DoubleSumSq x) ∧
      RamifiedAtTwo (Ideal.span {s}) ∧
      ∀ x : 𝓞 K, Indecomp x → ¬ IsUnit x → x ∈ Ideal.span {s} :=
  exists_sqrt_two_dyadic_prime QuadraticBasisProof.quadraticIntegralBasis_proved
    (sqrtTwoIndecomposables_of_universalForm hCKR hKK) hK

end Formalization
