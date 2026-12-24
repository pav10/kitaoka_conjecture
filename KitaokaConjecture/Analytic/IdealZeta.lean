/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice
public import Mathlib.RingTheory.ClassGroup.Basic
import all KitaokaConjecture.Analytic.MetrizedLattice

/-!
# The zeta function of a fractional ideal

[KKOY, §7]: if `Λ = 𝔞` is a fractional ideal with the norms `|σ_w(·)|`, then `p(α) = |N(α)|`, and
`Z_Λ(s)` is `2 N(𝔞)^{-s} / Reg_K` times the sum of `N(𝔟)^{-s}` over the integral ideals `𝔟` in the
ideal class of `𝔞⁻¹`.

The bijection behind this is `α ↦ 𝔟 = α 𝔞⁻¹` from the orbits of the units on `𝔞 ∖ 0` onto the
nonzero integral ideals `𝔟` with `[𝔟] = [𝔞]⁻¹` (`MetrizedLattice.orbitEquivIdeal`), under which
`|N(α)| = N(𝔞) N(𝔟)`. The identities `MetrizedLattice.zetaReal_ofFractionalIdeal` and
`MetrizedLattice.zeta_ofFractionalIdeal` hold termwise, for every `s` (both series converge
absolutely for `Re s > 1`; elsewhere both sides are `0` by the convention for `tsum`).
-/

public section

noncomputable section

open NumberField

open scoped nonZeroDivisors

namespace Formalization

namespace MetrizedLattice

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- A fractional ideal `𝔞` of `K` as a metrized lattice of rank one in `K`, with the norms
`|σ_w(·)|` [KKOY, §7]. -/
def ofFractionalIdeal (𝔞 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) : MetrizedLattice K K :=
  ofSubmodule ((𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K)
    (FractionalIdeal.fg_unit 𝔞)
    (by rw [ne_eq, FractionalIdeal.coeToSubmodule_eq_bot]; exact 𝔞.ne_zero)
    (fun _ => 1) (fun _ => one_ne_zero)

variable (𝔞 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)

theorem mem_ofFractionalIdeal_lattice (x : K) :
    x ∈ (ofFractionalIdeal 𝔞).lattice ↔ x ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
  Iff.rfl

theorem norm_ofFractionalIdeal_toSpace (w : InfinitePlace K) (x : K) :
    ‖(ofFractionalIdeal 𝔞).toSpace w x‖ = |realEmbedding K w x| := by
  change ‖(1 : ℝ) * realEmbedding K w x‖ = _
  rw [one_mul, Real.norm_eq_abs]

/-- `p(α) = |N(α)|` for the metrized lattice of a fractional ideal [KKOY, §7]. -/
theorem prodNorm_ofFractionalIdeal (x : K) :
    (ofFractionalIdeal 𝔞).prodNorm x = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, EuclideanStructure.prodNorm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [InfinitePlace.mult_isReal ⟨w, IsTotallyReal.isReal w⟩, pow_one,
    norm_ofFractionalIdeal_toSpace, abs_realEmbedding]

omit [IsTotallyReal K] in
/-- The class of a nonzero integral ideal `𝔟` is `[𝔞]⁻¹` if and only if `𝔟 𝔞` is principal. -/
theorem mk0_eq_inv_mk_iff (𝔟 : (Ideal (𝓞 K))⁰) :
    ClassGroup.mk0 𝔟 = (ClassGroup.mk K 𝔞)⁻¹ ↔
      ∃ α : K, α ≠ 0 ∧ ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
        (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α := by
  rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul, ClassGroup.mk_eq_one_iff,
    Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.isPrincipal_iff]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_, hα⟩
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero] at hα
    exact (mul_ne_zero ((FractionalIdeal.mk0 K 𝔟).ne_zero) 𝔞.ne_zero) (by
      rw [← hα, FractionalIdeal.coe_mk0])
  · rintro ⟨α, -, hα⟩
    exact ⟨α, hα⟩

omit [IsTotallyReal K] in
/-- For `α ∈ 𝔞`, the fractional ideal `α 𝔞⁻¹` is integral. -/
private theorem spanSingleton_mul_inv_le_one {α : K}
    (hα : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α *
      ((𝔞⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≤ 1 := by
  rw [← Units.mul_inv 𝔞]
  exact mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.2 hα) _

/-- The integral ideal `α 𝔞⁻¹`, for `α ∈ 𝔞`. -/
private def idealOf {α : K} (hα : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    Ideal (𝓞 K) :=
  (FractionalIdeal.le_one_iff_exists_coeIdeal.1 (spanSingleton_mul_inv_le_one 𝔞 hα)).choose

omit [IsTotallyReal K] in
private theorem coe_idealOf {α : K} (hα : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    ((idealOf 𝔞 hα : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α *
        ((𝔞⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
  (FractionalIdeal.le_one_iff_exists_coeIdeal.1 (spanSingleton_mul_inv_le_one 𝔞 hα)).choose_spec

omit [IsTotallyReal K] in
private theorem coe_idealOf_mul {α : K}
    (hα : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    ((idealOf 𝔞 hα : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
        (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α := by
  rw [coe_idealOf, mul_assoc, Units.inv_mul, mul_one]

omit [IsTotallyReal K] in
private theorem idealOf_mem_nonZeroDivisors {α : K}
    (hα : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) (hα0 : α ≠ 0) :
    idealOf 𝔞 hα ∈ (Ideal (𝓞 K))⁰ := by
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  have h1 := coe_idealOf_mul 𝔞 hα
  rw [h, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot, zero_mul, eq_comm,
    FractionalIdeal.spanSingleton_eq_zero_iff] at h1
  exact hα0 h1

omit [IsTotallyReal K] in
private theorem idealOf_congr {α β : K}
    (hα : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    (hβ : β ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    idealOf 𝔞 hα = idealOf 𝔞 hβ ↔
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) β := by
  rw [← FractionalIdeal.coeIdeal_inj (K := K), ← coe_idealOf_mul 𝔞 hα, ← coe_idealOf_mul 𝔞 hβ]
  exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ 𝔞.ne_zero h⟩

private theorem mem_of_nonzeroVector (x : (ofFractionalIdeal 𝔞).NonzeroVectors) :
    ((x.1 : (ofFractionalIdeal 𝔞).lattice) : K) ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :=
  x.1.2

/-- `α 𝔞⁻¹` for a nonzero vector `α` of the lattice `𝔞`, as a nonzero integral ideal in the
class of `𝔞⁻¹`. -/
private def idealOfVector (x : (ofFractionalIdeal 𝔞).NonzeroVectors) :
    {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K 𝔞)⁻¹} :=
  ⟨⟨idealOf 𝔞 (mem_of_nonzeroVector 𝔞 x),
      idealOf_mem_nonZeroDivisors 𝔞 (mem_of_nonzeroVector 𝔞 x) fun h => x.2 (Subtype.ext h)⟩,
    (mk0_eq_inv_mk_iff 𝔞 _).2
      ⟨_, fun h => x.2 (Subtype.ext h), coe_idealOf_mul 𝔞 (mem_of_nonzeroVector 𝔞 x)⟩⟩

private theorem coe_unitSMul_nonzeroVector (ε : (𝓞 K)ˣ) (x : (ofFractionalIdeal 𝔞).NonzeroVectors) :
    (((ε • x : (ofFractionalIdeal 𝔞).NonzeroVectors).1 : (ofFractionalIdeal 𝔞).lattice) : K) =
      ((ε : 𝓞 K) : K) * (x.1 : K) :=
  rfl

private theorem idealOfVector_eq_iff (x y : (ofFractionalIdeal 𝔞).NonzeroVectors) :
    idealOfVector 𝔞 x = idealOfVector 𝔞 y ↔ ∃ ε : (𝓞 K)ˣ, ε • y = x := by
  have key : idealOfVector 𝔞 x = idealOfVector 𝔞 y ↔
      idealOf 𝔞 (mem_of_nonzeroVector 𝔞 x) = idealOf 𝔞 (mem_of_nonzeroVector 𝔞 y) := by
    simp only [idealOfVector, Subtype.mk.injEq]
  rw [key, idealOf_congr, FractionalIdeal.spanSingleton_eq_spanSingleton]
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨ε⁻¹, Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_unitSMul_nonzeroVector, ← hε, Units.smul_def, Algebra.smul_def, ← mul_assoc]
    change (((ε⁻¹ * ε : (𝓞 K)ˣ) : 𝓞 K) : K) * _ = _
    rw [inv_mul_cancel, Units.val_one]
    exact one_mul _
  · rintro ⟨ε, rfl⟩
    refine ⟨ε⁻¹, ?_⟩
    rw [coe_unitSMul_nonzeroVector, Units.smul_def, Algebra.smul_def, ← mul_assoc]
    change (((ε⁻¹ * ε : (𝓞 K)ˣ) : 𝓞 K) : K) * _ = _
    rw [inv_mul_cancel, Units.val_one]
    exact one_mul _

/-- The bijection `α ↦ α 𝔞⁻¹` from the orbits of the units on `𝔞 ∖ 0` onto the nonzero integral
ideals in the class of `𝔞⁻¹` [KKOY, §7]. -/
def orbitEquivIdeal :
    MulAction.orbitRel.Quotient (𝓞 K)ˣ (ofFractionalIdeal 𝔞).NonzeroVectors ≃
      {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K 𝔞)⁻¹} :=
  Equiv.ofBijective
    (Quotient.lift (idealOfVector 𝔞) fun x y h => (idealOfVector_eq_iff 𝔞 x y).2 h) (by
      constructor
      · intro o o'
        induction o using Quotient.inductionOn
        induction o' using Quotient.inductionOn
        intro h
        exact Quotient.sound ((idealOfVector_eq_iff 𝔞 _ _).1 h)
      · rintro ⟨𝔟, h𝔟⟩
        obtain ⟨α, hα0, hα⟩ := (mk0_eq_inv_mk_iff 𝔞 𝔟).1 h𝔟
        have hmem : α ∈ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α ≤
              (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
            rw [← hα]
            exact mul_le_of_le_one_left zero_le (FractionalIdeal.coeIdeal_le_one)
          exact FractionalIdeal.spanSingleton_le_iff_mem.1 h1
        refine ⟨Quotient.mk _ ⟨⟨α, (mem_ofFractionalIdeal_lattice 𝔞 α).2 hmem⟩,
          fun h => hα0 (congrArg Subtype.val h)⟩, ?_⟩
        refine Subtype.ext (Subtype.ext ?_)
        change idealOf 𝔞 hmem = (𝔟 : Ideal (𝓞 K))
        rw [← FractionalIdeal.coeIdeal_inj (K := K)]
        refine mul_right_cancel₀ 𝔞.ne_zero ?_
        rw [coe_idealOf_mul, hα])

private theorem coe_orbitEquivIdeal_mk (x : (ofFractionalIdeal 𝔞).NonzeroVectors) :
    ((orbitEquivIdeal 𝔞 (Quotient.mk _ x) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      idealOf 𝔞 (mem_of_nonzeroVector 𝔞 x) :=
  rfl

/-- Under `orbitEquivIdeal`, `p(α) = |N(α)| = N(𝔞) N(α 𝔞⁻¹)` [KKOY, §7]. -/
theorem orbitProdNorm_eq_mul_absNorm
    (o : MulAction.orbitRel.Quotient (𝓞 K)ˣ (ofFractionalIdeal 𝔞).NonzeroVectors) :
    (ofFractionalIdeal 𝔞).orbitProdNorm o =
      (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (Ideal.absNorm ((orbitEquivIdeal 𝔞 o : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) := by
  induction o using Quotient.inductionOn with
  | h x =>
  rw [coe_orbitEquivIdeal_mk]
  change (ofFractionalIdeal 𝔞).prodNorm (x.1 : K) = _
  have h := congrArg FractionalIdeal.absNorm (coe_idealOf_mul 𝔞 (mem_of_nonzeroVector 𝔞 x))
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton] at h
  rw [prodNorm_ofFractionalIdeal, ← Rat.cast_abs, ← h]
  push_cast
  ring

/-- [KKOY, §7]: for the metrized lattice `Λ = 𝔞` of a fractional ideal with the norms `|σ_w(·)|`,
`Z_Λ(s) = (2 N(𝔞)^{-s} / Reg_K) ∑_𝔟 N(𝔟)^{-s}`, where `𝔟` runs over the integral ideals in the
ideal class of `𝔞⁻¹`. -/
theorem zetaReal_ofFractionalIdeal (s : ℝ) :
    (ofFractionalIdeal 𝔞).zetaReal s =
      2 * (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) ^ (-s) /
          NumberField.Units.regulator K *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K 𝔞)⁻¹},
          (Ideal.absNorm ((𝔟 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
  have h : ∀ o, (ofFractionalIdeal 𝔞).orbitProdNorm o ^ (-s) =
      (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) ^ (-s) *
        (Ideal.absNorm ((orbitEquivIdeal 𝔞 o : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
    intro o
    have h0 : (0 : ℝ) ≤ (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg _
    rw [orbitProdNorm_eq_mul_absNorm, Real.mul_rpow h0 (Nat.cast_nonneg _)]
  rw [zetaReal, tsum_congr h, tsum_mul_left,
    (orbitEquivIdeal 𝔞).tsum_eq
      (fun 𝔟 => (Ideal.absNorm ((𝔟 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  ring

/-- [KKOY, §7]: the identity of `zetaReal_ofFractionalIdeal` for complex `s`. -/
theorem zeta_ofFractionalIdeal (s : ℂ) :
    (ofFractionalIdeal 𝔞).zeta s =
      2 * ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) : ℂ) ^
          (-s) / (NumberField.Units.regulator K : ℂ) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K 𝔞)⁻¹},
          ((Ideal.absNorm ((𝔟 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-s) := by
  have h : ∀ o, (((ofFractionalIdeal 𝔞).orbitProdNorm o : ℝ) : ℂ) ^ (-s) =
      ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) : ℂ) ^
          (-s) *
        ((Ideal.absNorm ((orbitEquivIdeal 𝔞 o : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) : ℂ) ^
          (-s) := by
    intro o
    have h0 : (0 : ℝ) ≤ (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg _
    rw [orbitProdNorm_eq_mul_absNorm, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg h0 (Nat.cast_nonneg _)]
  rw [zeta, tsum_congr h, tsum_mul_left,
    (orbitEquivIdeal 𝔞).tsum_eq (fun 𝔟 =>
      ((Ideal.absNorm ((𝔟 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-s))]
  ring

end MetrizedLattice

end Formalization
