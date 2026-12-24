/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.MinimalSubfield
public import KitaokaConjecture.TraceMinimal
public import KitaokaConjecture.RootFields
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Normalizing the unit parameter to `u = 1` (Theorem 6.3, step E)

Let `F ∈ {ℚ(√3), ℚ(√5)}` be a proper subfield of the totally real field `K` and let `x` be
`F`-minimal with parameters `(A, y, u)` (`MinimalSubfieldParameters`, step A).  Granting that `u`
is totally positive (step D, the local hypothesis `UnitParameterPositive`) we prove, following
[KKOY, proof of Theorem 6.3, paragraph choosing `μ = 1`, p. 12]:

* `(Tr_{F/ℚ} u⁻¹ = Tr_{F/ℚ} u)` and the trace identities
  `Tr x = [K:F(y)] (2 Tr u + 2A)`, `Tr (u⁻¹ x) = [K:F(y)] (4 + A Tr u)`
  (`trace_data`), whence `Tr x - Tr (x/u) = [K:F(y)] (2 - A) (Tr u - 2)`;
* (1) `A = 1 → u = 1` (`u_eq_one_of_A_one`, Lemma 2.1 equality case);
* (2) `A = 2` and `u = μ²` implies `u = 1` (`u_eq_one_of_A_two_square`): `x/u` is `F`-minimal, with
  root `y/μ`; the prescribed-root constructor `exists_params_of_sq` (Lemma 3.5 as in step A) gives
  `x/u ± y/μ ∈ F`, whence `μ = ±1`;
* (3) `A = 2` and `u` not a square: `F = ℚ(√3)`, `2u = w²`, `x/u = (y/w)²` is `F`-minimal and a
  square, and (1) applies (`exists_halfsquare_normalization`);
* the conclusion `exists_normalized_minimal`: an `F`-minimal `x'` with parameter `u' = 1`.

The exceptional-field unit facts used below are supplied by `ExceptionalUnits`.
The sign argument in `ParameterSign` supplies positivity for each new minimal element,
including the element obtained by dividing by a nonsquare positive unit.
-/

public section

open NumberField Polynomial IntermediateField

namespace Formalization

namespace UnitParameter

/-! ### Interface hypotheses -/

/-- Local input: the unit parameter of every `F`-minimal element is
totally positive. -/
@[expose] def UnitParameterPositive {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) : Prop :=
  ∀ (x : 𝓞 K) (P : MinimalSubfieldParameters F x),
    TraceMinimal (subfieldAddSubgroup F) x → Pos P.u

/-- Local input: over `ℚ(√5)` all totally positive units are
squares of units. -/
@[expose] def PosUnitFactsSqrtFive (F : Type*) [Field F] [NumberField F] : Prop :=
  RootField F 5 → PosUnitsSquare F

/-- Local input: over `ℚ(√3)` if a totally positive unit is not a
square then twice it is a square. -/
@[expose] def PosUnitFactsSqrtThree (F : Type*) [Field F] [NumberField F] : Prop :=
  RootField F 3 → ∀ u : (𝓞 F)ˣ, Pos (u : 𝓞 F) → ¬ IsSquare (u : 𝓞 F) →
    IsSquare (2 * (u : 𝓞 F))

/-! ### Algebra in a quadratic field -/

section Quadratic

variable {L : Type*} [Field L] [NumberField L]

/-- Cayley–Hamilton in a quadratic number field (not yet in the pinned Mathlib). -/
theorem sq_sub_trace_add_norm_eq_zero (hdeg : Module.finrank ℚ L = 2) (a : L) :
    a ^ 2 - Algebra.trace ℚ L a • a + algebraMap ℚ L (Algebra.norm ℚ a) = 0 := by
  let b := Module.finBasisOfFinrankEq ℚ L hdeg
  have h0 := Algebra.aeval_self_charpoly_lmul (R := ℚ) a
  have hc : (Algebra.leftMulMatrix b a).charpoly = (Algebra.lmul ℚ L a).charpoly :=
    LinearMap.charpoly_toMatrix _ b
  rw [← hc, Matrix.charpoly_fin_two] at h0
  simpa [← Algebra.trace_eq_matrix_trace b, ← Algebra.norm_eq_matrix_det b, Algebra.smul_def,
    sub_eq_add_neg, pow_two] using h0

/-- In a quadratic number field, a norm-one element has the same trace as its inverse. -/
theorem trace_inv_eq_of_norm_one (hdeg : Module.finrank ℚ L = 2) {a : L}
    (ha : Algebra.norm ℚ a = 1) : Algebra.trace ℚ L a⁻¹ = Algebra.trace ℚ L a := by
  have hA := sq_sub_trace_add_norm_eq_zero hdeg a
  have hB := sq_sub_trace_add_norm_eq_zero hdeg a⁻¹
  rw [ha, map_one] at hA
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hA
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hNb : Algebra.norm ℚ a⁻¹ = 1 := by
    have h1 : Algebra.norm ℚ a * Algebra.norm ℚ a⁻¹ = 1 := by
      rw [← map_mul, hinv, map_one]
    rwa [ha, one_mul] at h1
  rw [hNb, map_one] at hB
  simp only [Rat.smul_def] at hA hB
  have key : (((Algebra.trace ℚ L a - Algebra.trace ℚ L a⁻¹ : ℚ)) : L) * a⁻¹ = 0 := by
    push_cast
    linear_combination hB - a⁻¹ ^ 2 * hA +
      (a * a⁻¹ + 1 - (Algebra.trace ℚ L a : L) * a⁻¹) * hinv
  rcases mul_eq_zero.mp key with h | h
  · have : Algebra.trace ℚ L a - Algebra.trace ℚ L a⁻¹ = 0 := by exact_mod_cast h
    linarith
  · exact absurd h (inv_ne_zero ha0)

theorem trace_natCast (hdeg : Module.finrank ℚ L = 2) (A : ℕ) :
    Algebra.trace ℚ L (A : L) = 2 * A := by
  have h : Algebra.trace ℚ L (algebraMap ℚ L (A : ℚ)) = Module.finrank ℚ L • (A : ℚ) :=
    Algebra.trace_algebraMap _
  rw [map_natCast] at h
  rw [h, hdeg, nsmul_eq_mul]
  norm_num

theorem trace_two (hdeg : Module.finrank ℚ L = 2) : Algebra.trace ℚ L (2 : L) = 4 := by
  have := trace_natCast hdeg 2
  norm_num at this
  exact this

theorem trace_two_mul_add (hdeg : Module.finrank ℚ L = 2) (u : L) (A : ℕ) :
    Algebra.trace ℚ L (2 * u + (A : L)) = 2 * Algebra.trace ℚ L u + 2 * A := by
  have h2 : (2 : L) * u = u + u := two_mul u
  rw [map_add, h2, map_add, trace_natCast hdeg]
  ring

/-- `Tr (e (2u + A)) = 4 + A Tr u` if `u e = 1` and `Tr e = Tr u`. -/
theorem trace_inv_mul (hdeg : Module.finrank ℚ L = 2) {u e : L} (hue : u * e = 1)
    (htr : Algebra.trace ℚ L e = Algebra.trace ℚ L u) (A : ℕ) :
    Algebra.trace ℚ L (e * (2 * u + (A : L))) = 4 + A * Algebra.trace ℚ L u := by
  have h : e * (2 * u + (A : L)) = 2 + (A : ℚ) • e := by
    rw [Rat.smul_def]
    push_cast
    linear_combination 2 * hue
  rw [h, map_add, map_smul, htr, trace_two hdeg, smul_eq_mul]

omit [NumberField L] in
/-- Cancellation in a field: used to conclude `μ = ±1`. -/
theorem sq_eq_one_aux {a m e s : L} (hs : s = 1 ∨ s = -1) (ham : a * m = 1) (hem : e = m * m)
    (h : s * m = e) : a * a = 1 := by
  have hm0 : m ≠ 0 := right_ne_zero_of_mul_eq_one ham
  have hsm : s = m := by
    apply mul_right_cancel₀ hm0
    rw [h, hem]
  rw [← hsm] at ham
  rcases hs with rfl | rfl
  · have : a = 1 := by linear_combination ham
    simp [this]
  · have : a = -1 := by linear_combination (-1 : L) * ham
    simp [this]

end Quadratic

theorem finrank_eq_two_of_rootField {F : Type*} [Field F] [NumberField F]
    (h : RootField F 3 ∨ RootField F 5) : Module.finrank ℚ F = 2 := by
  rcases h with h | h
  · exact rootField_finrank_of_prime Nat.prime_three h
  · exact rootField_finrank_of_prime Nat.prime_five h

/-! ### Positivity -/

theorem pos_of_mul_eq_one {L : Type*} [Field L] [NumberField L] {u v : 𝓞 L} (hp : Pos u)
    (h : u * v = 1) : Pos v := by
  intro σ
  have hc : (u : L) * (v : L) = 1 := by
    exact_mod_cast congrArg (fun z : 𝓞 L => (z : L)) h
  have h1 : σ (u : L) * σ (v : L) = 1 := by rw [← map_mul, hc, map_one]
  have hu := hp σ
  by_contra hneg
  push Not at hneg
  nlinarith

/-! ### The inclusion `𝓞 F → 𝓞 K` -/

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
variable {F : IntermediateField ℚ K}

instance finiteDimensional_over_subfield (F : IntermediateField ℚ K) : FiniteDimensional F K :=
  FiniteDimensional.right ℚ F K

/-- The inclusion of rings of integers `𝓞 F → 𝓞 K`. -/
abbrev incl (F : IntermediateField ℚ K) : 𝓞 F →+* 𝓞 K :=
  RingOfIntegers.mapRingHom (algebraMap F K)

omit [IsTotallyReal K] in
theorem coe_incl (z : 𝓞 F) : ((incl F z : 𝓞 K) : K) = ((z : F) : K) := by
  simp [incl, RingOfIntegers.mapRingHom_apply]

omit [IsTotallyReal K] in
theorem coe_incl_mul (η : 𝓞 F) (x : 𝓞 K) :
    ((incl F η * x : 𝓞 K) : K) = ((η : F) : K) * (x : K) := by
  simp [incl, RingOfIntegers.mapRingHom_apply]

omit [IsTotallyReal K] in
theorem incl_injective : Function.Injective (incl F) := by
  intro a b h
  apply Subtype.ext
  have := congrArg (fun z : 𝓞 K => (z : K)) h
  simp only [coe_incl] at this
  exact Subtype.val_injective this

omit [IsTotallyReal K] in
theorem pos_incl {z : 𝓞 F} (hz : Pos z) : Pos (incl F z) := by
  intro τ
  rw [coe_incl]
  have := hz (τ.comp (algebraMap F K))
  simpa using this

omit [IsTotallyReal K] in
/-- `Tr_{K/ℚ} z = [K:F] Tr_{F/ℚ} z` for `z ∈ 𝓞 F`. -/
theorem trace_incl (z : 𝓞 F) :
    (Algebra.trace ℤ (𝓞 K) (incl F z) : ℚ) =
      (Module.finrank F K : ℚ) * Algebra.trace ℚ F (z : F) := by
  rw [Algebra.coe_trace_int, coe_incl, ← Algebra.trace_trace (S := F)]
  have h : Algebra.trace F K (algebraMap F K (z : F)) = Module.finrank F K • (z : F) :=
    Algebra.trace_algebraMap _
  have h' : ((z : F) : K) = algebraMap F K (z : F) := rfl
  rw [h', h, map_nsmul, nsmul_eq_mul]

omit [IsTotallyReal K] in
theorem finrank_adjoin_pos (y : K) : 0 < Module.finrank F⟮y⟯ K := by
  have : FiniteDimensional F⟮y⟯ K := FiniteDimensional.right F _ K
  exact Module.finrank_pos

omit [IsTotallyReal K] in
/-- `η x ∉ F` for `x ∉ F` and `η ≠ 0` in `𝓞 F`. -/
theorem coe_incl_mul_not_mem {x : 𝓞 K} (hx : (x : K) ∉ subfieldAddSubgroup F) {η : 𝓞 F}
    (hη : η ≠ 0) : ((incl F η * x : 𝓞 K) : K) ∉ subfieldAddSubgroup F := by
  intro hmem
  apply hx
  rw [mem_subfieldAddSubgroup] at hmem ⊢
  rw [coe_incl_mul] at hmem
  have hη' : (η : F) ≠ 0 := fun h => hη (Subtype.ext h)
  have hηK : ((η : F) : K) ≠ 0 := by
    intro h
    apply hη'
    exact_mod_cast h
  have h1 : (x : K) = ((η : F) : K)⁻¹ * (((η : F) : K) * (x : K)) :=
    (inv_mul_cancel_left₀ hηK _).symm
  rw [h1]
  exact mul_mem (inv_mem (SetLike.coe_mem (η : F))) hmem

omit [IsTotallyReal K] in
/-- `x ↦ η x` preserves `F`-minimality of `x` for a totally positive unit `η ∈ 𝓞 F` as soon as
the trace is unchanged. -/
theorem traceMinimal_mul {x : 𝓞 K} (hx : TraceMinimal (subfieldAddSubgroup F) x) {η : 𝓞 F}
    (hηp : Pos η) (hηu : IsUnit η)
    (htr : Algebra.trace ℤ (𝓞 K) (incl F η * x) = Algebra.trace ℤ (𝓞 K) x) :
    TraceMinimal (subfieldAddSubgroup F) (incl F η * x) := by
  refine ⟨(pos_incl hηp).mul hx.1, coe_incl_mul_not_mem hx.2.1 hηu.ne_zero, ?_⟩
  intro z hz hzS
  rw [htr]
  exact hx.2.2 z hz hzS

omit [IsTotallyReal K] in
/-- If `y ∉ F` and `c y ∈ F` with `c ∈ F` then `c = 0`. -/
theorem coeff_eq_zero {y : K} (hy : y ∉ F) {c : F} {z : K} (hz : z ∈ F)
    (h : (c : K) * y = z) : c = 0 := by
  by_contra hc
  apply hy
  have hc' : (c : K) ≠ 0 := by
    intro h0
    apply hc
    exact_mod_cast h0
  have : y = (c : K)⁻¹ * z := by rw [← h, inv_mul_cancel_left₀ hc']
  rw [this]
  exact mul_mem (inv_mem (SetLike.coe_mem c)) hz

/-! ### Trace identities -/

/-- The trace comparison of step E: with `u η = 1`,
`Tr x = [K:F(y)] (2 Tr u + 2A)` and `Tr (η x) = [K:F(y)] (4 + A Tr u)`, and `Tr x ≤ Tr (η x)`.
Hence `Tr x - Tr (η x) = [K:F(y)] (2 - A) (Tr u - 2)`. -/
theorem trace_data (hdeg : Module.finrank ℚ F = 2) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) (P : MinimalSubfieldParameters F x)
    (hp : Pos P.u) {η : 𝓞 F} (hη : P.u * η = 1) :
    Algebra.trace ℤ (𝓞 K) x ≤ Algebra.trace ℤ (𝓞 K) (incl F η * x) ∧
    (Algebra.trace ℤ (𝓞 K) x : ℚ) = (Module.finrank F⟮(P.y : K)⟯ K : ℚ) *
        (2 * Algebra.trace ℚ F (P.u : F) + 2 * P.A) ∧
    (Algebra.trace ℤ (𝓞 K) (incl F η * x) : ℚ) = (Module.finrank F⟮(P.y : K)⟯ K : ℚ) *
        (4 + P.A * Algebra.trace ℚ F (P.u : F)) := by
  have hηu : IsUnit η := IsUnit.of_mul_eq_one P.u (show η * P.u = 1 by rw [mul_comm]; exact hη)
  have hηp : Pos η := pos_of_mul_eq_one hp hη
  have hηF : (P.u : F) * (η : F) = 1 := by
    exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) hη
  obtain ⟨hle, h1⟩ := P.trace_le_trace_mul hx η hηu hηp
  have hN : Algebra.norm ℚ (P.u : F) = 1 := by
    have h := norm_eq_one_of_pos_isUnit P.isUnit_u hp
    have h' : ((Algebra.norm ℤ P.u : ℤ) : ℚ) = Algebra.norm ℚ (P.u : F) := by
      rw [Algebra.coe_norm_int]
    rw [h] at h'
    simpa using h'.symm
  have htr : Algebra.trace ℚ F (η : F) = Algebra.trace ℚ F (P.u : F) := by
    have he : (η : F) = (P.u : F)⁻¹ := eq_inv_of_mul_eq_one_right hηF
    rw [he]
    exact trace_inv_eq_of_norm_one hdeg hN
  refine ⟨hle, ?_, ?_⟩
  · have h := P.trace_rat_mul (1 : F)
    simp only [map_one, one_mul] at h
    rw [Algebra.coe_trace_int, h, trace_two_mul_add hdeg]
  · refine h1.trans ?_
    rw [trace_inv_mul hdeg hηF htr]

/-- For `A = 2` the trace is unchanged under multiplication by `u⁻¹`. -/
theorem trace_mul_eq_of_A_two (hdeg : Module.finrank ℚ F = 2) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) (P : MinimalSubfieldParameters F x)
    (hp : Pos P.u) {η : 𝓞 F} (hη : P.u * η = 1) (hA : P.A = 2) :
    Algebra.trace ℤ (𝓞 K) (incl F η * x) = Algebra.trace ℤ (𝓞 K) x := by
  obtain ⟨-, h0, h1⟩ := trace_data hdeg hx P hp hη
  have hAq : (P.A : ℚ) = 2 := by exact_mod_cast hA
  have : ((Algebra.trace ℤ (𝓞 K) (incl F η * x) : ℤ) : ℚ) =
      ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℚ) := by
    rw [h0, h1, hAq]
    ring
  exact_mod_cast this

/-! ### Step E (1): `A = 1` -/

theorem u_eq_one_of_A_one (hF35 : RootField F 3 ∨ RootField F 5) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) (P : MinimalSubfieldParameters F x)
    (hA : P.A = 1) (hp : Pos P.u) : P.u = 1 := by
  have hdeg := finrank_eq_two_of_rootField hF35
  obtain ⟨η, hη⟩ := P.isUnit_u.exists_right_inv
  obtain ⟨hle, h0, h1⟩ := trace_data hdeg hx P hp hη
  have hAq : (P.A : ℚ) = 1 := by exact_mod_cast hA
  have hd : (0 : ℚ) < (Module.finrank F⟮(P.y : K)⟯ K : ℚ) := by
    exact_mod_cast finrank_adjoin_pos (F := F) (P.y : K)
  have hle' : (Algebra.trace ℤ (𝓞 K) x : ℚ) ≤
      (Algebra.trace ℤ (𝓞 K) (incl F η * x) : ℚ) := by exact_mod_cast hle
  rw [h0, h1, hAq] at hle'
  have htq : Algebra.trace ℚ F (P.u : F) ≤ 2 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hd (sub_pos.2 hlt)]
  have hKF : (Module.finrank ℚ F : ℚ) * (Module.finrank F K : ℚ) = Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F K
  have hTr : (Algebra.trace ℤ (𝓞 K) (incl F P.u) : ℚ) ≤ (Module.finrank ℚ K : ℚ) := by
    rw [trace_incl, ← hKF, hdeg]
    have h0' : (0 : ℚ) ≤ (Module.finrank F K : ℚ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0' (sub_nonneg.2 htq)]
  have hTrZ : Algebra.trace ℤ (𝓞 K) (incl F P.u) ≤ (Module.finrank ℚ K : ℤ) := by
    exact_mod_cast hTr
  have hge := (pos_incl hp).finrank_le_trace
  have heq : Algebra.trace ℤ (𝓞 K) (incl F P.u) = (Module.finrank ℚ K : ℤ) :=
    le_antisymm hTrZ hge
  have h1' : incl F P.u = 1 := (pos_incl hp).eq_one_of_trace_eq_finrank heq
  exact incl_injective (by rw [h1', map_one])

/-! ### The prescribed-root constructor (Lemma 3.5 as in step A) -/

theorem exists_params_aux {x y : 𝓞 K} {A : ℕ} (hA : A = 1 ∨ A = 2)
    (hxy : (A : 𝓞 K) * x = y ^ 2) (hxF : (x : K) ∉ F) (hunit : IsUnit x)
    (hmem : ((x + y : 𝓞 K) : K) ∈ F) :
    ∃ P : MinimalSubfieldParameters F x, P.A = A ∧ P.y = y := by
  have hyF := not_mem_of_sq_eq hA hxy hxF
  set uF : F := ⟨((x + y : 𝓞 K) : K), hmem⟩ with huF
  have hadd : (x : K) + (y : K) = (uF : K) := by simp [huF]
  have hA0 : 0 < A := by rcases hA with rfl | rfl <;> norm_num
  have h2 : (A : K) * (x : K) = (y : K) ^ 2 := by
    exact_mod_cast congrArg (fun w : 𝓞 K => (w : K)) hxy
  have heq : (y : K) ^ 2 + algebraMap F K (A : F) * (y : K) =
      algebraMap F K ((A : F) * uF) := by
    simp only [map_mul, map_natCast]
    change _ = (A : K) * (uF : K)
    linear_combination (-1 : K) * h2 + (A : K) * hadd
  have hyr : (y : K) ∉ Set.range (algebraMap F K) := by
    rintro ⟨f, hf⟩
    exact hyF (hf ▸ f.2)
  obtain ⟨w, hw, hwu⟩ := isUnit_of_quadratic_unit (A := A) hunit
    (by linear_combination hadd) hyF heq
  refine ⟨⟨A, y, w, hA, hxy, ?_, hyF, ?_, hwu, ?_⟩, rfl, rfl⟩
  · rw [hw]; exact hadd
  · rw [minpoly_eq_of_quadratic hyr heq, hw]
  · intro σ
    rw [hw]
    refine neg_quarter_lt_embedding hA0 hyF ?_ σ
    linear_combination (-1 : K) * h2 + (A : K) * hadd

/-- Step A with a *prescribed* constant and root: if `A x = y²` for an `F`-minimal `x`, with
`A ∈ {1, 2}`, then `x` has parameters with the same `A` and with root `y` or `-y`. -/
theorem exists_params_of_sq (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    (hF : F ≠ ⊤) {x y : 𝓞 K} {A : ℕ} (hx : TraceMinimal (subfieldAddSubgroup F) x)
    (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2) :
    ∃ P : MinimalSubfieldParameters F x, P.A = A ∧ (P.y = y ∨ P.y = -y) := by
  have hO := exists_integer_not_mem hF
  have h1 := one_mem_subfieldAddSubgroup F
  have hind : Indecomp x := hl34 _ h1 hO x hx
  have hunit : ∀ z : 𝓞 K, Indecomp z → IsUnit z := hp62 hSq (finrank_ne_one_of_ne_top hF)
  have hxunit : IsUnit x := hunit x hind
  have hxF : (x : K) ∉ F := fun h => hx.2.1 (mem_subfieldAddSubgroup.mpr h)
  obtain ⟨⟨-, -, hu1, hu2⟩, hdis⟩ := hl35 _ h1 hO x y A hA hxy hx
  have hmem : ∀ z : 𝓞 K, ¬ IsUnit z → ((z : K) ∈ F ∨ Indecomp z) → (z : K) ∈ F := by
    intro z hz h
    rcases h with h | h
    · exact h
    · exact absurd (hunit z h) hz
  have hdis' : ((x + y + 1 : 𝓞 K) : K) ∈ F ∨ ((x - y + 1 : 𝓞 K) : K) ∈ F := by
    rcases hdis with h | h | h | h
    · exact Or.inl h
    · exact Or.inl (hmem _ hu1 (Or.inr h))
    · exact Or.inr h
    · exact Or.inr (hmem _ hu2 (Or.inr h))
  have hshift : ∀ w : 𝓞 K, ((w + 1 : 𝓞 K) : K) ∈ F → (w : K) ∈ F := fun w h => by
    have := sub_mem h (one_mem F)
    simpa using this
  rcases hdis' with h | h
  · obtain ⟨P, hPA, hPy⟩ := exists_params_aux hA hxy hxF hxunit (hshift (x + y) h)
    exact ⟨P, hPA, Or.inl hPy⟩
  · obtain ⟨P, hPA, hPy⟩ := exists_params_aux hA (by rw [neg_sq]; exact hxy) hxF hxunit
      (hshift (x + -y) (by rwa [← sub_eq_add_neg]))
    exact ⟨P, hPA, Or.inr hPy⟩

/-! ### Step E (2): `A = 2`, `u = μ²` -/

theorem u_eq_one_of_A_two_square (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    (hF : F ≠ ⊤) (hF35 : RootField F 3 ∨ RootField F 5) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) (P : MinimalSubfieldParameters F x)
    (hA : P.A = 2) (hp : Pos P.u) {μ : 𝓞 F} (hμ : P.u = μ * μ) : P.u = 1 := by
  have hdeg := finrank_eq_two_of_rootField hF35
  obtain ⟨η, hη⟩ := P.isUnit_u.exists_right_inv
  have hηu : IsUnit η := IsUnit.of_mul_eq_one P.u (show η * P.u = 1 by rw [mul_comm]; exact hη)
  have hηp : Pos η := pos_of_mul_eq_one hp hη
  have htr := trace_mul_eq_of_A_two hdeg hx P hp hη hA
  have hx' := traceMinimal_mul hx hηp hηu htr
  have hμμ : IsUnit (μ * μ) := by rw [← hμ]; exact P.isUnit_u
  have hμu : IsUnit μ := isUnit_of_mul_isUnit_left hμμ
  obtain ⟨ν, hν⟩ := hμu.exists_right_inv
  have hη' : μ * μ * η = 1 := by rw [← hμ]; exact hη
  have hην : η = ν * ν := by
    linear_combination (-(η * (μ * ν + 1))) * hν + ν ^ 2 * hη'
  have hιη : incl F η = incl F ν ^ 2 := by rw [hην, map_mul, sq]
  have h2 : ((2 : ℕ) : 𝓞 K) * x = P.y ^ 2 := by
    have h := P.A_mul
    rw [hA] at h
    exact h
  have hxy' : ((2 : ℕ) : 𝓞 K) * (incl F η * x) = (incl F ν * P.y) ^ 2 := by
    linear_combination (incl F η) * h2 + P.y ^ 2 * hιη
  obtain ⟨P', hP'A, hP'y⟩ := exists_params_of_sq hl34 hl35 hp62 hSq hF hx' (Or.inr rfl) hxy'
  have hadd := P'.add_eq
  have hxK := coe_incl_mul η x
  have hwK := coe_incl_mul ν P.y
  have haddP := P.add_eq
  have heuK : ((P.u : F) : K) * ((η : F) : K) = 1 := by
    have hηF : (P.u : F) * (η : F) = 1 := by
      exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) hη
    exact_mod_cast hηF
  obtain ⟨s, hs, hsy⟩ : ∃ s : F, (s = 1 ∨ s = -1) ∧
      (P'.y : K) = (s : K) * ((incl F ν * P.y : 𝓞 K) : K) := by
    rcases hP'y with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  have hc : s * (ν : F) - (η : F) = 0 := by
    refine coeff_eq_zero P.not_mem (z := ((P'.u : F) : K) - 1)
      (sub_mem (SetLike.coe_mem _) (one_mem F)) ?_
    rw [hsy, hwK, hxK] at hadd
    push_cast
    linear_combination hadd - ((η : F) : K) * haddP - heuK
  have hsm : s * (ν : F) = (η : F) := sub_eq_zero.mp hc
  have hηF' : (η : F) = (ν : F) * (ν : F) := by
    exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) hην
  have hμν : (μ : F) * (ν : F) = 1 := by
    exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) hν
  have key := sq_eq_one_aux hs hμν hηF' hsm
  apply Subtype.ext
  rw [hμ]
  have key' : ((μ : F) * (μ : F)) = ((1 : 𝓞 F) : F) := by simpa using key
  exact key'

/-! ### Step E (3): `A = 2`, `u` not a square -/

theorem exists_halfsquare_normalization (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    (hF : F ≠ ⊤) (hF35 : RootField F 3 ∨ RootField F 5)
    (h5 : PosUnitFactsSqrtFive F) (h3 : PosUnitFactsSqrtThree F)
    (hpos : UnitParameterPositive F) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) (P : MinimalSubfieldParameters F x)
    (hA : P.A = 2) (hp : Pos P.u) (hns : ¬ IsSquare P.u) :
    ∃ (η : 𝓞 F) (t : 𝓞 K) (P'' : MinimalSubfieldParameters F (incl F η * x)),
      P.u * η = 1 ∧ RootField F 3 ∧ (∃ w : 𝓞 F, 2 * P.u = w * w) ∧
      TraceMinimal (subfieldAddSubgroup F) (incl F η * x) ∧ t ^ 2 = incl F η * x ∧
      (t : K) ∉ F ∧ P''.A = 1 ∧ (P''.y = t ∨ P''.y = -t) ∧ P''.u = 1 := by
  have hdeg := finrank_eq_two_of_rootField hF35
  have hu := P.isUnit_u
  have h3root : RootField F 3 := by
    rcases hF35 with h | h
    · exact h
    · exfalso
      obtain ⟨v, hv⟩ := h5 h hu.unit (by simpa using hp)
      apply hns
      refine ⟨(v : 𝓞 F), ?_⟩
      have := congrArg (fun z : (𝓞 F)ˣ => (z : 𝓞 F)) hv
      simpa using this
  obtain ⟨w, hw⟩ := h3 h3root hu.unit (by simpa using hp) (by simpa using hns)
  have hw' : 2 * P.u = w * w := by simpa using hw
  obtain ⟨η, hη⟩ := hu.exists_right_inv
  have hηu : IsUnit η := IsUnit.of_mul_eq_one P.u (show η * P.u = 1 by rw [mul_comm]; exact hη)
  have hηp : Pos η := pos_of_mul_eq_one hp hη
  have htr := trace_mul_eq_of_A_two hdeg hx P hp hη hA
  have hx' := traceMinimal_mul hx hηp hηu htr
  have hxF'' : ((incl F η * x : 𝓞 K) : K) ∉ F := fun h => hx'.2.1 (mem_subfieldAddSubgroup.mpr h)
  -- K-level identities
  have heuK : ((P.u : F) : K) * ((η : F) : K) = 1 := by
    have hηF : (P.u : F) * (η : F) = 1 := by
      exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) hη
    exact_mod_cast hηF
  have hw2K : ((w : F) : K) * ((w : F) : K) = 2 * ((P.u : F) : K) := by
    have this : (2 : K) * ((P.u : F) : K) = ((w : F) : K) * ((w : F) : K) :=
      congrArg (fun z : 𝓞 F => ((z : F) : K)) hw'
    linear_combination -this
  have huK0 : ((P.u : F) : K) ≠ 0 := left_ne_zero_of_mul_eq_one heuK
  have hwK0 : ((w : F) : K) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw2K
    exact huK0 ((mul_eq_zero.mp hw2K.symm).resolve_left two_ne_zero)
  have hy2' : 2 * (x : K) = (P.y : K) ^ 2 := by
    have h := P.A_mul
    rw [hA] at h
    have := congrArg (fun z : 𝓞 K => (z : K)) h
    push_cast at this
    exact this
  have hsqK : ((P.y : K) / ((w : F) : K)) ^ 2 = ((incl F η * x : 𝓞 K) : K) := by
    rw [div_pow, coe_incl_mul, div_eq_iff (pow_ne_zero 2 hwK0)]
    linear_combination (-1 : K) * hy2' - 2 * (x : K) * heuK -
      ((η : F) : K) * (x : K) * hw2K
  have hint : IsIntegral ℤ ((P.y : K) / ((w : F) : K)) :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hsqK]; exact (incl F η * x).isIntegral_coe)
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, (t : K) = (P.y : K) / ((w : F) : K) := ⟨⟨_, hint⟩, rfl⟩
  have ht2 : t ^ 2 = incl F η * x := by
    apply Subtype.ext
    have h : (t : K) ^ 2 = ((incl F η * x : 𝓞 K) : K) := by rw [ht]; exact hsqK
    exact h
  have hxy1 : ((1 : ℕ) : 𝓞 K) * (incl F η * x) = t ^ 2 := by
    rw [Nat.cast_one, one_mul]; exact ht2.symm
  have htF : (t : K) ∉ F := not_mem_of_sq_eq (Or.inl rfl) hxy1 hxF''
  obtain ⟨P'', hA'', hy''⟩ := exists_params_of_sq hl34 hl35 hp62 hSq hF hx' (Or.inl rfl) hxy1
  have hu'' : P''.u = 1 :=
    u_eq_one_of_A_one hF35 hx' P'' hA'' (hpos _ P'' hx')
  exact ⟨η, t, P'', hη, h3root, ⟨w, hw'⟩, hx', ht2, htF, hA'', hy'', hu''⟩

/-! ### Conclusion of step E -/

/-- **Step E**. For `F ∈ {ℚ(√3), ℚ(√5)}`, `F ⊊ K`, an `F`-minimal `x` with
parameters `P`: there is an `F`-minimal `x'` with parameters `P'` such that `u' = 1`. -/
theorem exists_normalized_minimal (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    (hF : F ≠ ⊤) (hF35 : RootField F 3 ∨ RootField F 5)
    (h5 : PosUnitFactsSqrtFive F) (h3 : PosUnitFactsSqrtThree F)
    (hpos : UnitParameterPositive F) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) (P : MinimalSubfieldParameters F x) :
    ∃ (x' : 𝓞 K) (P' : MinimalSubfieldParameters F x'),
      TraceMinimal (subfieldAddSubgroup F) x' ∧ P'.u = 1 := by
  have hp := hpos x P hx
  rcases P.A_cases with hA | hA
  · exact ⟨x, P, hx, u_eq_one_of_A_one hF35 hx P hA hp⟩
  · by_cases hsq : IsSquare P.u
    · obtain ⟨μ, hμ⟩ := hsq
      exact ⟨x, P, hx, u_eq_one_of_A_two_square hl34 hl35 hp62 hSq hF hF35 hx P hA hp hμ⟩
    · obtain ⟨η, t, P'', -, -, -, hx'', -, -, -, -, hu⟩ :=
        exists_halfsquare_normalization hl34 hl35 hp62 hSq hF hF35 h5 h3 hpos hx P hA hp hsq
      exact ⟨_, P'', hx'', hu⟩

omit [IsTotallyReal K] in
/-- If `u = 1` then `y` is a root of `T² + A T - A`. -/
theorem root_eq_of_u_eq_one {x : 𝓞 K} (P : MinimalSubfieldParameters F x) (hu : P.u = 1) :
    x + P.y = 1 ∧ P.y ^ 2 + (P.A : 𝓞 K) * P.y - (P.A : 𝓞 K) = 0 := by
  have hxy : x + P.y = 1 := by
    apply Subtype.ext
    have := P.add_eq
    rw [hu] at this
    have h1 : (x : K) + (P.y : K) = 1 := by simpa using this
    exact h1
  refine ⟨hxy, ?_⟩
  linear_combination (-1 : 𝓞 K) * P.A_mul + (P.A : 𝓞 K) * hxy

/-- **Step E, with existence.** There is an `F`-minimal element `x' = y'² / A'` (`A' ∈ {1, 2}`,
`y' ∉ F`) whose parameter `u' = x' + y'` equals `1`, i.e. `y'` is a root of `T² + A' T - A'`. -/
theorem exists_normalized_minimal_element (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    (hF : F ≠ ⊤) (hF35 : RootField F 3 ∨ RootField F 5)
    (h5 : PosUnitFactsSqrtFive F) (h3 : PosUnitFactsSqrtThree F)
    (hpos : UnitParameterPositive F) :
    ∃ (x' y' : 𝓞 K) (A' : ℕ), TraceMinimal (subfieldAddSubgroup F) x' ∧ (A' = 1 ∨ A' = 2) ∧
      (A' : 𝓞 K) * x' = y' ^ 2 ∧ (y' : K) ∉ F ∧ x' + y' = 1 ∧
      y' ^ 2 + (A' : 𝓞 K) * y' - (A' : 𝓞 K) = 0 := by
  obtain ⟨x, hx⟩ := exists_traceMinimal (one_mem_subfieldAddSubgroup F) (exists_integer_not_mem hF)
  obtain ⟨-, ⟨P⟩⟩ := exists_minimalSubfieldParameters hl34 hl35 hp62 hSq hF hx
  obtain ⟨x', P', hx', hu⟩ :=
    exists_normalized_minimal hl34 hl35 hp62 hSq hF hF35 h5 h3 hpos hx P
  obtain ⟨h1, h2⟩ := root_eq_of_u_eq_one P' hu
  exact ⟨x', P'.y, P'.A, hx', P'.A_cases, P'.A_mul, P'.not_mem, h1, h2⟩

end UnitParameter

end Formalization
