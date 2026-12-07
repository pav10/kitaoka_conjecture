/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Norm.Basic

/-! # The nonunit rank-one case

When `ℓ(g)` is not a unit in the rank-one case of [KKOY, Proposition 4.4],
a minimal positive nonunit divisor of two controls all nonsquare indecomposables.
Descent shows that their odd prime orders vanish. The remaining dyadic prime is
principal, and divisibility in the integrally closed ring makes the rank-one
linear factor integral. The binary lattice identities and representation
hypotheses used in these arguments are supplied in `DyadicValues`.
-/

public section

open NumberField

namespace Formalization
namespace RankOne

/-! ## Elementary lemmas on norms and positivity -/

section Basic

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- A nonzero integer is nonzero as an element of the field. -/
theorem coe_ne_zero {x : 𝓞 K} (hx : x ≠ 0) : (x : K) ≠ 0 :=
  NumberField.RingOfIntegers.coe_ne_zero_iff.2 hx

omit [NumberField K] in
theorem embedding_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (σ : K →+* ℝ) : σ (x : K) ≠ 0 := by
  rw [map_ne_zero]
  exact coe_ne_zero hx

/-- Units are exactly the elements whose absolute norm is `1`. -/
theorem isUnit_iff_natAbs_norm_eq_one {x : 𝓞 K} :
    IsUnit x ↔ (Algebra.norm ℤ x).natAbs = 1 := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff, Ideal.absNorm_span_singleton]

omit [NumberField K] in
theorem natAbs_norm_mul (x y : 𝓞 K) :
    (Algebra.norm ℤ (x * y)).natAbs = (Algebra.norm ℤ x).natAbs * (Algebra.norm ℤ y).natAbs := by
  rw [map_mul, Int.natAbs_mul]

theorem natAbs_norm_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < (Algebra.norm ℤ x).natAbs := by
  apply Int.natAbs_pos.2
  intro h
  exact hx (Algebra.norm_eq_zero_iff.1 h)

/-- `N(2) = 2 ^ d`. -/
theorem natAbs_norm_two : (Algebra.norm ℤ (2 : 𝓞 K)).natAbs = 2 ^ Module.finrank ℚ K := by
  have h : Algebra.norm ℤ (2 : 𝓞 K) = 2 ^ Module.finrank ℤ (𝓞 K) := by
    have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K) (2 : ℤ)
    simpa using this
  rw [h, Int.natAbs_pow, NumberField.RingOfIntegers.rank]
  rfl

theorem finrank_pos' : 0 < Module.finrank ℚ K := Module.finrank_pos

theorem not_isUnit_two : ¬ IsUnit (2 : 𝓞 K) := by
  rw [isUnit_iff_natAbs_norm_eq_one, natAbs_norm_two]
  exact (Nat.one_lt_two_pow finrank_pos'.ne').ne'

omit [NumberField K] in
/-- If `d² c = b²` in `𝓞 K` with `d ≠ 0`, then `b = d y` with `y² = c` and `y ∈ 𝓞 K`
(integral closedness of `𝓞 K`). -/
theorem exists_mul_of_sq_mul_eq {d c b : 𝓞 K} (hd : d ≠ 0) (h : d ^ 2 * c = b ^ 2) :
    ∃ y : 𝓞 K, b = d * y ∧ y ^ 2 = c := by
  have hd' : (d : K) ≠ 0 := coe_ne_zero hd
  have h' : (d : K) ^ 2 * (c : K) = (b : K) ^ 2 := by
    have := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using this
  have hx2 : ((b : K) / (d : K)) ^ 2 = (c : K) := by
    rw [div_pow, ← h']
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hd')
  have hint : IsIntegral ℤ ((b : K) / (d : K)) :=
    IsIntegral.of_pow (n := 2) (by norm_num) (by rw [hx2]; exact c.isIntegral_coe)
  refine ⟨⟨(b : K) / (d : K), hint⟩, ?_, ?_⟩
  · apply NumberField.RingOfIntegers.ext
    change (b : K) = (d : K) * ((b : K) / (d : K))
    field_simp
  · apply NumberField.RingOfIntegers.ext
    exact hx2

omit [NumberField K] in
theorem exists_min_norm (S : Set (𝓞 K)) (hS : S.Nonempty) :
    ∃ γ ∈ S, ∀ γ' ∈ S, (Algebra.norm ℤ γ).natAbs ≤ (Algebra.norm ℤ γ').natAbs := by
  obtain ⟨γ, hγ, hmin⟩ :=
    (InvImage.wf (fun x : 𝓞 K => (Algebra.norm ℤ x).natAbs) wellFounded_lt).has_min S hS
  exact ⟨γ, hγ, fun γ' h' => not_lt.1 (hmin γ' h')⟩

variable [IsTotallyReal K]

theorem nonempty_embedding : Nonempty (K →+* ℝ) := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  exact ⟨(IsTotallyReal.complexEmbedding_isReal φ).embedding⟩

theorem pos_ne_zero {x : 𝓞 K} (hx : Pos x) : x ≠ 0 := by
  obtain ⟨σ⟩ := nonempty_embedding (K := K)
  intro h
  have := hx σ
  simp [h] at this

omit [NumberField K] [IsTotallyReal K] in
theorem pos_mul {x y : 𝓞 K} (hx : Pos x) (hy : Pos y) : Pos (x * y) := fun σ => by
  have := mul_pos (hx σ) (hy σ)
  simpa using this

omit [NumberField K] [IsTotallyReal K] in
theorem pos_one : Pos (1 : 𝓞 K) := fun σ => by simp

omit [IsTotallyReal K] [NumberField K] in
theorem pos_sq_of_ne_zero {x : 𝓞 K} (hx : x ≠ 0) : Pos (x ^ 2) := fun σ => by
  have := pow_pos (abs_pos.2 (embedding_ne_zero hx σ)) 2
  rw [sq_abs] at this
  simpa using this

omit [NumberField K] [IsTotallyReal K] in
theorem pos_of_mul_pos {a b : 𝓞 K} (ha : Pos a) (h : Pos (a * b)) : Pos b := fun σ => by
  have h1 := h σ
  have h2 := ha σ
  simp only [map_mul] at h1
  exact (mul_pos_iff_of_pos_left h2).1 h1

omit [IsTotallyReal K] [NumberField K] in
/-- Multiplication by the square of a unit preserves indecomposability. -/
theorem indecomp_unit_sq_mul {x : 𝓞 K} (hx : Indecomp x) (η : (𝓞 K)ˣ) :
    Indecomp ((η : 𝓞 K) ^ 2 * x) := by
  have hη : Pos ((η : 𝓞 K) ^ 2) := pos_sq_of_ne_zero (Units.ne_zero η)
  have hη' : Pos (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2) := pos_sq_of_ne_zero (Units.ne_zero _)
  have hinv : ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 * (η : 𝓞 K) ^ 2 = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  refine ⟨pos_mul hη hx.1, ?_⟩
  intro b c hb hc h
  apply hx.2 (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 * b) (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 * c)
    (pos_mul hη' hb) (pos_mul hη' hc)
  calc x = (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 * (η : 𝓞 K) ^ 2) * x := by rw [hinv, one_mul]
    _ = ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 * ((η : 𝓞 K) ^ 2 * x) := by ring
    _ = _ := by rw [h]; ring

end Basic

/-! ## Orders at prime ideals -/

section Order

variable {K : Type*} [Field K] [NumberField K]

/-- The `p`-adic order of an integer, as the multiplicity of `p` in `(x)`. -/
@[expose] noncomputable def ordAt (p : Ideal (𝓞 K)) (x : 𝓞 K) : ℕ :=
  multiplicity p (Ideal.span {x})

variable {p : Ideal (𝓞 K)}

theorem finiteMultiplicity_span (hp : p.IsPrime) {x : 𝓞 K} (hx : x ≠ 0) :
    FiniteMultiplicity p (Ideal.span {x}) :=
  FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact hp.ne_top)
    (by simpa using hx)

theorem ordAt_mul (hp : p.IsPrime) (hp0 : p ≠ ⊥) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordAt p (x * y) = ordAt p x + ordAt p y := by
  have hpr : Prime p := Ideal.prime_of_isPrime hp0 hp
  have e : Ideal.span {x * y} = Ideal.span {x} * Ideal.span {y} :=
    (Ideal.span_singleton_mul_span_singleton x y).symm
  have hfin : FiniteMultiplicity p (Ideal.span {x} * Ideal.span {y}) := by
    rw [← e]; exact finiteMultiplicity_span hp (mul_ne_zero hx hy)
  unfold ordAt
  rw [e]
  exact multiplicity_mul hpr hfin

theorem ordAt_eq_zero_of_not_mem (hp : p.IsPrime) {x : 𝓞 K} (h : x ∉ p) : ordAt p x = 0 := by
  have hx : x ≠ 0 := fun h0 => h (by rw [h0]; exact Submodule.zero_mem p)
  have hfin := finiteMultiplicity_span hp hx
  unfold ordAt
  rw [multiplicity_eq_zero hfin, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact h

theorem not_mem_of_ordAt_eq_zero (hp : p.IsPrime) {x : 𝓞 K} (hx : x ≠ 0)
    (h : ordAt p x = 0) : x ∉ p := by
  have hfin := finiteMultiplicity_span hp hx
  unfold ordAt at h
  rw [multiplicity_eq_zero hfin, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h
  exact h

end Order

/-! ## Step (2): `ℓ(g)² = 2` -/

section SquareTwo

variable {K : Type*} [Field K] [NumberField K]

/-- If `3 = X² + ℓ²` with `ℓ` a nonunit, and `3` is not a square, then `ℓ² = 2`.
`h31` is Lemma 3.1 in the form `w ∈ {0, 1, 2, 3, φ², φ⁻²}` (`w² - 3 w + 1 = 0`). -/
theorem sq_eq_two_of_three_decomp
    (h31 : ∀ w : 𝓞 K, (∀ σ : K →+* ℝ, 0 ≤ σ (w : K) ∧ σ (w : K) ≤ 3) →
      w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w ^ 2 - 3 * w + 1 = 0)
    (h3 : ¬ IsSquare (3 : 𝓞 K)) {X l : 𝓞 K} (hX : (3 : 𝓞 K) = X ^ 2 + l ^ 2)
    (hl : ¬ IsUnit l) : l ^ 2 = 2 := by
  have hrange : ∀ σ : K →+* ℝ, 0 ≤ σ ((l ^ 2 : 𝓞 K) : K) ∧ σ ((l ^ 2 : 𝓞 K) : K) ≤ 3 := by
    intro σ
    have h0 : (3 : K) = (X : K) ^ 2 + (l : K) ^ 2 := by
      have := congrArg (fun z : 𝓞 K => (z : K)) hX
      push_cast at this
      exact this
    have h1 : σ (X : K) ^ 2 + σ (l : K) ^ 2 = 3 := by
      have := congrArg σ h0
      rw [map_add, map_pow, map_pow, map_ofNat] at this
      exact this.symm
    have e : σ ((l ^ 2 : 𝓞 K) : K) = σ (l : K) ^ 2 := by simp
    rw [e]
    exact ⟨sq_nonneg _, by linarith [sq_nonneg (σ (X : K))]⟩
  rcases h31 (l ^ 2) hrange with h | h | h | h | h
  · exact absurd ⟨X, by linear_combination hX + h⟩ h3
  · exact absurd (IsUnit.of_mul_eq_one l (by linear_combination h)) hl
  · exact h
  · exact absurd ⟨l, by linear_combination -h⟩ h3
  · exact absurd (IsUnit.of_mul_eq_one (l * (3 - l ^ 2)) (by linear_combination -h)) hl

end SquareTwo

/-! ## Step (1): the element `ρ` and the forms `y² / D` -/

section MinimalPi

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- A minimal nonunit divisor. Hypotheses: `U⁺ = U²` (through `hAssoc`), Lemma 2.1 (`h21`), `√2 ∈ K`
(`s² = 2`), and that every nonsquare indecomposable `β` has `Δ β` a square (this is Lemma 4.2
together with `Δ R(v) = B(v,f)²`).  The element `ρ` is a totally positive nonunit divisor of
`s = √2` of minimal absolute norm; it divides `2`, is irreducible, not a square, indecomposable, and every
indecomposable `β` satisfies `D β = y²` with `D ∈ {1, ρ}`. -/
theorem exists_minimal_pi
    (hK : PosUnitsSquare K)
    (hAssoc : PosUnitsSquare K → ∀ x : 𝓞 K, x ≠ 0 → ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * x))
    (h21 : ∀ x : 𝓞 K, Pos x → (Algebra.norm ℤ x).natAbs < 2 ^ Module.finrank ℚ K →
      Indecomp x)
    {Δ : 𝓞 K} (hΔ : Δ ≠ 0)
    (hval : ∀ β : 𝓞 K, Indecomp β → ¬ IsSquare β → ∃ b : 𝓞 K, Δ * β = b ^ 2)
    {s : 𝓞 K} (hs : s ^ 2 = 2) :
    ∃ ρ : 𝓞 K, Pos ρ ∧ ¬ IsUnit ρ ∧ ρ ∣ 2 ∧
      (ρ ∣ s ∧ ∀ ρ' : 𝓞 K, Pos ρ' → ¬ IsUnit ρ' → ρ' ∣ s →
        (Algebra.norm ℤ ρ).natAbs ≤ (Algebra.norm ℤ ρ').natAbs) ∧
      Irreducible ρ ∧ ¬ IsSquare ρ ∧ Indecomp ρ ∧
      ∀ β : 𝓞 K, Indecomp β → ∃ y D : 𝓞 K, (D = 1 ∨ D = ρ) ∧ D * β = y ^ 2 := by
  have hd : 0 < Module.finrank ℚ K := finrank_pos'
  have hs0 : s ≠ 0 := by
    intro h0
    have h2 : (2 : 𝓞 K) = 0 := by simpa [h0] using hs.symm
    have h3 := natAbs_norm_two (K := K)
    rw [h2, Algebra.norm_zero] at h3
    exact (pow_pos (by norm_num : (0 : ℕ) < 2) _).ne' h3.symm
  have hsu : ¬ IsUnit s := by
    intro hu
    apply not_isUnit_two (K := K)
    rw [← hs]
    exact hu.pow 2
  -- a totally positive associate of `s`
  obtain ⟨η, hη⟩ := hAssoc hK s hs0
  have hη2 : (η : 𝓞 K) * ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := Units.mul_inv η
  have hdvd0 : (η : 𝓞 K) * s ∣ s :=
    ⟨((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K), by linear_combination (-s) * hη2⟩
  have hnu0 : ¬ IsUnit ((η : 𝓞 K) * s) := fun hu => hsu (IsUnit.mul_iff.1 hu).2
  -- its norm is `< 2 ^ d`
  have hnorm0 : (Algebra.norm ℤ ((η : 𝓞 K) * s)).natAbs < 2 ^ Module.finrank ℚ K := by
    have h1 : (Algebra.norm ℤ (η : 𝓞 K)).natAbs = 1 :=
      isUnit_iff_natAbs_norm_eq_one.1 (Units.isUnit η)
    have h2 : (Algebra.norm ℤ s).natAbs * (Algebra.norm ℤ s).natAbs
        = 2 ^ Module.finrank ℚ K := by
      rw [← natAbs_norm_mul, ← sq, hs, natAbs_norm_two]
    rw [natAbs_norm_mul, h1, one_mul]
    by_contra hge
    rw [not_lt] at hge
    have h4 := Nat.mul_le_mul hge hge
    have h5 : 2 ≤ 2 ^ Module.finrank ℚ K := by
      have := Nat.one_lt_two_pow hd.ne'
      omega
    nlinarith [h2, h4, h5]
  -- minimal element
  obtain ⟨ρ, ⟨hρpos, hρnu, hρs⟩, hρmin⟩ := exists_min_norm
    {x : 𝓞 K | Pos x ∧ ¬ IsUnit x ∧ x ∣ s} ⟨(η : 𝓞 K) * s, hη, hnu0, hdvd0⟩
  have hρ2 : ρ ∣ 2 := dvd_trans hρs ⟨s, by rw [← sq, hs]⟩
  have hmin : ∀ ρ' : 𝓞 K, Pos ρ' → ¬ IsUnit ρ' → ρ' ∣ s →
      (Algebra.norm ℤ ρ).natAbs ≤ (Algebra.norm ℤ ρ').natAbs :=
    fun ρ' h1 h2 h3 => hρmin ρ' ⟨h1, h2, h3⟩
  have hρ0 : ρ ≠ 0 := pos_ne_zero hρpos
  have hind : Indecomp ρ :=
    h21 ρ hρpos (lt_of_le_of_lt (hmin _ hη hnu0 hdvd0) hnorm0)
  -- irreducibility
  have hirr : Irreducible ρ := by
    refine ⟨hρnu, fun a b hab => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ha, hb⟩ := hcon
    have ha0 : a ≠ 0 := fun h => hρ0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hρ0 (by rw [hab, h, mul_zero])
    obtain ⟨η₁, hη₁⟩ := hAssoc hK a ha0
    have hab' : ((η₁ : 𝓞 K) * a) * (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b) = ρ := by
      calc ((η₁ : 𝓞 K) * a) * (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b)
          = ((η₁ : 𝓞 K) * ((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) * (a * b) := by ring
        _ = ρ := by rw [Units.mul_inv, one_mul, ← hab]
    have hb'pos : Pos (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b) :=
      pos_of_mul_pos hη₁ (by rw [hab']; exact hρpos)
    have hnua : ¬ IsUnit ((η₁ : 𝓞 K) * a) := fun hu => ha (IsUnit.mul_iff.1 hu).2
    have hnub : ¬ IsUnit (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b) := fun hu => hb (IsUnit.mul_iff.1 hu).2
    have hda : (η₁ : 𝓞 K) * a ∣ s :=
      dvd_trans (Dvd.intro _ hab') hρs
    have hle := hmin _ hη₁ hnua hda
    have hmul : (Algebra.norm ℤ ρ).natAbs =
        (Algebra.norm ℤ ((η₁ : 𝓞 K) * a)).natAbs *
          (Algebra.norm ℤ (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b)).natAbs := by
      rw [← natAbs_norm_mul, hab']
    have hb1 : (Algebra.norm ℤ (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b)).natAbs ≠ 1 := fun h =>
      hnub (isUnit_iff_natAbs_norm_eq_one.2 h)
    have hb2 := natAbs_norm_pos (pos_ne_zero hb'pos)
    have ha2 := natAbs_norm_pos (pos_ne_zero hη₁)
    have hb3 : 2 ≤ (Algebra.norm ℤ (((η₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b)).natAbs := by omega
    nlinarith
  have hnsq : ¬ IsSquare ρ := by
    rintro ⟨y, hy⟩
    rcases hirr.isUnit_or_isUnit hy with h | h <;> exact hρnu (by rw [hy]; exact h.mul h)
  refine ⟨ρ, hρpos, hρnu, hρ2, ⟨hρs, hmin⟩, hirr, hnsq, hind, fun β hβ => ?_⟩
  by_cases hsq : IsSquare β
  · obtain ⟨y, hy⟩ := hsq
    exact ⟨y, 1, Or.inl rfl, by rw [hy]; ring⟩
  · obtain ⟨b₁, hb₁⟩ := hval ρ hind hnsq
    obtain ⟨b₂, hb₂⟩ := hval β hβ hsq
    have hprod : Δ ^ 2 * (ρ * β) = (b₁ * b₂) ^ 2 := by
      linear_combination (Δ * β) * hb₁ + b₁ ^ 2 * hb₂
    obtain ⟨y, -, hy⟩ := exists_mul_of_sq_mul_eq hΔ hprod
    exact ⟨y, ρ, Or.inr rfl, hy.symm⟩

end MinimalPi

/-! ## Step (3): vanishing of odd prime orders -/

section OddOrders

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- If `ρ ∈ O⁺` divides `2` and every indecomposable has the form
`y² / D` with `D ∈ {1, ρ}`, then `v_p(β) = 0` for all indecomposable `β` and every nonzero prime
`p ∌ 2`.  `hAssoc` encodes `U⁺ = U²` and `h32` is Lemma 3.2. -/
theorem ordAt_eq_zero_of_form
    (hK : PosUnitsSquare K)
    (hAssoc : PosUnitsSquare K → ∀ x : 𝓞 K, x ≠ 0 → ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * x))
    (h32 : ∀ Y A B w : 𝓞 K, Pos Y → Pos A → A * B = 2 → A * w = Y ^ 2 → Indecomp w →
      Indecomp Y)
    {ρ : 𝓞 K} (hρ : Pos ρ) (hρ2 : ρ ∣ 2)
    (hform : ∀ β : 𝓞 K, Indecomp β → ∃ y D : 𝓞 K, (D = 1 ∨ D = ρ) ∧ D * β = y ^ 2)
    {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) (h2 : (2 : 𝓞 K) ∉ p) :
    ∀ β : 𝓞 K, Indecomp β → ordAt p β = 0 := by
  have claim : ∀ n : ℕ, ∀ β : 𝓞 K, Indecomp β → 2 ^ n ∣ ordAt p β := by
    intro n
    induction n with
    | zero => intro β _; simp
    | succ n ih =>
      intro β hβ
      obtain ⟨y, D, hD, hDβ⟩ := hform β hβ
      have hβ0 : β ≠ 0 := pos_ne_zero hβ.1
      have hDpos : Pos D := by
        rcases hD with rfl | rfl
        · exact pos_one
        · exact hρ
      obtain ⟨B, hB⟩ : ∃ B : 𝓞 K, D * B = 2 := by
        rcases hD with rfl | rfl
        · exact ⟨2, one_mul _⟩
        · obtain ⟨B, hB⟩ := hρ2
          exact ⟨B, hB.symm⟩
      have hD0 : D ≠ 0 := pos_ne_zero hDpos
      have hy0 : y ≠ 0 := by
        intro h0
        apply mul_ne_zero hD0 hβ0
        simp [hDβ, h0]
      have hDp : D ∉ p := fun hmem => h2 (by rw [← hB]; exact p.mul_mem_right _ hmem)
      obtain ⟨η, hη⟩ := hAssoc hK y hy0
      have hw : Indecomp ((η : 𝓞 K) ^ 2 * β) := indecomp_unit_sq_mul hβ η
      have hDw : D * ((η : 𝓞 K) ^ 2 * β) = ((η : 𝓞 K) * y) ^ 2 := by
        linear_combination ((η : 𝓞 K) ^ 2) * hDβ
      have hY : Indecomp ((η : 𝓞 K) * y) := h32 _ D B _ hη hDpos hB hDw hw
      have hηp : (η : 𝓞 K) ∉ p := fun hmem => by
        apply hp.ne_top
        rw [Ideal.eq_top_iff_one]
        have := p.mul_mem_left ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) hmem
        rwa [Units.inv_mul] at this
      have hη0 : (η : 𝓞 K) ≠ 0 := Units.ne_zero η
      have e1 : ordAt p ((η : 𝓞 K) * y) = ordAt p y := by
        rw [ordAt_mul hp hp0 hη0 hy0, ordAt_eq_zero_of_not_mem hp hηp, zero_add]
      have e2 : ordAt p (D * β) = ordAt p β := by
        rw [ordAt_mul hp hp0 hD0 hβ0, ordAt_eq_zero_of_not_mem hp hDp, zero_add]
      have e3 : ordAt p (y ^ 2) = 2 * ordAt p y := by
        rw [pow_two, ordAt_mul hp hp0 hy0 hy0]; ring
      have e4 : ordAt p β = 2 * ordAt p ((η : 𝓞 K) * y) := by
        rw [e1, ← e3, ← hDβ, e2]
      rw [e4, pow_succ']
      exact mul_dvd_mul_left 2 (ih _ hY)
  intro β hβ
  exact Nat.eq_zero_of_dvd_of_lt (claim (ordAt p β) β hβ) Nat.lt_two_pow_self

end OddOrders

/-! ## Step (4): `(γ) = P` and the integral linear map `t` -/

section Dyadic

variable {K : Type*} [Field K] [NumberField K]

/-- `(γ) = P`: `γ ∈ P ∖ P²` with all odd prime orders zero, and `P` the only dyadic prime. -/
theorem span_eq_of_ordAt {P : Ideal (𝓞 K)} (_hP : Dyadic P)
    (hPonly : ∀ P' : Ideal (𝓞 K), Dyadic P' → P' = P)
    {γ : 𝓞 K} (hγ0 : γ ≠ 0) (hγP : γ ∈ P) (hγP2 : γ ∉ P ^ 2)
    (hodd : ∀ p : Ideal (𝓞 K), p.IsPrime → p ≠ ⊥ → (2 : 𝓞 K) ∉ p → ordAt p γ = 0) :
    Ideal.span {γ} = P := by
  have hle : Ideal.span {γ} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hγP
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {γ} := Ideal.dvd_iff_le.2 hle
  by_cases hJtop : J = ⊤
  · rw [hJ, hJtop, Ideal.mul_top]
  · exfalso
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJtop
    have hγJ : γ ∈ J := by
      have : γ ∈ Ideal.span {γ} := Ideal.mem_span_singleton_self γ
      rw [hJ] at this
      have hle' : P * J ≤ J := Ideal.mul_le_right
      exact hle' this
    have hγm : γ ∈ m := hJm hγJ
    by_cases h2 : (2 : 𝓞 K) ∈ m
    · have hmP : m = P := hPonly m ⟨hm.isPrime, h2⟩
      apply hγP2
      have : Ideal.span {γ} ≤ P ^ 2 := by
        rw [hJ, pow_two]
        exact Ideal.mul_mono_right (hmP ▸ hJm)
      exact this (Ideal.mem_span_singleton_self γ)
    · have hm0 : m ≠ ⊥ := by
        intro h0
        rw [h0] at hγm
        exact hγ0 ((Ideal.mem_bot).1 hγm)
      exact not_mem_of_ordAt_eq_zero hm.isPrime hγ0 (hodd m hm.isPrime hm0 h2) hγm

variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

omit [NumberField K] in
/-- The `O`-linear map `t = B(e', ·) / γ`, and `R = γ t²`.  Inputs: `γ R(v) = B(e',v)²`
(`hγR`) and `R(v) ∈ (γ)` (`hdvd`). -/
theorem exists_linear_t (R : M → 𝓞 K) (Bγ : M →ₗ[𝓞 K] 𝓞 K) {γ : 𝓞 K} (hγ0 : γ ≠ 0)
    (hγR : ∀ v, γ * R v = (Bγ v) ^ 2) (hdvd : ∀ v, R v ∈ Ideal.span {γ}) :
    ∃ t : M →ₗ[𝓞 K] 𝓞 K, ∀ v, Bγ v = γ * t v ∧ R v = γ * (t v) ^ 2 := by
  have key : ∀ v, ∃ y : 𝓞 K, Bγ v = γ * y := by
    intro v
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (hdvd v)
    have h := hγR v
    rw [hr] at h
    obtain ⟨y, hy, -⟩ := exists_mul_of_sq_mul_eq (d := γ) (c := r) (b := Bγ v) hγ0
      (by linear_combination h)
    exact ⟨y, hy⟩
  choose t ht using key
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ }, fun v => ⟨ht v, ?_⟩⟩
  · intro x y
    apply mul_left_cancel₀ hγ0
    calc γ * t (x + y) = Bγ (x + y) := (ht _).symm
      _ = γ * (t x + t y) := by rw [map_add, ht x, ht y]; ring
  · intro m x
    apply mul_left_cancel₀ hγ0
    simp only [RingHom.id_apply, smul_eq_mul]
    calc γ * t (m • x) = Bγ (m • x) := (ht _).symm
      _ = γ * (m * t x) := by rw [map_smul, smul_eq_mul, ht x]; ring
  · apply mul_left_cancel₀ hγ0
    change γ * R v = γ * (γ * t v ^ 2)
    rw [hγR v, ht v]; ring

end Dyadic

/-! ## The nonunit rank-one branch -/

section Assembly

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

/-- The nonunit subcase of the rank-one argument [KKOY, Proposition 4.4], in an abstract form independent of the construction of the form `R`.

* `M` is the lattice and `R : M → 𝓞 K` the form `Q₀ - ℓ²`, `B` the bilinear form of `Q₀`,
  `Δ` the determinant and `f ∈ M` the vector of the representation `Δ = c² + Q₀(f)`.
* `hΔR`: `Δ R(v) = B(v, f)²` (`p44_prelim` (1), valid as `c = 0`); `hΔ : Δ ≠ 0`.
* `hvalue`: Lemma 4.2, every nonsquare indecomposable is a value of `R`.
* `hRg`, `hg3`, `hlg`: `g` with `R g = 0`, `3 = X² + ℓ(g)² + R(g)` and `ℓ(g)` a nonunit.
* `hγ`, `hγP`, `hγP2`: the element `γ` of Lemma 3.7(b) (`v_P(γ) = 1`).
* `hprelim2`: `p44_prelim` (2), `∃ e', R(e') = γ ∧ γ R(v) = B(e', v)²`.
* `hPonly`, `hRP`: Proposition 4.3 (`P` the only dyadic prime; `R(v) ∈ P`).

Conclusion: `ℓ(g)² = 2`, `(γ) = P`, and with `a = γ` there is an `O`-linear `t : M → O` with
`R(v) = a t(v)²`, where `a ∈ O⁺`, `v_P(a) = 1` (`a ∈ P ∖ P²`). -/
theorem rankOne_nonunit
    (hK : PosUnitsSquare K)
    (hAssoc : PosUnitsSquare K → ∀ x : 𝓞 K, x ≠ 0 → ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * x))
    (h21 : ∀ x : 𝓞 K, Pos x → (Algebra.norm ℤ x).natAbs < 2 ^ Module.finrank ℚ K →
      Indecomp x)
    (h31 : ∀ w : 𝓞 K, (∀ σ : K →+* ℝ, 0 ≤ σ (w : K) ∧ σ (w : K) ≤ 3) →
      w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w ^ 2 - 3 * w + 1 = 0)
    (h32 : ∀ Y A B w : 𝓞 K, Pos Y → Pos A → A * B = 2 → A * w = Y ^ 2 → Indecomp w →
      Indecomp Y)
    (h3 : ¬ IsSquare (3 : 𝓞 K))
    (R : M → 𝓞 K) (B : M →ₗ[𝓞 K] M →ₗ[𝓞 K] 𝓞 K) (f : M)
    {Δ : 𝓞 K} (hΔ : Δ ≠ 0) (hΔR : ∀ v, Δ * R v = B v f ^ 2)
    (hvalue : ∀ β : 𝓞 K, Indecomp β → ¬ IsSquare β → ∃ v : M, R v = β)
    {g : M} {X lg : 𝓞 K} (hRg : R g = 0) (hg3 : (3 : 𝓞 K) = X ^ 2 + lg ^ 2 + R g)
    (hlg : ¬ IsUnit lg)
    {P : Ideal (𝓞 K)} (hP : RamifiedAtTwo P)
    (hPonly : ∀ P' : Ideal (𝓞 K), Dyadic P' → P' = P) (hRP : ∀ v, R v ∈ P)
    {γ : 𝓞 K} (hγ : Indecomp γ) (hγP : γ ∈ P) (hγP2 : γ ∉ P ^ 2)
    (hprelim2 : ∃ e' : M, R e' = γ ∧ ∀ v, γ * R v = (B e' v) ^ 2) :
    lg ^ 2 = 2 ∧ Ideal.span {γ} = P ∧
      ∃ a : 𝓞 K, Pos a ∧ a ∈ P ∧ a ∉ P ^ 2 ∧ ∃ t : M →ₗ[𝓞 K] 𝓞 K, ∀ v, R v = a * (t v) ^ 2 := by
  -- `ℓ(g)² = 2`
  have hl2 : lg ^ 2 = 2 := by
    rw [hRg, add_zero] at hg3
    exact sq_eq_two_of_three_decomp h31 h3 hg3 hlg
  -- nonsquare indecomposables have `Δ β` a square
  have hval : ∀ β : 𝓞 K, Indecomp β → ¬ IsSquare β → ∃ b : 𝓞 K, Δ * β = b ^ 2 := by
    intro β hβ hns
    obtain ⟨v, hv⟩ := hvalue β hβ hns
    exact ⟨B v f, by rw [← hv]; exact hΔR v⟩
  obtain ⟨ρ, hρpos, -, hρ2, -, -, -, -, hform⟩ :=
    exists_minimal_pi hK hAssoc h21 hΔ hval hl2
  have hodd : ∀ p : Ideal (𝓞 K), p.IsPrime → p ≠ ⊥ → (2 : 𝓞 K) ∉ p → ordAt p γ = 0 :=
    fun p hp hp0 h2 => ordAt_eq_zero_of_form hK hAssoc h32 hρpos hρ2 hform hp hp0 h2 γ hγ
  have hγ0 : γ ≠ 0 := pos_ne_zero hγ.1
  have hspan : Ideal.span {γ} = P := span_eq_of_ordAt hP.1 hPonly hγ0 hγP hγP2 hodd
  obtain ⟨e', -, hγR⟩ := hprelim2
  obtain ⟨t, ht⟩ := exists_linear_t R (B e') hγ0 hγR (fun v => by rw [hspan]; exact hRP v)
  exact ⟨hl2, hspan, γ, hγ.1, hγP, hγP2, t, fun v => (ht v).2⟩

end Assembly

end RankOne
end Formalization
