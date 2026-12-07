/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TraceNorm

/-!
# Trace minima outside an additive subgroup (Lemmas 3.4 and 3.5)

For an additive subgroup `S` of `K` with `1 ∈ S` and `𝓞 K ⊄ S`, the set `𝓞⁺ \ S` is nonempty,
`q_S = min {Tr x : x ∈ 𝓞⁺ \ S}` exists (`traceMinValue`), and the `S`-minimal elements are
exactly those of `Formalization.TraceMinimal`. We use the lower bound and equality case for
the trace from [KKOY, Lemma 2.1] to control the trace of a decomposable element.
-/

public section

open NumberField

namespace Formalization

variable {K : Type*} [Field K] [NumberField K]

/-! ### Basic facts on `𝓞⁺` -/

theorem Pos.sub_one_of_gt {x : 𝓞 K} (h : ∀ σ : K →+* ℝ, 1 < σ (x : K)) : Pos (x - 1) := by
  intro σ
  have := h σ
  push_cast
  rw [map_sub, map_one]
  linarith

theorem trace_one_eq_degree : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = (Module.finrank ℚ K : ℤ) := by
  have h := Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) (1 : ℤ)
  rw [map_one] at h
  rw [h, NumberField.RingOfIntegers.rank]
  simp

theorem finrank_pos' : 0 < (Module.finrank ℚ K : ℤ) := by
  exact_mod_cast Module.finrank_pos

theorem finite_embeddings_real : Finite (K →+* ℝ) := by
  refine Finite.of_injective (fun σ : K →+* ℝ => (algebraMap ℝ ℂ).comp σ) ?_
  intro σ τ h
  ext a
  have := congrArg (fun f : K →+* ℂ => f a) h
  simpa using this

/-- If `1 ∈ S` and `𝓞 K ⊄ S`, then `𝓞⁺ \ S` is nonempty (`β + m`, `m` large). -/
theorem exists_pos_not_mem (S : AddSubgroup K) (h1 : (1 : K) ∈ S)
    (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) : ∃ z : 𝓞 K, Pos z ∧ (z : K) ∉ S := by
  push Not at hO
  obtain ⟨β, hβ⟩ := hO
  have := finite_embeddings_real (K := K)
  obtain ⟨M, hM⟩ := (Set.finite_range fun σ : K →+* ℝ => -σ (β : K)).bddAbove
  refine ⟨β + ((⌈M⌉₊ + 1 : ℕ) : 𝓞 K), ?_, ?_⟩
  · intro σ
    have h1 : -σ (β : K) ≤ M := hM ⟨σ, rfl⟩
    have h2 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    push_cast
    simp only [map_add, map_natCast, map_one]
    linarith
  · intro hmem
    apply hβ
    have hn : (((⌈M⌉₊ + 1 : ℕ) : 𝓞 K) : K) ∈ S := by
      have : (((⌈M⌉₊ + 1 : ℕ) : 𝓞 K) : K) = ((⌈M⌉₊ + 1 : ℕ) : ℤ) • (1 : K) := by
        simp
      rw [this]
      exact S.zsmul_mem h1 _
    have := S.sub_mem hmem hn
    simpa using this

/-! ### The minimal trace `q_S` -/

/-- `q_S = min {Tr x : x ∈ 𝓞⁺ \ S}` (an infimum in `ℤ`; it is attained, see
`exists_trace_eq_traceMinValue`, whenever `𝓞⁺ \ S ≠ ∅`). -/
@[expose] noncomputable def traceMinValue (S : AddSubgroup K) : ℤ :=
  sInf {n : ℤ | ∃ z : 𝓞 K, Pos z ∧ (z : K) ∉ S ∧ Algebra.trace ℤ (𝓞 K) z = n}

section Minimum

variable [IsTotallyReal K]

theorem traceMinValue_le {S : AddSubgroup K} {z : 𝓞 K}
    (hz : Pos z) (hzS : (z : K) ∉ S) : traceMinValue S ≤ Algebra.trace ℤ (𝓞 K) z := by
  refine csInf_le ⟨(Module.finrank ℚ K : ℤ), ?_⟩ ⟨z, hz, hzS, rfl⟩
  rintro n ⟨w, hw, -, rfl⟩
  exact hw.finrank_le_trace

/-- Existence of `q_S`: it is attained by some element of `𝓞⁺ \ S`. -/
theorem exists_trace_eq_traceMinValue {S : AddSubgroup K}
    (h1 : (1 : K) ∈ S) (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) :
    ∃ z : 𝓞 K, Pos z ∧ (z : K) ∉ S ∧ Algebra.trace ℤ (𝓞 K) z = traceMinValue S := by
  obtain ⟨z, hz, hzS⟩ := exists_pos_not_mem S h1 hO
  have hmem := Int.csInf_mem (s := {n : ℤ | ∃ z : 𝓞 K, Pos z ∧ (z : K) ∉ S ∧
      Algebra.trace ℤ (𝓞 K) z = n}) ⟨_, z, hz, hzS, rfl⟩ ⟨(Module.finrank ℚ K : ℤ), by
    rintro n ⟨w, hw, -, rfl⟩
    exact hw.finrank_le_trace⟩
  obtain ⟨w, hw, hwS, hwe⟩ := hmem
  exact ⟨w, hw, hwS, hwe⟩

/-- `S`-minimal elements are exactly the elements of `𝓞⁺ \ S` of trace `q_S`. -/
theorem traceMinimal_iff {S : AddSubgroup K}
    (h1 : (1 : K) ∈ S) (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) {x : 𝓞 K} :
    TraceMinimal S x ↔ Pos x ∧ (x : K) ∉ S ∧ Algebra.trace ℤ (𝓞 K) x = traceMinValue S := by
  constructor
  · rintro ⟨hx, hxS, hmin⟩
    refine ⟨hx, hxS, le_antisymm ?_ (traceMinValue_le hx hxS)⟩
    obtain ⟨z, hz, hzS, hze⟩ := exists_trace_eq_traceMinValue h1 hO
    exact hze ▸ hmin z hz hzS
  · rintro ⟨hx, hxS, he⟩
    exact ⟨hx, hxS, fun z hz hzS => he ▸ traceMinValue_le hz hzS⟩

/-- Existence of `S`-minimal elements. -/
theorem exists_traceMinimal {S : AddSubgroup K}
    (h1 : (1 : K) ∈ S) (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) : ∃ x : 𝓞 K, TraceMinimal S x := by
  obtain ⟨z, hz, hzS, hze⟩ := exists_trace_eq_traceMinValue h1 hO
  exact ⟨z, (traceMinimal_iff h1 hO).2 ⟨hz, hzS, hze⟩⟩

/-! ### Lemma 3.4 -/

/-- Lemma 3.4(a): every `S`-minimal element is indecomposable. -/
theorem traceMinimal_indecomp {S : AddSubgroup K}
    (h1 : (1 : K) ∈ S) (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) {x : 𝓞 K}
    (hx : TraceMinimal S x) : Indecomp x := by
  have hx' := (traceMinimal_iff h1 hO).1 hx
  obtain ⟨hxp, hxS, hxt⟩ := hx'
  refine ⟨hxp, fun b c hb hc hbc => ?_⟩
  have hd := finrank_pos' (K := K)
  have hbt := hb.finrank_le_trace
  have hct := hc.finrank_le_trace
  have htr : Algebra.trace ℤ (𝓞 K) x =
      Algebra.trace ℤ (𝓞 K) b + Algebra.trace ℤ (𝓞 K) c := by rw [hbc, map_add]
  by_cases hbS : (b : K) ∈ S
  · have hcS : (c : K) ∉ S := by
      intro hcS
      apply hxS
      rw [hbc]
      push_cast
      exact S.add_mem hbS hcS
    have := traceMinValue_le hc hcS
    linarith
  · have := traceMinValue_le hb hbS
    linarith

/-- Core of Lemma 3.4(b): the splitting `x = y + z` with `y ∉ S`. -/
theorem trace_split_bound
    {S : AddSubgroup K} {x y z : 𝓞 K} (hy : Pos y) (hz : Pos z) (hyS : (y : K) ∉ S)
    (hxyz : x = y + z) :
    traceMinValue S + (Module.finrank ℚ K : ℤ) ≤ Algebra.trace ℤ (𝓞 K) x ∧
      (Algebra.trace ℤ (𝓞 K) x = traceMinValue S + (Module.finrank ℚ K : ℤ) → Pos (x - 1)) := by
  have h1 := traceMinValue_le hy hyS
  have h2 := hz.finrank_le_trace
  have htr : Algebra.trace ℤ (𝓞 K) x = Algebra.trace ℤ (𝓞 K) y + Algebra.trace ℤ (𝓞 K) z := by
    rw [hxyz, map_add]
  refine ⟨by linarith, fun he => ?_⟩
  have hzt : Algebra.trace ℤ (𝓞 K) z = (Module.finrank ℚ K : ℤ) := by linarith
  have hz1 := hz.eq_one_of_trace_eq_finrank hzt
  have : x - 1 = y := by rw [hxyz, hz1]; ring
  rw [this]
  exact hy

/-- Lemma 3.4(b): every decomposable `x ∈ 𝓞⁺ \ S` has `Tr x ≥ q_S + d`, and if
`Tr x = q_S + d` then `x - 1 ∈ 𝓞⁺`. -/
theorem decomposable_trace_bound
    {S : AddSubgroup K} (_h1 : (1 : K) ∈ S) (_hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) {x : 𝓞 K}
    (hx : Pos x) (hxS : (x : K) ∉ S) (hdec : ¬ Indecomp x) :
    traceMinValue S + (Module.finrank ℚ K : ℤ) ≤ Algebra.trace ℤ (𝓞 K) x ∧
      (Algebra.trace ℤ (𝓞 K) x = traceMinValue S + (Module.finrank ℚ K : ℤ) → Pos (x - 1)) := by
  have : ∃ b c : 𝓞 K, Pos b ∧ Pos c ∧ x = b + c := by
    by_contra hne
    push Not at hne
    exact hdec ⟨hx, hne⟩
  obtain ⟨b, c, hb, hc, hbc⟩ := this
  by_cases hbS : (b : K) ∈ S
  · have hcS : (c : K) ∉ S := by
      intro hcS
      apply hxS
      rw [hbc]
      push_cast
      exact S.add_mem hbS hcS
    exact trace_split_bound hc hb hcS (by rw [hbc, add_comm])
  · exact trace_split_bound hb hc hbS hbc

/-- Trace-minimal elements outside `S` are indecomposable; a decomposable element there
has trace at least `q_S+d`, with positive `x−1` at equality [KKOY, Lemma 3.4]. -/
theorem trace_alternative_outside (S : AddSubgroup K) (h1 : (1 : K) ∈ S)
    (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S) :
    (∀ x : 𝓞 K, TraceMinimal S x → Indecomp x) ∧
      ∀ x : 𝓞 K, Pos x → (x : K) ∉ S → ¬ Indecomp x →
        traceMinValue S + (Module.finrank ℚ K : ℤ) ≤ Algebra.trace ℤ (𝓞 K) x ∧
        (Algebra.trace ℤ (𝓞 K) x = traceMinValue S + (Module.finrank ℚ K : ℤ) → Pos (x - 1)) :=
  ⟨fun _ hx => traceMinimal_indecomp h1 hO hx, fun _ => decomposable_trace_bound h1 hO⟩

end Minimum

/-! ### Lemma 3.5 -/

/-- An algebraic integer of `K` equal to a rational number is a rational integer. -/
theorem exists_int_of_eq_rat (x : 𝓞 K) (q : ℚ) (h : (x : K) = algebraMap ℚ K q) :
    ∃ n : ℤ, (x : K) = (n : K) := by
  have hint : IsIntegral ℤ (algebraMap ℚ K q) := h ▸ x.isIntegral_coe
  have hq : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K) (algebraMap ℚ K).injective).1 hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  refine ⟨n, ?_⟩
  rw [h, ← hn]
  simp

/-- If `A x = y²` with `A ∈ {1, 2}`, `1 ∈ S` and `x ∉ S`, then `y` is not a rational integer. -/
theorem sq_not_int {S : AddSubgroup K} (h1 : (1 : K) ∈ S) {x y : 𝓞 K} {A : ℕ}
    (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2) (hxS : (x : K) ∉ S) :
    ∀ m : ℤ, y ≠ (m : 𝓞 K) := by
  intro m hm
  have hA0 : (A : ℚ) ≠ 0 := by rcases hA with rfl | rfl <;> norm_num
  have hK : (A : K) * (x : K) = (m : K) ^ 2 := by
    have := congrArg (fun w : 𝓞 K => (w : K)) hxy
    simpa [hm] using this
  have hxq : (x : K) = algebraMap ℚ K ((m : ℚ) ^ 2 / A) := by
    have hA0' : (A : K) ≠ 0 := by exact_mod_cast hA0
    rw [map_div₀]
    simp only [map_pow, map_intCast, map_natCast]
    field_simp
    rw [mul_comm]
    exact hK
  obtain ⟨n, hn⟩ := exists_int_of_eq_rat x _ hxq
  apply hxS
  rw [hn]
  have : (n : K) = n • (1 : K) := by simp
  rw [this]
  exact S.zsmul_mem h1 _

/-- No conjugate of `y` is rational in the minimal-square argument [KKOY, Lemma 3.5]. -/
theorem embedding_ne_rat_of_sq_outside {S : AddSubgroup K} (h1 : (1 : K) ∈ S)
    {x y : 𝓞 K} {A : ℕ} (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2)
    (hxS : (x : K) ∉ S) (σ : K →+* ℝ) (q : ℚ) : σ (y : K) ≠ (q : ℝ) := by
  intro he
  have hq : (y : K) = algebraMap ℚ K q := σ.injective (by simpa using he)
  obtain ⟨m, hm⟩ := exists_int_of_eq_rat y q hq
  exact sq_not_int h1 hA hxy hxS m (Subtype.ext (hm.trans rfl))

/-- For `x = y²` each conjugate of either shift is at least `3/4`
[KKOY, proof of Lemma 3.5, case `A = 1`]. -/
theorem three_quarters_le_square_shift (y : 𝓞 K) (σ : K →+* ℝ) :
    3 / 4 ≤ σ (((y ^ 2 + y + 1 : 𝓞 K)) : K) ∧
      3 / 4 ≤ σ (((y ^ 2 - y + 1 : 𝓞 K)) : K) := by
  change _ ≤ σ ((y : K) ^ 2 + y + 1) ∧ _ ≤ σ ((y : K) ^ 2 - y + 1)
  simp only [map_pow, map_add, map_sub, map_one]
  constructor
  · nlinarith [sq_nonneg (σ (y : K) + 1 / 2)]
  · nlinarith [sq_nonneg (σ (y : K) - 1 / 2)]

section Shifted

variable [IsTotallyReal K]

omit [IsTotallyReal K] in
/-- Total positivity and the `|σ(z - 1)| < σ z` estimate for `z = x + y + 1`. -/
theorem shifted_real_bounds {x y : 𝓞 K} {A : ℕ}
    (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2) (hy : ∀ m : ℤ, y ≠ (m : 𝓞 K))
    (σ : K →+* ℝ) : 1 / 2 < σ ((x + y + 1 : 𝓞 K) : K) := by
  have hσ : (A : ℝ) * σ (x : K) = σ (y : K) ^ 2 := by
    have := congrArg (fun w : 𝓞 K => σ (w : K)) hxy
    simpa using this
  have hne : σ (y : K) ≠ -1 := by
    intro h
    apply hy (-1)
    apply NumberField.RingOfIntegers.ext
    apply σ.injective
    have e : (((((-1 : ℤ) : 𝓞 K)) : K)) = -1 := by push_cast; simp
    rw [e, map_neg, map_one]
    exact h
  have hz : σ ((x + y + 1 : 𝓞 K) : K) = σ (x : K) + σ (y : K) + 1 := by
    push_cast
    simp
  rw [hz]
  rcases hA with rfl | rfl
  · simp at hσ
    nlinarith [sq_nonneg (σ (y : K) + 1 / 2)]
  · have hpos : 0 < (σ (y : K) + 1) ^ 2 := by
      have : σ (y : K) + 1 ≠ 0 := fun h => hne (by linarith)
      positivity
    simp at hσ
    nlinarith

/-- `z = x + y + 1` is totally positive and not a unit. -/
theorem shifted_pos_not_isUnit {x y : 𝓞 K}
    {A : ℕ} (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2)
    (hy : ∀ m : ℤ, y ≠ (m : 𝓞 K)) : Pos (x + y + 1) ∧ ¬ IsUnit (x + y + 1) := by
  have hb := shifted_real_bounds hA hxy hy
  have hpos : Pos (x + y + 1) := fun σ => by have := hb σ; linarith
  refine ⟨hpos, fun hu => ?_⟩
  have hlt : |Algebra.norm ℤ (x + y + 1 - 1)| < Algebra.norm ℤ (x + y + 1) :=
    abs_norm_lt_norm_of_abs_lt (fun σ => by
      have := hb σ
      have e : σ (((x + y + 1 - 1 : 𝓞 K)) : K) = σ ((x + y + 1 : 𝓞 K) : K) - 1 := by
        push_cast
        rw [map_sub, map_one]
      rw [e, abs_lt]
      constructor <;> linarith)
  have hn1 : Algebra.norm ℤ (x + y + 1) = 1 := by
    have hu' := hu.map (Algebra.norm ℤ)
    have := hpos.norm_pos
    rcases Int.isUnit_iff.1 hu' with h | h
    · exact h
    · omega
  rw [hn1] at hlt
  have h0 : Algebra.norm ℤ (x + y + 1 - 1) = 0 := by
    have := abs_lt.1 hlt
    omega
  have hxy0 : x + y = 0 := by
    have := (Algebra.norm_eq_zero_iff).1 h0
    simpa using this
  have hy2 : y * (y + A) = 0 := by
    calc y * (y + A) = y ^ 2 + A * y := by ring
      _ = A * x + A * y := by rw [hxy]
      _ = A * (x + y) := by ring
      _ = 0 := by rw [hxy0]; ring
  rcases mul_eq_zero.1 hy2 with h | h
  · exact hy 0 (by simpa using h)
  · exact hy (-(A : ℤ)) (by push_cast; linear_combination h)

/-- Lemma 3.5. Let `S` be an additive subgroup with `1 ∈ S` and `𝓞 K ⊄ S`, `y ∈ 𝓞 K` and
`A ∈ {1, 2}` with `x = y² / A` (that is, `A x = y²`) `S`-minimal.  Then `z± = x ± y + 1` are
totally positive, are not units, and at least one of them lies in `S` or is indecomposable. -/
theorem sq_traceMinimal
    {S : AddSubgroup K} (h1 : (1 : K) ∈ S) (hO : ¬ ∀ β : 𝓞 K, (β : K) ∈ S)
    {x y : 𝓞 K} {A : ℕ} (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2)
    (hx : TraceMinimal S x) :
    (Pos (x + y + 1) ∧ Pos (x - y + 1) ∧ ¬ IsUnit (x + y + 1) ∧ ¬ IsUnit (x - y + 1)) ∧
      (((x + y + 1 : 𝓞 K) : K) ∈ S ∨ Indecomp (x + y + 1) ∨
        ((x - y + 1 : 𝓞 K) : K) ∈ S ∨ Indecomp (x - y + 1)) := by
  obtain ⟨hxp, hxS, -⟩ := id hx
  have hy := sq_not_int h1 hA hxy hxS
  have hxy' : (A : 𝓞 K) * x = (-y) ^ 2 := by rw [neg_sq]; exact hxy
  have hy' : ∀ m : ℤ, -y ≠ (m : 𝓞 K) := by
    intro m hm
    apply hy (-m)
    push_cast
    rw [← hm, neg_neg]
  have hsub : x - y + 1 = x + -y + 1 := by ring
  obtain ⟨hp₁, hu₁⟩ := shifted_pos_not_isUnit hA hxy hy
  obtain ⟨hp₂, hu₂⟩ := shifted_pos_not_isUnit hA hxy' hy'
  rw [← hsub] at hp₂ hu₂
  refine ⟨⟨hp₁, hp₂, hu₁, hu₂⟩, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hS₁, hI₁, hS₂, hI₂⟩ := hcon
  have hb₁ := decomposable_trace_bound h1 hO hp₁ hS₁ hI₁
  have hb₂ := decomposable_trace_bound h1 hO hp₂ hS₂ hI₂
  have hxt : Algebra.trace ℤ (𝓞 K) x = traceMinValue S :=
    ((traceMinimal_iff h1 hO).1 hx).2.2
  have hsum : Algebra.trace ℤ (𝓞 K) (x + y + 1) + Algebra.trace ℤ (𝓞 K) (x - y + 1) =
      2 * traceMinValue S + 2 * (Module.finrank ℚ K : ℤ) := by
    have : (x + y + 1) + (x - y + 1) = (x + x) + (1 + 1) := by ring
    rw [← map_add, this, map_add, map_add, map_add, trace_one_eq_degree, hxt]
    ring
  have e₁ : Algebra.trace ℤ (𝓞 K) (x + y + 1) = traceMinValue S + (Module.finrank ℚ K : ℤ) := by
    omega
  have e₂ : Algebra.trace ℤ (𝓞 K) (x - y + 1) = traceMinValue S + (Module.finrank ℚ K : ℤ) := by
    omega
  have q₁ := hb₁.2 e₁
  have q₂ := hb₂.2 e₂
  have hgt : ∀ σ : K →+* ℝ, 1 < σ (x : K) := by
    intro σ
    have a := q₁ σ
    have b := q₂ σ
    have xs := hxp σ
    have hσ : (A : ℝ) * σ (x : K) = σ (y : K) ^ 2 := by
      have := congrArg (fun w : 𝓞 K => σ (w : K)) hxy
      simpa using this
    have a' : 0 < σ (x : K) + σ (y : K) := by
      have : σ (((x + y + 1 - 1 : 𝓞 K)) : K) = σ (x : K) + σ (y : K) := by
        push_cast
        simp
      rw [← this]
      exact a
    have b' : 0 < σ (x : K) - σ (y : K) := by
      have : σ (((x - y + 1 - 1 : 𝓞 K)) : K) = σ (x : K) - σ (y : K) := by
        push_cast
        simp
      rw [← this]
      exact b
    have hprod : 0 < σ (x : K) * σ (x : K) - σ (y : K) ^ 2 := by nlinarith
    rcases hA with rfl | rfl
    · simp at hσ
      nlinarith
    · simp at hσ
      nlinarith
  have hind := traceMinimal_indecomp h1 hO hx
  exact hind.2 (x - 1) 1 (Pos.sub_one_of_gt hgt) pos_one (by ring)

end Shifted

end Formalization
