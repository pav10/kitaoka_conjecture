/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.QuadraticTrace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# `F`-minimal elements and their unit parameter (Theorem 6.3, first steps)

Let `K` be a totally real number field and `F ⊊ K` a subfield.  For an `F`-minimal element `x`
(`TraceMinimal`) satisfying the square or half-square hypothesis we prove, following the
manuscript [KKOY, proof of Theorem 6.3]:

* `x` is a unit and `A x = y²` with `A ∈ {1, 2}`, and after replacing `y` by `-y` the element
  `u = x + y` lies in `F`;
* `y ∉ F`, `T² + A T - A u` is the minimal polynomial of `y` over `F`, so `N_{F(y)/F}(x) = u²` and
  `Tr_{F(y)/F}(x) = 2u + A` (6.1);
* `u` is a unit of `𝓞 F` and `σ u > -A / 4` at every real embedding `σ` of `F`;
* for `η` a totally positive unit of `F`, `Tr x ≤ Tr (η x)` and
  `Tr (η x) = [K : F(y)] Tr_{F/ℚ} (η (2u + A))`;
* for `F = ℚ`, `u = 1` and `K` contains `√5` (if `A = 1`) or `√3` (if `A = 2`).

In the manuscript's notation, `x`, `y`, `A` and `u` are `α`, `ξ`, `m` and `μ`.

The three preceding results of the manuscript used here (Lemma 3.4(a), Lemma 3.5 and
Proposition 6.2) are taken as the explicit hypotheses `MinimalIsIndecomposable`,
`ShiftedMinimalAlternative` and `IndecompIsUnit`.
-/

public section

open NumberField Polynomial IntermediateField

namespace Formalization

section Precursors

variable (K : Type*) [Field K] [NumberField K]

/-- Lemma 3.4(a): every `S`-minimal element is indecomposable
(`S` an additive subgroup containing `1` and not containing `𝓞 K`). -/
@[expose] def MinimalIsIndecomposable : Prop :=
  ∀ S : AddSubgroup K, (1 : K) ∈ S → (¬ ∀ β : 𝓞 K, (β : K) ∈ S) →
    ∀ x : 𝓞 K, TraceMinimal S x → Indecomp x

/-- Lemma 3.5: for `S`-minimal `x = y² / A`, the elements `x ± y + 1` are totally positive
non-units and one of them lies in `S` or is indecomposable. -/
@[expose] def ShiftedMinimalAlternative : Prop :=
  ∀ S : AddSubgroup K, (1 : K) ∈ S → (¬ ∀ β : 𝓞 K, (β : K) ∈ S) →
    ∀ (x y : 𝓞 K) (A : ℕ), (A = 1 ∨ A = 2) → (A : 𝓞 K) * x = y ^ 2 → TraceMinimal S x →
      (Pos (x + y + 1) ∧ Pos (x - y + 1) ∧ ¬ IsUnit (x + y + 1) ∧ ¬ IsUnit (x - y + 1)) ∧
        (((x + y + 1 : 𝓞 K) : K) ∈ S ∨ Indecomp (x + y + 1) ∨
          ((x - y + 1 : 𝓞 K) : K) ∈ S ∨ Indecomp (x - y + 1))

/-- Proposition 6.2: under (Sq) every indecomposable is a unit. -/
@[expose] def IndecompIsUnit : Prop :=
  SquareOrHalfSquares K → Module.finrank ℚ K ≠ 1 → ∀ x : 𝓞 K, Indecomp x → IsUnit x

/-- Existence of `S`-minimal elements (the minimum `q_S` exists). -/
@[expose] def ExistsTraceMinimal : Prop :=
  ∀ S : AddSubgroup K, (1 : K) ∈ S → (¬ ∀ β : 𝓞 K, (β : K) ∈ S) → ∃ x : 𝓞 K, TraceMinimal S x

end Precursors

variable {K : Type*} [Field K] [NumberField K]

/-- A subfield, viewed as an additive subgroup of `K`. -/
@[expose] def subfieldAddSubgroup (F : IntermediateField ℚ K) : AddSubgroup K :=
  F.toSubfield.toAddSubgroup

theorem mem_subfieldAddSubgroup {F : IntermediateField ℚ K} {z : K} :
    z ∈ subfieldAddSubgroup F ↔ z ∈ F := Iff.rfl

theorem one_mem_subfieldAddSubgroup (F : IntermediateField ℚ K) :
    (1 : K) ∈ subfieldAddSubgroup F :=
  mem_subfieldAddSubgroup.mpr (one_mem F)

/-- A proper subfield does not contain all algebraic integers. -/
theorem exists_integer_not_mem {F : IntermediateField ℚ K} (hF : F ≠ ⊤) :
    ¬ ∀ β : 𝓞 K, (β : K) ∈ subfieldAddSubgroup F := by
  intro h
  apply hF
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
  rw [← hab]
  exact div_mem (mem_subfieldAddSubgroup.mp (h a)) (mem_subfieldAddSubgroup.mp (h b))

theorem finrank_ne_one_of_ne_top {F : IntermediateField ℚ K} (hF : F ≠ ⊤) :
    Module.finrank ℚ K ≠ 1 := by
  intro h
  have hbt : (⊥ : IntermediateField ℚ K) = ⊤ :=
    IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr h
  exact hF (eq_top_iff.mpr (by rw [← hbt]; exact bot_le))

/-- Real embeddings of a subfield of a totally real field extend to the field. -/
theorem exists_realEmbedding_extend [IsTotallyReal K] (F : IntermediateField ℚ K)
    (σ : F →+* ℝ) : ∃ τ : K →+* ℝ, ∀ f : F, τ (f : K) = σ f := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hreal := IsTotallyReal.complexEmbedding_isReal
    (ComplexEmbedding.lift K ((algebraMap ℝ ℂ).comp σ))
  refine ⟨hreal.embedding, fun f => ?_⟩
  apply Complex.ofReal_injective
  rw [hreal.coe_embedding_apply]
  have := ComplexEmbedding.lift_algebraMap_apply (K := K) ((algebraMap ℝ ℂ).comp σ) f
  simpa using this

/-- The discriminant `A² + 4 A u` is totally positive: `σ u > -A / 4`. -/
theorem neg_quarter_lt_embedding [IsTotallyReal K] {F : IntermediateField ℚ K} {y : K}
    {A : ℕ} {u : F} (hA : 0 < A) (hy : y ∉ F)
    (h : y ^ 2 + (A : K) * y = (A : K) * (u : K)) (σ : F →+* ℝ) :
    -(A : ℝ) / 4 < σ u := by
  obtain ⟨τ, hτ⟩ := exists_realEmbedding_extend F σ
  have hA0 : (A : K) ≠ 0 := by exact_mod_cast hA.ne'
  have hsq : (2 * y + (A : K)) ^ 2 = (A : K) ^ 2 + 4 * (A : K) * (u : K) := by
    linear_combination 4 * h
  have hne : 2 * y + (A : K) ≠ 0 := by
    intro h0
    apply hy
    have : y = -((A : K) / 2) := by
      field_simp
      linear_combination h0
    rw [this]
    exact neg_mem (div_mem (_root_.natCast_mem F A) (by simp))
  have hτne : τ (2 * y + (A : K)) ≠ 0 := (map_ne_zero τ).mpr hne
  have hpos : 0 < τ (2 * y + (A : K)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hτne))
  have hmap := congrArg τ hsq
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, hτ] at hmap
  simp only [map_add, map_mul, map_natCast, map_ofNat] at hpos
  rw [hmap] at hpos
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  by_contra hle
  push Not at hle
  nlinarith [mul_nonneg hAr.le (sub_nonneg.2 hle)]

/-- If `A x = y²` with `A ∈ {1, 2}` and `x ∉ F`, then `y ∉ F`. -/
theorem not_mem_of_sq_eq {F : IntermediateField ℚ K} {x y : 𝓞 K} {A : ℕ}
    (hA : A = 1 ∨ A = 2) (hxy : (A : 𝓞 K) * x = y ^ 2) (hxF : (x : K) ∉ F) : (y : K) ∉ F := by
  intro hy
  apply hxF
  have hA0 : (A : K) ≠ 0 := by rcases hA with rfl | rfl <;> norm_num
  have h2 : (A : K) * (x : K) = (y : K) ^ 2 := by
    exact_mod_cast congrArg (fun w : 𝓞 K => (w : K)) hxy
  have : (x : K) = (y : K) ^ 2 / A := (eq_div_iff hA0).mpr (by rw [mul_comm]; exact h2)
  rw [this]
  exact div_mem (pow_mem hy 2) (_root_.natCast_mem F A)

/-- Unit and square data of an `F`-minimal element (first half of the proof of Theorem 6.3):
`x` is a unit, `A x = y²`, and after changing the sign of `y`, `x + y ∈ F`. -/
theorem exists_minimal_square_data (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    {F : IntermediateField ℚ K} (hF : F ≠ ⊤) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) :
    IsUnit x ∧ ∃ (A : ℕ) (y : 𝓞 K), (A = 1 ∨ A = 2) ∧ (A : 𝓞 K) * x = y ^ 2 ∧
      ((x + y : 𝓞 K) : K) ∈ F := by
  have hO := exists_integer_not_mem hF
  have h1 := one_mem_subfieldAddSubgroup F
  have hind : Indecomp x := hl34 _ h1 hO x hx
  have hunit : ∀ z : 𝓞 K, Indecomp z → IsUnit z := hp62 hSq (finrank_ne_one_of_ne_top hF)
  refine ⟨hunit x hind, ?_⟩
  obtain ⟨A, y, hA, hxy⟩ : ∃ (A : ℕ) (y : 𝓞 K), (A = 1 ∨ A = 2) ∧ (A : 𝓞 K) * x = y ^ 2 := by
    rcases hSq x hind with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨1, r, Or.inl rfl, by rw [Nat.cast_one, one_mul, hr, sq]⟩
    · exact ⟨2, r, Or.inr rfl, by rw [Nat.cast_ofNat, hr, sq]⟩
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
  · exact ⟨A, y, hA, hxy, hshift (x + y) h⟩
  · refine ⟨A, -y, hA, by rw [neg_sq]; exact hxy, hshift (x + -y) ?_⟩
    rwa [← sub_eq_add_neg]

/-- Parameters of an `F`-minimal element: `x = u - y`, `A x = y²`, `A ∈ {1, 2}`,
`y ∉ F`, `T² + A T - A u` is the minimal polynomial of `y` over `F`, `u` is a unit of `𝓞 F`
with `σ u > -A / 4` at every real embedding. -/
structure MinimalSubfieldParameters (F : IntermediateField ℚ K) (x : 𝓞 K) where
  /-- The constant `A ∈ {1, 2}`. -/
  A : ℕ
  /-- The root `y ∈ 𝓞 K` with `A x = y²`. -/
  y : 𝓞 K
  /-- The unit parameter `u = x + y ∈ 𝓞 F`. -/
  u : 𝓞 F
  A_cases : A = 1 ∨ A = 2
  A_mul : (A : 𝓞 K) * x = y ^ 2
  add_eq : (x : K) + (y : K) = ((u : F) : K)
  not_mem : (y : K) ∉ F
  minpoly_eq : minpoly F (y : K) = X ^ 2 + C (A : F) * X - C ((A : F) * (u : F))
  isUnit_u : IsUnit u
  lt_embedding : ∀ σ : F →+* ℝ, -(A : ℝ) / 4 < σ (u : F)

namespace MinimalSubfieldParameters

variable {F : IntermediateField ℚ K} {x : 𝓞 K} (P : MinimalSubfieldParameters F x)

/-- The quadratic relation `y² + A y = A u` in `K`. -/
theorem equation : (P.y : K) ^ 2 + algebraMap F K (P.A : F) * (P.y : K) =
    algebraMap F K ((P.A : F) * (P.u : F)) := by
  have h2 : (P.A : K) * (x : K) = (P.y : K) ^ 2 := by
    exact_mod_cast congrArg (fun w : 𝓞 K => (w : K)) P.A_mul
  have h3 := P.add_eq
  simp only [map_mul, map_natCast]
  change _ = (P.A : K) * ((P.u : F) : K)
  linear_combination (-1 : K) * h2 + (P.A : K) * h3

theorem not_mem_range : (P.y : K) ∉ Set.range (algebraMap F K) := by
  rintro ⟨f, hf⟩
  exact P.not_mem (hf ▸ f.2)

/-- `x` as an element of `F(y)`. -/
@[expose] def xGen : F⟮(P.y : K)⟯ :=
  algebraMap F F⟮(P.y : K)⟯ (P.u : F) - AdjoinSimple.gen F (P.y : K)

theorem coe_xGen : (P.xGen : K) = (x : K) := by
  have h3 := P.add_eq
  change ((P.u : F) : K) - (P.y : K) = (x : K)
  linear_combination -h3

/-- (6.1): `N_{F(y)/F}(x) = u²`. -/
theorem norm_xGen : Algebra.norm F P.xGen = (P.u : F) ^ 2 := by
  have := norm_sub_gen_of_quadratic P.not_mem_range P.equation (P.u : F)
  rw [xGen, this]
  ring

/-- (6.1): `Tr_{F(y)/F}(x) = 2u + A`. -/
theorem trace_xGen : Algebra.trace F F⟮(P.y : K)⟯ P.xGen = 2 * (P.u : F) + (P.A : F) := by
  have := trace_sub_gen_of_quadratic P.not_mem_range P.equation (P.u : F)
  rw [xGen, this]

theorem finrank_adjoin [FiniteDimensional ℚ K] :
    2 * Module.finrank F⟮(P.y : K)⟯ K = Module.finrank F K :=
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  finrank_mul_finrank_adjoin_of_quadratic P.not_mem_range P.equation

/-- The trace of `η x` for `η ∈ F`, through the tower `K / F / ℚ`:
`Tr_{K/ℚ}(η x) = [K : F(y)] Tr_{F/ℚ}(η (2u + A))`. -/
theorem trace_rat_mul (η : F) :
    Algebra.trace ℚ K (algebraMap F K η * (x : K)) =
      (Module.finrank F⟮(P.y : K)⟯ K : ℚ) *
        Algebra.trace ℚ F (η * (2 * (P.u : F) + (P.A : F))) := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hx : (x : K) = algebraMap F K (P.u : F) - (P.y : K) := by
    have h3 := P.add_eq
    change (x : K) = ((P.u : F) : K) - (P.y : K)
    linear_combination h3
  rw [hx, ← Algebra.trace_trace (S := F), trace_mul_sub_of_quadratic P.not_mem_range P.equation,
    ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- For `η` a totally positive unit of `F`, `η x` is totally positive and lies outside `F`, so
`Tr x ≤ Tr (η x)`, and the trace of `η x` is `[K : F(y)] Tr_{F/ℚ}(η (2u + A))`. -/
theorem trace_le_trace_mul [IsTotallyReal K] (hx : TraceMinimal (subfieldAddSubgroup F) x)
    (η : 𝓞 F) (hηu : IsUnit η) (hηpos : Pos η) :
    Algebra.trace ℤ (𝓞 K) x ≤
      Algebra.trace ℤ (𝓞 K) (RingOfIntegers.mapRingHom (algebraMap F K) η * x) ∧
    (Algebra.trace ℤ (𝓞 K) (RingOfIntegers.mapRingHom (algebraMap F K) η * x) : ℚ) =
      (Module.finrank F⟮(P.y : K)⟯ K : ℚ) *
        Algebra.trace ℚ F ((η : F) * (2 * (P.u : F) + (P.A : F))) := by
  have hcoe : ((RingOfIntegers.mapRingHom (algebraMap F K) η * x : 𝓞 K) : K) =
      algebraMap F K (η : F) * (x : K) := by
    simp [RingOfIntegers.mapRingHom_apply]
  refine ⟨?_, ?_⟩
  · have hη0 : (η : F) ≠ 0 := by
      intro h0
      apply hηu.ne_zero
      exact Subtype.ext h0
    refine hx.2.2 _ ?_ ?_
    · intro τ
      rw [hcoe, map_mul]
      refine mul_pos ?_ (hx.1 τ)
      have := hηpos (τ.comp (algebraMap F K))
      simpa using this
    · rw [hcoe]
      intro hmem
      apply hx.2.1
      have hη' : algebraMap F K (η : F) ≠ 0 := by simpa using hη0
      have h2 : (x : K) = (algebraMap F K (η : F))⁻¹ * (algebraMap F K (η : F) * (x : K)) := by
        rw [inv_mul_cancel_left₀ hη']
      rw [h2]
      exact mem_subfieldAddSubgroup.mpr
        (mul_mem (inv_mem (η : F).2) (mem_subfieldAddSubgroup.mp hmem))
  · rw [Algebra.coe_trace_int, hcoe, trace_rat_mul P]

end MinimalSubfieldParameters

/-- The unit parameter of a minimal element: if `y² = A (u - y)` then `u` is a unit of `𝓞 F`
when `x = u - y` is a unit of `𝓞 K`. -/
theorem isUnit_of_quadratic_unit {F : IntermediateField ℚ K} {x y : 𝓞 K} {A : ℕ} {u : F}
    (hx : IsUnit x) (hxu : (x : K) = (u : K) - (y : K)) (hy : (y : K) ∉ F)
    (h : (y : K) ^ 2 + algebraMap F K (A : F) * (y : K) = algebraMap F K ((A : F) * u)) :
    ∃ w : 𝓞 F, (w : F) = u ∧ IsUnit w := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hyr : (y : K) ∉ Set.range (algebraMap F K) := by
    rintro ⟨f, hf⟩
    exact hy (hf ▸ f.2)
  have : FiniteDimensional F⟮(y : K)⟯ K := FiniteDimensional.right F _ K
  have hd : 0 < Module.finrank F⟮(y : K)⟯ K := Module.finrank_pos
  obtain ⟨v, hv⟩ := hx.exists_right_inv
  have hxv : (x : K)⁻¹ = (v : K) := by
    apply inv_eq_of_mul_eq_one_right
    exact_mod_cast congrArg (fun w : 𝓞 K => (w : K)) hv
  have hx0 : (x : K) ≠ 0 := fun h0 => hx.ne_zero (Subtype.ext h0)
  have hN : Algebra.norm F (x : K) = u ^ (2 * Module.finrank F⟮(y : K)⟯ K) := by
    have := norm_sub_of_quadratic hyr h u
    rw [hxu]
    change Algebra.norm F (algebraMap F K u - (y : K)) = _
    rw [this, pow_mul]
    congr 1
    ring
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hN
    exact hx0 ((Algebra.norm_eq_zero_iff).mp hN)
  obtain ⟨hi, hi'⟩ := isIntegral_unit_of_norm_eq (F := F) (K := K) (by omega) hx0
    x.isIntegral_coe (by rw [hxv]; exact v.isIntegral_coe) hN
  refine ⟨⟨u, hi⟩, rfl, ?_⟩
  exact isUnit_iff_exists_inv.mpr ⟨(⟨u⁻¹, hi'⟩ : 𝓞 F), Subtype.ext (mul_inv_cancel₀ hu0)⟩

/-- Theorem 6.3, step A: parameters of an `F`-minimal element. -/
theorem exists_minimalSubfieldParameters [IsTotallyReal K] (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    {F : IntermediateField ℚ K} (hF : F ≠ ⊤) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup F) x) :
    IsUnit x ∧ Nonempty (MinimalSubfieldParameters F x) := by
  obtain ⟨hunit, A, y, hA, hxy, hmem⟩ := exists_minimal_square_data hl34 hl35 hp62 hSq hF hx
  refine ⟨hunit, ?_⟩
  have hxF : (x : K) ∉ F := fun h => hx.2.1 (mem_subfieldAddSubgroup.mpr h)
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
  refine ⟨⟨A, y, w, hA, hxy, ?_, hyF, ?_, hwu, ?_⟩⟩
  · rw [hw]; exact hadd
  · rw [minpoly_eq_of_quadratic hyr heq, hw]
  · intro σ
    rw [hw]
    refine neg_quarter_lt_embedding hA0 hyF ?_ σ
    linear_combination (-1 : K) * h2 + (A : K) * hadd

/-- Theorem 6.3, step B: the rational subfield.  For `F = ℚ` the unit parameter is `u = 1`, and
`K` contains `√5` (if `A = 1`) or `√3` (if `A = 2`). -/
theorem rational_minimal_parameters [IsTotallyReal K] (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K) (hSq : SquareOrHalfSquares K)
    (hK : Module.finrank ℚ K ≠ 1) {x : 𝓞 K}
    (hx : TraceMinimal (subfieldAddSubgroup (⊥ : IntermediateField ℚ K)) x) :
    ∃ (A : ℕ) (y : 𝓞 K), (A = 1 ∨ A = 2) ∧ (A : 𝓞 K) * x = y ^ 2 ∧ x + y = 1 ∧
      y ^ 2 + (A : 𝓞 K) * y - (A : 𝓞 K) = 0 ∧
      (A = 1 → ∃ t : K, t ^ 2 = 5) ∧ (A = 2 → ∃ t : K, t ^ 2 = 3) := by
  have hbot : (⊥ : IntermediateField ℚ K) ≠ ⊤ := fun h =>
    hK (IntermediateField.bot_eq_top_iff_finrank_eq_one.mp h)
  obtain ⟨-, ⟨P⟩⟩ := exists_minimalSubfieldParameters hl34 hl35 hp62 hSq hbot hx
  -- `u` is a unit of `𝓞 ℚ`, hence `±1`
  let e : (⊥ : IntermediateField ℚ K) ≃+* ℚ := (IntermediateField.botEquiv ℚ K).toRingEquiv
  obtain ⟨w, hw⟩ := P.isUnit_u.exists_right_inv
  have hmul : e (P.u : (⊥ : IntermediateField ℚ K)) * e (w : (⊥ : IntermediateField ℚ K)) = 1 := by
    rw [← map_mul, ← map_one e]
    congr 1
    exact congrArg (fun z : 𝓞 (⊥ : IntermediateField ℚ K) => (z : (⊥ : IntermediateField ℚ K))) hw
  have hint : ∀ z : 𝓞 (⊥ : IntermediateField ℚ K),
      ∃ m : ℤ, (m : ℚ) = e (z : (⊥ : IntermediateField ℚ K)) := by
    intro z
    have hz : IsIntegral ℤ (e (z : (⊥ : IntermediateField ℚ K))) :=
      z.isIntegral_coe.map (e : (⊥ : IntermediateField ℚ K) →+* ℚ).toIntAlgHom
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    exact ⟨m, by simpa using hm⟩
  obtain ⟨m, hm⟩ := hint P.u
  obtain ⟨m', hm'⟩ := hint w
  have hmm : m * m' = 1 := by
    have : ((m * m' : ℤ) : ℚ) = 1 := by push_cast; rw [hm, hm']; exact hmul
    exact_mod_cast this
  have hu1 : e (P.u : (⊥ : IntermediateField ℚ K)) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with h | h
    · rw [← hm, h]; simp
    · exfalso
      have hlt := P.lt_embedding ((algebraMap ℚ ℝ).comp (e : (⊥ : IntermediateField ℚ K) →+* ℚ))
      have hlt' : -(P.A : ℝ) / 4 < algebraMap ℚ ℝ (e (P.u : (⊥ : IntermediateField ℚ K))) := hlt
      rw [← hm, h] at hlt'
      have : (P.A : ℝ) ≤ 2 := by exact_mod_cast (by rcases P.A_cases with h | h <;> omega)
      have h' : (algebraMap ℚ ℝ) (((-1 : ℤ) : ℚ)) = -1 := by simp
      rw [h'] at hlt'
      have : (0 : ℝ) < P.A := by exact_mod_cast (by rcases P.A_cases with h | h <;> omega)
      linarith
  have hu : (P.u : (⊥ : IntermediateField ℚ K)) = 1 := e.injective (by rw [hu1, map_one])
  have hxy : x + P.y = 1 := by
    apply Subtype.ext
    have := P.add_eq
    rw [hu] at this
    change ((x + P.y : 𝓞 K) : K) = ((1 : 𝓞 K) : K)
    push_cast
    simpa using this
  have hq : P.y ^ 2 + (P.A : 𝓞 K) * P.y - (P.A : 𝓞 K) = 0 := by
    linear_combination (-1 : 𝓞 K) * P.A_mul + (P.A : 𝓞 K) * hxy
  have hqK : (P.y : K) ^ 2 + (P.A : K) * (P.y : K) - (P.A : K) = 0 := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hq
  refine ⟨P.A, P.y, P.A_cases, P.A_mul, hxy, hq, ?_, ?_⟩
  · intro hA1
    refine ⟨2 * (P.y : K) + 1, ?_⟩
    rw [hA1] at hqK
    push_cast at hqK
    linear_combination 4 * hqK
  · intro hA2
    refine ⟨(P.y : K) + 1, ?_⟩
    rw [hA2] at hqK
    push_cast at hqK
    linear_combination hqK

/-- Theorem 6.3, step B (consequence): under (Sq), `K` contains `√3` or `√5`. -/
theorem exists_sqrt_three_or_five [IsTotallyReal K] (hl34 : MinimalIsIndecomposable K)
    (hl35 : ShiftedMinimalAlternative K) (hp62 : IndecompIsUnit K)
    (hex : ExistsTraceMinimal K) (hSq : SquareOrHalfSquares K)
    (hK : Module.finrank ℚ K ≠ 1) :
    (∃ t : K, t ^ 2 = 3) ∨ (∃ t : K, t ^ 2 = 5) := by
  have hbot : (⊥ : IntermediateField ℚ K) ≠ ⊤ := fun h =>
    hK (IntermediateField.bot_eq_top_iff_finrank_eq_one.mp h)
  obtain ⟨x, hx⟩ := hex _ (one_mem_subfieldAddSubgroup ⊥) (exists_integer_not_mem hbot)
  obtain ⟨A, y, hA, -, -, -, h5, h3⟩ := rational_minimal_parameters hl34 hl35 hp62 hSq hK hx
  rcases hA with rfl | rfl
  · exact Or.inr (h5 rfl)
  · exact Or.inl (h3 rfl)

end Formalization
