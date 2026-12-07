/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.External
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.NumberTheory.NumberField.Units.Basic

public section

open NumberField

namespace Formalization

universe u

variable {K : Type u} [Field K]

/-! ### Real inequalities -/

section RealInequalities

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- AM-GM for `n` nonnegative reals, with the geometric mean written as a power. -/
theorem prod_rpow_inv_card_le_sum_div (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ^ ((Fintype.card ι : ℝ)⁻¹) ≤ (∑ i, z i) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => ((Fintype.card ι : ℝ)⁻¹)) z (fun _ _ => by positivity)
    (by simp [Finset.sum_const, hn.ne']) (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i), ← Finset.mul_sum] at h
  simpa [div_eq_inv_mul] using h

end RealInequalities

section TotallyReal

variable [NumberField K] [IsTotallyReal K]

/-- For a totally real field, real and complex embeddings correspond. -/
noncomputable def realEmbeddingEquivComplex : (K →+* ℝ) ≃ (K →+* ℂ) where
  toFun σ := Complex.ofRealHom.comp σ
  invFun φ := (IsTotallyReal.complexEmbedding_isReal φ).embedding
  left_inv σ := by
    ext x
    apply Complex.ofReal_injective
    have := (IsTotallyReal.complexEmbedding_isReal (Complex.ofRealHom.comp σ)).coe_embedding_apply x
    simp at this ⊢
  right_inv φ := by
    ext x
    have := (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply x
    simp at this ⊢

theorem card_realEmbeddings : Fintype.card (K →+* ℝ) = Module.finrank ℚ K := by
  rw [Fintype.card_congr realEmbeddingEquivComplex]
  exact NumberField.Embeddings.card K ℂ

omit [IsTotallyReal K] in
theorem sum_complexEmbeddings_eq_trace (x : K) :
    ∑ φ : K →+* ℂ, φ x = algebraMap ℚ ℂ (Algebra.trace ℚ K x) := by
  rw [_root_.trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ)]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)

omit [IsTotallyReal K] in
theorem prod_complexEmbeddings_eq_norm (x : K) :
    ∏ φ : K →+* ℂ, φ x = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
  rw [Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ)]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)

/-- [KKOY, §2] The absolute (unnormalized) trace of a field element is the sum of
its real conjugates. -/
theorem absoluteTrace_eq_sum_realEmbeddings (x : K) :
    (Algebra.trace ℚ K x : ℝ) = ∑ σ : K →+* ℝ, σ x := by
  have h := sum_complexEmbeddings_eq_trace x
  rw [← Fintype.sum_equiv realEmbeddingEquivComplex (fun σ => (σ x : ℂ)) _
    (fun _ => rfl)] at h
  apply Complex.ofReal_injective
  simpa using h.symm

/-- [KKOY, §2] The absolute field norm (without taking an absolute value) is the
product of the real conjugates. -/
theorem absoluteNorm_eq_prod_realEmbeddings (x : K) :
    (Algebra.norm ℚ x : ℝ) = ∏ σ : K →+* ℝ, σ x := by
  have h := prod_complexEmbeddings_eq_norm x
  rw [← Fintype.prod_equiv realEmbeddingEquivComplex (fun σ => (σ x : ℂ)) _
    (fun _ => rfl)] at h
  apply Complex.ofReal_injective
  simpa using h.symm

theorem trace_eq_sum_realEmbeddings (x : 𝓞 K) :
    ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℝ) = ∑ σ : K →+* ℝ, σ (x : K) := by
  rw [← absoluteTrace_eq_sum_realEmbeddings, ← Algebra.coe_trace_int, Rat.cast_intCast]

theorem norm_eq_prod_realEmbeddings (x : 𝓞 K) :
    ((Algebra.norm ℤ x : ℤ) : ℝ) = ∏ σ : K →+* ℝ, σ (x : K) := by
  rw [← absoluteNorm_eq_prod_realEmbeddings, ← Algebra.coe_norm_int, Rat.cast_intCast]


instance nonempty_realEmbedding : Nonempty (K →+* ℝ) := by
  rw [← Fintype.card_pos_iff, card_realEmbeddings]
  exact Module.finrank_pos

theorem Pos.ne_zero {x : 𝓞 K} (hx : Pos x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℝ))
  simpa using hx σ

/-- The norm of a totally positive integer is a positive integer. -/
theorem Pos.norm_pos {x : 𝓞 K} (hx : Pos x) : 0 < Algebra.norm ℤ x := by
  have h : (0 : ℝ) < ((Algebra.norm ℤ x : ℤ) : ℝ) := by
    rw [norm_eq_prod_realEmbeddings]
    exact Finset.prod_pos fun σ _ => hx σ
  exact_mod_cast h

theorem Pos.one_le_norm {x : 𝓞 K} (hx : Pos x) : 1 ≤ Algebra.norm ℤ x := hx.norm_pos

/-- The trace of a totally positive integer is positive. -/
theorem Pos.trace_pos {x : 𝓞 K} (hx : Pos x) : 0 < Algebra.trace ℤ (𝓞 K) x := by
  have h : (0 : ℝ) < ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℝ) := by
    rw [trace_eq_sum_realEmbeddings]
    exact Finset.sum_pos (fun σ _ => hx σ) Finset.univ_nonempty
  exact_mod_cast h

omit [IsTotallyReal K] in
/-- The `natAbs` of the norm of a nonzero integer is at least one. -/
theorem one_le_natAbs_norm {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ (Algebra.norm ℤ x).natAbs := by
  have : Algebra.norm ℤ x ≠ 0 := by
    intro h
    exact hx ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).1 h)
  omega

theorem Pos.natAbs_norm_eq {x : 𝓞 K} (hx : Pos x) :
    ((Algebra.norm ℤ x).natAbs : ℤ) = Algebra.norm ℤ x :=
  Int.natAbs_of_nonneg hx.norm_pos.le

theorem Pos.one_le_natAbs_norm {x : 𝓞 K} (hx : Pos x) : 1 ≤ (Algebra.norm ℤ x).natAbs :=
  Formalization.one_le_natAbs_norm hx.ne_zero

/-- The norm of a totally positive unit is `1`. -/
theorem norm_eq_one_of_pos_isUnit {u : 𝓞 K} (hu : IsUnit u) (hp : Pos u) :
    Algebra.norm ℤ u = 1 := by
  have h := NumberField.isUnit_iff_norm.1 hu
  have h2 : |(Algebra.norm ℤ u : ℚ)| = 1 := by
    rw [Algebra.coe_norm_int]; exact h
  have h3 : |Algebra.norm ℤ u| = 1 := by exact_mod_cast h2
  rwa [abs_of_pos hp.norm_pos] at h3

theorem norm_unit_eq_one_of_pos (u : (𝓞 K)ˣ) (hp : Pos (u : 𝓞 K)) :
    Algebra.norm ℤ (u : 𝓞 K) = 1 :=
  norm_eq_one_of_pos_isUnit u.isUnit hp

omit [NumberField K] [IsTotallyReal K] in
/-- Well-ordering of `|N|`: a nonempty set of integers has an element of minimal
`natAbs` norm. -/
theorem exists_min_natAbs_norm {S : Set (𝓞 K)} (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, (Algebra.norm ℤ x).natAbs ≤ (Algebra.norm ℤ y).natAbs := by
  classical
  have h : ∃ n, ∃ x ∈ S, (Algebra.norm ℤ x).natAbs = n := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hxS, hx⟩ := Nat.find_spec h
  refine ⟨x, hxS, fun y hy => ?_⟩
  rw [hx]
  exact Nat.find_min' h ⟨y, hy, rfl⟩

/-- Comparison of norms from comparison of all conjugates: if `|σ x| < σ y` for all `σ`
then `|N x| < N y`. -/
theorem abs_norm_lt_norm_of_abs_lt {x y : 𝓞 K}
    (h : ∀ σ : K →+* ℝ, |σ (x : K)| < σ (y : K)) :
    |Algebra.norm ℤ x| < Algebra.norm ℤ y := by
  have h' : |((Algebra.norm ℤ x : ℤ) : ℝ)| < ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    rw [norm_eq_prod_realEmbeddings, norm_eq_prod_realEmbeddings, Finset.abs_prod]
    by_cases hx : x = 0
    · subst hx
      rw [Finset.prod_eq_zero (i := Classical.arbitrary (K →+* ℝ)) (Finset.mem_univ _) (by simp)]
      exact Finset.prod_pos fun σ _ => by simpa using h σ
    · refine Finset.prod_lt_prod_of_nonempty₀ (fun σ _ => abs_pos.2 ?_)
        (fun σ _ => h σ) Finset.univ_nonempty
      intro h0
      apply hx
      have := (map_eq_zero σ).1 h0
      exact_mod_cast this
  exact_mod_cast h'

theorem abs_norm_le_norm_of_abs_le {x y : 𝓞 K}
    (h : ∀ σ : K →+* ℝ, |σ (x : K)| ≤ σ (y : K)) :
    |Algebra.norm ℤ x| ≤ Algebra.norm ℤ y := by
  have h' : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    rw [norm_eq_prod_realEmbeddings, norm_eq_prod_realEmbeddings, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun σ _ => abs_nonneg _) (fun σ _ => h σ)
  exact_mod_cast h'


/-! ### Lemma 2.1 -/

/-- The number of real embeddings, as a real number, is the degree. -/
theorem card_realEmbeddings_real :
    (Fintype.card (K →+* ℝ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
  rw [card_realEmbeddings]

theorem trace_one_eq_finrank : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = Module.finrank ℚ K := by
  have h : ((Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) : ℤ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rw [trace_eq_sum_realEmbeddings]
    simp [card_realEmbeddings]
  exact_mod_cast h

/-- **Lemma 2.1 (norm inequality).**  For totally positive integers `α, β`,
`N(α+β)^{1/d} ≥ N(α)^{1/d} + N(β)^{1/d}`. -/
theorem Pos.norm_rpow_add_le {α β : 𝓞 K} (hα : Pos α) (hβ : Pos β)
    (hN : NormSuperadditivity.{u}) :
    ((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) +
        ((Algebra.norm ℤ β : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
      ((Algebra.norm ℤ (α + β) : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  exact (hN K α β hα hβ).1

/-- `d ≤ N(α)^{1/d}` scaled: `1 ≤ N(α)^{1/d}` for totally positive `α`. -/
theorem Pos.one_le_norm_rpow {α : 𝓞 K} (hα : Pos α) :
    1 ≤ ((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  apply Real.one_le_rpow _ (by positivity)
  exact_mod_cast hα.one_le_norm

/-- **Lemma 2.1 (trace inequality, AM-GM part).** `Tr(α) ≥ d N(α)^{1/d}`. -/
theorem Pos.finrank_mul_norm_rpow_le_trace {α : 𝓞 K} (hα : Pos α) :
    (Module.finrank ℚ K : ℝ) * ((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
      ((Algebra.trace ℤ (𝓞 K) α : ℤ) : ℝ) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h := prod_rpow_inv_card_le_sum_div (fun σ : K →+* ℝ => σ (α : K)) (fun σ => (hα σ).le)
  rw [card_realEmbeddings_real, ← norm_eq_prod_realEmbeddings,
    ← trace_eq_sum_realEmbeddings] at h
  rw [le_div_iff₀ hd] at h
  linarith

/-- **Lemma 2.1 (trace inequality).**  `Tr(α) ≥ d N(α)^{1/d} ≥ d`. -/
theorem Pos.finrank_le_finrank_mul_norm_rpow {α : 𝓞 K} (hα : Pos α) :
    (Module.finrank ℚ K : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * ((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have := hα.one_le_norm_rpow
  nlinarith

theorem Pos.finrank_le_trace {α : 𝓞 K} (hα : Pos α) :
    (Module.finrank ℚ K : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α := by
  have := hα.finrank_mul_norm_rpow_le_trace.trans' hα.finrank_le_finrank_mul_norm_rpow
  exact_mod_cast this

/-- **Lemma 2.1 (equality case).** `Tr(α) = d` for totally positive `α` only for `α = 1`. -/
theorem Pos.eq_one_of_trace_eq_finrank {α : 𝓞 K} (hα : Pos α)
    (h : Algebra.trace ℤ (𝓞 K) α = Module.finrank ℚ K) : α = 1 := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Fintype.card (K →+* ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ σ : K →+* ℝ, σ (α : K) = Fintype.card (K →+* ℝ) := by
    rw [← trace_eq_sum_realEmbeddings, h]
    simp [card_realEmbeddings]
  have hprod : 1 ≤ ∏ σ : K →+* ℝ, σ (α : K) := by
    rw [← norm_eq_prod_realEmbeddings]; exact_mod_cast hα.one_le_norm
  have hw : ∀ σ ∈ (Finset.univ : Finset (K →+* ℝ)), 0 < ((Fintype.card (K →+* ℝ) : ℝ)⁻¹) :=
    fun _ _ => by positivity
  have hgm : ∏ σ : K →+* ℝ, (σ (α : K)) ^ ((Fintype.card (K →+* ℝ) : ℝ)⁻¹) =
      ∑ σ : K →+* ℝ, ((Fintype.card (K →+* ℝ) : ℝ)⁻¹) * σ (α : K) := by
    apply le_antisymm
    · exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun σ hσ => (hw σ hσ).le)
        (by simp [hn.ne']) (fun σ _ => (hα σ).le)
    · rw [Real.finsetProd_rpow _ _ (fun σ _ => (hα σ).le), ← Finset.mul_sum, hsum]
      have : (1 : ℝ) ≤ (∏ σ : K →+* ℝ, σ (α : K)) ^ ((Fintype.card (K →+* ℝ) : ℝ)⁻¹) :=
        Real.one_le_rpow hprod (by positivity)
      rw [inv_mul_cancel₀ hn.ne']
      exact this
  have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' _ _ _ hw (by simp [hn.ne'])
    (fun σ _ => (hα σ).le)).1 hgm
  have hone : ∀ σ : K →+* ℝ, σ (α : K) = 1 := by
    intro σ
    have h1 := hall σ (Finset.mem_univ _)
    rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hn.ne'] at h1
    exact h1
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℝ))
  apply Subtype.ext
  apply σ.injective
  exact (hone σ).trans (map_one σ).symm

/-- **Lemma 2.1 (trace equality).** For totally positive `α`, `Tr(α) = d` iff `α = 1`. -/
theorem Pos.trace_eq_finrank_iff {α : 𝓞 K} (hα : Pos α) :
    Algebra.trace ℤ (𝓞 K) α = Module.finrank ℚ K ↔ α = 1 :=
  ⟨hα.eq_one_of_trace_eq_finrank, fun h => h ▸ trace_one_eq_finrank⟩

/-- **Lemma 2.1 (decomposable elements have large norm).** If `α = β + γ` with `β, γ`
totally positive then `2^d ≤ N(α)`. -/
theorem norm_ge_two_pow_of_add (hN : NormSuperadditivity.{u}) {β γ : 𝓞 K}
    (hβ : Pos β) (hγ : Pos γ) :
    (2 : ℤ) ^ Module.finrank ℚ K ≤ Algebra.norm ℤ (β + γ) := by
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h := hβ.norm_rpow_add_le hγ hN
  have h2 : (2 : ℝ) ≤ ((Algebra.norm ℤ (β + γ) : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
    linarith [hβ.one_le_norm_rpow, hγ.one_le_norm_rpow]
  have hnonneg : (0 : ℝ) ≤ ((Algebra.norm ℤ (β + γ) : ℤ) : ℝ) := by
    have := (hβ.add hγ).norm_pos
    exact_mod_cast this.le
  have h3 : (2 : ℝ) ^ Module.finrank ℚ K ≤
      (((Algebra.norm ℤ (β + γ) : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ Module.finrank ℚ K :=
    pow_le_pow_left₀ (by norm_num) h2 _
  rw [Real.rpow_inv_natCast_pow hnonneg hd] at h3
  exact_mod_cast h3

/-- **Lemma 2.1 (indecomposability criterion).** A totally positive integer of norm
less than `2^d` is indecomposable. -/
theorem Pos.indecomp_of_norm_lt {α : 𝓞 K} (hα : Pos α) (hN : NormSuperadditivity.{u})
    (h : Algebra.norm ℤ α < (2 : ℤ) ^ Module.finrank ℚ K) : Indecomp α := by
  refine ⟨hα, fun b c hb hc hbc => ?_⟩
  have := norm_ge_two_pow_of_add hN hb hc
  rw [← hbc] at this
  omega

theorem Pos.indecomp_of_natAbs_norm_lt {α : 𝓞 K} (hα : Pos α) (hN : NormSuperadditivity.{u})
    (h : (Algebra.norm ℤ α).natAbs < 2 ^ Module.finrank ℚ K) : Indecomp α := by
  apply hα.indecomp_of_norm_lt hN
  have := hα.natAbs_norm_eq
  rw [← this]
  exact_mod_cast h

/-- **Lemma 2.1.** Combined statement. -/
theorem norm_trace_bounds_of_positive (hN : NormSuperadditivity.{u}) {α β : 𝓞 K}
    (hα : Pos α) (hβ : Pos β) :
    (((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) +
        ((Algebra.norm ℤ β : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
      ((Algebra.norm ℤ (α + β) : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
    ((Module.finrank ℚ K : ℝ) * ((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        ((Algebra.trace ℤ (𝓞 K) α : ℤ) : ℝ) ∧
      (Module.finrank ℚ K : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * ((Algebra.norm ℤ α : ℤ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
    (Algebra.trace ℤ (𝓞 K) α = Module.finrank ℚ K ↔ α = 1) ∧
    (Algebra.norm ℤ α < (2 : ℤ) ^ Module.finrank ℚ K → Indecomp α) :=
  ⟨hα.norm_rpow_add_le hβ hN,
    ⟨hα.finrank_mul_norm_rpow_le_trace, hα.finrank_le_finrank_mul_norm_rpow⟩,
    hα.trace_eq_finrank_iff, hα.indecomp_of_norm_lt hN⟩

end TotallyReal

end Formalization
