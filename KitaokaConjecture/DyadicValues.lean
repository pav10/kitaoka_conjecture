/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.QuadraticIntegers
public import KitaokaConjecture.BinaryForm
public import KitaokaConjecture.Indecomposable
public import KitaokaConjecture.SquareResidues
public import KitaokaConjecture.RankOneValues
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Dyadic values of the binary part of a universal ternary form (§4: Propositions 4.3, 4.4)

The binary lattice `M = 𝓞 K × 𝓞 K` is the common `BinaryDetData` of `BinaryForm.lean`
(identities (4.1)–(4.4) and Lemmas 4.1, 4.2 are *not* re-proved here).

* Remark 4.5: `1` is represented by the split form and the representation of `Δ` is in
  `BinaryDetData`. Proposition 4.3 uses only representations of nonsquare indecomposables.
  In Proposition 4.4, `R_eq_two_or_rank_one_of_representation_three` analyzes a fixed
  representation of `3`. The `R(g) = 2` branch needs nothing further
  (`doubleSumSq_of_R_eq_two`); the rank-one branch needs only the representation of
  `3 * λ` for the same `λ` as in its factorization (`doubleSumSq_of_values_of_represents`).
* `WeakRepresentations D P` and `SplitLattice.toWeak` provide a convenient, uniform sufficient
  bundle, asking for more representations than the proof uses in a given branch.
* `reduced_values_mem_dyadic`, `units_outside_and_unique_dyadic`: Proposition 4.3.
* `doubleSumSq_of_values`: the last paragraph of the proof of Proposition 4.4.
* `doubleSumSq_of_weak_representations`, `SplitLattice.doubleSumSq_of_ramification`: Proposition 4.4.

The small-conjugate cases come from [KKOY, Lemma 3.1]; the comparison of the
unit signature ranks is [KK, Lemma 2.2]. The case in which the reduced form has rank one
and `ℓ(g)` is not a unit is treated in `RankOneValues`.
-/

public section

open NumberField

namespace Formalization
namespace DyadicValues

universe u

theorem cases_of_embedding_bounds {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
    (w : 𝓞 K)
    (hw : ∀ σ : K →+* ℝ, 0 ≤ σ (w : K) ∧ σ (w : K) ≤ 3) :
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w ^ 2 - 3 * w + 1 = 0 :=
  small_conjugates_cases w (fun σ => (hw σ).1) (fun σ => (hw σ).2)

/-! ### Ring homomorphisms to `ℝ` and positivity -/

/-- The embedding `σ` evaluated on an integer, as a ring homomorphism. -/
@[expose] def emb {K : Type*} [Field K] (σ : K →+* ℝ) : 𝓞 K →+* ℝ :=
  σ.comp (algebraMap (𝓞 K) K)

theorem emb_apply {K : Type*} [Field K] (σ : K →+* ℝ) (x : 𝓞 K) : emb σ x = σ (x : K) := rfl

theorem pos_three {K : Type*} [Field K] : Pos (3 : 𝓞 K) := fun σ => by
  have h : σ (((3 : 𝓞 K)) : K) = 3 := map_ofNat (emb σ) 3
  rw [h]; norm_num

/-! ### Ideal-theoretic helpers -/

section Ideals

variable {K : Type*} [Field K] [NumberField K]

theorem dyadic_ne_bot {P : Ideal (𝓞 K)} (hP : Dyadic P) : P ≠ ⊥ := by
  intro h
  have h2 := hP.2
  rw [h, Ideal.mem_bot] at h2
  exact two_ne_zero h2

theorem dyadic_isMaximal {P : Ideal (𝓞 K)} (hP : Dyadic P) : P.IsMaximal :=
  have := hP.1
  Ideal.IsPrime.isMaximal hP.1 (dyadic_ne_bot hP)

/-- If `γ ∉ P²` and `r ∉ P` then `γ r ∉ P²`. -/
theorem mul_not_mem_sq {P : Ideal (𝓞 K)} (hP : Dyadic P) {γ r : 𝓞 K} (hγ : γ ∉ P ^ 2)
    (hr : r ∉ P) : γ * r ∉ P ^ 2 := by
  intro hmem
  have := dyadic_isMaximal hP
  have h1 : P ⊔ Ideal.span {r} = ⊤ := by
    by_contra hne
    have := (inferInstance : P.IsMaximal).eq_of_le hne le_sup_left
    exact hr (this ▸ (le_sup_right : Ideal.span {r} ≤ P ⊔ Ideal.span {r})
      (Ideal.mem_span_singleton_self r))
  have h2 : P ^ 2 ⊔ Ideal.span {r} = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 h1).pow_left)
  have h3 : (1 : 𝓞 K) ∈ P ^ 2 ⊔ Ideal.span {r} := by rw [h2]; trivial
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h3
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hq
  apply hγ
  have : γ = γ * p + (γ * r) * s := by
    calc γ = γ * (p + s * r) := by rw [hpq]; ring
      _ = _ := by ring
  rw [this]
  exact (P ^ 2).add_mem ((P ^ 2).mul_mem_left _ hp) ((P ^ 2).mul_mem_right _ hmem)

omit [NumberField K] in
theorem not_isSquare_of_mem_not_sq {P : Ideal (𝓞 K)} (hP : Dyadic P) {γ : 𝓞 K} (hγ : γ ∈ P)
    (hγ2 : γ ∉ P ^ 2) : ¬ IsSquare γ := by
  rintro ⟨x, rfl⟩
  have hx : x ∈ P := by
    have := hP.1.mem_or_mem hγ
    tauto
  exact hγ2 (by rw [pow_two]; exact Ideal.mul_mem_mul hx hx)

omit [NumberField K] in
theorem one_not_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) : (1 : 𝓞 K) ∉ P :=
  (Ideal.ne_top_iff_one P).1 hP.ne_top

end Ideals

/-! ### Remark 4.5: the weak representation hypotheses -/

section Weak

variable {K : Type*} [Field K] [NumberField K]

/-- A uniform sufficient bundle for §4. It asks for `3a` for every totally positive
`a ∈ P ∖ P²`, although Remark 4.5 uses this only for the coefficient of the selected
rank-one factorization. The representations of `1` and `Δ` are already available from
the split form and `BinaryDetData`, respectively. -/
structure WeakRepresentations (D : BinaryDetData K) (P : Ideal (𝓞 K)) : Prop where
  indec : ∀ α : 𝓞 K, Indecomp α → ¬ IsSquare α → D.gram.Represents α
  three : D.gram.Represents (3 : 𝓞 K)
  three_mul : ∀ a : 𝓞 K, Pos a → a ∈ P → a ∉ P ^ 2 → D.gram.Represents (3 * a)

omit [NumberField K] in
/-- Universality of `⟨1⟩ ⊥ M` gives the weak representations. -/
theorem _root_.Formalization.BinaryDetData.toWeak (D : BinaryDetData K)
    (h : ∀ α : 𝓞 K, Pos α → D.gram.Represents α) (P : Ideal (𝓞 K)) :
    WeakRepresentations D P where
  indec := fun α hα _ => h α hα.1
  three := h 3 pos_three
  three_mul := fun _a ha _ _ => h _ (Pos.mul pos_three ha)

omit [NumberField K] in
/-- Universality under (L) supplies the uniform sufficient representation bundle. -/
theorem _root_.Formalization.SplitLattice.toWeak (L : SplitLattice K) (P : Ideal (𝓞 K)) :
    WeakRepresentations L.toBinaryDetData P :=
  BinaryDetData.toWeak L.toBinaryDetData L.universal P

omit [NumberField K] in
/-- A universal positive definite binary lattice supplies the uniform sufficient bundle. -/
theorem _root_.Formalization.UniversalBinary.toWeak (U : UniversalBinary K) (P : Ideal (𝓞 K)) :
    WeakRepresentations U.toSplitLattice.toBinaryDetData P :=
  U.toSplitLattice.toWeak P

end Weak

/-! ### Proposition 4.3 -/

section Prop43

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {D : BinaryDetData K} {P : Ideal (𝓞 K)}

omit [IsTotallyReal K] in
/-- Lemma 4.2 (existence) from the weak representation hypotheses. -/
theorem exists_ell_eq_zero_of_weak (W : WeakRepresentations D P) {x : 𝓞 K} (hx : Indecomp x)
    (hns : ¬ IsSquare x) : ∃ e : 𝓞 K × 𝓞 K, D.ell e = 0 ∧ D.Q0 e = x ∧ D.R e = x :=
  D.exists_ell_eq_zero_of_represents hx hns (W.indec x hx hns)

/-- **Proposition 4.3(a).** Only representations of nonsquare indecomposables are needed. -/
theorem reduced_values_mem_dyadic_of_representations (hsig : UnitSignatureIndex.{u})
    (hK : PosUnitsSquare K) (hP : RamifiedAtTwo P)
    (hindec : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → D.gram.Represents x) :
    (∀ v : 𝓞 K × 𝓞 K, D.R v ∈ P) ∧ ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P := by
  obtain ⟨γ, hγ, hγP, hγ2, -⟩ := exists_indecomp_min_norm_of_order_one hsig hK P hP
  have hns := not_isSquare_of_mem_not_sq hP.1 hγP hγ2
  obtain ⟨e, he1, he2, -⟩ := D.exists_ell_eq_zero_of_represents hγ hns (hindec γ hγ hns)
  have hR : ∀ v : 𝓞 K × 𝓞 K, D.R v ∈ P := fun v => by
    by_contra hv
    have h4 := D.mul_R_eq_of_ell_eq_zero he1 he2 v
    have hmem : γ * D.R v ∈ P := P.mul_mem_right _ hγP
    have hmem2 : γ * D.R v ∈ P ^ 2 := by
      rw [h4] at hmem ⊢
      exact sq_add_sq_mem_sq hP hmem
    exact mul_not_mem_sq hP.1 hγ2 hv hmem2
  refine ⟨hR, fun x hx hxs => ?_⟩
  obtain ⟨e', -, -, he'⟩ := D.exists_ell_eq_zero_of_represents hx hxs (hindec x hx hxs)
  rw [← he']
  exact hR e'

/-- **Proposition 4.3(a)** from the uniform representation bundle. -/
theorem reduced_values_mem_dyadic (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K) (hP : RamifiedAtTwo P)
    (W : WeakRepresentations D P) :
    (∀ v : 𝓞 K × 𝓞 K, D.R v ∈ P) ∧ ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P :=
  reduced_values_mem_dyadic_of_representations hsig hK hP W.indec

/-- **Proposition 4.3(b).** Only representations of nonsquare indecomposables are needed. -/
theorem units_outside_and_unique_dyadic_of_representations (hsig : UnitSignatureIndex.{u})
    (hKK : UnsquaringNonunits.{u}) (hK : PosUnitsSquare K) (hP : RamifiedAtTwo P)
    (hindec : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → D.gram.Represents x) :
    (∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x) ∧
      ∀ P' : Ideal (𝓞 K), Dyadic P' → P' = P := by
  have hfirst : ∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x :=
    isUnit_of_indecomp_not_mem hKK hK P hP.1.1
      (reduced_values_mem_dyadic_of_representations hsig hK hP hindec).2
  refine ⟨hfirst, fun P' hP' => ?_⟩
  by_contra hne
  have := dyadic_isMaximal hP'
  have := hP.1.1
  have h2P : (2 : 𝓞 K) ∈ P := Ideal.pow_le_self (by norm_num) hP.2
  set M : Set (𝓞 K) := {x | x ∈ P' ∧ x ∉ P} with hM
  have hnon : M.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle : P' ≤ P := fun x hx => by
      by_contra hxP
      have : x ∈ M := ⟨hx, hxP⟩
      rw [hemp] at this; exact this
    exact hne ((dyadic_isMaximal hP').eq_of_le hP.1.1.ne_top hle)
  have hM0 : ∀ m ∈ M, ¬ (2 : 𝓞 K) ∣ m := by
    rintro m hm ⟨y, h⟩
    exact hm.2 (by rw [h]; exact P.mul_mem_right _ h2P)
  have hM2 : ∀ m ∈ M, ∀ y : 𝓞 K, m + 2 * y ∈ M := fun m hm y => by
    refine ⟨P'.add_mem hm.1 (P'.mul_mem_right _ hP'.2), fun h => hm.2 ?_⟩
    have := P.sub_mem h (P.mul_mem_right y h2P)
    simpa using this
  have hMU : ∀ m ∈ M, ∀ η : (𝓞 K)ˣ, (η : 𝓞 K) * m ∈ M := fun m hm η => by
    refine ⟨P'.mul_mem_left _ hm.1, fun h => hm.2 ?_⟩
    have := P.mul_mem_left ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) h
    simpa [← mul_assoc] using this
  obtain ⟨-, hindec, γ, hγM, hγpos, hγmin⟩ :=
    indecomp_of_min_norm_in_stable_set hsig hK M hnon hM0 hM2 hMU
  have hind := hindec γ hγM hγpos hγmin
  have hunit := hfirst γ hind hγM.2
  exact hP'.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    obtain ⟨v, hv⟩ := hunit
    have : (1 : 𝓞 K) = (↑v⁻¹ : 𝓞 K) * γ := by rw [← hv]; simp
    rw [this]; exact P'.mul_mem_left _ hγM.1))

/-- **Proposition 4.3(b)** from the uniform representation bundle. -/
theorem units_outside_and_unique_dyadic (hsig : UnitSignatureIndex.{u}) (hKK : UnsquaringNonunits.{u})
    (hK : PosUnitsSquare K) (hP : RamifiedAtTwo P) (W : WeakRepresentations D P) :
    (∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x) ∧
      ∀ P' : Ideal (𝓞 K), Dyadic P' → P' = P :=
  units_outside_and_unique_dyadic_of_representations hsig hKK hK hP W.indec

end Prop43

/-! ### Proposition 4.4: the last paragraph -/

section Prop44End

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {D : BinaryDetData K} {P : Ideal (𝓞 K)}

/-- The congruence step: `a (3 - z²) = r² + s²` with `a ∈ P ∖ P²` forces `z² = 1`. -/
theorem sq_eq_one_of_key (hP : RamifiedAtTwo P)
    (h3 : ¬ IsSquare (3 : 𝓞 K)) {a r s z : 𝓞 K} (ha : Pos a) (haP : a ∈ P) (ha2 : a ∉ P ^ 2)
    (hkey : a * (3 - z ^ 2) = r ^ 2 + s ^ 2) : z ^ 2 = 1 := by
  have hPp : P.IsPrime := hP.1.1
  have h2P : (2 : 𝓞 K) ∈ P := Ideal.pow_le_self (by norm_num) hP.2
  have hrange : ∀ σ : K →+* ℝ, 0 ≤ σ ((z ^ 2 : 𝓞 K) : K) ∧ σ ((z ^ 2 : 𝓞 K) : K) ≤ 3 := by
    intro σ
    have h1 := congrArg (emb σ) hkey
    simp only [map_mul, map_sub, map_pow, map_add, map_ofNat] at h1
    have ha' : 0 < emb σ a := ha σ
    have hsq : 0 ≤ emb σ r ^ 2 + emb σ s ^ 2 := by positivity
    have h5 : 0 ≤ emb σ a * (3 - emb σ z ^ 2) := by rw [h1]; exact hsq
    have h4 : 0 ≤ 3 - emb σ z ^ 2 := nonneg_of_mul_nonneg_right h5 ha'
    have h6 : emb σ (z ^ 2) = emb σ z ^ 2 := map_pow _ _ _
    have h7 : 0 ≤ emb σ z ^ 2 := sq_nonneg _
    refine ⟨?_, ?_⟩
    · change 0 ≤ emb σ (z ^ 2)
      rw [h6]; exact h7
    · change emb σ (z ^ 2) ≤ 3
      rw [h6]; linarith
  have hmemP : a * (3 - z ^ 2) ∈ P ^ 2 := by
    rw [hkey]
    exact sq_add_sq_mem_sq hP (by rw [← hkey]; exact P.mul_mem_right _ haP)
  have h3z : (3 - z ^ 2) ∈ P := by
    by_contra hn
    exact mul_not_mem_sq hP.1 ha2 hn hmemP
  rcases cases_of_embedding_bounds (z ^ 2) hrange with h | h | h | h | h
  · exfalso
    rw [h] at h3z
    have h1 : (1 : 𝓞 K) = (3 - 0) - 2 := by norm_num
    exact one_not_mem hPp (by rw [h1]; exact P.sub_mem h3z h2P)
  · exact h
  · exfalso
    rw [h] at h3z
    have : (3 : 𝓞 K) - 2 = 1 := by norm_num
    rw [this] at h3z
    exact one_not_mem hPp h3z
  · exact absurd ⟨z, by rw [← h]; ring⟩ h3
  · exfalso
    refine one_not_mem hPp ?_
    have : (1 : 𝓞 K) = 3 * (3 - z ^ 2) - (3 - z ^ 2) ^ 2 := by linear_combination h
    rw [this]
    exact P.sub_mem (P.mul_mem_left _ h3z) (Ideal.pow_mem_of_mem P h3z 2 (by norm_num))

/-- The last paragraph of Proposition 4.4 needs only a representation of `3 * a` for
 the very same `a` as in `R = a t²`. It proves the conclusion for any value `α = R(e)`. -/
theorem doubleSumSq_of_values_of_represents (hP : RamifiedAtTwo P)
    (h3 : ¬ IsSquare (3 : 𝓞 K)) {a : 𝓞 K} (ha : Pos a)
    (haP : a ∈ P) (ha2 : a ∉ P ^ 2) (t : 𝓞 K × 𝓞 K → 𝓞 K)
    (ht : ∀ v, D.R v = a * t v ^ 2) (hrep : D.gram.Represents (3 * a))
    {α : 𝓞 K} {e : 𝓞 K × 𝓞 K} (he : D.R e = α) : DoubleSumSq α := by
  obtain ⟨r, w, hw⟩ := hrep
  have hw' : 3 * a = r ^ 2 + D.Q0 w := hw
  have hQ : D.Q0 w = D.ell w ^ 2 + a * t w ^ 2 := by
    have h1 := D.R_eq w
    rw [ht w] at h1
    linear_combination -h1
  have hkey : a * (3 - t w ^ 2) = r ^ 2 + D.ell w ^ 2 := by linear_combination hw' + hQ
  have hz1 := sq_eq_one_of_key hP h3 ha haP ha2 hkey
  have h2a : 2 * a = r ^ 2 + D.ell w ^ 2 := by
    rw [← hkey, hz1]; ring
  refine ⟨r * t e, D.ell w * t e, ?_⟩
  subst he
  rw [ht e]
  linear_combination (t e ^ 2) * h2a

/-- The last paragraph of Proposition 4.4, using the uniform bundle to represent `3 * a`. -/
theorem doubleSumSq_of_values (hP : RamifiedAtTwo P)
    (W : WeakRepresentations D P) (h3 : ¬ IsSquare (3 : 𝓞 K)) {a : 𝓞 K} (ha : Pos a)
    (haP : a ∈ P) (ha2 : a ∉ P ^ 2) (t : 𝓞 K × 𝓞 K → 𝓞 K)
    (ht : ∀ v, D.R v = a * t v ^ 2) {α : 𝓞 K} {e : 𝓞 K × 𝓞 K} (he : D.R e = α) :
    DoubleSumSq α :=
  doubleSumSq_of_values_of_represents hP h3 ha haP ha2 t ht (W.three_mul a ha haP ha2) he

end Prop44End

/-! ### Proposition 4.4: the values of `R(g)` for `3 = X² + Q₀(g)` -/

section Prop44Cases

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {D : BinaryDetData K} {P : Ideal (𝓞 K)}

omit [NumberField K] [IsTotallyReal K] in
theorem gram_Q_zero (D : BinaryDetData K) : D.gram.Q (0 : 𝓞 K × 𝓞 K) = 0 := by
  simp [BinaryGram.Q]

/-- `R(g) ∈ {0, 2}` for a representation `3 = X² + Q₀(g)` as soon as `R(g) ∈ P`. -/
theorem R_eq_zero_or_two_of_mem (hP : RamifiedAtTwo P)
    {X : 𝓞 K} {g : 𝓞 K × 𝓞 K} (hXg : (3 : 𝓞 K) = X ^ 2 + D.Q0 g) (hRP : D.R g ∈ P) :
    D.R g = 0 ∨ D.R g = 2 := by
  have hPp : P.IsPrime := hP.1.1
  have h2P : (2 : 𝓞 K) ∈ P := Ideal.pow_le_self (by norm_num) hP.2
  have hsplit : (3 : 𝓞 K) = X ^ 2 + D.ell g ^ 2 + D.R g := by
    have := D.R_eq g
    linear_combination hXg - this
  have hrange : ∀ σ : K →+* ℝ, 0 ≤ σ ((D.R g : 𝓞 K) : K) ∧ σ ((D.R g : 𝓞 K) : K) ≤ 3 := by
    intro σ
    refine ⟨D.R_totallyNonneg g σ, ?_⟩
    have h1 := congrArg (emb σ) hsplit
    simp only [map_add, map_pow, map_ofNat] at h1
    have : emb σ (D.R g) ≤ 3 := by
      nlinarith [sq_nonneg (emb σ X), sq_nonneg (emb σ (D.ell g))]
    exact this
  rcases cases_of_embedding_bounds (D.R g) hrange with h | h | h | h | h
  · exact Or.inl h
  · exfalso
    rw [h] at hRP
    exact one_not_mem hPp hRP
  · exact Or.inr h
  · exfalso
    rw [h] at hRP
    have h1 : (1 : 𝓞 K) = 3 - 2 := by norm_num
    exact one_not_mem hPp (by rw [h1]; exact P.sub_mem hRP h2P)
  · exfalso
    refine one_not_mem hPp ?_
    have : (1 : 𝓞 K) = 3 * D.R g - D.R g ^ 2 := by linear_combination h
    rw [this]
    exact P.sub_mem (P.mul_mem_left _ hRP) (Ideal.pow_mem_of_mem P hRP 2 (by norm_num))

/-- `R(g) ∈ {0, 2}` for a representation `3 = X² + Q₀(g)` (Lemma 3.1 and Proposition 4.3(a)). -/
theorem R_eq_zero_or_two (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P) (W : WeakRepresentations D P)
    {X : 𝓞 K} {g : 𝓞 K × 𝓞 K} (hXg : (3 : 𝓞 K) = X ^ 2 + D.Q0 g) :
    D.R g = 0 ∨ D.R g = 2 :=
  R_eq_zero_or_two_of_mem hP hXg ((reduced_values_mem_dyadic hsig hK hP W).1 g)

omit [NumberField K] [IsTotallyReal K] in
/-- The split summand `⟨1⟩` supplies the representation of `1` in Remark 4.5. -/
theorem represents_one (D : BinaryDetData K) : D.gram.Represents (1 : 𝓞 K) := by
  refine ⟨1, 0, ?_⟩
  rw [gram_Q_zero]; ring

omit [NumberField K] [IsTotallyReal K] in
/-- `BinaryDetData.det_eq` is precisely the representation of `Δ` in Remark 4.5. -/
theorem represents_delta (D : BinaryDetData K) : D.gram.Represents D.Delta :=
  ⟨D.c, D.f, D.det_eq⟩

end Prop44Cases

/-! ### Proposition 4.4, case `R(g) = 0`, `ℓ(g)` a unit -/

section RankOneUnit

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {D : BinaryDetData K} {P : Ideal (𝓞 K)}

/-- Cramer's rule for the Gram form: `[x,y] B(v,y) = [v,y] B(x,y) + [x,v] B(y,y)`. -/
theorem cramer_B {A : Type*} [CommRing A] (G : BinaryGram A) (v x y : A × A) :
    G.B v y * bracket x y = bracket v y * G.B x y + bracket x v * G.B y y := by
  simp only [BinaryGram.B, bracket]; ring

/-- Change from the basis `g,f` to the original coordinates; `s` is the inverse of
`[g,f]`. The inverse change has second coordinate `[g,v]s`. -/
def bracketBasisChange {A : Type*} [CommRing A] (g f : A × A) (s : A)
    (hs : bracket g f * s = 1) : (A × A) ≃ₗ[A] (A × A) where
  toFun v := v.1 • g + v.2 • f
  invFun v := (bracket v f * s, bracket g v * s)
  left_inv v := by
    apply Prod.ext
    · change ((v.1 * g.1 + v.2 * f.1) * f.2 - (v.1 * g.2 + v.2 * f.2) * f.1) * s = v.1
      unfold bracket at hs
      linear_combination v.1 * hs
    · change (g.1 * (v.1 * g.2 + v.2 * f.2) - g.2 * (v.1 * g.1 + v.2 * f.1)) * s = v.2
      unfold bracket at hs
      linear_combination v.2 * hs
  right_inv v := by
    apply Prod.ext
    · change bracket v f * s * g.1 + bracket g v * s * f.1 = v.1
      unfold bracket at hs ⊢
      linear_combination v.1 * hs
    · change bracket v f * s * g.2 + bracket g v * s * f.2 = v.2
      unfold bracket at hs ⊢
      linear_combination v.2 * hs
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a x := by simp [smul_add, smul_smul]

/-- The coordinate vectors in this basis change are the two specified lattice vectors. -/
theorem bracketBasisChange_columns {A : Type*} [CommRing A] (g f : A × A) (s : A)
    (hs : bracket g f * s = 1) :
    bracketBasisChange g f s hs (1, 0) = g ∧ bracketBasisChange g f s hs (0, 1) = f := by
  change (1 : A) • g + (0 : A) • f = g ∧ (0 : A) • g + (1 : A) • f = f
  simp

/-- If `c = 0`, `R(g) = 0` and `ℓ(g)` is a unit, then `g, f` is a basis of `M`, and
`R(v) = Δ t(v)²` with `t(v) = [g, v] ℓ(g)⁻¹ ∈ 𝓞` (with `a = Δ`, as in the manuscript). -/
theorem rank_one_unit_values (hc : D.c = 0) {g : 𝓞 K × 𝓞 K} (hg : D.R g = 0)
    (hu : IsUnit (D.ell g)) :
    ∃ t : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K, ∀ v, D.R v = D.Delta * t v ^ 2 := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have hΔ : D.Delta ≠ 0 := D.Delta_pos.ne_zero
  have hΔR : ∀ v, D.Delta * D.R v = D.B v D.f ^ 2 := fun v => by
    rw [D.Delta_mul_R v, hc]; ring
  have hBgf : D.B g D.f = 0 := by
    have := hΔR g
    rw [hg, mul_zero] at this
    exact (pow_eq_zero_iff two_ne_zero).1 this.symm
  have hBff : D.B D.f D.f = D.Delta := by
    change D.gram.B D.f D.f = D.gram.det
    rw [← BinaryGram.Q_eq_B_self D.gram D.f, D.det_eq, hc]; ring
  let e := bracketBasisChange g D.f u' hu'
  refine ⟨(LinearMap.snd (𝓞 K) (𝓞 K) (𝓞 K)).comp e.symm.toLinearMap, fun v => ?_⟩
  have hcr : D.B v D.f * D.ell g = bracket v D.f * D.B g D.f + bracket g v * D.B D.f D.f :=
    cramer_B D.gram v g D.f
  rw [hBgf, hBff] at hcr
  have hBv : D.B v D.f = bracket g v * u' * D.Delta := by
    linear_combination (-(D.B v D.f)) * hu' + u' * hcr
  change D.R v = D.Delta * (bracket g v * u') ^ 2
  apply mul_left_cancel₀ hΔ
  rw [hΔR v, hBv]; ring

/-- `a ∈ P ∖ P²` whenever `R = a t²` and a nonsquare indecomposable of valuation one exists
(`v_P(a) = 1 - 2 v_P(t(e'))`, as in the manuscript). -/
theorem mem_not_mem_sq_of_R_eq_of_representations (hsig : UnitSignatureIndex.{u})
    (hK : PosUnitsSquare K) (hP : RamifiedAtTwo P)
    (hindec : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → D.gram.Represents x) {a : 𝓞 K}
    {t : 𝓞 K × 𝓞 K → 𝓞 K} (ht : ∀ v, D.R v = a * t v ^ 2) : a ∈ P ∧ a ∉ P ^ 2 := by
  have hPp : P.IsPrime := hP.1.1
  obtain ⟨γ, hγ, hγP, hγ2, -⟩ := exists_indecomp_min_norm_of_order_one hsig hK P hP
  have hns := not_isSquare_of_mem_not_sq hP.1 hγP hγ2
  obtain ⟨e, -, -, he⟩ := D.exists_ell_eq_zero_of_represents hγ hns (hindec γ hγ hns)
  have hγa : γ = a * t e ^ 2 := by rw [← he, ht e]
  constructor
  · by_contra haP
    have hmem : a * t e ^ 2 ∈ P := by rw [← hγa]; exact hγP
    have h1 : t e ^ 2 ∈ P := by
      rcases hPp.mem_or_mem hmem with h | h
      · exact absurd h haP
      · exact h
    have h2 : t e ∈ P := hPp.mem_of_pow_mem 2 h1
    have h3 : t e ^ 2 ∈ P ^ 2 := Ideal.pow_mem_pow h2 2
    exact hγ2 (by rw [hγa]; exact (P ^ 2).mul_mem_left a h3)
  · intro ha2
    exact hγ2 (by rw [hγa]; exact (P ^ 2).mul_mem_right _ ha2)

/-- The coefficient of a rank-one factorization has order one, using the uniform bundle. -/
theorem mem_not_mem_sq_of_R_eq (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P) (W : WeakRepresentations D P) {a : 𝓞 K}
    {t : 𝓞 K × 𝓞 K → 𝓞 K} (ht : ∀ v, D.R v = a * t v ^ 2) : a ∈ P ∧ a ∉ P ^ 2 :=
  mem_not_mem_sq_of_R_eq_of_representations hsig hK hP W.indec ht

end RankOneUnit

/-! ### Proposition 4.4, case `R(g) = 0`, `ℓ(g)` a nonunit: the bilinear form and `RankOne` -/

section RankOneNonunit

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {D : BinaryDetData K} {P : Ideal (𝓞 K)}

/-- The bilinear form `B` of `M = 𝓞 K × 𝓞 K` as a bilinear map. -/
@[expose] def bilinB (D : BinaryDetData K) :
    (𝓞 K × 𝓞 K) →ₗ[𝓞 K] (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K :=
  LinearMap.mk₂ (𝓞 K) D.B
    (fun m₁ m₂ n => by
      simp only [BinaryDetData.B, BinaryGram.B, Prod.fst_add, Prod.snd_add]; ring)
    (fun c m n => by
      simp only [BinaryDetData.B, BinaryGram.B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun m n₁ n₂ => by
      simp only [BinaryDetData.B, BinaryGram.B, Prod.fst_add, Prod.snd_add]; ring)
    (fun c m n => by
      simp only [BinaryDetData.B, BinaryGram.B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

omit [NumberField K] [IsTotallyReal K] in
theorem bilinB_apply (D : BinaryDetData K) (v w : 𝓞 K × 𝓞 K) : bilinB D v w = D.B v w := rfl

/-- The nonunit branch of the case `R(g) = 0` of Proposition 4.4, obtained from
`RankOne.rankOne_nonunit` (`RankOneValues.lean`): there are `a ∈ 𝓞⁺ ∩ (P ∖ P²)` and an
`𝓞`-linear `t : M → 𝓞` with `R = a t²`. -/
theorem rank_one_nonunit_values_of_representations (hsig : UnitSignatureIndex.{u})
    (hKK : UnsquaringNonunits.{u}) (hN : NormSuperadditivity.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P)
    (hindec : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → D.gram.Represents x)
    (h3 : ¬ IsSquare (3 : 𝓞 K))
    {g : 𝓞 K × 𝓞 K} {X : 𝓞 K} (hc : D.c = 0) (hR0 : D.R g = 0)
    (hX3 : (3 : 𝓞 K) = X ^ 2 + D.ell g ^ 2) (hnu : ¬ IsUnit (D.ell g)) :
    ∃ (a : 𝓞 K) (t : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K), Pos a ∧ a ∈ P ∧ a ∉ P ^ 2 ∧
      ∀ v, D.R v = a * t v ^ 2 := by
  have hΔ : D.Delta ≠ 0 := D.Delta_pos.ne_zero
  have hΔR : ∀ v, D.Delta * D.R v = bilinB D v D.f ^ 2 := fun v => by
    change D.Delta * D.R v = D.B v D.f ^ 2
    rw [D.Delta_mul_R v, hc]; ring
  obtain ⟨γ, hγ, hγP, hγ2, -⟩ := exists_indecomp_min_norm_of_order_one hsig hK P hP
  have hns := not_isSquare_of_mem_not_sq hP.1 hγP hγ2
  obtain ⟨e', he1, he2, he3⟩ := D.exists_ell_eq_zero_of_represents hγ hns (hindec γ hγ hns)
  have hprelim2 : ∃ e' : 𝓞 K × 𝓞 K, D.R e' = γ ∧
      ∀ v, γ * D.R v = (bilinB D e' v) ^ 2 := by
    refine ⟨e', he3, fun v => ?_⟩
    have h4 := D.mul_R_eq_of_ell_eq_zero he1 he2 v
    have hω : D.omega e' v = 0 := by
      change D.c * bracket e' v = 0
      rw [hc, zero_mul]
    rw [hω] at h4
    change γ * D.R v = D.B e' v ^ 2
    rw [h4]; ring
  have hvalue : ∀ β : 𝓞 K, Indecomp β → ¬ IsSquare β → ∃ v : 𝓞 K × 𝓞 K, D.R v = β :=
    fun β hβ hbs => by
      obtain ⟨e, -, -, he⟩ := D.exists_ell_eq_zero_of_represents hβ hbs (hindec β hβ hbs)
      exact ⟨e, he⟩
  have hg3 : (3 : 𝓞 K) = X ^ 2 + D.ell g ^ 2 + D.R g := by rw [hR0, add_zero]; exact hX3
  obtain ⟨-, -, a, ha, haP, ha2, t, ht⟩ := RankOne.rankOne_nonunit hK
    (fun hK' x hx => exists_unit_mul_pos hsig hK' hx)
    (fun x hx hlt => hx.indecomp_of_natAbs_norm_lt hN hlt)
    cases_of_embedding_bounds
    (fun Y A B w hY hA hAB hw hind => indecomp_of_sq_div hY hA hAB hw hind)
    h3 D.R (bilinB D) D.f hΔ hΔR hvalue hR0 hg3 hnu hP
    (units_outside_and_unique_dyadic_of_representations hsig hKK hK hP hindec).2
    (reduced_values_mem_dyadic_of_representations hsig hK hP hindec).1 hγ hγP hγ2 hprelim2
  exact ⟨a, t, ha, haP, ha2, ht⟩

/-- The nonunit rank-one branch, using the uniform representation bundle. -/
theorem rank_one_nonunit_values (hsig : UnitSignatureIndex.{u}) (hKK : UnsquaringNonunits.{u})
    (hN : NormSuperadditivity.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P) (W : WeakRepresentations D P) (h3 : ¬ IsSquare (3 : 𝓞 K))
    {g : 𝓞 K × 𝓞 K} {X : 𝓞 K} (hc : D.c = 0) (hR0 : D.R g = 0)
    (hX3 : (3 : 𝓞 K) = X ^ 2 + D.ell g ^ 2) (hnu : ¬ IsUnit (D.ell g)) :
    ∃ (a : 𝓞 K) (t : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K), Pos a ∧ a ∈ P ∧ a ∉ P ^ 2 ∧
      ∀ v, D.R v = a * t v ^ 2 :=
  rank_one_nonunit_values_of_representations hsig hKK hN hK hP W.indec h3 hc hR0 hX3 hnu

end RankOneNonunit

/-! ### The proof of Proposition 4.4 -/

section Prop44

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {D : BinaryDetData K} {P : Ideal (𝓞 K)}

/-- For a fixed representation `3 = X² + Q₀(g)`, either `R(g) = 2`, or `R(g) = 0` and
the rank-one factorization has coefficient `λ ∈ 𝓞⁺ ∩ (P ∖ P²)`. This is the case split
and Claim of Proposition 4.4, before any representation of `3 * λ` is used. -/
theorem R_eq_two_or_rank_one_of_representation_three (hsig : UnitSignatureIndex.{u})
    (hKK : UnsquaringNonunits.{u}) (hN : NormSuperadditivity.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P)
    (hindec : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → D.gram.Represents x)
    (h3 : ¬ IsSquare (3 : 𝓞 K)) {X : 𝓞 K} {g : 𝓞 K × 𝓞 K}
    (hXg : (3 : 𝓞 K) = X ^ 2 + D.Q0 g) :
    D.R g = 2 ∨ (D.R g = 0 ∧
      ∃ (a : 𝓞 K) (t : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K), Pos a ∧ a ∈ P ∧ a ∉ P ^ 2 ∧
        ∀ v, D.R v = a * t v ^ 2) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply h3
    refine ⟨X, ?_⟩
    have h0 : D.Q0 (0 : 𝓞 K × 𝓞 K) = 0 := gram_Q_zero D
    rw [h0] at hXg
    rw [hXg]; ring
  have hRP := (reduced_values_mem_dyadic_of_representations hsig hK hP hindec).1 g
  rcases R_eq_zero_or_two_of_mem hP hXg hRP with hR0 | hR2
  · refine Or.inr ⟨hR0, ?_⟩
    have hc : D.c = 0 := by
      by_contra hc
      exact (D.R_pos hc hg0).ne_zero hR0
    have hX3 : (3 : 𝓞 K) = X ^ 2 + D.ell g ^ 2 := by
      have := D.R_eq g
      rw [hR0] at this
      linear_combination hXg - this
    by_cases hu : IsUnit (D.ell g)
    · obtain ⟨t, ht⟩ := rank_one_unit_values hc hR0 hu
      obtain ⟨haP, ha2⟩ := mem_not_mem_sq_of_R_eq_of_representations hsig hK hP hindec ht
      exact ⟨D.Delta, t, D.Delta_pos, haP, ha2, ht⟩
    · exact rank_one_nonunit_values_of_representations hsig hKK hN hK hP hindec h3 hc hR0 hX3 hu
  · exact Or.inl hR2

omit [IsTotallyReal K] in
/-- The `R(g) = 2` branch of Proposition 4.4: equation (4.4) finishes with no
additional representation beyond that of the nonsquare indecomposable `α`. -/
theorem doubleSumSq_of_R_eq_two {g : 𝓞 K × 𝓞 K} (hR2 : D.R g = 2)
    {α : 𝓞 K} (hα : Indecomp α) (hns : ¬ IsSquare α) (hrep : D.gram.Represents α) :
    DoubleSumSq α := by
  obtain ⟨e, he1, he2, -⟩ := D.exists_ell_eq_zero_of_represents hα hns hrep
  refine ⟨D.B e g, D.omega e g, ?_⟩
  have h4 := D.mul_R_eq_of_ell_eq_zero he1 he2 g
  rw [hR2] at h4
  linear_combination h4

/-- Proposition 4.4 for a nonsquare indecomposable `α`, assuming `3` is not a square. -/
theorem doubleSumSq_of_nonsquare (hsig : UnitSignatureIndex.{u}) (hKK : UnsquaringNonunits.{u})
    (hN : NormSuperadditivity.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P) (W : WeakRepresentations D P) (h3 : ¬ IsSquare (3 : 𝓞 K))
    {α : 𝓞 K} (hα : Indecomp α) (hns : ¬ IsSquare α) : DoubleSumSq α := by
  obtain ⟨X, g, hXg⟩ := W.three
  rcases R_eq_two_or_rank_one_of_representation_three hsig hKK hN hK hP W.indec h3 hXg with
    hR2 | ⟨-, a, t, ha, haP, ha2, ht⟩
  · exact doubleSumSq_of_R_eq_two hR2 hα hns (W.indec α hα hns)
  · obtain ⟨e, -, -, he⟩ := exists_ell_eq_zero_of_weak W hα hns
    exact doubleSumSq_of_values hP W h3 ha haP ha2 t ht he

/-- **Proposition 4.4** (weak form, Remark 4.5): for a dyadic `P` with `e_P ≥ 2`, if `3` is not a
square then `2α` is a sum of two squares of integers for every indecomposable `α`. -/
theorem doubleSumSq_of_weak_representations (hsig : UnitSignatureIndex.{u}) (hKK : UnsquaringNonunits.{u})
    (hN : NormSuperadditivity.{u}) (hK : PosUnitsSquare K)
    (hP : RamifiedAtTwo P) (W : WeakRepresentations D P) (h3 : ¬ IsSquare (3 : 𝓞 K)) :
    ∀ α : 𝓞 K, Indecomp α → DoubleSumSq α := by
  intro α hα
  by_cases hsq : IsSquare α
  · obtain ⟨x, hx⟩ := hsq
    exact ⟨x, x, by rw [hx]; ring⟩
  · exact doubleSumSq_of_nonsquare hsig hKK hN hK hP W h3 hα hsq

end Prop44

/-! ### `3` is not a square -/

section ThreeNonsquare

theorem rat_mul_self_ne {n : ℕ} (hn : ¬ IsSquare n) (q : ℚ) : q * q ≠ (n : ℚ) := by
  intro h
  exact hn (Rat.isSquare_natCast_iff.mp ⟨q, h.symm⟩)

theorem not_isSquare_nat_two : ¬ IsSquare (2 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem not_isSquare_nat_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem not_isSquare_nat_six : ¬ IsSquare (6 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem rat_ne_two (q : ℚ) : q * q ≠ 2 := by
  simpa using rat_mul_self_ne not_isSquare_nat_two q

theorem rat_ne_three (q : ℚ) : q * q ≠ 3 := by
  simpa using rat_mul_self_ne not_isSquare_nat_three q

theorem rat_ne_six (q : ℚ) : q * q ≠ 6 := by
  simpa using rat_mul_self_ne not_isSquare_nat_six q

/-- No `p + q s` (`p, q ∈ ℚ`, `s² = 3`) squares to `2 + s`. -/
theorem no_rational_coords {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ^ 2 = 3)
    (p q : ℚ) (h : ((p : K) + (q : K) * s) ^ 2 = 2 + s) : False := by
  have hlin : ((p ^ 2 + 3 * q ^ 2 - 2 : ℚ) : K) + ((2 * p * q - 1 : ℚ) : K) * s = 0 := by
    push_cast
    linear_combination h - (q : K) ^ 2 * hs
  by_cases hB : (2 * p * q - 1 : ℚ) = 0
  · have hA : (p ^ 2 + 3 * q ^ 2 - 2 : ℚ) = 0 := by
      rw [hB] at hlin
      simp only [Rat.cast_zero, zero_mul, add_zero] at hlin
      exact_mod_cast hlin
    have h1 : (p ^ 2 - 3 * q ^ 2 - 1) * (p ^ 2 - 3 * q ^ 2 + 1) = 0 := by
      linear_combination (p ^ 2 + 3 * q ^ 2 + 2) * hA - 3 * (2 * p * q + 1) * hB
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact rat_ne_six (2 * p) (by linear_combination 2 * hA + 2 * h2)
    · exact rat_ne_two (2 * p) (by linear_combination 2 * hA + 2 * h2)
  · obtain ⟨A, hAdef⟩ : ∃ A : ℚ, A = p ^ 2 + 3 * q ^ 2 - 2 := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : ℚ, B = 2 * p * q - 1 := ⟨_, rfl⟩
    rw [← hAdef, ← hBdef] at hlin
    rw [← hBdef] at hB
    have hsq : (A : K) ^ 2 = 3 * (B : K) ^ 2 := by
      linear_combination ((A : K) - (B : K) * s) * hlin + (B : K) ^ 2 * hs
    have hQ : A ^ 2 = 3 * B ^ 2 := by exact_mod_cast hsq
    exact rat_ne_three (A / B) (by field_simp; linear_combination hQ)

open Polynomial in
/-- Elements of `ℚ⟮s⟯` with `s² = 3` have the form `p + q s`. -/
theorem exists_coords {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ^ 2 = 3) {y : K}
    (hy : y ∈ IntermediateField.adjoin ℚ ({s} : Set K)) :
    ∃ p q : ℚ, y = (p : K) + (q : K) * s := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℚ[X], m = X ^ 2 - C (3 : ℚ) := ⟨_, rfl⟩
  have hm : m.Monic := by rw [hmdef]; exact monic_X_pow_sub_C (3 : ℚ) two_ne_zero
  have hdeg : m.natDegree = 2 := by rw [hmdef]; exact natDegree_X_pow_sub_C
  have hroot : aeval s m = 0 := by rw [hmdef]; simp [hs]
  have halg : IsAlgebraic ℚ s := ⟨m, hm.ne_zero, hroot⟩
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hy
  have hne1 : m ≠ 1 := by
    intro h1
    rw [h1, natDegree_one] at hdeg
    omega
  have hlt := natDegree_modByMonic_lt f hm hne1
  rw [hdeg] at hlt
  have hdec := eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp hlt)
  have hmod : aeval s (f %ₘ m) = aeval s f := aeval_modByMonic_eq_self_of_root hroot
  refine ⟨(f %ₘ m).coeff 0, (f %ₘ m).coeff 1, ?_⟩
  rw [← hf, ← hmod]
  conv_lhs => rw [hdec]
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
  ring

/-- The field `ℚ(s)` inside `K`. -/
abbrev SqrtF {K : Type*} [Field K] [CharZero K] (s : K) : Type _ :=
  ↥(IntermediateField.adjoin ℚ ({s} : Set K))

/-- `PosUnitsSquare ℚ(√3)` is false: `2 + √3` is a totally positive unit that is not a square. -/
theorem not_posUnitsSquare_sqrt_three {K : Type*} [Field K] [CharZero K] {s : K}
    (hs : s ^ 2 = 3) :
    ¬ PosUnitsSquare (SqrtF s) := by
  intro hF
  have hsE : s ∈ IntermediateField.adjoin ℚ ({s} : Set K) :=
    IntermediateField.mem_adjoin_simple_self ℚ s
  obtain ⟨t0, ht0K⟩ : ∃ t0 : SqrtF s, (t0 : K) = s :=
    ⟨⟨s, hsE⟩, rfl⟩
  have ht0 : t0 ^ 2 = 3 := by
    apply (algebraMap (SqrtF s) K).injective
    rw [map_pow, map_ofNat]
    have : algebraMap (SqrtF s) K t0 = s := ht0K
    rw [this]; exact hs
  have h3int : IsIntegral ℤ (3 : SqrtF s) := by
    simpa using (isIntegral_algebraMap (R := ℤ)
      (A := SqrtF s) (x := (3 : ℤ)))
  have ht0int : IsIntegral ℤ t0 := IsIntegral.of_pow (n := 2) (by norm_num) (by rw [ht0]; exact h3int)
  obtain ⟨τ, hτE⟩ : ∃ τ : 𝓞 (SqrtF s),
      (τ : SqrtF s) = t0 := ⟨⟨t0, ht0int⟩, rfl⟩
  have hτ : τ ^ 2 = 3 := by
    have h1 : ((τ ^ 2 : 𝓞 (SqrtF s)) :
        SqrtF s) =
        ((3 : 𝓞 (SqrtF s)) :
        SqrtF s) := by
      have e1 : algebraMap (𝓞 (SqrtF s)) (SqrtF s) (τ ^ 2) =
          algebraMap (𝓞 (SqrtF s)) (SqrtF s) 3 := by
        rw [map_pow, map_ofNat]
        have : algebraMap (𝓞 (SqrtF s)) (SqrtF s) τ = t0 := hτE
        rw [this]; exact ht0
      exact e1
    exact RingOfIntegers.coe_injective h1
  obtain ⟨u, hu⟩ : ∃ u : (𝓞 (SqrtF s))ˣ, (u : 𝓞 _) = 2 + τ :=
    ⟨⟨2 + τ, 2 - τ, by linear_combination (-1) * hτ, by linear_combination (-1) * hτ⟩, rfl⟩
  have hpos : Pos (u : 𝓞 (SqrtF s)) := by
    intro σ
    have h1 : emb σ τ ^ 2 = 3 := by
      have := congrArg (emb σ) hτ
      rw [map_pow, map_ofNat] at this
      exact this
    have h2 : emb σ (2 + τ) = 2 + emb σ τ := by rw [map_add, map_ofNat]
    rw [hu]
    change 0 < emb σ (2 + τ)
    rw [h2]
    nlinarith
  obtain ⟨r, hr⟩ := hF u hpos
  have hy : (2 + τ) = (r : 𝓞 (SqrtF s)) * r := by
    have h := congrArg Units.val hr
    rw [Units.val_mul, hu] at h
    exact h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 (SqrtF s) →+* K,
      ∀ z, ψ z = (((z : SqrtF s)) : K) :=
    ⟨(algebraMap (SqrtF s) K).comp (algebraMap (𝓞 (SqrtF s)) (SqrtF s)),
      fun z => rfl⟩
  have hψτ : ψ τ = s := by rw [hψ, hτE]; exact ht0K
  have h1 := congrArg ψ hy
  rw [map_add, map_mul, map_ofNat, hψτ] at h1
  obtain ⟨p, q, hpq⟩ := exists_coords hs
    (((r : 𝓞 (SqrtF s)) :
      SqrtF s).2)
  have hψr : ψ (r : 𝓞 (SqrtF s)) = (p : K) + (q : K) * s := by
    rw [hψ]; exact hpq
  rw [hψr] at h1
  exact no_rational_coords hs p q (by rw [sq]; exact h1.symm)

/-- Signature-free consequences: `ENat.card (U⁺/U²) ≤ 1` when `U⁺ = U²`. -/
theorem card_le_one_of_posUnitsSquare {E : Type*} [Field E] (h : PosUnitsSquare E) :
    ENat.card (↥(posUnits E) ⧸ (unitSquares E).subgroupOf (posUnits E)) ≤ 1 := by
  have : Subsingleton (↥(posUnits E) ⧸ (unitSquares E).subgroupOf (posUnits E)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact posUnitsSquare_iff.mp h (a⁻¹ * b).2
  exact ENat.card_le_one

theorem posUnitsSquare_of_card_le_one {E : Type*} [Field E]
    (h : ENat.card (↥(posUnits E) ⧸ (unitSquares E).subgroupOf (posUnits E)) ≤ 1) :
    PosUnitsSquare E := by
  have := (ENat.card_le_one_iff_subsingleton _).1 h
  rw [posUnitsSquare_iff]
  intro u hu
  have := Subsingleton.elim
    (QuotientGroup.mk (⟨u, hu⟩ : ↥(posUnits E)) :
      ↥(posUnits E) ⧸ (unitSquares E).subgroupOf (posUnits E)) (QuotientGroup.mk 1)
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at this
  simpa using this

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- In the proof of Proposition 4.4: if `U⁺ = U²`, then `3` is not a square in `K`.
Otherwise, `F = ℚ(√3)` is a subfield, and `2 + √3` is a nonsquare totally positive unit of `F`,
contradicting monotonicity of the number of positive unit classes. The manuscript cites
[EMP, Theorem 2.1, p. 34], which states the inequality for the 2-ranks of the finite
positive-unit square-class groups. The general cardinality comparison used here is
`PositiveUnitClassesMonotone` [KK, Lemma 2.2]. -/
theorem three_not_isSquare (hmon : PositiveUnitClassesMonotone.{u}) (hK : PosUnitsSquare K) :
    ¬ IsSquare (3 : 𝓞 K) := by
  rintro ⟨x, hx⟩
  have hs : (x : K) ^ 2 = 3 := by
    have h1 : algebraMap (𝓞 K) K 3 = algebraMap (𝓞 K) K (x * x) := congrArg _ hx
    rw [map_mul, map_ofNat] at h1
    rw [sq]; exact h1.symm
  have : Module.Finite (IntermediateField.adjoin ℚ ({(x : K)} : Set K)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ ({(x : K)} : Set K)) K :=
    Algebra.IsAlgebraic.of_finite _ K
  have h := hmon (↥(IntermediateField.adjoin ℚ ({(x : K)} : Set K))) K
  have h1 := h.trans (card_le_one_of_posUnitsSquare hK)
  exact not_posUnitsSquare_sqrt_three hs (posUnitsSquare_of_card_le_one h1)

end ThreeNonsquare

/-! ### Final statements under hypothesis (L) -/

section Final

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- **Proposition 4.3(a)** under (L). -/
theorem _root_.Formalization.SplitLattice.reduced_values_mem_dyadic (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    (L : SplitLattice K) {P : Ideal (𝓞 K)} (hP : RamifiedAtTwo P) :
    (∀ v : 𝓞 K × 𝓞 K, L.R v ∈ P) ∧ ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P :=
  DyadicValues.reduced_values_mem_dyadic hsig hK hP (L.toWeak P)

/-- **Proposition 4.3(b)** under (L). -/
theorem _root_.Formalization.SplitLattice.units_outside_and_unique_dyadic (hsig : UnitSignatureIndex.{u}) (hKK : UnsquaringNonunits.{u})
    (hK : PosUnitsSquare K) (L : SplitLattice K) {P : Ideal (𝓞 K)} (hP : RamifiedAtTwo P) :
    (∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x) ∧ ∀ P' : Ideal (𝓞 K), Dyadic P' → P' = P :=
  DyadicValues.units_outside_and_unique_dyadic hsig hKK hK hP (L.toWeak P)

/-- All values of the reduced form and all nonsquare indecomposables lie in the ramified
prime. Outside it every indecomposable is a unit, and no other dyadic prime exists
[KKOY, Proposition 4.3]. -/
theorem _root_.Formalization.SplitLattice.dyadic_divisibility (hsig : UnitSignatureIndex.{u})
    (hdesc : UnsquaringNonunits.{u}) (hK : PosUnitsSquare K) (L : SplitLattice K)
    {P : Ideal (𝓞 K)} (hP : RamifiedAtTwo P) :
    (∀ v : 𝓞 K × 𝓞 K, L.R v ∈ P) ∧ (∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P) ∧
    (∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x) ∧ ∀ J : Ideal (𝓞 K), Dyadic J → J = P := by
  obtain ⟨hR,hI⟩ := L.reduced_values_mem_dyadic hsig hK hP
  exact ⟨hR, hI, L.units_outside_and_unique_dyadic hsig hdesc hK hP⟩

/-- **Proposition 4.4.**  Assume (L), `U⁺ = U²` and that `2` is ramified in `K`.  Then `2α` is a
sum of two squares of elements of `𝓞 K` for every indecomposable `α`. -/
theorem _root_.Formalization.SplitLattice.doubleSumSq_of_ramification (hsig : UnitSignatureIndex.{u}) (hKK : UnsquaringNonunits.{u})
    (hN : NormSuperadditivity.{u}) (hmon : PositiveUnitClassesMonotone.{u})
    (hK : PosUnitsSquare K) (L : SplitLattice K) (hram : ∃ P : Ideal (𝓞 K), RamifiedAtTwo P) :
    ∀ α : 𝓞 K, Indecomp α → DoubleSumSq α := by
  obtain ⟨P, hP⟩ := hram
  exact doubleSumSq_of_weak_representations hsig hKK hN hK hP (L.toWeak P) (three_not_isSquare hmon hK)

end Final

end DyadicValues
end Formalization
