/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TraceNorm

/-!
# Unit signatures, indecomposables under units, square descent and norm minimization

Positive associates in specified residue classes are chosen using the index of the unit
signature group. Minimizing their norm produces the indecomposables of [KKOY, Lemma 3.7].
-/

public section

open NumberField

namespace Formalization


section SignatureIndex

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- If all totally positive units are squares, units have all possible signatures. -/
theorem unitSignature_surjective (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K) :
    Function.Surjective (unitSignature K) := by
  have h1 : (unitSquares K).relIndex (posUnits K) = 1 :=
    Subgroup.relIndex_eq_one.mpr (posUnitsSquare_iff.mp hK)
  have h2 := hsig K
  rw [h1, Subgroup.index_eq_one] at h2
  intro s
  have : s ∈ (unitSignature K).range := by rw [h2]; trivial
  exact this

omit [NumberField K] [IsTotallyReal K] in
theorem embedding_ne_zero_of_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (σ : K →+* ℝ) :
    σ (x : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast hx

/-- If `U⁺ = U²`, every nonzero integer is made totally positive by a unit
(§2, after Lemma 2.1). -/
theorem exists_unit_mul_pos (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    {x : 𝓞 K} (hx : x ≠ 0) : ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * x) := by
  obtain ⟨η, hη⟩ := unitSignature_surjective hsig hK (fun σ => signOf (σ (x : K)))
  refine ⟨η, fun σ => ?_⟩
  have h := congrFun hη σ
  have h' : signOf (σ ((η : 𝓞 K) : K)) = signOf (σ (x : K)) := h
  have := pos_mul_of_signOf_eq (embedding_unit_ne_zero η σ) (embedding_ne_zero_of_ne_zero hx σ) h'
  simpa using this

/-- The unit signature index and its consequence when positive units are squares
[KKOY, §2 following Lemma 2.1]. -/
theorem index_and_range_of_unitSignature (hsig : UnitSignatureIndex.{u}) :
    (unitSignature K).ker = posUnits K ∧
    (unitSignature K).range.index = (unitSquares K).relIndex (posUnits K) ∧
    (PosUnitsSquare K → Function.Surjective (unitSignature K)) :=
  ⟨ker_unitSignature, hsig K, unitSignature_surjective hsig⟩

end SignatureIndex

section Descent

variable {K : Type*} [Field K]

/-- Lemma 3.2: if `Y²/A` is indecomposable for a totally positive divisor `A` of `2`, then
`Y` is indecomposable. Here `Y²/A` is the integer `w` with `A * w = Y ^ 2` and `2/A` is the
integer `B` with `A * B = 2`. -/
theorem indecomp_of_sq_div {Y A B w : 𝓞 K} (hY : Pos Y) (hA : Pos A) (hAB : A * B = 2)
    (hw : A * w = Y ^ 2) (hind : Indecomp w) : Indecomp Y := by
  refine ⟨hY, fun β γ hβ hγ hYβγ => ?_⟩
  have hBpos : Pos B := by
    intro σ
    have h := congrArg (fun z : 𝓞 K => σ (z : K)) hAB
    push_cast at h
    simp only [map_mul] at h
    have h2 : σ ((2 : 𝓞 K) : K) = 2 := by
      have : ((2 : 𝓞 K) : K) = 2 := by norm_cast
      rw [this, map_ofNat]
    rw [h2] at h
    have hAσ := hA σ
    by_contra hneg
    have : σ (A : K) * σ (B : K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAσ.le (not_lt.mp hneg)
    linarith
  -- the integer `w' = (β² + γ²)/A`
  set w' : 𝓞 K := w - B * (β * γ) with hw'
  have hAw' : A * w' = β ^ 2 + γ ^ 2 := by
    have : A * w' = A * w - (A * B) * (β * γ) := by rw [hw']; ring
    rw [this, hAB, hw, hYβγ]; ring
  have hw'pos : Pos w' := by
    intro σ
    have h := congrArg (fun z : 𝓞 K => σ (z : K)) hAw'
    push_cast at h
    simp only [map_mul, map_add, map_pow] at h
    have hsum : 0 < σ (β : K) ^ 2 + σ (γ : K) ^ 2 := by
      have := hβ σ
      positivity
    by_contra hneg
    have : σ (A : K) * σ (w' : K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hA σ).le (not_lt.mp hneg)
    linarith
  refine hind.2 w' (B * (β * γ)) hw'pos (hBpos.mul (hβ.mul hγ)) ?_
  rw [hw']; ring

end Descent

section Unsquaring

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- [KKOY, Lemma 3.3]: if `U⁺ = U²` and an ideal `P` of `𝓞 K` contains every indecomposable
that is not a square, then `P` contains every nonunit indecomposable. The ideal is arbitrary;
the conclusion is stated contrapositively, as an indecomposable outside `P` being a unit. -/
theorem isUnit_of_indecomp_not_mem_ideal (hKK : UnsquaringNonunits.{u}) (hK : PosUnitsSquare K)
    (P : Ideal (𝓞 K)) (hPsq : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P) :
    ∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x := by
  intro x hx hxP
  by_contra hnu
  obtain ⟨μ, β, k, _, hnonsq, hα, hind⟩ := hKK K hK x hx.pos.ne_zero hnu
  apply hxP
  rw [hα]
  refine P.mul_mem_left _ ?_
  have hβP : β ∈ P := hPsq β (hind hx) hnonsq
  have : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
  rw [this, pow_succ]
  exact P.mul_mem_left _ hβP

/-- The special case of [KKOY, Lemma 3.3] for a prime ideal `P`, the form in which the lemma
is applied. The primality hypothesis is not used; `isUnit_of_indecomp_not_mem_ideal` is the
statement for an arbitrary ideal. -/
theorem isUnit_of_indecomp_not_mem (hKK : UnsquaringNonunits.{u}) (hK : PosUnitsSquare K)
    (P : Ideal (𝓞 K)) (_hP : P.IsPrime)
    (hPsq : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P) :
    ∀ x : 𝓞 K, Indecomp x → x ∉ P → IsUnit x := by
  intro x hx hxP
  by_contra hnu
  obtain ⟨μ, β, k, _, hnonsq, hα, hind⟩ := hKK K hK x hx.pos.ne_zero hnu
  apply hxP
  rw [hα]
  refine P.mul_mem_left _ ?_
  have hβP : β ∈ P := hPsq β (hind hx) hnonsq
  have : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
  rw [this, pow_succ]
  exact P.mul_mem_left _ hβP

end Unsquaring

section NormMinimization

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- The absolute norm of an integer of a totally real field is the product of the absolute
values at its (real) places. -/
theorem abs_norm_eq_prod_places (x : 𝓞 K) :
    ((|Algebra.norm ℤ x| : ℤ) : ℝ) = ∏ w : InfinitePlace K, w (x : K) := by
  have h := InfinitePlace.prod_eq_abs_norm (x : K)
  have hm : ∀ w : InfinitePlace K, w.mult = 1 := fun w => (IsTotallyReal.isReal w).mult_eq_one
  simp only [hm, pow_one] at h
  rw [h]
  push_cast
  rw [← Algebra.coe_norm_int]
  push_cast
  rfl

omit [NumberField K] in
/-- Value of a real place at an element, via a real embedding. -/
theorem place_apply_eq_abs (w : InfinitePlace K) (x : K) :
    w x = |(InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)) x| := by
  rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w) x]
  rfl

theorem norm_pos_of_pos {x : 𝓞 K} (hx : Pos x) : 0 < Algebra.norm ℤ x := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  have hreal : ∀ φ : K →ₐ[ℚ] ℂ, ∃ r : ℝ, 0 < r ∧ φ (x : K) = r := by
    intro φ
    have hφ := IsTotallyReal.complexEmbedding_isReal (K := K) φ.toRingHom
    refine ⟨hφ.embedding (x : K), hx _, ?_⟩
    exact (hφ.coe_embedding_apply (x : K)).symm
  choose r hr hrφ using hreal
  have hprod : ((∏ φ : K →ₐ[ℚ] ℂ, r φ : ℝ) : ℂ) = ((Algebra.norm ℚ (x : K) : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp_rw [← hrφ]
    simpa using h.symm
  have hpos : 0 < ∏ φ : K →ₐ[ℚ] ℂ, r φ := Finset.prod_pos fun φ _ => hr φ
  have hq : ((Algebra.norm ℚ (x : K) : ℚ) : ℝ) = ∏ φ : K →ₐ[ℚ] ℂ, r φ := by
    exact_mod_cast hprod.symm
  rw [hq.symm.trans rfl] at hpos
  have : (0 : ℚ) < Algebra.norm ℚ (x : K) := by exact_mod_cast hpos
  rw [← Algebra.coe_norm_int] at this
  exact_mod_cast this

theorem prod_lt_prod_of_pos {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (by simp)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have h1 := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    have ha1 := hf a (Finset.mem_cons_self a t)
    have ha2 := hfg a (Finset.mem_cons_self a t)
    have hp : 0 < ∏ i ∈ t, f i := Finset.prod_pos fun i hi => hf i (Finset.mem_cons_of_mem hi)
    calc f a * ∏ i ∈ t, f i < g a * ∏ i ∈ t, f i := mul_lt_mul_of_pos_right ha2 hp
      _ < g a * ∏ i ∈ t, g i := mul_lt_mul_of_pos_left h1 (ha1.trans ha2)

theorem abs_norm_lt_norm {δ γ : 𝓞 K} (hδ : δ ≠ 0) (hγ : Pos γ)
    (h : ∀ σ : K →+* ℝ, |σ (δ : K)| < σ (γ : K)) :
    |Algebra.norm ℤ δ| < Algebra.norm ℤ γ := by
  have hγN := norm_pos_of_pos hγ
  have hne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
    obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
    exact Finset.univ_nonempty_iff.mpr ⟨InfinitePlace.mk φ⟩
  have h1 := abs_norm_eq_prod_places δ
  have h2 := abs_norm_eq_prod_places γ
  rw [abs_of_pos hγN] at h2
  have hlt : ∏ w : InfinitePlace K, w (δ : K) < ∏ w : InfinitePlace K, w (γ : K) := by
    refine prod_lt_prod_of_pos hne (fun w _ => ?_) (fun w _ => ?_)
    · exact (InfinitePlace.pos_iff).mpr (by exact_mod_cast hδ)
    · rw [place_apply_eq_abs w (δ : K), place_apply_eq_abs w (γ : K),
        abs_of_pos (hγ _)]
      exact h _
  rw [← h1, ← h2] at hlt
  exact_mod_cast hlt

omit [NumberField K] [IsTotallyReal K] in
theorem abs_norm_unit (η : (𝓞 K)ˣ) : |Algebra.norm ℤ (η : 𝓞 K)| = 1 := by
  have : IsUnit (Algebra.norm ℤ (η : 𝓞 K)) := (Units.isUnit η).map (Algebra.norm ℤ)
  exact Int.isUnit_iff_abs_eq.mp this

omit [IsTotallyReal K] in
/-- Some natural number `m` makes `x + 2 m` totally positive. -/
theorem exists_nat_add_two_mul_pos (x : 𝓞 K) :
    ∃ m : ℕ, Pos (x + 2 * (m : 𝓞 K)) := by
  have : ∀ σ : K →+* ℝ, ∃ n : ℕ, -σ (x : K) < n := fun σ => exists_nat_gt _
  choose n hn using this
  refine ⟨Finset.univ.sup n, fun σ => ?_⟩
  have hle : (n σ : ℝ) ≤ (Finset.univ.sup n : ℕ) := by
    exact_mod_cast Finset.le_sup (f := n) (Finset.mem_univ σ)
  have h2 : ((x + 2 * ((Finset.univ.sup n : ℕ) : 𝓞 K) : 𝓞 K) : K) =
      (x : K) + 2 * ((Finset.univ.sup n : ℕ) : K) := by
    have h22 : ((2 : 𝓞 K) : K) = 2 := by norm_cast
    push_cast [h22]
    ring
  rw [h2]
  simp only [map_add, map_mul, map_natCast, map_ofNat]
  have := hn σ
  have h0 : (0 : ℝ) ≤ n σ := Nat.cast_nonneg _
  linarith

omit [IsTotallyReal K] in
/-- Lemma 3.7(a), first half: the set `M ∩ O⁺` is nonempty. -/
theorem exists_mem_pos_of_closed (M : Set (𝓞 K)) (hne : M.Nonempty)
    (hM2 : ∀ m ∈ M, ∀ t : 𝓞 K, m + 2 * t ∈ M) : ∃ x ∈ M, Pos x := by
  obtain ⟨β, hβ⟩ := hne
  obtain ⟨m, hm⟩ := exists_nat_add_two_mul_pos β
  exact ⟨_, hM2 β hβ m, hm⟩

/-- A minimal-norm totally positive element of `M` exists. -/
theorem exists_min_norm (M : Set (𝓞 K)) (hne : ∃ x ∈ M, Pos x) :
    ∃ γ ∈ M, Pos γ ∧ ∀ γ' ∈ M, Pos γ' → Algebra.norm ℤ γ ≤ Algebra.norm ℤ γ' := by
  set S : Set (𝓞 K) := {x | x ∈ M ∧ Pos x} with hS
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hxp⟩ := hne
    exact ⟨x, hx, hxp⟩
  let f : 𝓞 K → ℕ := fun x => (Algebra.norm ℤ x).toNat
  obtain ⟨γ, hγS, hγmin⟩ : ∃ γ ∈ S, ∀ γ' ∈ S, f γ ≤ f γ' :=
    ⟨Function.argminOn f S hSne, Function.argminOn_mem f S hSne,
      fun γ' hγ' => Function.argminOn_le f S hγ'⟩
  refine ⟨γ, hγS.1, hγS.2, fun γ' hγ'M hγ'p => ?_⟩
  have := hγmin γ' ⟨hγ'M, hγ'p⟩
  simp only [f] at this
  have h1 := norm_pos_of_pos hγS.2
  have h2 := norm_pos_of_pos hγ'p
  omega

/-- Lemma 3.7(a), second half: a minimal-norm totally positive element of `M` is
indecomposable, assuming `U⁺ = U²`. -/
theorem indecomp_of_min_norm (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    (M : Set (𝓞 K)) (hM0 : ∀ m ∈ M, ¬ (2 : 𝓞 K) ∣ m)
    (hM2 : ∀ m ∈ M, ∀ t : 𝓞 K, m + 2 * t ∈ M)
    (hMU : ∀ m ∈ M, ∀ η : (𝓞 K)ˣ, (η : 𝓞 K) * m ∈ M)
    {γ : 𝓞 K} (hγM : γ ∈ M) (hγ : Pos γ)
    (hmin : ∀ γ' ∈ M, Pos γ' → Algebra.norm ℤ γ ≤ Algebra.norm ℤ γ') : Indecomp γ := by
  refine ⟨hγ, fun b c hb hc hbc => ?_⟩
  have hδM : b - c ∈ M := by
    have := hM2 γ hγM (-c)
    rwa [hbc, show b + c + 2 * -c = b - c by ring] at this
  have hδ0 : b - c ≠ 0 := by
    intro h0
    exact hM0 _ hδM ⟨0, by rw [h0]; simp⟩
  have hlt : ∀ σ : K →+* ℝ, |σ ((b - c : 𝓞 K) : K)| < σ (γ : K) := by
    intro σ
    have e1 : σ ((b - c : 𝓞 K) : K) = σ (b : K) - σ (c : K) := by push_cast; simp
    have e2 : σ (γ : K) = σ (b : K) + σ (c : K) := by rw [hbc]; push_cast; simp
    rw [e1, e2, abs_sub_lt_iff]
    have := hb σ
    have := hc σ
    constructor <;> linarith
  have hltN := abs_norm_lt_norm hδ0 hγ hlt
  obtain ⟨η, hη⟩ := exists_unit_mul_pos hsig hK hδ0
  have hηM := hMU _ hδM η
  have h1 := hmin _ hηM hη
  have h2 : |Algebra.norm ℤ ((η : 𝓞 K) * (b - c))| = |Algebra.norm ℤ (b - c)| := by
    rw [map_mul, abs_mul, abs_norm_unit, one_mul]
  have h3 := le_abs_self (Algebra.norm ℤ ((η : 𝓞 K) * (b - c)))
  omega

/-- **Lemma 3.7(a)** (assuming `U⁺ = U²`): for `M` nonempty with `M ∩ 2𝒪 = ∅`,
`M + 2𝒪 ⊆ M` and `U M ⊆ M`, the set `M ∩ 𝒪⁺` is nonempty, and every element of `M ∩ 𝒪⁺`
of minimal norm is indecomposable.  Existence of a minimal-norm element is included. -/
theorem indecomp_of_min_norm_in_stable_set (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    (M : Set (𝓞 K)) (hne : M.Nonempty) (hM0 : ∀ m ∈ M, ¬ (2 : 𝓞 K) ∣ m)
    (hM2 : ∀ m ∈ M, ∀ t : 𝓞 K, m + 2 * t ∈ M)
    (hMU : ∀ m ∈ M, ∀ η : (𝓞 K)ˣ, (η : 𝓞 K) * m ∈ M) :
    (∃ x ∈ M, Pos x) ∧
      (∀ γ ∈ M, Pos γ → (∀ γ' ∈ M, Pos γ' → Algebra.norm ℤ γ ≤ Algebra.norm ℤ γ') →
        Indecomp γ) ∧
      ∃ γ ∈ M, Pos γ ∧ (∀ γ' ∈ M, Pos γ' → Algebra.norm ℤ γ ≤ Algebra.norm ℤ γ') := by
  have hex := exists_mem_pos_of_closed M hne hM2
  exact ⟨hex, fun γ hγM hγ hmin => indecomp_of_min_norm hsig hK M hM0 hM2 hMU hγM hγ hmin,
    exists_min_norm M hex⟩

/-- **Lemma 3.7(b)** (assuming `U⁺ = U²`): for a dyadic prime `P` with `e_P ≥ 2`
(i.e. `2 ∈ P²`), there is an indecomposable `γ` of valuation `1` at `P` (that is,
`γ ∈ P \ P²`) whose norm is minimal among totally positive elements of `P \ P²`. -/
theorem exists_indecomp_min_norm_of_order_one (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K)
    (P : Ideal (𝓞 K)) (hP : RamifiedAtTwo P) :
    ∃ γ : 𝓞 K, Indecomp γ ∧ γ ∈ P ∧ γ ∉ P ^ 2 ∧
      ∀ γ' : 𝓞 K, Pos γ' → γ' ∈ P → γ' ∉ P ^ 2 →
        Algebra.norm ℤ γ ≤ Algebra.norm ℤ γ' := by
  obtain ⟨⟨hprime, h2P⟩, h2P2⟩ := hP
  have hbot : P ≠ ⊥ := by
    rintro rfl
    simp at h2P
  set M : Set (𝓞 K) := {x | x ∈ P ∧ x ∉ P ^ 2} with hM
  have hne : M.Nonempty := by
    obtain ⟨x, hx, hx2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hbot hprime.ne_top 1
    exact ⟨x, by simpa using hx, hx2⟩
  have hM0 : ∀ m ∈ M, ¬ (2 : 𝓞 K) ∣ m := by
    rintro m ⟨_, hm2⟩ ⟨t, rfl⟩
    exact hm2 (Ideal.mul_mem_right _ _ h2P2)
  have hM2 : ∀ m ∈ M, ∀ t : 𝓞 K, m + 2 * t ∈ M := by
    rintro m ⟨hm, hm2⟩ t
    refine ⟨P.add_mem hm (Ideal.mul_mem_right _ _ h2P), fun h => hm2 ?_⟩
    have h' : 2 * t ∈ P ^ 2 := Ideal.mul_mem_right _ _ h2P2
    have := (P ^ 2).sub_mem h h'
    simpa using this
  have hMU : ∀ m ∈ M, ∀ η : (𝓞 K)ˣ, (η : 𝓞 K) * m ∈ M := by
    rintro m ⟨hm, hm2⟩ η
    refine ⟨Ideal.mul_mem_left _ _ hm, fun h => hm2 ?_⟩
    have := Ideal.mul_mem_left (P ^ 2) ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) h
    simpa [← mul_assoc] using this
  obtain ⟨_, hind, γ, hγM, hγ, hmin⟩ := indecomp_of_min_norm_in_stable_set hsig hK M hne hM0 hM2 hMU
  exact ⟨γ, hind γ hγM hγ hmin, hγM.1, hγM.2, fun γ' hγ' h1 h2 => hmin γ' ⟨h1, h2⟩ hγ'⟩

/-- Norm minimization in sets invariant under units and translation by `2𝓞 K`,
and its dyadic valuation-one consequence [KKOY, Lemma 3.7]. -/
theorem norm_minimizers_in_stable_sets (hsig : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K) :
    (∀ M : Set (𝓞 K), M.Nonempty → (∀ m ∈ M, ¬ (2 : 𝓞 K) ∣ m) →
      (∀ m ∈ M, ∀ t : 𝓞 K, m + 2 * t ∈ M) → (∀ m ∈ M, ∀ η : (𝓞 K)ˣ, (η : 𝓞 K) * m ∈ M) →
      (∃ x ∈ M, Pos x) ∧ ∀ γ ∈ M, Pos γ →
        (∀ z ∈ M, Pos z → Algebra.norm ℤ γ ≤ Algebra.norm ℤ z) → Indecomp γ) ∧
    ∀ P : Ideal (𝓞 K), RamifiedAtTwo P → ∃ γ : 𝓞 K, Indecomp γ ∧ γ ∈ P ∧ γ ∉ P ^ 2 ∧
      ∀ z : 𝓞 K, Pos z → z ∈ P → z ∉ P ^ 2 → Algebra.norm ℤ γ ≤ Algebra.norm ℤ z := by
  refine ⟨?_, exists_indecomp_min_norm_of_order_one hsig hK⟩
  intro M hn h0 h2 hU
  obtain ⟨he, hi, _⟩ := indecomp_of_min_norm_in_stable_set hsig hK M hn h0 h2 hU
  exact ⟨he, hi⟩

end NormMinimization

end Formalization
