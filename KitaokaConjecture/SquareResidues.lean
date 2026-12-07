/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TraceMinimal

/-! # Square residues modulo the square of a dyadic prime

For a prime `P` of `𝓞 K` with `2 ∈ P ^ 2`, squaring is additive on `𝓞 K ⧸ P ^ 2`, so the
elements congruent to a square modulo `P ^ 2` form an additive subgroup `S_P`
([KKOY, §3, before Lemma 3.6]).  This file proves the facts about `S_P` (including (3.1)),
Lemma 3.6 and Lemma 5.1.

The valuation `v_P` is expressed through power membership: `v_P(a) ≥ n ↔ a ∈ P ^ n`, so
`e_P ≥ 2` is `2 ∈ P ^ 2` and `e_P = 2` is `2 ∈ P ^ 2 ∧ 2 ∉ P ^ 3`.

The trace arguments use the lower bound for a decomposable element outside an additive
subgroup and the shifts of a minimal half-square from [KKOY, Lemmas 3.4–3.5].
-/

public section

open NumberField

namespace Formalization

variable {K : Type*} [Field K] [NumberField K]

/-! ### Basic ideal facts -/

section Ideal

variable {P : Ideal (𝓞 K)}

omit [NumberField K] in
lemma RamifiedAtTwo.isPrime (hP : RamifiedAtTwo P) : P.IsPrime := hP.1.1

lemma RamifiedAtTwo.ne_bot (hP : RamifiedAtTwo P) : P ≠ ⊥ := by
  rintro rfl
  have h : (2 : 𝓞 K) = 0 := by simpa using hP.1.2
  exact two_ne_zero h

omit [NumberField K] in
lemma RamifiedAtTwo.ne_top (hP : RamifiedAtTwo P) : P ≠ ⊤ := hP.isPrime.ne_top

/-- If `y ^ 2 ∈ P ^ 3` for a nonzero prime `P` of a Dedekind domain then `y ∈ P ^ 2`
(that is, `2 v_P(y) ≥ 3` forces `v_P(y) ≥ 2`). -/
lemma mem_pow_two_of_sq_mem_pow_three (hP : RamifiedAtTwo P) {y : 𝓞 K}
    (h : y ^ 2 ∈ P ^ 3) : y ∈ P ^ 2 := by
  have := hP.isPrime
  by_contra hy
  have hyP : y ∈ P :=
    hP.isPrime.mem_of_pow_mem 2 (Ideal.pow_le_self (by norm_num) h)
  have hlt : P ^ 2 < Ideal.span {y} ⊔ P ^ 2 := by
    refine lt_of_le_of_ne le_sup_right fun heq => hy ?_
    have : Ideal.span {y} ≤ P ^ 2 := heq ▸ le_sup_left
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  have hle : Ideal.span {y} ⊔ P ^ 2 ≤ P :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 hyP) (Ideal.pow_le_self (by norm_num))
  have hJ : Ideal.span {y} ⊔ P ^ 2 = P := by
    have := Ideal.eq_prime_pow_of_succ_lt_of_le (P := P) (I := Ideal.span {y} ⊔ P ^ 2)
      hP.ne_bot (i := 1) (by simpa using hlt) (by simpa using hle)
    simpa using this
  have hsq : P ^ 2 ≤ P ^ 3 := by
    rw [pow_two]
    nth_rewrite 1 [← hJ]
    nth_rewrite 2 [← hJ]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    obtain ⟨i, hi, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨j, hj, q', hq', rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.1 hj
    have hyP' : y ∈ P := hyP
    have e : (c * y + q) * (c' * y + q') =
        (c * c') * y ^ 2 + (c * y) * q' + q * (c' * y) + q * q' := by ring
    have h3 : ∀ u ∈ P, ∀ v ∈ P ^ 2, u * v ∈ P ^ 3 := fun u hu v hv => by
      rw [pow_succ']; exact Ideal.mul_mem_mul hu hv
    rw [e]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ _ h
    · exact h3 _ (Ideal.mul_mem_left _ _ hyP) _ hq'
    · rw [mul_comm]; exact h3 _ (Ideal.mul_mem_left _ _ hyP) _ hq
    · have : q * q' ∈ P ^ 2 * P ^ 2 := Ideal.mul_mem_mul hq hq'
      rw [← pow_add] at this
      exact Ideal.pow_le_pow_right (by norm_num) this
  exact absurd (Ideal.pow_succ_lt_pow hP.ne_bot 2) (not_lt_of_ge hsq)

end Ideal

/-! ### The subgroup of squares modulo `P ^ 2` -/

section SquareResidues

variable {P : Ideal (𝓞 K)}

/-- The additive subgroup `S_P` of elements of `K` that are integral and congruent to a
square modulo `P ^ 2` ([KKOY, §3, before Lemma 3.6]); additivity needs `2 ∈ P ^ 2`. -/
def squareResidueSubgroup (P : Ideal (𝓞 K)) (h2 : (2 : 𝓞 K) ∈ P ^ 2) : AddSubgroup K where
  carrier := {a | ∃ a' w : 𝓞 K, (a' : K) = a ∧ a' - w ^ 2 ∈ P ^ 2}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, w, rfl, ha⟩ ⟨b, v, rfl, hb⟩
    refine ⟨a + b, w + v, by simp, ?_⟩
    have e : a + b - (w + v) ^ 2 = (a - w ^ 2) + (b - v ^ 2) - 2 * (w * v) := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.add_mem _ ha hb) (Ideal.mul_mem_right _ _ h2)
  neg_mem' := by
    rintro _ ⟨a, w, rfl, ha⟩
    refine ⟨-a, w, by simp, ?_⟩
    have e : -a - w ^ 2 = -(a - w ^ 2) - 2 * w ^ 2 := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.neg_mem_iff _ |>.2 ha) (Ideal.mul_mem_right _ _ h2)

variable (h2 : (2 : 𝓞 K) ∈ P ^ 2)

omit [NumberField K] in
include h2 in
lemma mem_squareResidueSubgroup_iff (a : 𝓞 K) :
    (a : K) ∈ squareResidueSubgroup P h2 ↔ ∃ w : 𝓞 K, a - w ^ 2 ∈ P ^ 2 := by
  constructor
  · rintro ⟨a', w, h, ha⟩
    have : a' = a := Subtype.ext h
    exact ⟨w, this ▸ ha⟩
  · rintro ⟨w, hw⟩
    exact ⟨a, w, rfl, hw⟩

omit [NumberField K] in
include h2 in
lemma one_mem_squareResidueSubgroup : (1 : K) ∈ squareResidueSubgroup P h2 := by
  have := (mem_squareResidueSubgroup_iff h2 (1 : 𝓞 K)).2 ⟨1, by simp⟩
  simpa using this

omit [NumberField K] in
include h2 in
lemma isSquare_mem_squareResidueSubgroup {a : 𝓞 K} (ha : IsSquare a) :
    (a : K) ∈ squareResidueSubgroup P h2 := by
  obtain ⟨r, rfl⟩ := ha
  exact (mem_squareResidueSubgroup_iff h2 _).2 ⟨r, by simp [sq]⟩

omit [NumberField K] in
include h2 in
lemma mem_squareResidueSubgroup_of_mem_sq {a : 𝓞 K} (ha : a ∈ P ^ 2) :
    (a : K) ∈ squareResidueSubgroup P h2 :=
  (mem_squareResidueSubgroup_iff h2 _).2 ⟨0, by simpa using ha⟩

omit [NumberField K] in
/-- (3.1): `S_P ∩ P = P ^ 2`, in the form `a ∈ S_P → a ∈ P → a ∈ P ^ 2`. -/
lemma mem_sq_of_mem_squareResidueSubgroup_of_mem (hP : RamifiedAtTwo P) {a : 𝓞 K}
    (haS : (a : K) ∈ squareResidueSubgroup P hP.2) (haP : a ∈ P) : a ∈ P ^ 2 := by
  obtain ⟨w, hw⟩ := (mem_squareResidueSubgroup_iff hP.2 a).1 haS
  have hw2 : w ^ 2 ∈ P := by
    have : w ^ 2 = a - (a - w ^ 2) := by ring
    rw [this]
    exact Ideal.sub_mem _ haP (Ideal.pow_le_self (by norm_num) hw)
  have hwP : w ∈ P := hP.isPrime.mem_of_pow_mem 2 hw2
  have : a = (a - w ^ 2) + w ^ 2 := by ring
  rw [this]
  exact Ideal.add_mem _ hw (Ideal.pow_mem_pow hwP 2)

omit [NumberField K] in
/-- (3.1) as an equality of sets of integers. -/
lemma squareResidueSubgroup_inter (hP : RamifiedAtTwo P) (a : 𝓞 K) :
    ((a : K) ∈ squareResidueSubgroup P hP.2 ∧ a ∈ P) ↔ a ∈ P ^ 2 :=
  ⟨fun h => mem_sq_of_mem_squareResidueSubgroup_of_mem hP h.1 h.2,
    fun h => ⟨mem_squareResidueSubgroup_of_mem_sq hP.2 h, Ideal.pow_le_self (by norm_num) h⟩⟩

/-- `S_P ≠ 𝓞 K`: some integer lies outside `S_P`. -/
lemma not_forall_mem_squareResidueSubgroup (hP : RamifiedAtTwo P) :
    ¬ ∀ z : 𝓞 K, (z : K) ∈ squareResidueSubgroup P hP.2 := by
  intro h
  have := hP.isPrime
  obtain ⟨a, haP, ha2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP.ne_bot hP.ne_top 1
  rw [pow_one] at haP
  exact ha2 (mem_sq_of_mem_squareResidueSubgroup_of_mem hP (h a) haP)

omit [NumberField K] in
/-- If `r ^ 2 + s ^ 2 ∈ P` then `r ^ 2 + s ^ 2 ∈ P ^ 2`. -/
lemma sq_add_sq_mem_sq (hP : RamifiedAtTwo P) {r s : 𝓞 K} (h : r ^ 2 + s ^ 2 ∈ P) :
    r ^ 2 + s ^ 2 ∈ P ^ 2 := by
  refine mem_sq_of_mem_squareResidueSubgroup_of_mem hP ?_ h
  refine (mem_squareResidueSubgroup_iff hP.2 _).2 ⟨r + s, ?_⟩
  have e : r ^ 2 + s ^ 2 - (r + s) ^ 2 = -(2 * (r * s)) := by ring
  rw [e]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hP.2)

end SquareResidues

/-! ### Lemma 3.6 -/

section Lemma36

variable {P : Ideal (𝓞 K)}

/-- [KKOY, Lemma 3.6].  Let `P` be dyadic with `e_P ≥ 2` and `G ≤ 𝓞 K ⧸ P ^ 2` an additive
subgroup not containing the class of `1` but containing the class of every nonsquare
indecomposable.  Then no `S_P`-minimal `x = y ^ 2 / 2` has `y ∈ P ^ 2`. -/
theorem no_traceMinimal_half_square_of_mem_sq
    [IsTotallyReal K]
    (hP : RamifiedAtTwo P) (G : AddSubgroup (𝓞 K ⧸ P ^ 2))
    (h1 : Ideal.Quotient.mk (P ^ 2) 1 ∉ G)
    (hG : ∀ α : 𝓞 K, Indecomp α → ¬ IsSquare α → Ideal.Quotient.mk (P ^ 2) α ∈ G) :
    ¬ ∃ x y : 𝓞 K, y ∈ P ^ 2 ∧ 2 * x = y ^ 2 ∧
      TraceMinimal (squareResidueSubgroup P hP.2) x := by
  rintro ⟨x, y, hy, hxy, hmin⟩
  set S := squareResidueSubgroup P hP.2 with hSdef
  have hS1 : (1 : K) ∈ S := one_mem_squareResidueSubgroup hP.2
  have hSne : ¬ ∀ z : 𝓞 K, (z : K) ∈ S := not_forall_mem_squareResidueSubgroup hP
  have hyS : (y : K) ∈ S := mem_squareResidueSubgroup_of_mem_sq hP.2 hy
  have hxS : (x : K) ∉ S := hmin.2.1
  have hdis := (sq_traceMinimal hS1 hSne (x := x) (y := y) (A := 2) (Or.inr rfl)
    (by simpa using hxy) hmin).2
  have hxind : Indecomp x := traceMinimal_indecomp hS1 hSne hmin
  have hxnsq : ¬ IsSquare x := fun h => hxS (isSquare_mem_squareResidueSubgroup hP.2 h)
  have hxG := hG x hxind hxnsq
  have hy0 : Ideal.Quotient.mk (P ^ 2) y = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hy
  -- the sign-`ε` element `z = x + ε y + 1` is not in `S`
  have hnot : ∀ z : 𝓞 K, ((z : K) ∈ S ∨ Indecomp z) → (z = x + y + 1 ∨ z = x - y + 1) →
      Indecomp z := by
    intro z hz hzeq
    rcases hz with hz | hz
    · exfalso
      apply hxS
      rcases hzeq with rfl | rfl
      · have hx' : (x : K) = ((x + y + 1 : 𝓞 K) : K) - y - 1 := by push_cast; ring
        rw [hx']
        exact S.sub_mem (S.sub_mem hz hyS) hS1
      · have hx' : (x : K) = ((x - y + 1 : 𝓞 K) : K) + y - 1 := by push_cast; ring
        rw [hx']
        exact S.sub_mem (S.add_mem hz hyS) hS1
    · exact hz
  have key : ∃ z : 𝓞 K, Indecomp z ∧ (z = x + y + 1 ∨ z = x - y + 1) := by
    rcases hdis with h | h | h | h
    · exact ⟨_, hnot _ (Or.inl h) (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, hnot _ (Or.inl h) (Or.inr rfl), Or.inr rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨z, hzind, hzeq⟩ := key
  have hznsq : ¬ IsSquare z := by
    intro hsq
    have hzS := isSquare_mem_squareResidueSubgroup hP.2 hsq
    rcases hzeq with rfl | rfl
    · apply hxS
      have : (x : K) = ((x + y + 1 : 𝓞 K) : K) - y - 1 := by push_cast; ring
      rw [this]; exact S.sub_mem (S.sub_mem hzS hyS) hS1
    · apply hxS
      have : (x : K) = ((x - y + 1 : 𝓞 K) : K) + y - 1 := by push_cast; ring
      rw [this]; exact S.sub_mem (S.add_mem hzS hyS) hS1
  have hzG := hG z hzind hznsq
  apply h1
  have hmk : Ideal.Quotient.mk (P ^ 2) 1 =
      Ideal.Quotient.mk (P ^ 2) z - Ideal.Quotient.mk (P ^ 2) x := by
    rcases hzeq with rfl | rfl
    · rw [← map_sub]
      have : x + y + 1 - x = y + 1 := by ring
      rw [this, map_add, hy0, zero_add]
    · rw [← map_sub]
      have : x - y + 1 - x = -y + 1 := by ring
      rw [this, map_add, map_neg, hy0, neg_zero, zero_add]
  rw [hmk]
  exact G.sub_mem hzG hxG

end Lemma36

/-! ### Lemma 5.1 -/

section Lemma51

variable {P : Ideal (𝓞 K)}

omit [NumberField K] in
/-- A nonzero integer `x` with `2 x = y ^ 2` is totally positive. -/
lemma pos_of_two_mul_eq_sq {x y : 𝓞 K} (h : 2 * x = y ^ 2) (hx : x ≠ 0) : Pos x := by
  intro σ
  have h' : 2 * σ (x : K) = (σ (y : K)) ^ 2 := by
    have hK : (2 : K) * x = (y : K) ^ 2 := by
      have := congrArg (fun t : 𝓞 K => (t : K)) h
      push_cast at this
      exact this
    have := congrArg σ hK
    rwa [map_mul, map_ofNat, map_pow] at this
  have hne : σ (x : K) ≠ 0 := by
    intro h0
    apply hx
    have : (x : K) = 0 := (map_eq_zero σ).1 h0
    exact_mod_cast this
  have hnn : 0 ≤ σ (x : K) := by nlinarith [sq_nonneg (σ (y : K))]
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- In the proof of [KKOY, Lemma 5.1], under `e_P ≥ 3`, the sum-of-squares
representation of `2 x` gives `r + s ∈ P ^ 2` and both shifts of `x` are `S_P`-minimal. -/
theorem traceMinimal_shifts_of_two_mul_eq_sum_sq
    (hP : RamifiedAtTwo P) (h3 : (2 : 𝓞 K) ∈ P ^ 3) {x r s : 𝓞 K}
    (hmin : TraceMinimal (squareResidueSubgroup P hP.2) x) (hrs : 2 * x = r ^ 2 + s ^ 2) :
    r + s ∈ P ^ 2 ∧ TraceMinimal (squareResidueSubgroup P hP.2) (x + r * s) ∧
      TraceMinimal (squareResidueSubgroup P hP.2) (x - r * s) := by
  set S := squareResidueSubgroup P hP.2
  have hxS : (x : K) ∉ S := hmin.2.1
  -- `y = r + s ∈ P ^ 2`
  have hy2 : (r + s) ^ 2 ∈ P ^ 3 := by
    have e : (r + s) ^ 2 = 2 * (x + r * s) := by linear_combination -hrs
    rw [e]
    exact Ideal.mul_mem_right _ _ h3
  have hy : r + s ∈ P ^ 2 := mem_pow_two_of_sq_mem_pow_three hP hy2
  -- `r s ∈ S_P`
  have hrsS : ((r * s : 𝓞 K) : K) ∈ S := by
    refine (mem_squareResidueSubgroup_iff hP.2 _).2 ⟨r, ?_⟩
    have e : r * s - r ^ 2 = r * (r + s) - 2 * r ^ 2 := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hP.2)
  have hS0 : ((0 : 𝓞 K) : K) ∈ S := by simp
  -- the two elements `x ± r s`
  have hplusS : ((x + r * s : 𝓞 K) : K) ∉ S := by
    intro h
    apply hxS
    have : (x : K) = ((x + r * s : 𝓞 K) : K) - ((r * s : 𝓞 K) : K) := by push_cast; ring
    rw [this]; exact S.sub_mem h hrsS
  have hminusS : ((x - r * s : 𝓞 K) : K) ∉ S := by
    intro h
    apply hxS
    have : (x : K) = ((x - r * s : 𝓞 K) : K) + ((r * s : 𝓞 K) : K) := by push_cast; ring
    rw [this]; exact S.add_mem h hrsS
  have hplus_ne : x + r * s ≠ 0 := fun h => hplusS (h ▸ hS0)
  have hminus_ne : x - r * s ≠ 0 := fun h => hminusS (h ▸ hS0)
  have hplus_pos : Pos (x + r * s) :=
    pos_of_two_mul_eq_sq (y := r + s) (by linear_combination hrs) hplus_ne
  have hminus_pos : Pos (x - r * s) :=
    pos_of_two_mul_eq_sq (y := r - s) (by linear_combination hrs) hminus_ne
  have h1 := hmin.2.2 _ hplus_pos hplusS
  have h2 := hmin.2.2 _ hminus_pos hminusS
  have hsum_tr : Algebra.trace ℤ (𝓞 K) (x + r * s) + Algebra.trace ℤ (𝓞 K) (x - r * s) =
      Algebra.trace ℤ (𝓞 K) x + Algebra.trace ℤ (𝓞 K) x := by
    rw [← map_add, ← map_add]; congr 1; ring
  refine ⟨hy, ⟨hplus_pos, hplusS, ?_⟩, ⟨hminus_pos, hminusS, ?_⟩⟩
  all_goals
    intro z hz hzS
    have := hmin.2.2 z hz hzS
    omega

/-- [KKOY, Lemma 5.1].  Let `P` be a dyadic prime with `e_P ≥ 2` (`2 ∈ P ^ 2`).  If every
nonsquare indecomposable lies in `P` and has twice it a sum of two squares of integers, then
`e_P = 2`, i.e. `2 ∉ P ^ 3` (together with `2 ∈ P ^ 2`). -/
theorem ramificationIndex_eq_two_of_nonsquare_indecomposables
    [IsTotallyReal K]
    (hP : RamifiedAtTwo P)
    (hmem : ∀ α : 𝓞 K, Indecomp α → ¬ IsSquare α → α ∈ P)
    (hsum : ∀ α : 𝓞 K, Indecomp α → ¬ IsSquare α → DoubleSumSq α) :
    (2 : 𝓞 K) ∈ P ^ 2 ∧ (2 : 𝓞 K) ∉ P ^ 3 := by
  refine ⟨hP.2, fun h3 => ?_⟩
  have hS1 := one_mem_squareResidueSubgroup hP.2
  have hSne := not_forall_mem_squareResidueSubgroup hP
  obtain ⟨x, hmin⟩ := exists_traceMinimal hS1 hSne
  have hxind : Indecomp x := traceMinimal_indecomp hS1 hSne hmin
  have hxnsq : ¬ IsSquare x := fun h => hmin.2.1 (isSquare_mem_squareResidueSubgroup hP.2 h)
  obtain ⟨r, s, hrs⟩ := hsum x hxind hxnsq
  obtain ⟨hy, hmin_plus, _⟩ := traceMinimal_shifts_of_two_mul_eq_sum_sq hP h3 hmin hrs
  -- apply Lemma 3.6 with `G = P / P ^ 2`
  refine no_traceMinimal_half_square_of_mem_sq hP
    (Submodule.toAddSubgroup (P.map (Ideal.Quotient.mk (P ^ 2)))) ?_ ?_
    ⟨x + r * s, r + s, hy, by linear_combination hrs, hmin_plus⟩
  · intro hmem1
    obtain ⟨p, hpP, hp⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hmem1
    have hpm : p - 1 ∈ P ^ 2 := Ideal.Quotient.eq.1 hp
    have : (1 : 𝓞 K) ∈ P := by
      have e : (1 : 𝓞 K) = p - (p - 1) := by ring
      rw [e]
      exact Ideal.sub_mem _ hpP (Ideal.pow_le_self (by norm_num) hpm)
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  · intro α hα hαsq
    exact Ideal.mem_map_of_mem _ (hmem α hα hαsq)

end Lemma51

end Formalization
