/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Indecomposable
public import KitaokaConjecture.SquareResidues
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Extraction of `√2` from (Dy) (Lemma 5.2) -/

public section

open NumberField IsDedekindDomain

namespace Formalization

namespace RamifiedRoot

variable {K : Type*} [Field K] [NumberField K]

/-- `x` has `P`-adic order exactly `n`, expressed by ideal-power membership. -/
@[expose] def PowOrder (P : Ideal (𝓞 K)) (n : ℕ) (x : 𝓞 K) : Prop :=
  x ∈ P ^ n ∧ x ∉ P ^ (n + 1)

section Order

variable {P : Ideal (𝓞 K)} [hP : P.IsPrime]

/-- The height-one spectrum point attached to a nonzero prime. -/
def toSpectrum (hP0 : P ≠ ⊥) : HeightOneSpectrum (𝓞 K) := ⟨P, hP, hP0⟩

theorem powOrder_iff_intValuation (hP0 : P ≠ ⊥) (n : ℕ) (x : 𝓞 K) :
    PowOrder P n x ↔ (toSpectrum hP0).intValuation x = WithZero.exp (-(n : ℤ)) := by
  have hmem : ∀ k : ℕ, x ∈ P ^ k ↔ (toSpectrum hP0).intValuation x ≤ WithZero.exp (-(k : ℤ)) :=
    fun k => ((toSpectrum hP0).intValuation_le_pow_iff_mem x k).symm
  unfold PowOrder
  rw [hmem, hmem]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : (toSpectrum hP0).intValuation x ≠ 0 := by
      intro h0
      apply h2
      rw [h0]; exact zero_le
    have hex := WithZero.exp_log hne
    set m := WithZero.log ((toSpectrum hP0).intValuation x)
    rw [← hex] at h1 h2 ⊢
    rw [WithZero.exp_le_exp] at h1
    rw [WithZero.exp_le_exp] at h2
    push_cast at h2
    rw [WithZero.exp_inj]
    omega
  · intro h
    rw [h]
    refine ⟨le_rfl, ?_⟩
    rw [WithZero.exp_le_exp]
    push_cast
    omega

theorem PowOrder.mul {a b : ℕ} {x y : 𝓞 K} (hx : PowOrder P a x) (hy : PowOrder P b y)
    (hP0 : P ≠ ⊥) : PowOrder P (a + b) (x * y) := by
  rw [powOrder_iff_intValuation hP0] at *
  rw [map_mul, hx, hy, ← WithZero.exp_add]
  push_cast
  congr 1
  ring

omit [NumberField K] hP in
theorem PowOrder.ne_zero {n : ℕ} {x : 𝓞 K} (hx : PowOrder P n x) : x ≠ 0 := by
  rintro rfl
  exact hx.2 (Submodule.zero_mem _)

omit [NumberField K] hP in
theorem PowOrder.unique {a b : ℕ} {x : 𝓞 K} (ha : PowOrder P a x) (hb : PowOrder P b x) :
    a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ha.2 (Ideal.pow_le_pow_right h hb.1)
  · exact hb.2 (Ideal.pow_le_pow_right h ha.1)

theorem exists_powOrder (hP0 : P ≠ ⊥) {x : 𝓞 K} (hx : x ≠ 0) : ∃ n : ℕ, PowOrder P n x := by
  have hne : (toSpectrum hP0).intValuation x ≠ 0 :=
    (toSpectrum hP0).intValuation_ne_zero x hx
  have hle := (toSpectrum hP0).intValuation_le_one x
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (toSpectrum hP0).intValuation x = WithZero.exp m :=
    ⟨_, (WithZero.exp_log hne).symm⟩
  rw [hm, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  refine ⟨(-m).toNat, ?_⟩
  rw [powOrder_iff_intValuation hP0, hm, WithZero.exp_inj]
  omega

omit [NumberField K] hP in
theorem PowOrder.add_of_mem {a : ℕ} {x y : 𝓞 K} (hx : PowOrder P a x) (hy : y ∈ P ^ (a + 1)) :
    PowOrder P a (x + y) := by
  refine ⟨?_, ?_⟩
  · exact Ideal.add_mem _ hx.1 (Ideal.pow_le_pow_right (Nat.le_succ a) hy)
  · intro h
    apply hx.2
    have := Ideal.sub_mem _ h hy
    simpa using this

omit [NumberField K] hP in
theorem PowOrder.neg {a : ℕ} {x : 𝓞 K} (hx : PowOrder P a x) : PowOrder P a (-x) := by
  refine ⟨?_, ?_⟩
  · exact (Ideal.neg_mem_iff _).mpr hx.1
  · intro h
    exact hx.2 ((Ideal.neg_mem_iff _).mp h)

omit [NumberField K] hP in
theorem pow_mul_mem {a b : ℕ} {x y : 𝓞 K} (hx : x ∈ P ^ a) (hy : y ∈ P ^ b) :
    x * y ∈ P ^ (a + b) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

omit [NumberField K] in
theorem PowOrder.isUnit {u : 𝓞 K} (hu : IsUnit u) : PowOrder P 0 u := by
  refine ⟨by simp, ?_⟩
  intro h
  rw [pow_one] at h
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hu)

omit [NumberField K] hP in
theorem PowOrder.zero_iff {x : 𝓞 K} : PowOrder P 0 x ↔ x ∉ P := by
  simp [PowOrder]

omit [NumberField K] hP in
theorem PowOrder.mem_of_pos {n : ℕ} {x : 𝓞 K} (hx : PowOrder P n x) (hn : 1 ≤ n) : x ∈ P := by
  simpa using Ideal.pow_le_pow_right hn hx.1

end Order


section Valuations

variable {P : Ideal (𝓞 K)}

/-- Order computation in the proof of Lemma 5.2: `v_P(r) = v_P(s) = 0` and
`v_P(r ± s) = 1`, where `2γ = r² + s²`, `v_P(2) = 2`, `v_P(γ) = 1`. -/
theorem orders_of_sum_sq (hram : RamifiedAtTwo P) (h3 : (2 : 𝓞 K) ∉ P ^ 3) {γ r s : 𝓞 K}
    (hγ : PowOrder P 1 γ) (hrs : 2 * γ = r ^ 2 + s ^ 2) :
    PowOrder P 0 r ∧ PowOrder P 0 s ∧ PowOrder P 1 (r + s) ∧ PowOrder P 1 (r - s) := by
  have hPprime : P.IsPrime := hram.1.1
  have h2P : (2 : 𝓞 K) ∈ P := hram.1.2
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact two_ne_zero (Ideal.mem_bot.mp h2P)
  have h2 : PowOrder P 2 (2 : 𝓞 K) := ⟨hram.2, h3⟩
  have h2γ : PowOrder P 3 (2 * γ) := h2.mul hγ hP0
  have hγP : γ ∈ P := by simpa using hγ.1
  have h2γP : 2 * γ ∈ P := Ideal.mul_mem_right _ _ h2P
  -- `(r+s)^2 = 2γ + 2rs`
  have hsq : (r + s) ^ 2 = 2 * γ + 2 * r * s := by rw [hrs]; ring
  have hsq' : (r - s) ^ 2 = 2 * γ + -(2 * r * s) := by rw [hrs]; ring
  have hrsP : r + s ∈ P := by
    refine hPprime.mem_of_pow_mem 2 ?_
    rw [hsq]
    exact Ideal.add_mem _ h2γP (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h2P))
  -- `r ∉ P`
  have hrnot : r ∉ P := by
    intro hr
    have hs : s ∈ P := by simpa using Ideal.sub_mem _ hrsP hr
    have h4 : 2 * r * s ∈ P ^ 4 := by
      have := pow_mul_mem (P := P) (pow_mul_mem (P := P) hram.2 (pow_one P ▸ hr)) (pow_one P ▸ hs)
      simpa [mul_assoc] using this
    have hord : PowOrder P 3 ((r + s) ^ 2) := by
      rw [hsq]; exact h2γ.add_of_mem h4
    obtain ⟨m, hm⟩ := exists_powOrder hP0 (x := r + s) (by
      intro h0; rw [h0] at hord; exact hord.ne_zero (by simp))
    have := (hm.mul hm hP0)
    rw [← sq] at this
    have := hord.unique this
    omega
  have hsnot : s ∉ P := by
    intro hs
    exact hrnot (by simpa using Ideal.sub_mem _ hrsP hs)
  have hr0 : PowOrder P 0 r := PowOrder.zero_iff.mpr hrnot
  have hs0 : PowOrder P 0 s := PowOrder.zero_iff.mpr hsnot
  have h2rs : PowOrder P 2 (2 * r * s) := by
    have := (h2.mul hr0 hP0).mul hs0 hP0
    simpa using this
  have hord1 : PowOrder P 2 ((r + s) ^ 2) := by
    rw [hsq, add_comm]; exact h2rs.add_of_mem (by simpa using h2γ.1)
  have hord2 : PowOrder P 2 ((r - s) ^ 2) := by
    rw [hsq', add_comm]; exact h2rs.neg.add_of_mem (by simpa using h2γ.1)
  have key : ∀ x : 𝓞 K, PowOrder P 2 (x ^ 2) → PowOrder P 1 x := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_powOrder hP0 (x := x) (by
      intro h0; rw [h0] at hx; exact hx.ne_zero (by simp))
    have := hm.mul hm hP0
    rw [← sq] at this
    have := hx.unique this
    have hm1 : m = 1 := by omega
    subst hm1; exact hm
  exact ⟨hr0, hs0, key _ hord1, key _ hord2⟩

end Valuations


section Norms

theorem norm_two : Algebra.norm ℤ (2 : 𝓞 K) = 2 ^ Module.finrank ℚ K := by
  have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K) (2 : ℤ)
  rw [← NumberField.RingOfIntegers.rank K]
  simpa using h

omit [NumberField K] in
theorem norm_unit_mul_sq (η : (𝓞 K)ˣ) (x : 𝓞 K) :
    Algebra.norm ℤ ((η : 𝓞 K) * x) ^ 2 = Algebra.norm ℤ x ^ 2 := by
  have hu : IsUnit (Algebra.norm ℤ (η : 𝓞 K)) := η.isUnit.map (Algebra.norm ℤ)
  rw [map_mul, mul_pow]
  rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> ring

omit [NumberField K] in
theorem pos_of_two_mul_eq_sq {h x : 𝓞 K} (hx : x ≠ 0) (hh : 2 * h = x ^ 2) : Pos h := by
  intro σ
  have h1 : σ ((2 * h : 𝓞 K) : K) = σ ((x ^ 2 : 𝓞 K) : K) := by rw [hh]
  push_cast at h1
  rw [map_mul, map_pow] at h1
  have h2 : σ (((2 : 𝓞 K) : K)) = 2 := by
    have : (((2 : 𝓞 K) : K)) = 2 := by norm_cast
    rw [this, map_ofNat]
  rw [h2] at h1
  have hσ : σ (x : K) ≠ 0 := by
    rw [map_ne_zero]
    exact_mod_cast hx
  have : 0 < σ (x : K) ^ 2 := by positivity
  linarith

/-- Strict norm inequality `|N(r² - s²)| < N(2γ)` when `2γ = r² + s²`, `r, s ≠ 0`. -/
theorem abs_norm_sub_sq_lt [IsTotallyReal K] {γ r s : 𝓞 K} (hr : r ≠ 0)
    (hs : s ≠ 0) (hrs : 2 * γ = r ^ 2 + s ^ 2) :
    |Algebra.norm ℤ (r ^ 2 - s ^ 2)| < Algebra.norm ℤ (2 * γ) := by
  apply abs_norm_lt_norm_of_abs_lt
  intro σ
  have hr' := embedding_ne_zero_of_ne_zero hr σ
  have hs' := embedding_ne_zero_of_ne_zero hs σ
  rw [hrs, abs_lt]
  change -σ ((r : K)^2 + (s : K)^2) < σ ((r : K)^2 - (s : K)^2) ∧
    σ ((r : K)^2 - (s : K)^2) < σ ((r : K)^2 + (s : K)^2)
  simp only [map_sub, map_add, map_pow]
  constructor <;> linarith [sq_pos_of_ne_zero hr', sq_pos_of_ne_zero hs']

end Norms


section Assembly

/-- The integer inequalities finishing the norm estimate in Lemma 5.2:
`N(h₊), N(h₋) < 2 ^ d`. -/
theorem lt_of_norm_bounds {a b g D m : ℤ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hg : 0 < g)
    (hfa : g ^ 2 ≤ D * a) (hfb : g ^ 2 ≤ D * b) (hm : m ^ 2 = D ^ 2 * (a * b))
    (hlt : |m| < D * g) : a < D ∧ b < D := by
  have h1 : m ^ 2 < (D * g) ^ 2 := by
    have := sq_lt_sq.mpr (show |m| < |D * g| by rwa [abs_of_pos (mul_pos hD hg)])
    exact this
  have h2 : a * b < g ^ 2 := by
    rw [hm, mul_pow] at h1
    have hD2 : 0 < D ^ 2 := by positivity
    exact lt_of_mul_lt_mul_left h1 hD2.le
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith
  · by_contra hcon
    push Not at hcon
    nlinarith

/-- Norm lower bound `N(γ)² ≤ 2 ^ d N(h)` from `N(γ)`-minimality among valuation-one
elements, for `2h = x²` with `v_P(x) = 1` and a unit multiplier making `x` totally positive. -/
theorem norm_sq_le_two_pow_mul {P : Ideal (𝓞 K)} [P.IsPrime] (hP0 : P ≠ ⊥) {γ x h : 𝓞 K}
    (hγpos : 0 < Algebra.norm ℤ γ)
    (hγmin : ∀ γ' : 𝓞 K, Pos γ' → PowOrder P 1 γ' → Algebra.norm ℤ γ ≤ Algebra.norm ℤ γ')
    (hx : PowOrder P 1 x) (hh : 2 * h = x ^ 2) (hη : ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * x)) :
    Algebra.norm ℤ γ ^ 2 ≤ 2 ^ Module.finrank ℚ K * Algebra.norm ℤ h := by
  obtain ⟨η, hη⟩ := hη
  have hord : PowOrder P 1 ((η : 𝓞 K) * x) := by
    have := (PowOrder.isUnit (P := P) η.isUnit).mul hx hP0
    simpa using this
  have h1 := hγmin _ hη hord
  have h2 : Algebra.norm ℤ γ ^ 2 ≤ Algebra.norm ℤ ((η : 𝓞 K) * x) ^ 2 :=
    pow_le_pow_left₀ hγpos.le h1 2
  rw [norm_unit_mul_sq] at h2
  have h3 : Algebra.norm ℤ x ^ 2 = Algebra.norm ℤ (2 * h) := by rw [hh, map_pow]
  rw [h3, map_mul, norm_two] at h2
  exact h2


end Assembly

end RamifiedRoot

open RamifiedRoot

universe u

variable {K : Type u} [Field K] [NumberField K]

section DyConsequences

variable {P : Ideal (𝓞 K)}

omit [NumberField K] in
/-- For the prime chosen in (Dy), an indecomposable outside `P` is a square of a unit
([KKOY, §5, paragraph fixing `P` after (Dy), p. 9]). -/
theorem indecomp_isUnitSquare_of_not_mem_dyadic_prime (hU : PosUnitsSquare K)
    (hP : ∀ z : 𝓞 K, Indecomp z → ¬ IsUnit z → z ∈ P)
    {z : 𝓞 K} (hz : Indecomp z) (hzP : z ∉ P) : ∃ w : (𝓞 K)ˣ, z = (w : 𝓞 K) ^ 2 := by
  have hu : IsUnit z := by
    by_contra hnu
    exact hzP (hP z hz hnu)
  obtain ⟨v, hv⟩ := hu
  obtain ⟨w, hw⟩ := hU v (hv.symm ▸ hz.1)
  exact ⟨w, by rw [← hv, hw]; simp [sq]⟩

omit [NumberField K] in
/-- Every nonsquare indecomposable belongs to the prime chosen in (Dy)
([KKOY, §5, paragraph fixing `P` after (Dy), p. 9]). -/
theorem nonsquare_indecomp_mem_dyadic_prime (hU : PosUnitsSquare K)
    (hP : ∀ z : 𝓞 K, Indecomp z → ¬ IsUnit z → z ∈ P)
    {z : 𝓞 K} (hz : Indecomp z) (hnsq : ¬ IsSquare z) : z ∈ P := by
  by_contra hzP
  obtain ⟨w, hw⟩ := indecomp_isUnitSquare_of_not_mem_dyadic_prime hU hP hz hzP
  exact hnsq ⟨(w : 𝓞 K), by simpa [sq] using hw⟩

end DyConsequences

/-- If `e_P = 2` and `v_P(t) = 1`, an integer `z = t²/2` of sufficiently small norm is
an indecomposable outside `P`. Under the unit conditions of (Dy) it is a unit square. -/
theorem square_unit_of_half_square_order_one [IsTotallyReal K] {P : Ideal (𝓞 K)} [P.IsPrime]
    (hN : NormSuperadditivity.{u}) (hU : PosUnitsSquare K) (hP0 : P ≠ ⊥)
    (h2 : PowOrder P 2 (2 : 𝓞 K)) (hP : ∀ z : 𝓞 K, Indecomp z → ¬ IsUnit z → z ∈ P)
    {t z : 𝓞 K} (ht : PowOrder P 1 t) (he : 2 * z = t ^ 2) (hz : Pos z)
    (hn : Algebra.norm ℤ z < 2 ^ Module.finrank ℚ K) :
    Indecomp z ∧ PowOrder P 0 z ∧ ∃ w : (𝓞 K)ˣ, z = (w : 𝓞 K) ^ 2 := by
  have hind := hz.indecomp_of_norm_lt hN hn
  obtain ⟨n, hnz⟩ := exists_powOrder hP0 hz.ne_zero
  have h2n := h2.mul hnz hP0
  rw [he] at h2n
  have htt := ht.mul ht hP0
  rw [← sq] at htt
  have hn0 : n = 0 := by have := h2n.unique htt; omega
  subst n
  exact ⟨hind, hnz, indecomp_isUnitSquare_of_not_mem_dyadic_prime hU hP hind
    (PowOrder.zero_iff.mp hnz)⟩

/-- The two shifts `h₊` and `h₋` in [KKOY, proof of Lemma 5.2] are both indecomposable
unit squares. Their defining equalities are stated without division. -/
theorem exists_square_unit_shifts_of_dy [IsTotallyReal K]
    (hN : NormSuperadditivity.{u}) (hsig : UnitSignatureIndex.{u}) (hDy : Dy K) :
    ∃ γ r s : 𝓞 K, ∃ up um : (𝓞 K)ˣ,
      2 * γ = r ^ 2 + s ^ 2 ∧ Indecomp (γ + r * s) ∧ Indecomp (γ - r * s) ∧
      γ + r * s = (up : 𝓞 K) ^ 2 ∧ γ - r * s = (um : 𝓞 K) ^ 2 := by
  obtain ⟨hU, hsum, P, hram, hP⟩ := hDy
  let _ : P.IsPrime := hram.1.1
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact two_ne_zero (Ideal.mem_bot.mp hram.1.2)
  have h3 := (ramificationIndex_eq_two_of_nonsquare_indecomposables hram
    (fun _ hx hns => nonsquare_indecomp_mem_dyadic_prime hU hP hx hns)
    (fun x hx _ => hsum x hx)).2
  obtain ⟨γ, hγind, hγP, hγP2, hmin⟩ := exists_indecomp_min_norm_of_order_one hsig hU P hram
  have hγ1 : PowOrder P 1 γ := ⟨by simpa using hγP, hγP2⟩
  have hγmin : ∀ z : 𝓞 K, Pos z → PowOrder P 1 z → Algebra.norm ℤ γ ≤ Algebra.norm ℤ z :=
    fun z hz horder => hmin z hz (by simpa using horder.1) horder.2
  obtain ⟨r, s, hrs⟩ := hsum γ hγind
  obtain ⟨hr0, hs0, hp, hm⟩ := orders_of_sum_sq hram h3 hγ1 hrs
  have hr : r ≠ 0 := hr0.ne_zero
  have hs : s ≠ 0 := hs0.ne_zero
  have hγN : 0 < Algebra.norm ℤ γ := hγind.1.norm_pos
  -- the elements `h₊ = (r+s)²/2` and `h₋ = (r-s)²/2`
  have hhp : 2 * (γ + r * s) = (r + s) ^ 2 := by linear_combination hrs
  have hhm : 2 * (γ - r * s) = (r - s) ^ 2 := by linear_combination hrs
  have hposp : Pos (γ + r * s) := RamifiedRoot.pos_of_two_mul_eq_sq hp.ne_zero hhp
  have hposm : Pos (γ - r * s) := RamifiedRoot.pos_of_two_mul_eq_sq hm.ne_zero hhm
  have hNp := hposp.norm_pos
  have hNm := hposm.norm_pos
  have hlowp := norm_sq_le_two_pow_mul hP0 hγN hγmin hp hhp (exists_unit_mul_pos hsig hU hp.ne_zero)
  have hlowm := norm_sq_le_two_pow_mul hP0 hγN hγmin hm hhm (exists_unit_mul_pos hsig hU hm.ne_zero)
  have hD : (0 : ℤ) < 2 ^ Module.finrank ℚ K := by positivity
  have hlt := abs_norm_sub_sq_lt hr hs hrs
  rw [map_mul, norm_two] at hlt
  have hprod : (Algebra.norm ℤ (r ^ 2 - s ^ 2)) ^ 2 = (2 ^ Module.finrank ℚ K) ^ 2 *
      (Algebra.norm ℤ (γ + r * s) * Algebra.norm ℤ (γ - r * s)) := by
    have : (r ^ 2 - s ^ 2) ^ 2 = (2 * (γ + r * s)) * (2 * (γ - r * s)) := by
      rw [hhp, hhm]; ring
    rw [← map_pow, this, map_mul, map_mul, map_mul, norm_two]; ring
  obtain ⟨hltp, hltm⟩ := lt_of_norm_bounds hNp hNm hD hγN hlowp hlowm hprod hlt
  have h2 : PowOrder P 2 (2 : 𝓞 K) := ⟨hram.2, h3⟩
  obtain ⟨hip, _, up, hep⟩ := square_unit_of_half_square_order_one hN hU hP0 h2 hP hp hhp hposp hltp
  obtain ⟨him, _, um, hem⟩ := square_unit_of_half_square_order_one hN hU hP0 h2 hP hm hhm hposm hltm
  exact ⟨γ,r,s,up,um,hrs,hip,him,hep,hem⟩

/-- Under (Dy), `2` is the square of an integral element [KKOY, Lemma 5.2]. -/
theorem exists_integral_sqrt_two_of_Dy [IsTotallyReal K]
    (hN : NormSuperadditivity.{u}) (hsig : UnitSignatureIndex.{u}) (hDy : Dy K) :
    ∃ t : 𝓞 K, t ^ 2 = 2 := by
  obtain ⟨γ,r,s,w,_,hrs,_,_,hw,_⟩ := exists_square_unit_shifts_of_dy hN hsig hDy
  refine ⟨(r + s) * ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K), ?_⟩
  have hsq : (r + s) ^ 2 = 2 * ((w : 𝓞 K) * w) := by
    linear_combination -hrs + 2 * hw
  have hww : (w : 𝓞 K) * ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc ((r + s) * ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) ^ 2
      = (r + s) ^ 2 * ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 := by ring
    _ = 2 * (((w : 𝓞 K) * ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) * ((w : 𝓞 K) * ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K))) := by
        rw [hsq]; ring
    _ = 2 := by rw [hww]; ring

/-- **Lemma 5.2**, field form: assume (Dy). Then `√2 ∈ K`. -/
theorem exists_sqrt_two_of_Dy [IsTotallyReal K]
    (hN : NormSuperadditivity.{u}) (hsig : UnitSignatureIndex.{u}) (hDy : Dy K) :
    ∃ t : K, t ^ 2 = 2 := by
  obtain ⟨t, ht⟩ := exists_integral_sqrt_two_of_Dy hN hsig hDy
  refine ⟨(t : K), ?_⟩
  change (algebraMap (𝓞 K) K t) ^ 2 = 2
  rw [← map_pow, ht, map_ofNat]

end Formalization
