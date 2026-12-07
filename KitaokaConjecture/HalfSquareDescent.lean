/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.PrimeOrder
public import KitaokaConjecture.Indecomposable
public import KitaokaConjecture.SquareResidues
public import Mathlib.NumberTheory.NumberField.Units.Basic

/-!
# Square classes of totally positive units and descent for nonunit indecomposables

Lemma 6.1 and Proposition 6.2 of [KKOY, §6].

Everything is proved from the lower-level results of the earlier sections.  The only external
inputs are the two literature statements `NormSuperadditivity` (behind Lemma 2.1) and
`UnitSignatureIndex` (the index of the unit signature group, [KKK, Lemma 3.10(a)]).

* Lemma 2.1 enters through `Pos.indecomp_of_norm_lt` (`hN : NormSuperadditivity`).
* Lemma 3.2 is `indecomp_of_sq_div`, Lemma 3.4(a) is `traceMinimal_indecomp`, Lemma 3.6 is
  `no_traceMinimal_half_square_of_mem_sq`, Lemma 3.7(b) is `exists_indecomp_min_norm_of_order_one`
  and Lemma 5.1 is `ramificationIndex_eq_two_of_nonsquare_indecomposables`.
* The sign corrections of §2 are `exists_unit_mul_pos` (case `U⁺ = U²`) and
  `exists_unit_mul_mul_pos` (case `|U⁺/U²| = 2`: the signatures of units form an index two
  subgroup of `{±1}^d`, so the product of two cosets outside it lies in it).
-/

public section

open NumberField IsDedekindDomain

namespace Formalization

universe u

namespace Descent

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-! ### Elementary facts about `2` and units -/

omit [IsTotallyReal K] in
theorem ringOfIntegers_two_ne_zero : (2 : 𝓞 K) ≠ 0 := by
  intro h
  have h' : ((2 : 𝓞 K) : K) = 0 := by simp [h]
  have h2 : ((2 : 𝓞 K) : K) = 2 := by norm_cast
  rw [h2] at h'
  exact two_ne_zero h'

omit [IsTotallyReal K] in
theorem isUnit_iff_isUnit_norm (x : 𝓞 K) : IsUnit x ↔ IsUnit (Algebra.norm ℤ x) := by
  have h : (((RingOfIntegers.norm ℚ x : 𝓞 ℚ)) : ℚ) = (Algebra.norm ℤ x : ℚ) := by
    rw [RingOfIntegers.coe_norm, Algebra.coe_norm_int]
  rw [NumberField.isUnit_iff_norm, Int.isUnit_iff, h]
  constructor
  · intro h1
    have : |Algebra.norm ℤ x| = 1 := by exact_mod_cast h1
    rcases abs_eq (zero_le_one) |>.1 this with h | h <;> simp [h]
  · rintro (h | h) <;> simp [h]

omit [IsTotallyReal K] in
theorem norm_two_eq : Algebra.norm ℤ (2 : 𝓞 K) = 2 ^ Module.finrank ℚ K := by
  have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K) (2 : ℤ)
  rw [← NumberField.RingOfIntegers.rank K]
  simpa using h

omit [IsTotallyReal K] in
theorem two_le_two_pow_finrank : (2 : ℤ) ≤ 2 ^ Module.finrank ℚ K := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd

omit [IsTotallyReal K] in
theorem not_isUnit_two : ¬ IsUnit (2 : 𝓞 K) := by
  intro h
  rw [isUnit_iff_isUnit_norm, norm_two_eq, Int.isUnit_iff] at h
  have := two_le_two_pow_finrank (K := K)
  omega

omit [NumberField K] [IsTotallyReal K] in
theorem unit_of_isSquare {u : (𝓞 K)ˣ} (h : IsSquare (u : 𝓞 K)) : u ∈ unitSquares K := by
  obtain ⟨x, hx⟩ := h
  have hx1 : IsUnit x := isUnit_iff_exists_inv.2 ⟨x * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K), by
    rw [← mul_assoc, ← hx, Units.mul_inv]⟩
  refine ⟨hx1.unit, ?_⟩
  ext
  simp [sq, hx]

omit [NumberField K] [IsTotallyReal K] in
theorem pos_of_two_mul {β : 𝓞 K} (h : Pos (2 * β)) : Pos β := fun σ => by
  have h1 := h σ
  have e : ((2 * β : 𝓞 K) : K) = 2 * (β : K) := by
    have h2 := map_mul (algebraMap (𝓞 K) K) 2 β
    rw [map_ofNat] at h2
    exact h2
  rw [e, map_mul, map_ofNat] at h1
  linarith

omit [NumberField K] [IsTotallyReal K] in
/-- A totally positive element divisible by `2` is decomposable. -/
theorem not_two_dvd_of_indecomp {α : 𝓞 K} (hα : Indecomp α) : ¬ (2 : 𝓞 K) ∣ α := by
  rintro ⟨β, rfl⟩
  have hβ : Pos β := pos_of_two_mul hα.1
  exact hα.2 β β hβ hβ (by ring)

omit [IsTotallyReal K] in
theorem dyadic_ne_bot {P : Ideal (𝓞 K)} (hP : Dyadic P) : P ≠ ⊥ := by
  rintro rfl
  have : (2 : 𝓞 K) = 0 := by simpa using hP.2
  exact ringOfIntegers_two_ne_zero this

omit [IsTotallyReal K] in
theorem exists_dyadic : ∃ P : Ideal (𝓞 K), Dyadic P := by
  have h : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_two
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  exact ⟨M, hM.isPrime, hle (Ideal.mem_span_singleton_self _)⟩

omit [IsTotallyReal K] in
theorem ne_zero_of_two_mul_eq {α y : 𝓞 K} (hα : α ≠ 0) (h : 2 * α = y * y) : y ≠ 0 := by
  rintro rfl
  have h0 : 2 * α = 0 := by simpa using h
  exact hα ((mul_eq_zero.1 h0).resolve_left ringOfIntegers_two_ne_zero)

omit [IsTotallyReal K] in
theorem h_ne_zero {ε : (𝓞 K)ˣ} {h : 𝓞 K} (hh : h ^ 2 = 2 * (ε : 𝓞 K)) : h ≠ 0 := by
  rintro rfl
  have : (2 : 𝓞 K) * ε = 0 := by rw [← hh]; ring
  exact mul_ne_zero ringOfIntegers_two_ne_zero ε.ne_zero this

omit [IsTotallyReal K] in
/-- `P`-adic order of `2` when `h² = 2ε`: `ord_P 2 = 2 ord_P h`. -/
theorem primeOrder_two_eq_of_sq {ε : (𝓞 K)ˣ} {h : 𝓞 K} (hh : h ^ 2 = 2 * (ε : 𝓞 K))
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    primeOrder P (2 : 𝓞 K) = 2 * primeOrder P h := by
  have := primeOrder_pow hP hP0 (h_ne_zero hh) 2
  rw [hh, primeOrder_mul hP hP0 ringOfIntegers_two_ne_zero ε.ne_zero,
    primeOrder_eq_zero_of_isUnit hP ε.isUnit] at this
  omega

/-! ### Lemma 6.1 -/

theorem posUnit_sq_or_half (hN : NormSuperadditivity.{u}) (hSq : SquareOrHalfSquares K)
    {u : (𝓞 K)ˣ} (hu : Pos (u : 𝓞 K)) : IsSquare (u : 𝓞 K) ∨ IsSquare (2 * (u : 𝓞 K)) := by
  apply hSq
  apply hu.indecomp_of_norm_lt hN
  rw [norm_unit_eq_one_of_pos u hu]
  have := two_le_two_pow_finrank (K := K)
  omega

omit [IsTotallyReal K] in
/-- Two totally positive units that are half-squares have a product in `U²`. -/
theorem mul_mem_unitSquares_of_half {u v : (𝓞 K)ˣ} {x y : 𝓞 K}
    (hx : 2 * (u : 𝓞 K) = x * x) (hy : 2 * (v : 𝓞 K) = y * y) : u * v ∈ unitSquares K := by
  have hdvd : (2 : 𝓞 K) ^ 2 ∣ (x * y) ^ 2 := ⟨(u : 𝓞 K) * v, by
    calc (x * y) ^ 2 = (x * x) * (y * y) := by ring
      _ = (2 * u) * (2 * v) := by rw [hx, hy]
      _ = 2 ^ 2 * (u * v) := by ring⟩
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (two_ne_zero)).1 hdvd
  have hw2 : w * w = (u : 𝓞 K) * v := by
    have h4 : (4 : 𝓞 K) * (w * w) = 4 * ((u : 𝓞 K) * v) := by
      calc (4 : 𝓞 K) * (w * w) = (2 * w) * (2 * w) := by ring
        _ = (x * y) * (x * y) := by rw [← hw]
        _ = (x * x) * (y * y) := by ring
        _ = (2 * u) * (2 * v) := by rw [hx, hy]
        _ = 4 * (u * v) := by ring
    have h40 : (4 : 𝓞 K) ≠ 0 := by
      have : (4 : 𝓞 K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero ringOfIntegers_two_ne_zero ringOfIntegers_two_ne_zero
    exact mul_left_cancel₀ h40 h4
  have hw1 : IsUnit w := isUnit_iff_exists_inv.2 ⟨w * (((u * v)⁻¹ : (𝓞 K)ˣ) : 𝓞 K), by
    rw [← mul_assoc, hw2]
    exact_mod_cast Units.mul_inv (u * v)⟩
  refine ⟨hw1.unit, ?_⟩
  ext
  simp [sq, hw2]

/-- **Lemma 6.1, first assertion.**  Under (Sq), the relative index of `U²` in `U⁺` divides `2`. -/
theorem relIndex_dvd_two (hN : NormSuperadditivity.{u}) (hSq : SquareOrHalfSquares K) :
    (unitSquares K).relIndex (posUnits K) ∣ 2 := by
  rw [Subgroup.relIndex_dvd_two_iff]
  by_cases hle : posUnits K ≤ unitSquares K
  · exact ⟨1, (posUnits K).one_mem, fun b hb => Or.inr (hle hb)⟩
  · obtain ⟨ε, hε, hεn⟩ := SetLike.not_le_iff_exists.1 hle
    refine ⟨ε, hε, fun b hb => ?_⟩
    by_cases hbs : b ∈ unitSquares K
    · exact Or.inr hbs
    · left
      have hb2 : IsSquare (2 * (b : 𝓞 K)) :=
        (posUnit_sq_or_half hN hSq hb).resolve_left fun h => hbs (unit_of_isSquare h)
      have hε2 : IsSquare (2 * (ε : 𝓞 K)) :=
        (posUnit_sq_or_half hN hSq hε).resolve_left fun h => hεn (unit_of_isSquare h)
      obtain ⟨x, hx⟩ := hb2
      obtain ⟨y, hy⟩ := hε2
      exact mul_mem_unitSquares_of_half hx hy

theorem relIndex_ne_zero (hN : NormSuperadditivity.{u}) (hSq : SquareOrHalfSquares K) :
    (unitSquares K).relIndex (posUnits K) ≠ 0 := by
  intro h
  have := relIndex_dvd_two hN hSq
  rw [h] at this
  exact absurd (zero_dvd_iff.1 this) (by norm_num)

theorem relIndex_eq_one_or_two (hN : NormSuperadditivity.{u}) (hSq : SquareOrHalfSquares K) :
    (unitSquares K).relIndex (posUnits K) = 1 ∨ (unitSquares K).relIndex (posUnits K) = 2 := by
  have h1 := relIndex_dvd_two hN hSq
  have h0 := relIndex_ne_zero hN hSq
  have hle := Nat.le_of_dvd (by norm_num) h1
  omega

/-- **Lemma 6.1(a)**: there is `h ∈ 𝓞 K` with `h² = 2ε`, and every prime has even order at `2`,
indeed `ord_P 2 = 2 ord_P h`. -/
theorem exists_square_root_of_twice_nonsquare_unit (hN : NormSuperadditivity.{u}) (hSq : SquareOrHalfSquares K)
    {ε : (𝓞 K)ˣ} (hε : Pos (ε : 𝓞 K)) (hεn : ε ∉ unitSquares K) :
    ∃ h : 𝓞 K, h ^ 2 = 2 * (ε : 𝓞 K) ∧
      ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → primeOrder P (2 : 𝓞 K) = 2 * primeOrder P h := by
  obtain ⟨h, hh⟩ :=
    (posUnit_sq_or_half hN hSq hε).resolve_left fun h => hεn (unit_of_isSquare h)
  have hh' : h ^ 2 = 2 * (ε : 𝓞 K) := by rw [sq, ← hh]
  exact ⟨h, hh', fun P hP hP0 => primeOrder_two_eq_of_sq hh' hP hP0⟩

omit [IsTotallyReal K] in
/-- **Lemma 6.1(b)**: with `ε ∈ U⁺ \ U²` and `h² = 2ε`, every indecomposable has the form
`x²` or `ε x²` with `x ∈ 𝓞 K`. -/
theorem square_or_unit_times_square (hSq : SquareOrHalfSquares K) {ε : (𝓞 K)ˣ} {h : 𝓞 K}
    (hh : h ^ 2 = 2 * (ε : 𝓞 K)) {α : 𝓞 K} (hα : Indecomp α) :
    (∃ x : 𝓞 K, α = x ^ 2) ∨ ∃ x : 𝓞 K, α = (ε : 𝓞 K) * x ^ 2 := by
  rcases hSq α hα with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨x, by rw [hx, sq]⟩
  · right
    have hdvd : h ^ 2 ∣ y ^ 2 := ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α, by
      calc y ^ 2 = 2 * α := by rw [sq, ← hy]
        _ = (2 * (ε : 𝓞 K)) * ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α := by
          rw [mul_assoc (2 : 𝓞 K), Units.mul_inv, mul_one]
        _ = h ^ 2 * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α) := by rw [hh]; ring⟩
    obtain ⟨t, ht⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (two_ne_zero)).1 hdvd
    refine ⟨t, ?_⟩
    have h2 : (2 : 𝓞 K) * α = 2 * ((ε : 𝓞 K) * t ^ 2) := by
      calc (2 : 𝓞 K) * α = y * y := hy
        _ = (h * t) * (h * t) := by rw [← ht]
        _ = h ^ 2 * t ^ 2 := by ring
        _ = 2 * ((ε : 𝓞 K) * t ^ 2) := by rw [hh]; ring
    exact mul_left_cancel₀ ringOfIntegers_two_ne_zero h2

/-! ### Signature corrections (§2) -/

omit [NumberField K] [IsTotallyReal K] in
/-- If the signature of `z` is the signature of a unit, some unit makes `z` totally positive. -/
theorem exists_unit_mul_pos_of_signature_mem {z : 𝓞 K} (hz : z ≠ 0)
    (h : (fun σ : K →+* ℝ => signOf (σ (z : K))) ∈ (unitSignature K).range) :
    ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * z) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨η, fun σ => ?_⟩
  have h' : signOf (σ ((η : 𝓞 K) : K)) = signOf (σ (z : K)) := congrFun hη σ
  have := pos_mul_of_signOf_eq (embedding_unit_ne_zero η σ)
    (embedding_ne_zero_of_ne_zero hz σ) h'
  simpa using this

omit [NumberField K] [IsTotallyReal K] in
/-- The signature of a product of nonzero integers is the product of the signatures. -/
theorem signature_mul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun σ : K →+* ℝ => signOf (σ ((x * y : 𝓞 K) : K))) =
      (fun σ : K →+* ℝ => signOf (σ (x : K))) * (fun σ : K →+* ℝ => signOf (σ (y : K))) := by
  funext σ
  have e : ((x * y : 𝓞 K) : K) = (x : K) * (y : K) := by norm_cast
  simp only [Pi.mul_apply]
  rw [e, map_mul]
  exact signOf_mul (embedding_ne_zero_of_ne_zero hx σ) (embedding_ne_zero_of_ne_zero hy σ)

/-- **Signature correction when `|U⁺/U²| = 2`** (§2): the signatures of units form an index two
subgroup of `{±1}^d` ([KKK, Lemma 3.10(a)] via `UnitSignatureIndex`), so if neither `x` nor `y`
can be made totally positive by a unit, then `xy` can. -/
theorem exists_unit_mul_mul_pos (hsig : UnitSignatureIndex.{u})
    (hcount : (unitSquares K).relIndex (posUnits K) = 2) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hnx : ¬ ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * x))
    (hny : ¬ ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * y)) :
    ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * (x * y)) := by
  have hidx : (unitSignature K).range.index = 2 := (hsig K).trans hcount
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.1 hidx
  set G := (unitSignature K).range with hG
  set sx : (K →+* ℝ) → ℤˣ := fun σ => signOf (σ (x : K)) with hsx
  set sy : (K →+* ℝ) → ℤˣ := fun σ => signOf (σ (y : K)) with hsy
  have hsxG : sx ∉ G := fun h => hnx (exists_unit_mul_pos_of_signature_mem hx h)
  have hsyG : sy ∉ G := fun h => hny (exists_unit_mul_pos_of_signature_mem hy h)
  have hxa : sx * a ∈ G := by
    rcases ha sx with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hsxG
  have hya : sy * a ∈ G := by
    rcases ha sy with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hsyG
  have haG : a ∉ G := fun h => hsxG (by
    have := G.mul_mem hxa (G.inv_mem h)
    simpa using this)
  have haa : a * a ∈ G := by
    rcases ha a with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 haG
  have hprod : sx * sy ∈ G := by
    have h1 := G.mul_mem (G.mul_mem hxa hya) (G.inv_mem haa)
    have e : sx * a * (sy * a) * (a * a)⁻¹ = sx * sy := by
      rw [mul_inv_eq_iff_eq_mul]
      ac_rfl
    rwa [e] at h1
  rw [← signature_mul hx hy] at hprod
  exact exists_unit_mul_pos_of_signature_mem (mul_ne_zero hx hy) hprod

/-! ### Proposition 6.2, case `U⁺ = U²` -/

/-- In the case `U⁺ = U²`, 2 is unramified: no dyadic prime has `2 ∈ P²`. -/
theorem two_not_mem_sq_of_posUnitsSquare (hsig : UnitSignatureIndex.{u})
    (hSq : SquareOrHalfSquares K) (hK : PosUnitsSquare K) {P : Ideal (𝓞 K)} (hP : Dyadic P) :
    (2 : 𝓞 K) ∉ P ^ 2 := by
  intro h2
  have hR : RamifiedAtTwo P := ⟨hP, h2⟩
  have hPp := hP.1
  have hP0 := dyadic_ne_bot hP
  obtain ⟨γ, hγ, hγP, hγP2, -⟩ := exists_indecomp_min_norm_of_order_one hsig hK P hR
  have hγ0 := hγ.1.ne_zero
  have hordγ : primeOrder P γ = 1 := by
    have h1 : 1 ≤ primeOrder P γ := (mem_iff_one_le_primeOrder hPp hγ0).1 hγP
    have h2' : ¬ 2 ≤ primeOrder P γ := fun h => hγP2 ((mem_pow_iff_le_primeOrder hPp hγ0).2 h)
    omega
  have hnsq : ¬ IsSquare γ := by
    rintro ⟨r, rfl⟩
    have hr : r ∈ P := (hPp.mem_or_mem hγP).elim id id
    exact hγP2 (by rw [pow_two]; exact Ideal.mul_mem_mul hr hr)
  obtain ⟨y, hy⟩ := (hSq γ hγ).resolve_left hnsq
  have hy0 := ne_zero_of_two_mul_eq hγ0 hy
  have hord : primeOrder P 2 + primeOrder P γ = primeOrder P y + primeOrder P y := by
    rw [← primeOrder_mul hPp hP0 ringOfIntegers_two_ne_zero hγ0, hy,
      primeOrder_mul hPp hP0 hy0 hy0]
  have h2ord : 2 ≤ primeOrder P 2 :=
    (mem_pow_iff_le_primeOrder hPp ringOfIntegers_two_ne_zero).1 h2
  have h23 : (2 : 𝓞 K) ∈ P ^ 3 :=
    (mem_pow_iff_le_primeOrder hPp ringOfIntegers_two_ne_zero).2 (by omega)
  refine (ramificationIndex_eq_two_of_nonsquare_indecomposables hR (fun α hα hαsq => ?_)
    (fun α hα hαsq => ?_)).2 h23
  · have hα0 := hα.1.ne_zero
    obtain ⟨y', hy'⟩ := (hSq α hα).resolve_left hαsq
    have hy0' := ne_zero_of_two_mul_eq hα0 hy'
    have hord' : primeOrder P 2 + primeOrder P α = primeOrder P y' + primeOrder P y' := by
      rw [← primeOrder_mul hPp hP0 ringOfIntegers_two_ne_zero hα0, hy',
        primeOrder_mul hPp hP0 hy0' hy0']
    exact (mem_iff_one_le_primeOrder hPp hα0).2 (by omega)
  · obtain ⟨y', hy'⟩ := (hSq α hα).resolve_left hαsq
    exact ⟨y', 0, by rw [hy']; ring⟩

/-- In the case `U⁺ = U²` every indecomposable is a square. -/
theorem indecomp_isSquare_of_posUnitsSquare (hsig : UnitSignatureIndex.{u})
    (hSq : SquareOrHalfSquares K) (hK : PosUnitsSquare K) {α : 𝓞 K} (hα : Indecomp α) :
    IsSquare α := by
  by_contra hnsq
  have hα0 := hα.1.ne_zero
  obtain ⟨y, hy⟩ := (hSq α hα).resolve_left hnsq
  have hy0 := ne_zero_of_two_mul_eq hα0 hy
  refine not_two_dvd_of_indecomp hα
    ((dvd_iff_forall_primeOrder_le ringOfIntegers_two_ne_zero hα0).2 fun P hP hP0 => ?_)
  by_cases h2 : (2 : 𝓞 K) ∈ P
  · have hdy : Dyadic P := ⟨hP, h2⟩
    have hnot := two_not_mem_sq_of_posUnitsSquare hsig hSq hK hdy
    have h1 : 1 ≤ primeOrder P (2 : 𝓞 K) :=
      (mem_iff_one_le_primeOrder hP ringOfIntegers_two_ne_zero).1 h2
    have h2' : ¬ 2 ≤ primeOrder P (2 : 𝓞 K) := fun h =>
      hnot ((mem_pow_iff_le_primeOrder hP ringOfIntegers_two_ne_zero).2 h)
    have hord : primeOrder P 2 + primeOrder P α = primeOrder P y + primeOrder P y := by
      rw [← primeOrder_mul hP hP0 ringOfIntegers_two_ne_zero hα0, hy,
        primeOrder_mul hP hP0 hy0 hy0]
    omega
  · rw [(primeOrder_eq_zero_iff hP ringOfIntegers_two_ne_zero).2 h2]
    exact Nat.zero_le _

/-- Step 1 of Proposition 6.2, case `U⁺ = U²`. -/
theorem decomposition_of_posUnitsSquare (hsig : UnitSignatureIndex.{u})
    (hSq : SquareOrHalfSquares K) (hK : PosUnitsSquare K) {α : 𝓞 K} (hα : Indecomp α) :
    ∃ u : (𝓞 K)ˣ, Pos (u : 𝓞 K) ∧ ∃ (r : 𝓞 K) (η : (𝓞 K)ˣ),
      α = (u : 𝓞 K) * r ^ 2 ∧ Pos ((η : 𝓞 K) * r) := by
  obtain ⟨r, hr⟩ := indecomp_isSquare_of_posUnitsSquare hsig hSq hK hα
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hα.1.ne_zero (by simpa using hr)
  obtain ⟨η, hη⟩ := exists_unit_mul_pos hsig hK hr0
  exact ⟨1, by simpa using (Pos.one : Pos (1 : 𝓞 K)), r, η, by rw [hr]; simp [sq], hη⟩

/-! ### Proposition 6.2, case `|U⁺/U²| = 2` -/

theorem primeOrder_even_of_indecomp (hSq : SquareOrHalfSquares K) {ε : (𝓞 K)ˣ} {h : 𝓞 K}
    (hh : h ^ 2 = 2 * (ε : 𝓞 K)) {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    {α : 𝓞 K} (hα : Indecomp α) : ∃ k : ℕ, primeOrder P α = 2 * k := by
  have hα0 := hα.1.ne_zero
  rcases square_or_unit_times_square hSq hh hα with ⟨x, hx⟩ | ⟨x, hx⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hα0 (by simpa using hx)
    exact ⟨primeOrder P x, by rw [hx, primeOrder_pow hP hP0 hx0]⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hα0 (by simpa using hx)
    refine ⟨primeOrder P x, ?_⟩
    rw [hx, primeOrder_mul hP hP0 ε.ne_zero (pow_ne_zero 2 hx0),
      primeOrder_eq_zero_of_isUnit hP ε.isUnit, primeOrder_pow hP hP0 hx0]
    omega

/-- Step `p62_B1`: for a dyadic prime `P`, `v_P(h) = 1`, hence `e_P = 2`.  This is the argument
with the `S_P`-minimal element `x = ε r² = (hr)²/2` and Lemma 3.6. -/
theorem primeOrder_h_eq_one (hSq : SquareOrHalfSquares K)
    {ε : (𝓞 K)ˣ} {h : 𝓞 K} (hh : h ^ 2 = 2 * (ε : 𝓞 K))
    {P : Ideal (𝓞 K)} (hP : Dyadic P) : primeOrder P h = 1 := by
  have hPp := hP.1
  have hP0 := dyadic_ne_bot hP
  have hh0 := h_ne_zero hh
  have hord2 := primeOrder_two_eq_of_sq hh hPp hP0
  have h1 : 1 ≤ primeOrder P (2 : 𝓞 K) :=
    (mem_iff_one_le_primeOrder hPp ringOfIntegers_two_ne_zero).1 hP.2
  by_contra hne
  have hge2 : 2 ≤ primeOrder P h := by omega
  have hhP2 : h ∈ P ^ 2 := (mem_pow_iff_le_primeOrder hPp hh0).2 hge2
  have h2P2 : (2 : 𝓞 K) ∈ P ^ 2 :=
    (mem_pow_iff_le_primeOrder hPp ringOfIntegers_two_ne_zero).2 (by omega)
  have hR : RamifiedAtTwo P := ⟨hP, h2P2⟩
  have hS1 : (1 : K) ∈ squareResidueSubgroup P hR.2 := one_mem_squareResidueSubgroup hR.2
  have hSne : ¬ ∀ z : 𝓞 K, (z : K) ∈ squareResidueSubgroup P hR.2 :=
    not_forall_mem_squareResidueSubgroup hR
  obtain ⟨x, hx⟩ := exists_traceMinimal hS1 hSne
  have hxind := traceMinimal_indecomp hS1 hSne hx
  have hxS : (x : K) ∉ squareResidueSubgroup P hR.2 := hx.2.1
  have hxnsq : ¬ IsSquare x := fun hsq => hxS (isSquare_mem_squareResidueSubgroup hR.2 hsq)
  obtain ⟨r, hr⟩ := (square_or_unit_times_square hSq hh hxind).resolve_left (by
    rintro ⟨r, hr⟩
    exact hxnsq ⟨r, by rw [hr, sq]⟩)
  -- the subgroup `G = {ε t² mod P²}`
  let G : AddSubgroup (𝓞 K ⧸ P ^ 2) :=
    { carrier := {q | ∃ t : 𝓞 K, q = Ideal.Quotient.mk (P ^ 2) ((ε : 𝓞 K) * t ^ 2)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, ?_⟩
        rw [← map_add, Ideal.Quotient.eq]
        have e : (ε : 𝓞 K) * a ^ 2 + ε * b ^ 2 - ε * (a + b) ^ 2 = (-(ε * (a * b))) * 2 := by
          ring
        rw [e]
        exact Ideal.mul_mem_left _ _ h2P2
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        rw [← map_neg, Ideal.Quotient.eq]
        have e : -((ε : 𝓞 K) * a ^ 2) - ε * a ^ 2 = (-(ε * a ^ 2)) * 2 := by ring
        rw [e]
        exact Ideal.mul_mem_left _ _ h2P2 }
  have hG1 : Ideal.Quotient.mk (P ^ 2) 1 ∉ G := by
    rintro ⟨t, ht⟩
    rw [Ideal.Quotient.eq] at ht
    have htP : t ∉ P := fun htP => by
      have h1P : (1 : 𝓞 K) ∈ P := by
        have e : (1 : 𝓞 K) = (1 - ε * t ^ 2) + ε * t ^ 2 := by ring
        rw [e]
        exact P.add_mem (Ideal.pow_le_self (by norm_num) ht)
          (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem P htP 2 (by norm_num)))
      exact hPp.ne_top ((Ideal.eq_top_iff_one P).2 h1P)
    have hmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPp hP0
    have hsup : P ⊔ Ideal.span {t} = ⊤ := by
      apply hmax.out.2
      refine lt_of_le_of_ne le_sup_left fun heq => htP ?_
      exact (Ideal.span_singleton_le_iff_mem P).1 (by rw [heq]; exact le_sup_right)
    have hcop : IsCoprime P (Ideal.span {t}) := Ideal.isCoprime_iff_sup_eq.2 hsup
    have hcop2 : P ^ 2 ⊔ Ideal.span {t} = ⊤ := Ideal.isCoprime_iff_sup_eq.1 hcop.pow_left
    have h1mem : (1 : 𝓞 K) ∈ P ^ 2 ⊔ Ideal.span {t} := by rw [hcop2]; trivial
    obtain ⟨p, hp, c, hc, hpc⟩ := Submodule.mem_sup.1 h1mem
    obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton'.1 hc
    have hdiff : (ε : 𝓞 K) - t' ^ 2 ∈ P ^ 2 := by
      have e : (ε : 𝓞 K) - t' ^ 2 = ε * (p * (1 + t' * t)) - t' ^ 2 * (1 - ε * t ^ 2) := by
        linear_combination (-((ε : 𝓞 K) * (1 + t' * t))) * hpc
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hp))
        (Ideal.mul_mem_left _ _ ht)
    apply hxS
    refine (mem_squareResidueSubgroup_iff hR.2 x).2 ⟨t' * r, ?_⟩
    have e : x - (t' * r) ^ 2 = ((ε : 𝓞 K) - t' ^ 2) * r ^ 2 := by rw [hr]; ring
    rw [e]
    exact Ideal.mul_mem_right _ _ hdiff
  have hG : ∀ α : 𝓞 K, Indecomp α → ¬ IsSquare α → Ideal.Quotient.mk (P ^ 2) α ∈ G := by
    intro α hα hαsq
    rcases square_or_unit_times_square hSq hh hα with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact absurd ⟨t, by rw [ht, sq]⟩ hαsq
    · exact ⟨t, by rw [ht]⟩
  refine no_traceMinimal_half_square_of_mem_sq hR G hG1 hG ⟨x, h * r, ?_, ?_, hx⟩
  · exact Ideal.mul_mem_right _ _ hhP2
  · rw [hr, mul_pow, hh]; ring

/-- No unit has the same signature as `h`, where `h² = 2ε`. -/
theorem no_unit_pos_mul_h (hN : NormSuperadditivity.{u}) (hSq : SquareOrHalfSquares K)
    {ε : (𝓞 K)ˣ} {h : 𝓞 K} (hh : h ^ 2 = 2 * (ε : 𝓞 K)) :
    ¬ ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * h) := by
  rintro ⟨η, hη⟩
  have hD := two_le_two_pow_finrank (K := K)
  have hNη := Int.isUnit_iff.1 ((isUnit_iff_isUnit_norm (η : 𝓞 K)).1 η.isUnit)
  have hNε := Int.isUnit_iff.1 ((isUnit_iff_isUnit_norm (ε : 𝓞 K)).1 ε.isUnit)
  have hNh : (Algebra.norm ℤ h) ^ 2 =
      2 ^ Module.finrank ℚ K * Algebra.norm ℤ (ε : 𝓞 K) := by
    rw [← map_pow, hh, map_mul, norm_two_eq]
  have hNε1 : Algebra.norm ℤ (ε : 𝓞 K) = 1 := by
    rcases hNε with h' | h'
    · exact h'
    · exfalso
      rw [h'] at hNh
      nlinarith [sq_nonneg (Algebra.norm ℤ h)]
  have hn : (Algebra.norm ℤ ((η : 𝓞 K) * h)) ^ 2 = 2 ^ Module.finrank ℚ K := by
    rw [map_mul, mul_pow, hNh, hNε1]
    rcases hNη with h' | h' <;> simp [h']
  have hindec : Indecomp ((η : 𝓞 K) * h) := by
    apply hη.indecomp_of_norm_lt hN
    by_contra hge
    push Not at hge
    nlinarith
  obtain ⟨P, hP⟩ := exists_dyadic (K := K)
  have hord1 := primeOrder_h_eq_one hSq hh hP
  obtain ⟨k, hk⟩ := primeOrder_even_of_indecomp hSq hh hP.1 (dyadic_ne_bot hP) hindec
  rw [primeOrder_mul hP.1 (dyadic_ne_bot hP) η.ne_zero (h_ne_zero hh),
    primeOrder_eq_zero_of_isUnit hP.1 η.isUnit, hord1] at hk
  omega

theorem decomposition_of_relIndex_two (hN : NormSuperadditivity.{u})
    (hsig : UnitSignatureIndex.{u}) (hSq : SquareOrHalfSquares K)
    (hcount : (unitSquares K).relIndex (posUnits K) = 2) {ε : (𝓞 K)ˣ} (hε : Pos (ε : 𝓞 K))
    {h : 𝓞 K} (hh : h ^ 2 = 2 * (ε : 𝓞 K)) {α : 𝓞 K} (hα : Indecomp α) :
    ∃ u : (𝓞 K)ˣ, Pos (u : 𝓞 K) ∧ ∃ (r : 𝓞 K) (η : (𝓞 K)ˣ),
      α = (u : 𝓞 K) * r ^ 2 ∧ Pos ((η : 𝓞 K) * r) := by
  have hα0 := hα.1.ne_zero
  have hh0 := h_ne_zero hh
  obtain ⟨u, hu, r, hr⟩ : ∃ u : (𝓞 K)ˣ, Pos (u : 𝓞 K) ∧ ∃ r : 𝓞 K, α = (u : 𝓞 K) * r ^ 2 := by
    rcases square_or_unit_times_square hSq hh hα with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨1, by simpa using (Pos.one : Pos (1 : 𝓞 K)), x, by simpa using hx⟩
    · exact ⟨ε, hε, x, hx⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hα0 (by simpa using hr)
  have hex : ∃ η : (𝓞 K)ˣ, Pos ((η : 𝓞 K) * r) := by
    by_contra hno
    obtain ⟨η, hη⟩ := exists_unit_mul_mul_pos hsig hcount hh0 hr0
      (no_unit_pos_mul_h hN hSq hh) hno
    have hw : (η ^ 2 * u⁻¹ : (𝓞 K)ˣ) ∈ posUnits K :=
      (posUnits K).mul_mem (unitSquares_le_posUnits ⟨η, rfl⟩) ((posUnits K).inv_mem hu)
    have hZ : Indecomp (((η ^ 2 * u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α) := hα.unit_mul hw
    have hApos : Pos (h ^ 2) := by rw [hh]; exact Pos.two.mul hε
    have hAB : h ^ 2 * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 2 := by
      rw [hh, mul_assoc, Units.mul_inv, mul_one]
    have hAZ : h ^ 2 * (((η ^ 2 * u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α) = ((η : 𝓞 K) * (h * r)) ^ 2 := by
      have hui : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) * u = 1 := Units.inv_mul u
      rw [hr]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      linear_combination (h ^ 2 * (η : 𝓞 K) ^ 2 * r ^ 2) * hui
    have hY := indecomp_of_sq_div hη hApos hAB hAZ hZ
    have hmain : (2 : 𝓞 K) ∣ α := by
      refine (dvd_iff_forall_primeOrder_le ringOfIntegers_two_ne_zero hα0).2
        fun P hP hP0 => ?_
      by_cases h2 : (2 : 𝓞 K) ∈ P
      · have hdy : Dyadic P := ⟨hP, h2⟩
        have hord1 := primeOrder_h_eq_one hSq hh hdy
        have hord2 := primeOrder_two_eq_of_sq hh hP hP0
        obtain ⟨k, hk⟩ := primeOrder_even_of_indecomp hSq hh hP hP0 hY
        rw [primeOrder_mul hP hP0 η.ne_zero (mul_ne_zero hh0 hr0),
          primeOrder_eq_zero_of_isUnit hP η.isUnit,
          primeOrder_mul hP hP0 hh0 hr0, hord1] at hk
        have hα' : primeOrder P α = 2 * primeOrder P r := by
          rw [hr, primeOrder_mul hP hP0 u.ne_zero (pow_ne_zero 2 hr0),
            primeOrder_eq_zero_of_isUnit hP u.isUnit, primeOrder_pow hP hP0 hr0]
          omega
        omega
      · rw [(primeOrder_eq_zero_iff hP ringOfIntegers_two_ne_zero).2 h2]
        exact Nat.zero_le _
    exact not_two_dvd_of_indecomp hα hmain
  obtain ⟨η, hη⟩ := hex
  exact ⟨u, hu, r, η, hr, hη⟩

/-! ### The final descent step -/

/-- Step `p62_end`: if every indecomposable is `u r²` with `u ∈ U⁺` and `η r ≻ 0` for a unit `η`,
then every indecomposable is a unit (minimal norm argument). -/
theorem isUnit_of_decomposition
    (H : ∀ α : 𝓞 K, Indecomp α → ∃ u : (𝓞 K)ˣ, Pos (u : 𝓞 K) ∧ ∃ (r : 𝓞 K) (η : (𝓞 K)ˣ),
      α = (u : 𝓞 K) * r ^ 2 ∧ Pos ((η : 𝓞 K) * r)) :
    ∀ α : 𝓞 K, Indecomp α → IsUnit α := by
  suffices key : ∀ n : ℕ, ∀ α : 𝓞 K, (Algebra.norm ℤ α).natAbs = n → Indecomp α → IsUnit α from
    fun α hα => key _ α rfl hα
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α hn hα
  by_contra hnu
  obtain ⟨u, hu, r, η, hαr, hηr⟩ := H α hα
  have hα0 := hα.1.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hα0 (by simpa using hαr)
  have hw : (η ^ 2 * u⁻¹ : (𝓞 K)ˣ) ∈ posUnits K :=
    (posUnits K).mul_mem (unitSquares_le_posUnits ⟨η, rfl⟩) ((posUnits K).inv_mem hu)
  have hZ : Indecomp (((η ^ 2 * u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α) := hα.unit_mul hw
  have hsq : (1 : 𝓞 K) * (((η ^ 2 * u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α) = ((η : 𝓞 K) * r) ^ 2 := by
    have hui : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) * u = 1 := Units.inv_mul u
    rw [hαr]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination ((η : 𝓞 K) ^ 2 * r ^ 2) * hui
  have hY : Indecomp ((η : 𝓞 K) * r) :=
    indecomp_of_sq_div hηr Pos.one (by norm_num : (1 : 𝓞 K) * 2 = 2) hsq hZ
  have hrnu : ¬ IsUnit r := fun hr => hnu (by
    rw [hαr]; exact u.isUnit.mul (hr.pow 2))
  have hηrnu : ¬ IsUnit ((η : 𝓞 K) * r) := fun h => hrnu (isUnit_of_mul_isUnit_right h)
  have hNu : (Algebra.norm ℤ (u : 𝓞 K)).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.1 ((isUnit_iff_isUnit_norm _).1 u.isUnit)
  have hNη : (Algebra.norm ℤ (η : 𝓞 K)).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.1 ((isUnit_iff_isUnit_norm _).1 η.isUnit)
  have hn1 : (Algebra.norm ℤ α).natAbs = (Algebra.norm ℤ r).natAbs ^ 2 := by
    rw [hαr, map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, hNu, one_mul]
  have hn2 : (Algebra.norm ℤ ((η : 𝓞 K) * r)).natAbs = (Algebra.norm ℤ r).natAbs := by
    rw [map_mul, Int.natAbs_mul, hNη, one_mul]
  have hm0 : (Algebra.norm ℤ r).natAbs ≠ 0 := by
    intro h0
    exact hr0 (Algebra.norm_eq_zero_iff.1 (Int.natAbs_eq_zero.1 h0))
  have hm1 : (Algebra.norm ℤ r).natAbs ≠ 1 := fun h1 =>
    hrnu ((isUnit_iff_isUnit_norm r).2 (Int.isUnit_iff_natAbs_eq.2 h1))
  have hlt : (Algebra.norm ℤ r).natAbs < n := by
    rw [← hn, hn1]
    have : 2 ≤ (Algebra.norm ℤ r).natAbs := by omega
    nlinarith
  exact hηrnu (ih _ hlt ((η : 𝓞 K) * r) hn2 hY)

end Descent

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

/-- **Proposition 6.2.**  Assume every indecomposable is a square or a half-square.  Then every
indecomposable is a unit.  (The condition `K ≠ ℚ` of (Sq) is not needed.)  The external inputs
are the norm superadditivity behind Lemma 2.1 and the index of the unit signature group. -/
theorem indecomp_isUnit_of_squareOrHalfSquares (hN : NormSuperadditivity.{u})
    (hsig : UnitSignatureIndex.{u}) (hSq : SquareOrHalfSquares K) :
    ∀ α : 𝓞 K, Indecomp α → IsUnit α := by
  refine Descent.isUnit_of_decomposition fun α hα => ?_
  rcases Descent.relIndex_eq_one_or_two hN hSq with h1 | h2
  · have hK : PosUnitsSquare K := posUnitsSquare_iff.2 (Subgroup.relIndex_eq_one.1 h1)
    exact Descent.decomposition_of_posUnitsSquare hsig hSq hK hα
  · have hnle : ¬ posUnits K ≤ unitSquares K := fun hle =>
      by simp [Subgroup.relIndex_eq_one.2 hle] at h2
    obtain ⟨ε, hε, hεn⟩ := SetLike.not_le_iff_exists.1 hnle
    obtain ⟨h, hh, -⟩ := Descent.exists_square_root_of_twice_nonsquare_unit hN hSq (mem_posUnits.1 hε) hεn
    exact Descent.decomposition_of_relIndex_two hN hsig hSq h2 (mem_posUnits.1 hε) hh hα

/-- There are at most two totally positive unit square classes under (Sq). In the
index-two case a representative `ε` of the nonidentity class has `2ε = h²`, all
dyadic ramification indices are even, and each indecomposable is a square or is `ε`
times a square [KKOY, Lemma 6.1]. -/
theorem unit_square_classes_of_halfSquares (hN : NormSuperadditivity.{u})
    (hSq : NonrationalHalfSquareField K) :
    (unitSquares K).relIndex (posUnits K) ≤ 2 ∧
    ((unitSquares K).relIndex (posUnits K) = 2 → ∀ ε : (𝓞 K)ˣ,
      ε ∈ posUnits K → ε ∉ unitSquares K →
      (∃ h : 𝓞 K, h ^ 2 = 2 * (ε : 𝓞 K)) ∧
      (∀ P : Ideal (𝓞 K), Dyadic P → Even (primeOrder P (2 : 𝓞 K))) ∧
      ∀ x : 𝓞 K, Indecomp x → (∃ r : 𝓞 K, x = r ^ 2) ∨ ∃ r : 𝓞 K, x = (ε : 𝓞 K) * r ^ 2) := by
  constructor
  · rcases Descent.relIndex_eq_one_or_two hN hSq.2 with h | h <;> omega
  · intro _ ε hp hns
    obtain ⟨h, hh, hv⟩ := Descent.exists_square_root_of_twice_nonsquare_unit hN hSq.2 hp hns
    refine ⟨⟨h, hh⟩, fun P hP => ?_, fun _ hx => Descent.square_or_unit_times_square hSq.2 hh hx⟩
    exact ⟨primeOrder P h, by rw [hv P hP.1 (Descent.dyadic_ne_bot hP), two_mul]⟩

end Formalization
