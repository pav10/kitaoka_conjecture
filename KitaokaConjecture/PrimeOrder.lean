/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Multiplicity

/-!
# Prime orders of nonzero integers in Dedekind domains

For a prime ideal `P` and `x : R` (`R` Dedekind), `primeOrder P x` is the exponent of `P` in the
factorization of the principal ideal `(x)`; it is the Mathlib `multiplicity P (span {x})`.
For `P` prime and nonzero and `x ≠ 0` it is the manuscript's `v_P(x)` (Section 2).
All lemmas take `(hP : P.IsPrime) (hP0 : P ≠ ⊥)` and nonzero elements where needed.

Main results: `mem_pow_iff_le_primeOrder`, `primeOrder_mul`, `primeOrder_pow`,
`primeOrder_add_of_ne`, `exists_primeOrder_eq_one`, `isUnit_iff_forall_primeOrder_eq_zero`,
`dvd_iff_forall_primeOrder_le`, `span_singleton_eq_iff_forall_primeOrder_eq`,
`span_singleton_eq_of_primeOrder`.
-/

public section

open IsDedekindDomain

namespace Formalization

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The `P`-order of `x`: the exponent of `P` in the ideal factorization of `(x)`.
For `P` a nonzero prime and `x ≠ 0` this is `v_P(x)`. -/
@[expose] noncomputable def primeOrder (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})

variable {P Q : Ideal R} {x y : R} {n : ℕ}

theorem prime_ideal_of_isPrime (hP : P.IsPrime) (hP0 : P ≠ ⊥) : Prime P :=
  Ideal.prime_of_isPrime hP0 hP

theorem finiteMultiplicity_span_singleton (hP : P.IsPrime) (hx : x ≠ 0) :
    FiniteMultiplicity P (Ideal.span {x}) :=
  FiniteMultiplicity.of_not_isUnit (fun h => hP.ne_top (Ideal.isUnit_iff.1 h))
    (by simpa using hx)

/-- `P ^ n ∣ (x) ↔ n ≤ v_P(x)`. -/
theorem pow_dvd_span_singleton_iff (hP : P.IsPrime) (hx : x ≠ 0) :
    P ^ n ∣ Ideal.span {x} ↔ n ≤ primeOrder P x :=
  (finiteMultiplicity_span_singleton hP hx).pow_dvd_iff_le_multiplicity

/-- `x ∈ P ^ n ↔ n ≤ v_P(x)` for `x ≠ 0`. -/
theorem mem_pow_iff_le_primeOrder (hP : P.IsPrime) (hx : x ≠ 0) :
    x ∈ P ^ n ↔ n ≤ primeOrder P x := by
  rw [← pow_dvd_span_singleton_iff hP hx, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

theorem mem_pow_primeOrder (hP : P.IsPrime) (hx : x ≠ 0) : x ∈ P ^ primeOrder P x :=
  (mem_pow_iff_le_primeOrder hP hx).2 le_rfl

theorem notMem_pow_succ_primeOrder (hP : P.IsPrime) (hx : x ≠ 0) :
    x ∉ P ^ (primeOrder P x + 1) := by
  rw [mem_pow_iff_le_primeOrder hP hx]; omega

/-- `x ∈ P ↔ 1 ≤ v_P(x)`. -/
theorem mem_iff_one_le_primeOrder (hP : P.IsPrime) (hx : x ≠ 0) :
    x ∈ P ↔ 1 ≤ primeOrder P x := by
  simpa using mem_pow_iff_le_primeOrder (n := 1) hP hx

theorem primeOrder_eq_zero_iff (hP : P.IsPrime) (hx : x ≠ 0) :
    primeOrder P x = 0 ↔ x ∉ P := by
  rw [mem_iff_one_le_primeOrder hP hx]; omega

/-- `x ∈ P ^ 2 ↔ 2 ≤ v_P(x)` (for `x ≠ 0`). -/
theorem mem_sq_iff_two_le_primeOrder (hP : P.IsPrime) (hx : x ≠ 0) :
    x ∈ P ^ 2 ↔ 2 ≤ primeOrder P x :=
  mem_pow_iff_le_primeOrder hP hx

/-- `v_P(x) = 1 ↔ x ∈ P \ P²`. -/
theorem primeOrder_eq_one_iff (hP : P.IsPrime) (hx : x ≠ 0) :
    primeOrder P x = 1 ↔ x ∈ P ∧ x ∉ P ^ 2 := by
  rw [mem_iff_one_le_primeOrder hP hx, mem_sq_iff_two_le_primeOrder hP hx]; omega

/-- `v_P(x) = n ↔ x ∈ P^n \ P^(n+1)`. -/
theorem primeOrder_eq_iff (hP : P.IsPrime) (hx : x ≠ 0) :
    primeOrder P x = n ↔ x ∈ P ^ n ∧ x ∉ P ^ (n + 1) := by
  rw [mem_pow_iff_le_primeOrder hP hx, mem_pow_iff_le_primeOrder hP hx]; omega

omit [IsDedekindDomain R] in
theorem primeOrder_zero : primeOrder P (0 : R) = 0 := by
  simp [primeOrder]

theorem primeOrder_one (hP : P.IsPrime) : primeOrder P (1 : R) = 0 := by
  rw [primeOrder_eq_zero_iff hP one_ne_zero]
  exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)

/-- `v_P(xy) = v_P(x) + v_P(y)`. -/
theorem primeOrder_mul (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) (hy : y ≠ 0) :
    primeOrder P (x * y) = primeOrder P x + primeOrder P y := by
  unfold primeOrder
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (prime_ideal_of_isPrime hP hP0) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact finiteMultiplicity_span_singleton hP (mul_ne_zero hx hy)

/-- `v_P(x ^ k) = k * v_P(x)`. -/
theorem primeOrder_pow (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) (k : ℕ) :
    primeOrder P (x ^ k) = k * primeOrder P x := by
  induction k with
  | zero => simp [primeOrder_one hP]
  | succ k ih => rw [pow_succ, primeOrder_mul hP hP0 (pow_ne_zero k hx) hx, ih]; ring

theorem primeOrder_sq (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) :
    primeOrder P (x ^ 2) = 2 * primeOrder P x :=
  primeOrder_pow hP hP0 hx 2

theorem primeOrder_eq_zero_of_isUnit (hP : P.IsPrime) (hu : IsUnit x) : primeOrder P x = 0 :=
  (primeOrder_eq_zero_iff hP hu.ne_zero).2 fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

/-- Unit factors do not change the order. -/
theorem primeOrder_mul_of_isUnit (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hu : IsUnit x) (hy : y ≠ 0) :
    primeOrder P (x * y) = primeOrder P y := by
  rw [primeOrder_mul hP hP0 hu.ne_zero hy, primeOrder_eq_zero_of_isUnit hP hu, zero_add]

theorem primeOrder_neg (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) :
    primeOrder P (-x) = primeOrder P x := by
  rw [← neg_one_mul, primeOrder_mul_of_isUnit hP hP0 isUnit_one.neg hx]

/-- Associated elements have the same order. -/
theorem primeOrder_eq_of_associated (hP : P.IsPrime) (hP0 : P ≠ ⊥) (h : Associated x y)
    (hy : y ≠ 0) : primeOrder P x = primeOrder P y := by
  obtain ⟨u, rfl⟩ := h
  rw [primeOrder_mul hP hP0 (left_ne_zero_of_mul hy) u.ne_zero,
    primeOrder_eq_zero_of_isUnit hP u.isUnit, add_zero]

/-- If `x ∣ y` and `y ≠ 0` then `v_P(x) ≤ v_P(y)`. -/
theorem primeOrder_le_of_dvd (hP : P.IsPrime) (hP0 : P ≠ ⊥) (h : x ∣ y) (hy : y ≠ 0) :
    primeOrder P x ≤ primeOrder P y := by
  obtain ⟨z, rfl⟩ := h
  have hx : x ≠ 0 := left_ne_zero_of_mul hy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  rw [primeOrder_mul hP hP0 hx hz]; omega

/-- Ultrametric inequality (all of `x`, `y`, `x + y` nonzero). -/
theorem min_primeOrder_le_primeOrder_add (hP : P.IsPrime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (primeOrder P x) (primeOrder P y) ≤ primeOrder P (x + y) := by
  rw [← mem_pow_iff_le_primeOrder hP hxy]
  refine add_mem ?_ ?_
  · exact Ideal.pow_le_pow_right (min_le_left _ _) (mem_pow_primeOrder hP hx)
  · exact Ideal.pow_le_pow_right (min_le_right _ _) (mem_pow_primeOrder hP hy)

/-- If `v_P(x) < v_P(y)` then `v_P(x + y) = v_P(x)`. -/
theorem primeOrder_add_of_lt (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : primeOrder P x < primeOrder P y) : primeOrder P (x + y) = primeOrder P x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have : x = -y := eq_neg_of_add_eq_zero_left h0
    rw [this, primeOrder_neg hP hP0 hy] at h
    omega
  have h1 := min_primeOrder_le_primeOrder_add hP hx hy hxy
  rw [min_eq_left h.le] at h1
  by_contra hne
  have h2 : primeOrder P x + 1 ≤ primeOrder P (x + y) := by omega
  have hxmem : x ∈ P ^ (primeOrder P x + 1) := by
    have h3 : (x + y) - y ∈ P ^ (primeOrder P x + 1) :=
      sub_mem ((mem_pow_iff_le_primeOrder hP hxy).2 h2)
        ((mem_pow_iff_le_primeOrder hP hy).2 (by omega))
    simpa using h3
  exact notMem_pow_succ_primeOrder hP hx hxmem

/-- Distinct orders: `v_P(x + y) = min (v_P(x), v_P(y))`. -/
theorem primeOrder_add_of_ne (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : primeOrder P x ≠ primeOrder P y) :
    primeOrder P (x + y) = min (primeOrder P x) (primeOrder P y) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [primeOrder_add_of_lt hP hP0 hx hy h, min_eq_left h.le]
  · rw [add_comm, primeOrder_add_of_lt hP hP0 hy hx h, min_eq_right h.le]

/-- `v_P(x - y) = min` for distinct orders. -/
theorem primeOrder_sub_of_ne (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : primeOrder P x ≠ primeOrder P y) :
    primeOrder P (x - y) = min (primeOrder P x) (primeOrder P y) := by
  rw [sub_eq_add_neg, primeOrder_add_of_ne hP hP0 hx (neg_ne_zero.2 hy), primeOrder_neg hP hP0 hy]
  rwa [primeOrder_neg hP hP0 hy]

/-- `P ^ 2 < P` for a nonzero prime `P`. -/
theorem ideal_sq_lt_self (hP : P.IsPrime) (hP0 : P ≠ ⊥) : P ^ 2 < P := by
  simpa using Ideal.pow_succ_lt_pow (P := P) hP0 1

theorem ideal_sq_ne_self (hP : P.IsPrime) (hP0 : P ≠ ⊥) : P ^ 2 ≠ P :=
  (ideal_sq_lt_self hP hP0).ne

/-- A uniformizer: some `x ∈ P \ P²`; equivalently an element of order exactly `1`. -/
theorem exists_mem_ideal_sdiff_sq (hP : P.IsPrime) (hP0 : P ≠ ⊥) : ∃ x ∈ P, x ∉ P ^ 2 := by
  by_contra h
  push Not at h
  exact ideal_sq_ne_self hP hP0 (le_antisymm (ideal_sq_lt_self hP hP0).le h)

theorem exists_primeOrder_eq_one (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ primeOrder P x = 1 := by
  obtain ⟨x, hxP, hx2⟩ := exists_mem_ideal_sdiff_sq hP hP0
  have hx : x ≠ 0 := by rintro rfl; exact hx2 (zero_mem _)
  exact ⟨x, hx, (primeOrder_eq_one_iff hP hx).2 ⟨hxP, hx2⟩⟩

/-- Order `1` means being a uniformizer, i.e. `x ∈ P \ P²`, so `M = P \ P²` consists of
the elements of order `1`. -/
theorem mem_sdiff_sq_iff_primeOrder_eq_one (hP : P.IsPrime) (hx : x ≠ 0) :
    (x ∈ P ∧ x ∉ P ^ 2) ↔ primeOrder P x = 1 :=
  (primeOrder_eq_one_iff hP hx).symm

/-- The order equals the multiplicity of `P` among the normalized prime factors of `(x)`. -/
theorem primeOrder_eq_count_normalizedFactors (hP : P.IsPrime) (hx : x ≠ 0) :
    primeOrder P x = Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {x})) := by
  symm
  have := hP
  refine Ideal.count_normalizedFactors_eq (n := primeOrder P x) ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]; exact mem_pow_primeOrder hP hx
  · rw [Ideal.span_singleton_le_iff_mem]; exact notMem_pow_succ_primeOrder hP hx

/-- Compatibility with Mathlib's adic integer valuation. -/
theorem intValuation_eq_exp_neg_primeOrder (v : HeightOneSpectrum R) (hx : x ≠ 0) :
    v.intValuation x = WithZero.exp (-(primeOrder v.asIdeal x : ℤ)) :=
  v.intValuation_eq_exp_neg_multiplicity hx

/-! ### Normalized additive valuation on the fraction field -/

section FractionField

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- [KKOY, §2] The normalized additive valuation `v_P : Kˣ → ℤ`. The negative
logarithm converts Mathlib's multiplicative adic valuation to the additive
convention in which a uniformizer has value `1`. -/
@[expose] noncomputable def normalizedPrimeValuation (v : HeightOneSpectrum R) (x : Kˣ) : ℤ :=
  -WithZero.log (v.valuation K (x : K))

/-- The additive value recovers the multiplicative valuation on nonzero inputs. -/
theorem exp_neg_normalizedPrimeValuation (v : HeightOneSpectrum R) (x : Kˣ) :
    WithZero.exp (-normalizedPrimeValuation v x) = v.valuation K (x : K) := by
  rw [normalizedPrimeValuation, neg_neg]
  exact WithZero.exp_log ((v.valuation K).ne_zero_iff.mpr x.ne_zero)

/-- [KKOY, §2] Normalization: the values on `Kˣ` fill `ℤ`. -/
theorem normalizedPrimeValuation_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (normalizedPrimeValuation (K := K) v) := by
  intro n
  obtain ⟨x, hx⟩ := v.valuation_surjective K (WithZero.exp (-n))
  have hx0 : x ≠ 0 := (v.valuation K).ne_zero_iff.mp (by rw [hx]; exact WithZero.exp_ne_zero)
  refine ⟨Units.mk0 x hx0, ?_⟩
  change -WithZero.log (v.valuation K x) = n
  rw [hx, WithZero.log_exp, neg_neg]

/-- On nonzero integers, `v_P` is the exponent of `P` in the principal ideal.
In particular, for a dyadic prime of a number field, the index `e_P = v_P(2)`
is `primeOrder P 2`. -/
theorem normalizedPrimeValuation_eq_primeOrder (v : HeightOneSpectrum R) (hx : x ≠ 0) :
    normalizedPrimeValuation v
      (Units.mk0 (algebraMap R K x) (by
        simpa only [map_zero] using (IsFractionRing.injective R K).ne hx)) =
      (primeOrder v.asIdeal x : ℤ) := by
  change -WithZero.log (v.valuation K (algebraMap R K x)) = _
  rw [v.valuation_of_algebraMap, intValuation_eq_exp_neg_primeOrder v hx,
    WithZero.log_exp, neg_neg]

end FractionField

/-! ### Divisibility, units, principal ideals -/

/-- Divisibility of nonzero elements is detected by orders at all nonzero primes. -/
theorem dvd_iff_forall_primeOrder_le (hx : x ≠ 0) (hy : y ≠ 0) :
    x ∣ y ↔ ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → primeOrder P x ≤ primeOrder P y := by
  constructor
  · intro h P hP hP0
    exact primeOrder_le_of_dvd hP hP0 h hy
  · intro h
    rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (by simpa using hx) (by simpa using hy), Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
    · have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor a ha
      have haP : a.IsPrime := Ideal.isPrime_of_prime hprime
      rw [← primeOrder_eq_count_normalizedFactors haP hx,
        ← primeOrder_eq_count_normalizedFactors haP hy]
      exact h a haP hprime.ne_zero
    · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _

/-- Principal ideal equality is detected by orders at all nonzero primes. -/
theorem span_singleton_eq_iff_forall_primeOrder_eq (hx : x ≠ 0) (hy : y ≠ 0) :
    Ideal.span {x} = Ideal.span {y} ↔
      ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → primeOrder P x = primeOrder P y := by
  rw [Ideal.span_singleton_eq_span_singleton]
  constructor
  · intro h P hP hP0
    exact primeOrder_eq_of_associated hP hP0 h hy
  · intro h
    have h1 := (dvd_iff_forall_primeOrder_le hx hy).2 fun P hP hP0 => (h P hP hP0).le
    have h2 := (dvd_iff_forall_primeOrder_le hy hx).2 fun P hP hP0 => (h P hP hP0).ge
    exact associated_of_dvd_dvd h1 h2

theorem associated_iff_forall_primeOrder_eq (hx : x ≠ 0) (hy : y ≠ 0) :
    Associated x y ↔
      ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → primeOrder P x = primeOrder P y := by
  rw [← span_singleton_eq_iff_forall_primeOrder_eq hx hy, Ideal.span_singleton_eq_span_singleton]

/-- A nonzero element is a unit iff its order is `0` at every nonzero prime. -/
theorem isUnit_iff_forall_primeOrder_eq_zero (hx : x ≠ 0) :
    IsUnit x ↔ ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → primeOrder P x = 0 := by
  rw [isUnit_iff_dvd_one, dvd_iff_forall_primeOrder_le hx one_ne_zero]
  refine forall_congr' fun P => forall_congr' fun hP => forall_congr' fun _ => ?_
  rw [primeOrder_one hP]; omega

/-- If `x` is a nonunit nonzero element, some nonzero prime has order `≥ 1` at `x`. -/
theorem exists_prime_primeOrder_pos (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ∃ P : Ideal R, P.IsPrime ∧ P ≠ ⊥ ∧ 1 ≤ primeOrder P x := by
  by_contra h
  push Not at h
  exact hu ((isUnit_iff_forall_primeOrder_eq_zero hx).2 fun P hP hP0 => by
    have := h P hP hP0; omega)

/-- A nonzero element `x` with order `1` at `P` and order `0` at every other nonzero prime
generates `P`. -/
theorem span_singleton_eq_of_primeOrder (hP : P.IsPrime) (_hP0 : P ≠ ⊥) (hx : x ≠ 0)
    (h1 : primeOrder P x = 1)
    (h0 : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → Q ≠ P → primeOrder Q x = 0) :
    Ideal.span {x} = P := by
  have hxP : x ∈ P := (mem_iff_one_le_primeOrder hP hx).2 h1.ge
  have hx2 : x ∉ P ^ 2 := ((primeOrder_eq_one_iff hP hx).1 h1).2
  have hle : P ≤ Ideal.span {x} → Ideal.span {x} = P := fun h =>
    le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 hxP) h
  have hdvd : P ∣ Ideal.span {x} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hxP)
  obtain ⟨J, hJ⟩ := hdvd
  have hxPJ : x ∈ P * J := by
    rw [← hJ]; exact Ideal.mem_span_singleton_self x
  by_cases hJtop : J = ⊤
  · rw [hJ, hJtop, Ideal.mul_top]
  · exfalso
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJtop
    have hPJJ : P * J ≤ J := Ideal.mul_le_right
    have hxJ : x ∈ J := hPJJ hxPJ
    have hxM : x ∈ M := hJM hxJ
    have hMP0 : M ≠ ⊥ := by
      rintro rfl
      exact hx (by simpa using hxM)
    have hMP : M = P := by
      by_contra hne
      have h00 : primeOrder M x = 0 := h0 M hM.isPrime hMP0 hne
      have h11 : 1 ≤ primeOrder M x := (mem_iff_one_le_primeOrder hM.isPrime hx).1 hxM
      omega
    rw [hMP] at hJM
    have hsq : P * J ≤ P ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mono_right hJM
    exact hx2 (hsq hxPJ)

end Formalization
