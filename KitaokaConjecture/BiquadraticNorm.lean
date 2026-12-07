/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The degree-four norm obstruction to `√3` and `√5` -/

public section

open NumberField Polynomial IntermediateField Module

namespace Formalization

/-- Lemma 2.1 of [KKOY], in the form used: a totally positive integer of norm `< 2^d`
is indecomposable. Taken as an upstream hypothesis. -/
@[expose] def NormCriterion (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ x : 𝓞 K, Pos x → (Algebra.norm ℤ x).natAbs < 2 ^ finrank ℚ K → Indecomp x

/-- Conclusion of Proposition 6.2 of [KKOY]: every indecomposable is a unit. -/
@[expose] def IndecompAreUnits (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ x : 𝓞 K, Indecomp x → IsUnit x

section Rational

lemma not_rat_sq_eq_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro h
  have : IsSquare ((3 : ℕ) : ℚ) := ⟨q, by push_cast; rw [← h]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨r, hr⟩ := this
  have : r ≤ 15 := by nlinarith
  interval_cases r <;> omega

lemma not_rat_sq_eq_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have : IsSquare ((5 : ℕ) : ℚ) := ⟨q, by push_cast; rw [← h]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨r, hr⟩ := this
  have : r ≤ 15 := by nlinarith
  interval_cases r <;> omega

lemma not_rat_sq_eq_fifteen (q : ℚ) : q ^ 2 ≠ 15 := by
  intro h
  have : IsSquare ((15 : ℕ) : ℚ) := ⟨q, by push_cast; rw [← h]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨r, hr⟩ := this
  have : r ≤ 15 := by nlinarith
  interval_cases r <;> omega

end Rational

section Coordinates

variable {K : Type*} [Field K] [CharZero K] {t5 : K}

/-- `1` and `√5` are linearly independent over `ℚ`. -/
lemma rat_coords_eq_zero (h5 : t5 ^ 2 = 5) {a b : ℚ} (h : (a : K) + b * t5 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  exfalso
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb
  have ht : t5 = -(a / b : ℚ) := by
    push_cast
    field_simp
    linear_combination h
  have : ((a / b) ^ 2 : ℚ) = 5 := by
    have h2 : (((a / b) ^ 2 : ℚ) : K) = ((5 : ℚ) : K) := by
      push_cast
      have : (a : K) / b = -t5 := by rw [ht]; push_cast; ring
      rw [this]; linear_combination h5
    exact_mod_cast h2
  exact not_rat_sq_eq_five _ this

/-- Every element of `ℚ(√5)` has the form `a + b √5`. -/
lemma mem_adjoin_sqrt_five (h5 : t5 ^ 2 = 5) {x : K} (hx : x ∈ (ℚ⟮t5⟯ : IntermediateField ℚ K)) :
    ∃ a b : ℚ, x = a + b * t5 := by
  have hint : IsIntegral ℚ t5 := ⟨X ^ 2 - C 5, monic_X_pow_sub_C _ (by decide), by simp [h5]⟩
  have hx' : x ∈ Algebra.adjoin ℚ ({t5} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, 1, by simp [hy]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    refine ⟨a * c + 5 * b * d, a * d + b * c, ?_⟩
    push_cast
    linear_combination (b * d : K) * h5

/-- `√3` does not lie in `ℚ(√5)`. -/
lemma sqrt_three_not_mem {t3 : K} (h3 : t3 ^ 2 = 3) (h5 : t5 ^ 2 = 5) :
    t3 ∉ (ℚ⟮t5⟯ : IntermediateField ℚ K) := by
  intro hmem
  obtain ⟨a, b, hab⟩ := mem_adjoin_sqrt_five h5 hmem
  have hsq : ((a ^ 2 + 5 * b ^ 2 - 3 : ℚ) : K) + ((2 * a * b : ℚ) : K) * t5 = 0 := by
    push_cast
    linear_combination h3 - (b ^ 2 : K) * h5 - (t3 + a + b * t5) * hab
  obtain ⟨h1, h2⟩ := rat_coords_eq_zero h5 hsq
  have hab0 : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp (show 2 * a * b = 0 from h2) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr h
  rcases hab0 with rfl | rfl
  · apply not_rat_sq_eq_fifteen (5 * b)
    nlinarith
  · apply not_rat_sq_eq_three a
    nlinarith

end Coordinates

section Norm

variable {K : Type*} [Field K] [NumberField K] {t3 t5 : K}

/-- `ℚ(√5)` has degree two. -/
lemma finrank_adjoin_sqrt_five (h5 : t5 ^ 2 = 5) :
    finrank ℚ (ℚ⟮t5⟯ : IntermediateField ℚ K) = 2 := by
  have hi : Irreducible (X ^ 2 - C (5 : ℚ)) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    exact not_rat_sq_eq_five b hb
  have hm : X ^ 2 - C (5 : ℚ) = minpoly ℚ t5 :=
    minpoly.eq_of_irreducible_of_monic hi (by simp [h5]) (monic_X_pow_sub_C _ (by decide))
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral t5), ← hm,
    Polynomial.natDegree_X_pow_sub_C]

/-- The relative norm from `K` to `ℚ(√5)` of `√3 + √5`, computed through the tower
`ℚ(√5) ⊂ ℚ(√5)(√3+√5) ⊂ K`. -/
lemma norm_relative_sqrt_three_add_sqrt_five (h3 : t3 ^ 2 = 3) (h5 : t5 ^ 2 = 5) :
    Algebra.norm (ℚ⟮t5⟯ : IntermediateField ℚ K) (t3 + t5) =
      (2 : (ℚ⟮t5⟯ : IntermediateField ℚ K)) ^
        finrank (IntermediateField.adjoin (ℚ⟮t5⟯ : IntermediateField ℚ K) {t3 + t5}) K ∧
    finrank (ℚ⟮t5⟯ : IntermediateField ℚ K) (IntermediateField.adjoin
      (ℚ⟮t5⟯ : IntermediateField ℚ K) {t3 + t5}) = 2 := by
  set F : IntermediateField ℚ K := ℚ⟮t5⟯ with hF
  set y : K := t3 + t5 with hy
  set g : F := AdjoinSimple.gen ℚ t5 with hg
  have hgK : (g : K) = t5 := rfl
  have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  let P : F[X] := X ^ 2 + C (-(2 * g)) * X + C 2
  have hPm : P.Monic := by unfold P; monicity!
  have hPd : P.natDegree = 2 := by unfold P; compute_degree!
  have hP : aeval y P = 0 := by
    simp only [P, map_add, map_pow, aeval_X, map_mul, aeval_C, map_neg, map_ofNat]
    have hga : algebraMap F K g = t5 := rfl
    rw [hga, hy]
    linear_combination h3 - h5
  have hyF : y ∉ (algebraMap F K).range := by
    rintro ⟨f, hf⟩
    apply sqrt_three_not_mem h3 h5
    have : t3 = (f : K) - t5 := by
      rw [show (algebraMap F K f) = (f : K) from rfl] at hf
      rw [hf, hy]; ring
    rw [this]
    exact sub_mem f.2 (mem_adjoin_simple_self ℚ t5)
  have hdeg : 2 ≤ (minpoly F y).natDegree := by
    have h1 : (minpoly F y).natDegree ≠ 1 := fun h => hyF (minpoly.natDegree_eq_one_iff.mp h)
    have h0 := minpoly.natDegree_pos hint
    omega
  have hmin : minpoly F y = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPm
      (minpoly.dvd F y hP) (by omega)).symm
  have hrank : finrank F (IntermediateField.adjoin F {y}) = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hPd]
  refine ⟨?_, hrank⟩
  rw [Algebra.norm_eq_norm_adjoin F y]
  congr 1
  have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (IntermediateField.adjoin.powerBasis hint)
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmin,
    IntermediateField.adjoin.powerBasis_dim, hmin, hPd] at this
  rw [this]
  simp [P]

/-- The absolute norm of `√3 + √5` is `4 ^ (d / 4)`, where `d = [K : ℚ]`. -/
lemma norm_rat_sqrt_three_add_sqrt_five (h3 : t3 ^ 2 = 3) (h5 : t5 ^ 2 = 5) :
    ∃ m : ℕ, Algebra.norm ℚ (t3 + t5) = 4 ^ m ∧ finrank ℚ K = 4 * m := by
  obtain ⟨hnorm, hrank⟩ := norm_relative_sqrt_three_add_sqrt_five h3 h5
  set F : IntermediateField ℚ K := ℚ⟮t5⟯ with hF
  set m := finrank (IntermediateField.adjoin F {t3 + t5}) K with hm
  refine ⟨m, ?_, ?_⟩
  · rw [← Algebra.norm_norm (R := ℚ) (S := F) (a := t3 + t5), hnorm, map_pow]
    have h2 : (2 : F) = algebraMap ℚ F 2 := by simp
    rw [h2, Algebra.norm_algebraMap, finrank_adjoin_sqrt_five h5]
    norm_num
  · rw [← Module.finrank_mul_finrank ℚ F K,
      ← Module.finrank_mul_finrank F (IntermediateField.adjoin F {t3 + t5}) K,
      finrank_adjoin_sqrt_five h5, hrank, hm]
    ring

end Norm

section Main

/-- The sign computation of the manuscript: `(1 + b)/2 * (a + b) > 0` whenever
`a² = 3`, `b² = 5`. -/
lemma real_sign_computation {a b : ℝ} (ha : a ^ 2 = 3) (hb : b ^ 2 = 5) :
    0 < (1 + b) / 2 * (a + b) := by
  have hab : |a| < |b| := sq_lt_sq.mp (by rw [ha, hb]; norm_num)
  rcases lt_or_gt_of_ne (show b ≠ 0 by rintro rfl; norm_num at hb) with hneg | hpos
  · rw [abs_of_neg hneg] at hab
    have h1 : b < -2 := by nlinarith
    have h2 : a + b < 0 := by linarith [neg_abs_le a, abs_lt.mp hab]
    nlinarith
  · rw [abs_of_pos hpos] at hab
    have h1 : 2 < b := by nlinarith
    have h2 : 0 < a + b := by linarith [neg_abs_le a, abs_lt.mp hab]
    nlinarith

variable {K : Type*} [Field K] [NumberField K]

/-- The norm obstruction in [KKOY, proof of Theorem 6.3, p. 10] needs only the
indecomposability criterion of Lemma 2.1 and that every indecomposable is a unit. -/
theorem not_sqrt_three_and_sqrt_five_of_norm_criterion (hl21 : NormCriterion K)
    (hunits : IndecompAreUnits K) :
    ¬ ∃ t3 t5 : K, t3 ^ 2 = 3 ∧ t5 ^ 2 = 5 := by
  rintro ⟨t3, t5, h3, h5⟩
  have hI3 : IsIntegral ℤ t3 := ⟨X ^ 2 - C 3, monic_X_pow_sub_C _ (by decide), by simp [h3]⟩
  have hI5 : IsIntegral ℤ t5 := ⟨X ^ 2 - C 5, monic_X_pow_sub_C _ (by decide), by simp [h5]⟩
  have hIφ : IsIntegral ℤ ((1 + t5) / 2) := by
    refine ⟨X ^ 2 - X - 1, by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    linear_combination (1 / 4 : K) * h5
  let a3 : 𝓞 K := ⟨t3, hI3⟩
  let a5 : 𝓞 K := ⟨t5, hI5⟩
  let φ : 𝓞 K := ⟨(1 + t5) / 2, hIφ⟩
  let ξ : 𝓞 K := φ * (a3 + a5)
  have hξK : (ξ : K) = (1 + t5) / 2 * (t3 + t5) := rfl
  have hφunit : IsUnit φ := by
    refine ⟨⟨φ, φ - 1, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (1 + t5) / 2 * ((1 + t5) / 2 - 1) = 1
      linear_combination (1 / 4 : K) * h5
    · apply Subtype.ext
      change ((1 + t5) / 2 - 1) * ((1 + t5) / 2) = 1
      linear_combination (1 / 4 : K) * h5
  have hpos : Pos ξ := by
    intro σ
    rw [hξK]
    have ha : (σ t3) ^ 2 = 3 := by
      have := congrArg σ h3
      rwa [map_pow, map_ofNat] at this
    have hb : (σ t5) ^ 2 = 5 := by
      have := congrArg σ h5
      rwa [map_pow, map_ofNat] at this
    have := real_sign_computation ha hb
    simpa only [map_mul, map_add, map_div₀, map_one, map_ofNat] using this
  obtain ⟨m, hm, hd⟩ := norm_rat_sqrt_three_add_sqrt_five h3 h5
  have hny : Algebra.norm ℤ (a3 + a5) = 4 ^ m := by
    have := Algebra.coe_norm_int (a3 + a5)
    have h' : ((Algebra.norm ℤ (a3 + a5) : ℤ) : ℚ) = 4 ^ m := by
      rw [this]; exact hm
    exact_mod_cast h'
  have hnφ : (Algebra.norm ℤ φ).natAbs = 1 := by
    exact Int.isUnit_iff_natAbs_eq.mp (hφunit.map (Algebra.norm ℤ))
  have hnξ : (Algebra.norm ℤ ξ).natAbs = 4 ^ m := by
    change (Algebra.norm ℤ (φ * (a3 + a5))).natAbs = _
    rw [map_mul, Int.natAbs_mul, hnφ, hny]
    simp
  have hm1 : 1 ≤ m := by
    have : 0 < finrank ℚ K := finrank_pos
    omega
  have hlt : (Algebra.norm ℤ ξ).natAbs < 2 ^ finrank ℚ K := by
    rw [hnξ, hd, pow_mul]
    calc 4 ^ m < (2 ^ 4) ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = _ := rfl
  have hind := hl21 ξ hpos hlt
  have hunit := hunits ξ hind
  have := Int.isUnit_iff_natAbs_eq.mp (hunit.map (Algebra.norm ℤ))
  rw [hnξ] at this
  have h4 : 1 < 4 ^ m := Nat.one_lt_pow (by omega) (by norm_num)
  omega

/-- Under (Sq), Lemma 2.1 and Proposition 6.2 exclude simultaneous square roots of three
and five [KKOY, proof of Theorem 6.3, p. 10]. -/
theorem not_sqrt_three_and_sqrt_five (hSq : SquareOrHalfSquares K)
    (hl21 : NormCriterion K) (hp62 : SquareOrHalfSquares K → IndecompAreUnits K) :
    ¬ ∃ t3 t5 : K, t3 ^ 2 = 3 ∧ t5 ^ 2 = 5 :=
  not_sqrt_three_and_sqrt_five_of_norm_criterion hl21 (hp62 hSq)

end Main

end Formalization
