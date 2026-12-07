/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Units of the exceptional real quadratic fields `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)`

The integral models for the three fields have explicit fundamental units. We compute
their conjugates, signs, norms and power traces for the cases of [KKOY, §§4–6].
-/

public section

open NumberField

namespace Formalization

universe u

namespace QuadUnits

/-! ## Generic theory in `ℤ[ω]`, `ω² = a + bω` -/

section Generic

variable {a b : ℤ}

/-- Evaluation of `ℤ[ω]`, `ω² = a + bω`, at a real root `r` of `X² = a + bX`. -/
@[expose] def evalRoot (r : ℝ) (hr : r * r = (a : ℝ) + b * r) : QuadraticAlgebra ℤ a b →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * r
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' x y := by simp [add_mul]; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-((x.im : ℝ) * y.im)) * hr

theorem evalRoot_apply (r : ℝ) (hr : r * r = (a : ℝ) + b * r) (x : QuadraticAlgebra ℤ a b) :
    evalRoot r hr x = x.re + x.im * r := rfl

theorem evalRoot_injective {r : ℝ} (hr : r * r = (a : ℝ) + b * r) (hirr : Irrational r) :
    Function.Injective (evalRoot r hr) := by
  intro x y hxy
  rw [evalRoot_apply, evalRoot_apply] at hxy
  have him : x.im = y.im := by
    by_contra hne
    have hne' : ((y.im : ℝ) - x.im) ≠ 0 := by
      intro h
      apply hne
      have : (y.im : ℝ) = x.im := by linarith
      exact_mod_cast this.symm
    apply hirr
    refine ⟨((x.re - y.re : ℤ) : ℚ) / ((y.im - x.im : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hne']
    linear_combination hxy
  have hre : x.re = y.re := by
    rw [him] at hxy
    have : (x.re : ℝ) = y.re := by linarith
    exact_mod_cast this
  exact QuadraticAlgebra.ext hre him

/-- Two real roots of `X² = a + bX`, the first irrational. -/
structure RealRootData (a b : ℤ) where
  rp : ℝ
  rm : ℝ
  sum_eq : rp + rm = (b : ℝ)
  mul_eq : rp * rm = -(a : ℝ)
  irrational_rp : Irrational rp
  rm_lt : rm < rp

namespace RealRootData

variable (R : RealRootData a b)

theorem rp_sq : R.rp * R.rp = (a : ℝ) + b * R.rp := by
  linear_combination R.rp * R.sum_eq - R.mul_eq

theorem rm_sq : R.rm * R.rm = (a : ℝ) + b * R.rm := by
  linear_combination R.rm * R.sum_eq - R.mul_eq

/-- The real embedding sending `ω` to the larger root. -/
@[expose] def evalP : QuadraticAlgebra ℤ a b →+* ℝ := evalRoot R.rp R.rp_sq

/-- The real embedding sending `ω` to the smaller root. -/
@[expose] def evalM : QuadraticAlgebra ℤ a b →+* ℝ := evalRoot R.rm R.rm_sq

theorem evalP_apply (x : QuadraticAlgebra ℤ a b) : R.evalP x = x.re + x.im * R.rp := rfl

theorem evalM_apply (x : QuadraticAlgebra ℤ a b) : R.evalM x = x.re + x.im * R.rm := rfl

theorem evalP_injective : Function.Injective R.evalP :=
  evalRoot_injective _ R.irrational_rp

theorem evalP_mul_evalM (x : QuadraticAlgebra ℤ a b) :
    R.evalP x * R.evalM x = (x.norm : ℝ) := by
  rw [evalP_apply, evalM_apply, QuadraticAlgebra.norm_def]
  push_cast
  linear_combination ((x.re : ℝ) * x.im) * R.sum_eq + ((x.im : ℝ) * x.im) * R.mul_eq

/-- Total positivity of an element of `ℤ[ω]`: positive under both real embeddings. -/
@[expose] def IsPos (x : QuadraticAlgebra ℤ a b) : Prop := 0 < R.evalP x ∧ 0 < R.evalM x

end RealRootData

theorem hom_zpow (f : QuadraticAlgebra ℤ a b →+* ℝ) (ε : (QuadraticAlgebra ℤ a b)ˣ) (n : ℤ) :
    f ((ε ^ n : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b) = f ε ^ n := by
  have := congrArg (fun v : ℝˣ => (v : ℝ))
    (map_zpow (Units.map (f : QuadraticAlgebra ℤ a b →* ℝ)) ε n)
  rw [Units.val_zpow_eq_zpow_val] at this
  exact this

namespace RealRootData

variable (R : RealRootData a b)

/-- The descent argument: a unit `ε` with `ε > 1` and no unit strictly between `1` and `ε`
generates all units up to sign. -/
theorem units_eq_pm_zpow (ε : (QuadraticAlgebra ℤ a b)ˣ) (h1 : 1 < R.evalP ε)
    (hmin : ∀ u : (QuadraticAlgebra ℤ a b)ˣ, 1 < R.evalP u → R.evalP ε ≤ R.evalP u)
    (u : (QuadraticAlgebra ℤ a b)ˣ) : ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n := by
  have core : ∀ v : (QuadraticAlgebra ℤ a b)ˣ, 0 < R.evalP v → ∃ n : ℤ, v = ε ^ n := by
    intro v hv
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hv h1
    have hc : 0 < R.evalP ε ^ n := zpow_pos (by linarith) n
    obtain ⟨w, hw⟩ : ∃ w : (QuadraticAlgebra ℤ a b)ˣ, w = v * ε ^ (-n) := ⟨_, rfl⟩
    have hρw : R.evalP w = R.evalP v * (R.evalP ε ^ n)⁻¹ := by
      rw [hw, Units.val_mul, map_mul, hom_zpow, zpow_neg]
    have hge : 1 ≤ R.evalP w := by
      rw [hρw, ← div_eq_mul_inv, le_div_iff₀ hc]; linarith
    have hlt : R.evalP w < R.evalP ε := by
      rw [hρw, ← div_eq_mul_inv, div_lt_iff₀ hc]
      have : R.evalP ε ^ (n + 1) = R.evalP ε ^ n * R.evalP ε := zpow_add_one₀ (by linarith) n
      linarith
    have hw1 : w = 1 := by
      have h : R.evalP w = 1 := by
        by_contra hne
        have : 1 < R.evalP w := lt_of_le_of_ne hge (Ne.symm hne)
        linarith [hmin w this]
      apply Units.ext
      apply R.evalP_injective
      rw [h]; simp
    refine ⟨n, ?_⟩
    have : v = w * ε ^ n := by
      rw [hw, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [this, hw1, one_mul]
  have hne : R.evalP u ≠ 0 := by
    intro h0
    have h1' : R.evalP u * R.evalP (u⁻¹ : (QuadraticAlgebra ℤ a b)ˣ) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rw [h0, zero_mul] at h1'
    exact zero_ne_one h1'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have : 0 < R.evalP ((-u : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b) := by
      rw [Units.val_neg, map_neg]; linarith
    obtain ⟨n, hn⟩ := core (-u) this
    exact ⟨n, Or.inr (neg_eq_iff_eq_neg.1 hn)⟩
  · obtain ⟨n, hn⟩ := core u hpos
    exact ⟨n, Or.inl hn⟩

/-- Basic bounds for a unit `u > 1`: both coordinates are controlled via the conjugate. -/
theorem bounds_of_unit (u : (QuadraticAlgebra ℤ a b)ˣ) (h : 1 < R.evalP u) :
    1 ≤ (u : QuadraticAlgebra ℤ a b).im ∧
      0 < 2 * (u : QuadraticAlgebra ℤ a b).re + b * (u : QuadraticAlgebra ℤ a b).im := by
  have hN : (u : QuadraticAlgebra ℤ a b).norm = 1 ∨ (u : QuadraticAlgebra ℤ a b).norm = -1 :=
    Int.isUnit_iff.1 (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 u.isUnit)
  have hXY := R.evalP_mul_evalM (u : QuadraticAlgebra ℤ a b)
  have hXY' : R.evalP (u : QuadraticAlgebra ℤ a b) * R.evalM (u : QuadraticAlgebra ℤ a b) = 1 ∨
      R.evalP (u : QuadraticAlgebra ℤ a b) * R.evalM (u : QuadraticAlgebra ℤ a b) = -1 := by
    rcases hN with h' | h'
    · left; rw [hXY, h']; simp
    · right; rw [hXY, h']; simp
  generalize hx : (u : QuadraticAlgebra ℤ a b) = x at h hXY' ⊢
  have hY1 : R.evalM x < 1 := by
    by_contra hY
    push Not at hY
    rcases hXY' with h' | h' <;>
      nlinarith [mul_nonneg (sub_nonneg.2 hY) (by linarith : (0 : ℝ) ≤ R.evalP x)]
  have hY2 : -1 < R.evalM x := by
    by_contra hY
    push Not at hY
    rcases hXY' with h' | h' <;>
      nlinarith [mul_nonneg (sub_nonneg.2 hY) (by linarith : (0 : ℝ) ≤ R.evalP x)]
  constructor
  · have hd : R.evalP x - R.evalM x = x.im * (R.rp - R.rm) := by
      rw [evalP_apply, evalM_apply]; ring
    have hpos : 0 < R.rp - R.rm := by linarith [R.rm_lt]
    have : (0 : ℝ) < x.im := by
      have : 0 < (x.im : ℝ) * (R.rp - R.rm) := by rw [← hd]; linarith
      exact (mul_pos_iff_of_pos_right hpos).1 this
    have : 0 < x.im := by exact_mod_cast this
    omega
  · have hs : R.evalP x + R.evalM x = ((2 * x.re + b * x.im : ℤ) : ℝ) := by
      rw [evalP_apply, evalM_apply]; push_cast
      linear_combination (x.im : ℝ) * R.sum_eq
    have : (0 : ℝ) < ((2 * x.re + b * x.im : ℤ) : ℝ) := by rw [← hs]; linarith
    exact_mod_cast this

theorem zpow_injective_of_one_lt (ε : (QuadraticAlgebra ℤ a b)ˣ) (h1 : 1 < R.evalP ε) :
    Function.Injective (fun n : ℤ => ε ^ n) := by
  intro m n h
  have h2 : R.evalP ε ^ m = R.evalP ε ^ n := by
    rw [← hom_zpow, ← hom_zpow]
    exact congrArg (fun v : (QuadraticAlgebra ℤ a b)ˣ => R.evalP (v : QuadraticAlgebra ℤ a b)) h
  exact zpow_right_injective₀ (by linarith) (by linarith) h2

/-- Signs of the powers of a unit with a conjugate of negative sign. -/
theorem isPos_zpow_iff_even (ε : (QuadraticAlgebra ℤ a b)ˣ) (hp : 0 < R.evalP ε)
    (hm : R.evalM ε < 0) (n : ℤ) :
    R.IsPos ((ε ^ n : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b) ↔ Even n := by
  unfold IsPos
  rw [hom_zpow, hom_zpow]
  constructor
  · rintro ⟨_, h⟩
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    exact absurd h (not_lt.2 (Odd.zpow_neg hodd hm).le)
  · intro he
    exact ⟨zpow_pos hp n, Even.zpow_pos he hm.ne⟩

theorem isPos_zpow_of_pos (ε : (QuadraticAlgebra ℤ a b)ˣ) (hp : 0 < R.evalP ε)
    (hm : 0 < R.evalM ε) (n : ℤ) :
    R.IsPos ((ε ^ n : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b) := by
  unfold IsPos
  rw [hom_zpow, hom_zpow]
  exact ⟨zpow_pos hp n, zpow_pos hm n⟩

theorem not_isPos_neg_zpow (ε : (QuadraticAlgebra ℤ a b)ˣ) (hp : 0 < R.evalP ε) (n : ℤ) :
    ¬ R.IsPos ((-ε ^ n : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b) := by
  unfold IsPos
  rintro ⟨h, _⟩
  rw [Units.val_neg, map_neg, hom_zpow] at h
  linarith [zpow_pos hp n]

end RealRootData

end Generic

/-! ### `ℤ[√2]` -/

section Two

/-- The roots `±√2` of `X² = 2`. -/
@[expose] noncomputable def rd2 : RealRootData 2 0 where
  rp := Real.sqrt 2
  rm := -Real.sqrt 2
  sum_eq := by push_cast; ring
  mul_eq := by push_cast; rw [mul_neg, Real.mul_self_sqrt (by norm_num)]
  irrational_rp := irrational_sqrt_two
  rm_lt := by
    have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    linarith

theorem rd2_rp : rd2.rp = Real.sqrt 2 := rfl
theorem rd2_rm : rd2.rm = -Real.sqrt 2 := rfl

theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem isUnit_one_add_omega2 : IsUnit (⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) :=
  QuadraticAlgebra.isUnit_iff_norm_isUnit.2
    (Int.isUnit_iff.2 (Or.inr (by simp [QuadraticAlgebra.norm_def])))

/-- The unit `1 + √2`. -/
@[expose] noncomputable def eps2 : (QuadraticAlgebra ℤ 2 0)ˣ := isUnit_one_add_omega2.unit

theorem coe_eps2 : (eps2 : QuadraticAlgebra ℤ 2 0) = ⟨1, 1⟩ := rfl

theorem evalP_eps2 : rd2.evalP eps2 = 1 + Real.sqrt 2 := by
  rw [RealRootData.evalP_apply, coe_eps2, rd2_rp]; simp

theorem evalM_eps2 : rd2.evalM eps2 = 1 - Real.sqrt 2 := by
  rw [RealRootData.evalM_apply, coe_eps2, rd2_rm]; simp; ring

theorem eps2_min (u : (QuadraticAlgebra ℤ 2 0)ˣ) (hu : 1 < rd2.evalP u) :
    rd2.evalP eps2 ≤ rd2.evalP u := by
  obtain ⟨hq, hp⟩ := rd2.bounds_of_unit u hu
  have hp' : 1 ≤ (u : QuadraticAlgebra ℤ 2 0).re := by omega
  have hp'' : (1 : ℝ) ≤ (u : QuadraticAlgebra ℤ 2 0).re := by exact_mod_cast hp'
  have hq'' : (1 : ℝ) ≤ (u : QuadraticAlgebra ℤ 2 0).im := by exact_mod_cast hq
  rw [evalP_eps2, RealRootData.evalP_apply, rd2_rp]
  nlinarith [mul_nonneg (sub_nonneg.2 hq'') (Real.sqrt_nonneg 2)]

theorem one_lt_evalP_eps2 : 1 < rd2.evalP eps2 := by
  rw [evalP_eps2]; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]

theorem units2 (u : (QuadraticAlgebra ℤ 2 0)ˣ) :
    ∃ n : ℤ, u = eps2 ^ n ∨ u = -eps2 ^ n :=
  rd2.units_eq_pm_zpow eps2 one_lt_evalP_eps2 eps2_min u

theorem eps2_norm : (eps2 : QuadraticAlgebra ℤ 2 0).norm = -1 := by
  simp [coe_eps2, QuadraticAlgebra.norm_def]

end Two

/-! ### `ℤ[√3]` -/

section Three

/-- The roots `±√3` of `X² = 3`. -/
@[expose] noncomputable def rd3 : RealRootData 3 0 where
  rp := Real.sqrt 3
  rm := -Real.sqrt 3
  sum_eq := by push_cast; ring
  mul_eq := by push_cast; rw [mul_neg, Real.mul_self_sqrt (by norm_num)]
  irrational_rp := by simpa using (Nat.prime_three.irrational_sqrt)
  rm_lt := by
    have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
    linarith

theorem rd3_rp : rd3.rp = Real.sqrt 3 := rfl
theorem rd3_rm : rd3.rm = -Real.sqrt 3 := rfl

theorem one_lt_sqrt_three : 1 < Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem isUnit_two_add_omega3 : IsUnit (⟨2, 1⟩ : QuadraticAlgebra ℤ 3 0) :=
  QuadraticAlgebra.isUnit_iff_norm_isUnit.2
    (Int.isUnit_iff.2 (Or.inl (by simp [QuadraticAlgebra.norm_def])))

/-- The unit `2 + √3`. -/
@[expose] noncomputable def eps3 : (QuadraticAlgebra ℤ 3 0)ˣ := isUnit_two_add_omega3.unit

theorem coe_eps3 : (eps3 : QuadraticAlgebra ℤ 3 0) = ⟨2, 1⟩ := rfl

theorem evalP_eps3 : rd3.evalP eps3 = 2 + Real.sqrt 3 := by
  rw [RealRootData.evalP_apply, coe_eps3, rd3_rp]; simp

theorem evalM_eps3 : rd3.evalM eps3 = 2 - Real.sqrt 3 := by
  rw [RealRootData.evalM_apply, coe_eps3, rd3_rm]; simp; ring

/-- No element of `ℤ[√3]` has norm `-1`: `p² - 3q² ≡ p² (mod 3)`. -/
theorem norm_ne_neg_one3 (x : QuadraticAlgebra ℤ 3 0) : x.norm ≠ -1 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have h2 : (x.re * x.re) % 3 = 2 := by
    have : x.re * x.re = 3 * (x.im * x.im) - 1 := by linarith
    omega
  rcases (by omega : x.re % 3 = 0 ∨ x.re % 3 = 1 ∨ x.re % 3 = 2) with h3 | h3 | h3 <;>
    simp [Int.mul_emod, h3] at h2

theorem eps3_min (u : (QuadraticAlgebra ℤ 3 0)ˣ) (hu : 1 < rd3.evalP u) :
    rd3.evalP eps3 ≤ rd3.evalP u := by
  obtain ⟨hq, hp⟩ := rd3.bounds_of_unit u hu
  have hp' : 1 ≤ (u : QuadraticAlgebra ℤ 3 0).re := by omega
  have hN : (u : QuadraticAlgebra ℤ 3 0).norm = 1 ∨ (u : QuadraticAlgebra ℤ 3 0).norm = -1 :=
    Int.isUnit_iff.1 (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 u.isUnit)
  rw [evalP_eps3, RealRootData.evalP_apply, rd3_rp]
  have hs1 := one_lt_sqrt_three
  rcases (by omega : (u : QuadraticAlgebra ℤ 3 0).im = 1 ∨ 2 ≤ (u : QuadraticAlgebra ℤ 3 0).im)
    with h1 | h2
  · have hre : (u : QuadraticAlgebra ℤ 3 0).re = 2 := by
      rcases hN with h | h
      · rw [QuadraticAlgebra.norm_def, h1] at h
        have : (u : QuadraticAlgebra ℤ 3 0).re * (u : QuadraticAlgebra ℤ 3 0).re = 4 := by linarith
        have hle : (u : QuadraticAlgebra ℤ 3 0).re ≤ 2 := by nlinarith
        generalize (u : QuadraticAlgebra ℤ 3 0).re = p at *
        interval_cases p
        · norm_num at this
        · rfl
      · exact absurd h (norm_ne_neg_one3 _)
    rw [hre, h1]; simp
  · have hp'' : (1 : ℝ) ≤ (u : QuadraticAlgebra ℤ 3 0).re := by exact_mod_cast hp'
    have hq'' : (2 : ℝ) ≤ (u : QuadraticAlgebra ℤ 3 0).im := by exact_mod_cast h2
    nlinarith [mul_nonneg (sub_nonneg.2 hq'') (Real.sqrt_nonneg 3)]

theorem one_lt_evalP_eps3 : 1 < rd3.evalP eps3 := by
  rw [evalP_eps3]; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]

theorem units3 (u : (QuadraticAlgebra ℤ 3 0)ˣ) :
    ∃ n : ℤ, u = eps3 ^ n ∨ u = -eps3 ^ n :=
  rd3.units_eq_pm_zpow eps3 one_lt_evalP_eps3 eps3_min u

end Three

/-! ### `ℤ[(1+√5)/2]` -/

section Five

/-- The roots `(1 ± √5)/2` of `X² = 1 + X`. -/
@[expose] noncomputable def rd5 : RealRootData 1 1 where
  rp := (1 + Real.sqrt 5) / 2
  rm := (1 - Real.sqrt 5) / 2
  sum_eq := by push_cast; ring
  mul_eq := by
    push_cast
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  irrational_rp := by
    have h5 : Irrational (Real.sqrt 5) := by
      simpa using (by decide : Nat.Prime 5).irrational_sqrt
    rintro ⟨q, hq⟩
    apply h5
    refine ⟨2 * q - 1, ?_⟩
    push_cast
    linarith
  rm_lt := by
    have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)
    linarith

theorem rd5_rp : rd5.rp = (1 + Real.sqrt 5) / 2 := rfl
theorem rd5_rm : rd5.rm = (1 - Real.sqrt 5) / 2 := rfl

theorem one_lt_sqrt_five : 1 < Real.sqrt 5 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

theorem isUnit_omega5 : IsUnit (⟨0, 1⟩ : QuadraticAlgebra ℤ 1 1) :=
  QuadraticAlgebra.isUnit_iff_norm_isUnit.2
    (Int.isUnit_iff.2 (Or.inr (by simp [QuadraticAlgebra.norm_def])))

/-- The unit `φ = (1 + √5)/2`. -/
@[expose] noncomputable def phi5 : (QuadraticAlgebra ℤ 1 1)ˣ := isUnit_omega5.unit

theorem coe_phi5 : (phi5 : QuadraticAlgebra ℤ 1 1) = ⟨0, 1⟩ := rfl

theorem evalP_phi5 : rd5.evalP phi5 = (1 + Real.sqrt 5) / 2 := by
  rw [RealRootData.evalP_apply, coe_phi5, rd5_rp]; simp

theorem evalM_phi5 : rd5.evalM phi5 = (1 - Real.sqrt 5) / 2 := by
  rw [RealRootData.evalM_apply, coe_phi5, rd5_rm]; simp

theorem phi5_min (u : (QuadraticAlgebra ℤ 1 1)ˣ) (hu : 1 < rd5.evalP u) :
    rd5.evalP phi5 ≤ rd5.evalP u := by
  obtain ⟨hq, hp⟩ := rd5.bounds_of_unit u hu
  have hp' : 1 ≤ 2 * (u : QuadraticAlgebra ℤ 1 1).re + (u : QuadraticAlgebra ℤ 1 1).im := by
    omega
  have hp'' : (1 : ℝ) ≤ 2 * (u : QuadraticAlgebra ℤ 1 1).re + (u : QuadraticAlgebra ℤ 1 1).im := by
    exact_mod_cast hp'
  have hq'' : (1 : ℝ) ≤ (u : QuadraticAlgebra ℤ 1 1).im := by exact_mod_cast hq
  rw [evalP_phi5, RealRootData.evalP_apply, rd5_rp]
  nlinarith [mul_nonneg (sub_nonneg.2 hq'') (Real.sqrt_nonneg 5)]

theorem one_lt_evalP_phi5 : 1 < rd5.evalP phi5 := by
  rw [evalP_phi5]; linarith [one_lt_sqrt_five]

theorem evalM_phi5_neg : rd5.evalM phi5 < 0 := by
  rw [evalM_phi5]; linarith [one_lt_sqrt_five]

theorem units5 (u : (QuadraticAlgebra ℤ 1 1)ˣ) :
    ∃ n : ℤ, u = phi5 ^ n ∨ u = -phi5 ^ n :=
  rd5.units_eq_pm_zpow phi5 one_lt_evalP_phi5 phi5_min u

theorem phi5_sq : (phi5 : QuadraticAlgebra ℤ 1 1) ^ 2 = phi5 + 1 := by
  rw [coe_phi5]
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

end Five

/-! ## Signatures, norms, squares and traces (concrete) -/

namespace RealRootData

variable {a b : ℤ} (R : RealRootData a b)

/-- With a mixed-sign fundamental unit, the totally positive units are the even powers. -/
theorem isPos_iff_even_zpow (ε : (QuadraticAlgebra ℤ a b)ˣ) (hp : 0 < R.evalP ε)
    (hm : R.evalM ε < 0) (hU : ∀ u : (QuadraticAlgebra ℤ a b)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n)
    (u : (QuadraticAlgebra ℤ a b)ˣ) :
    R.IsPos (u : QuadraticAlgebra ℤ a b) ↔ ∃ n : ℤ, u = ε ^ (2 * n) := by
  constructor
  · intro h
    obtain ⟨n, hn | hn⟩ := hU u
    · rw [hn] at h
      obtain ⟨m, hm'⟩ := (R.isPos_zpow_iff_even ε hp hm n).1 h
      exact ⟨m, by rw [hn]; congr 1; omega⟩
    · rw [hn] at h
      exact absurd h (R.not_isPos_neg_zpow ε hp n)
  · rintro ⟨m, rfl⟩
    exact (R.isPos_zpow_iff_even ε hp hm _).2 ⟨m, by ring⟩

/-- With a fundamental unit of positive conjugate, the totally positive units are the powers. -/
theorem isPos_iff_zpow (ε : (QuadraticAlgebra ℤ a b)ˣ) (hp : 0 < R.evalP ε)
    (hm : 0 < R.evalM ε) (hU : ∀ u : (QuadraticAlgebra ℤ a b)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n)
    (u : (QuadraticAlgebra ℤ a b)ˣ) :
    R.IsPos (u : QuadraticAlgebra ℤ a b) ↔ ∃ n : ℤ, u = ε ^ n := by
  constructor
  · intro h
    obtain ⟨n, hn | hn⟩ := hU u
    · exact ⟨n, hn⟩
    · rw [hn] at h
      exact absurd h (R.not_isPos_neg_zpow ε hp n)
  · rintro ⟨m, rfl⟩
    exact R.isPos_zpow_of_pos ε hp hm m

theorem norm_neg_eq (x : QuadraticAlgebra ℤ a b) : (-x).norm = x.norm := by
  simp [QuadraticAlgebra.norm_def]

include R in
/-- The norm of `ε ^ n` for a unit of norm `-1`, as a real number. -/
theorem norm_zpow_real (ε : (QuadraticAlgebra ℤ a b)ˣ) (hn : (ε : QuadraticAlgebra ℤ a b).norm = -1)
    (n : ℤ) : (((ε ^ n : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b).norm : ℝ) = (-1) ^ n := by
  rw [← R.evalP_mul_evalM, hom_zpow, hom_zpow, ← mul_zpow, R.evalP_mul_evalM, hn]
  norm_num

include R in
/-- A power of a norm `-1` unit has norm `-1` exactly when the exponent is odd. -/
theorem norm_zpow_eq_neg_one_iff (ε : (QuadraticAlgebra ℤ a b)ˣ)
    (hn : (ε : QuadraticAlgebra ℤ a b).norm = -1) (n : ℤ) :
    ((ε ^ n : (QuadraticAlgebra ℤ a b)ˣ) : QuadraticAlgebra ℤ a b).norm = -1 ↔ Odd n := by
  have h := R.norm_zpow_real ε hn n
  constructor
  · intro h1
    by_contra hodd
    rw [Int.not_odd_iff_even] at hodd
    rw [h1, hodd.neg_one_zpow] at h
    norm_num at h
  · intro hodd
    rw [hodd.neg_one_zpow] at h
    exact_mod_cast h

/-- The fundamental unit is not a square of a unit. -/
theorem not_isSquare_unit (ε : (QuadraticAlgebra ℤ a b)ˣ) (h1 : 1 < R.evalP ε)
    (hU : ∀ u : (QuadraticAlgebra ℤ a b)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n) :
    ¬ IsSquare ε := by
  rintro ⟨v, hv⟩
  obtain ⟨m, hm | hm⟩ := hU v
  · rw [hm, ← zpow_add] at hv
    have := R.zpow_injective_of_one_lt ε h1 (show ε ^ (1 : ℤ) = ε ^ (m + m) by rw [zpow_one]; exact hv)
    omega
  · rw [hm, neg_mul_neg, ← zpow_add] at hv
    have := R.zpow_injective_of_one_lt ε h1 (show ε ^ (1 : ℤ) = ε ^ (m + m) by rw [zpow_one]; exact hv)
    omega

/-- The fundamental unit is not a square in the ring either. -/
theorem not_isSquare_elem (ε : (QuadraticAlgebra ℤ a b)ˣ) (h1 : 1 < R.evalP ε)
    (hU : ∀ u : (QuadraticAlgebra ℤ a b)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n) :
    ¬ IsSquare (ε : QuadraticAlgebra ℤ a b) := by
  rintro ⟨x, hx⟩
  have hu : IsUnit x := isUnit_of_mul_isUnit_left (by rw [← hx]; exact ε.isUnit)
  obtain ⟨v, rfl⟩ := hu
  exact R.not_isSquare_unit ε h1 hU ⟨v, Units.ext hx⟩

end RealRootData

/-- Group-theoretic core of `|U⁺/U²| = 2`: in a ring whose units are `±ε ^ n` with `ε` of infinite
order, `ε ^ n` is a square exactly for even `n`. -/
theorem zpow_mem_squares_iff {S : Type*} [CommRing S] (ε : Sˣ)
    (hU : ∀ u : Sˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n) (hinj : Function.Injective fun n : ℤ => ε ^ n)
    (n : ℤ) : ε ^ n ∈ (powMonoidHom 2 : Sˣ →* Sˣ).range ↔ Even n := by
  constructor
  · rintro ⟨v, hv⟩
    simp only [powMonoidHom_apply] at hv
    obtain ⟨m, hm | hm⟩ := hU v
    · rw [hm, sq, ← zpow_add] at hv
      exact ⟨m, hinj hv.symm⟩
    · rw [hm, sq, neg_mul_neg, ← zpow_add] at hv
      exact ⟨m, hinj hv.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨ε ^ m, by simp [sq, ← zpow_add, hm]⟩

/-- If the elements of `P` are the powers of `ε` and `ε ^ n` is in `S` iff `n` is even, then
`[P : S] = 2`. -/
theorem relIndex_eq_two_of_zpow {U : Type*} [CommGroup U] (S P : Subgroup U) (ε : U) (hε : ε ∈ P)
    (hP : ∀ u ∈ P, ∃ n : ℤ, u = ε ^ n) (hS : ∀ n : ℤ, ε ^ n ∈ S ↔ Even n) :
    S.relIndex P = 2 := by
  unfold Subgroup.relIndex
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨ε, hε⟩, fun x => ?_⟩
  obtain ⟨n, hn⟩ := hP x x.2
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  rw [hn, ← zpow_add_one, hS, hS, Int.even_add_one]
  by_cases h : Even n <;> simp [Xor, h]

/-! ### `ℤ[√2]` -/

theorem units2_norm_odd_re (u : (QuadraticAlgebra ℤ 2 0)ˣ) :
    (u : QuadraticAlgebra ℤ 2 0).re % 2 = 1 := by
  have hN : (u : QuadraticAlgebra ℤ 2 0).norm = 1 ∨ (u : QuadraticAlgebra ℤ 2 0).norm = -1 :=
    Int.isUnit_iff.1 (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 u.isUnit)
  rw [QuadraticAlgebra.norm_def] at hN
  by_contra hne
  have h0 : (u : QuadraticAlgebra ℤ 2 0).re % 2 = 0 := by omega
  have hsq : (u : QuadraticAlgebra ℤ 2 0).re * (u : QuadraticAlgebra ℤ 2 0).re % 2 = 0 := by
    simp [Int.mul_emod, h0]
  rcases hN with h | h
  · have h' : (u : QuadraticAlgebra ℤ 2 0).re * (u : QuadraticAlgebra ℤ 2 0).re =
        2 * ((u : QuadraticAlgebra ℤ 2 0).im * (u : QuadraticAlgebra ℤ 2 0).im) + 1 := by linarith
    omega
  · have h' : (u : QuadraticAlgebra ℤ 2 0).re * (u : QuadraticAlgebra ℤ 2 0).re =
        2 * ((u : QuadraticAlgebra ℤ 2 0).im * (u : QuadraticAlgebra ℤ 2 0).im) - 1 := by linarith
    omega

theorem isPos_iff_units2 (u : (QuadraticAlgebra ℤ 2 0)ˣ) :
    rd2.IsPos (u : QuadraticAlgebra ℤ 2 0) ↔ ∃ n : ℤ, u = eps2 ^ (2 * n) :=
  RealRootData.isPos_iff_even_zpow rd2 eps2 (by linarith [one_lt_evalP_eps2])
    (by rw [evalM_eps2]; linarith [one_lt_sqrt_two]) units2 u

theorem norm_zpow_eps2 (n : ℤ) :
    ((eps2 ^ n : (QuadraticAlgebra ℤ 2 0)ˣ) : QuadraticAlgebra ℤ 2 0).norm = -1 ↔ Odd n :=
  RealRootData.norm_zpow_eq_neg_one_iff rd2 eps2 eps2_norm n

theorem zpow_eps2_injective : Function.Injective fun n : ℤ => eps2 ^ n :=
  rd2.zpow_injective_of_one_lt eps2 one_lt_evalP_eps2

/-- `ω = √2` is not a unit, since its norm is `-2`. -/
theorem not_isUnit_omega2 : ¬ IsUnit (⟨0, 1⟩ : QuadraticAlgebra ℤ 2 0) := by
  intro h
  rcases Int.isUnit_iff.1 (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 h) with h | h <;>
    simp [QuadraticAlgebra.norm_def] at h

/-! ### `ℤ[√3]` -/

theorem units3_norm (u : (QuadraticAlgebra ℤ 3 0)ˣ) : (u : QuadraticAlgebra ℤ 3 0).norm = 1 :=
  (Int.isUnit_iff.1 (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 u.isUnit)).resolve_right
    (norm_ne_neg_one3 _)

theorem isPos_iff_units3 (u : (QuadraticAlgebra ℤ 3 0)ˣ) :
    rd3.IsPos (u : QuadraticAlgebra ℤ 3 0) ↔ ∃ n : ℤ, u = eps3 ^ n :=
  RealRootData.isPos_iff_zpow rd3 eps3 (by linarith [one_lt_evalP_eps3])
    (by rw [evalM_eps3]; linarith [sqrt_three_lt_two]) units3 u

theorem isPos_eps3 : rd3.IsPos (eps3 : QuadraticAlgebra ℤ 3 0) :=
  (isPos_iff_units3 eps3).2 ⟨1, by simp⟩

theorem not_isSquare_eps3 : ¬ IsSquare eps3 := rd3.not_isSquare_unit eps3 one_lt_evalP_eps3 units3

theorem not_isSquare_eps3_elem : ¬ IsSquare (eps3 : QuadraticAlgebra ℤ 3 0) :=
  rd3.not_isSquare_elem eps3 one_lt_evalP_eps3 units3

theorem zpow_eps3_injective : Function.Injective fun n : ℤ => eps3 ^ n :=
  rd3.zpow_injective_of_one_lt eps3 one_lt_evalP_eps3

/-- `2 (2 + √3) = (1 + √3)²`. -/
theorem two_mul_eps3 :
    (⟨2, 0⟩ : QuadraticAlgebra ℤ 3 0) * eps3 = (⟨1, 1⟩ : QuadraticAlgebra ℤ 3 0) ^ 2 := by
  rw [coe_eps3]
  ext <;> simp [sq]

/-! ### `ℤ[(1+√5)/2]` -/

theorem isPos_iff_units5 (u : (QuadraticAlgebra ℤ 1 1)ˣ) :
    rd5.IsPos (u : QuadraticAlgebra ℤ 1 1) ↔ ∃ n : ℤ, u = phi5 ^ (2 * n) :=
  RealRootData.isPos_iff_even_zpow rd5 phi5 (by linarith [one_lt_evalP_phi5]) evalM_phi5_neg units5 u

theorem phi5_norm : (phi5 : QuadraticAlgebra ℤ 1 1).norm = -1 := by
  simp [coe_phi5, QuadraticAlgebra.norm_def]

theorem norm_zpow_phi5 (n : ℤ) :
    ((phi5 ^ n : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1).norm = -1 ↔ Odd n :=
  RealRootData.norm_zpow_eq_neg_one_iff rd5 phi5 phi5_norm n

/-- The units of norm `-1` in `ℤ[φ]` are exactly `±φ ^ n` with `n` odd. -/
theorem norm_eq_neg_one_iff_units5 (u : (QuadraticAlgebra ℤ 1 1)ˣ) :
    (u : QuadraticAlgebra ℤ 1 1).norm = -1 ↔ ∃ n : ℤ, Odd n ∧ (u = phi5 ^ n ∨ u = -phi5 ^ n) := by
  constructor
  · intro h
    obtain ⟨n, hn | hn⟩ := units5 u
    · rw [hn, norm_zpow_phi5] at h
      exact ⟨n, h, Or.inl hn⟩
    · rw [hn, Units.val_neg, RealRootData.norm_neg_eq] at h
      exact ⟨n, (norm_zpow_phi5 n).1 h, Or.inr hn⟩
  · rintro ⟨n, hn, h | h⟩
    · rw [h]; exact (norm_zpow_phi5 n).2 hn
    · rw [h, Units.val_neg, RealRootData.norm_neg_eq]; exact (norm_zpow_phi5 n).2 hn

theorem zpow_phi5_injective : Function.Injective fun n : ℤ => phi5 ^ n :=
  rd5.zpow_injective_of_one_lt phi5 one_lt_evalP_phi5

/-- The inverse of `φ` is `φ - 1 = -1 + ω`. -/
theorem coe_phi5_inv : ((phi5⁻¹ : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1) = ⟨-1, 1⟩ := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [coe_phi5]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem trace_phi5 : QuadraticAlgebra.trace (phi5 : QuadraticAlgebra ℤ 1 1) = 1 := by
  simp [coe_phi5, QuadraticAlgebra.trace_def]

theorem trace_phi5_inv :
    QuadraticAlgebra.trace ((phi5⁻¹ : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1) = -1 := by
  simp [coe_phi5_inv, QuadraticAlgebra.trace_def]

/-- `φ² + φ⁻² = 3`. -/
theorem phi5_sq_add_inv_sq :
    (phi5 : QuadraticAlgebra ℤ 1 1) ^ 2 +
      ((phi5⁻¹ : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1) ^ 2 = ⟨3, 0⟩ := by
  rw [coe_phi5_inv, coe_phi5]
  ext <;> simp [sq]

/-- The Lucas numbers `Tr φⁿ`. -/
noncomputable def lucas5 (n : ℕ) : ℤ :=
  QuadraticAlgebra.trace ((phi5 ^ n : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1)

theorem lucas5_zero : lucas5 0 = 2 := by
  simp [lucas5, QuadraticAlgebra.trace_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem lucas5_one : lucas5 1 = 1 := by
  simpa [lucas5] using trace_phi5

theorem lucas5_add_two (n : ℕ) : lucas5 (n + 2) = lucas5 (n + 1) + lucas5 n := by
  unfold lucas5
  rw [← map_add]
  congr 1
  simp only [Units.val_pow_eq_pow_val]
  rw [pow_add, phi5_sq]
  ring

theorem lucas5_two : lucas5 2 = 3 := by
  have := lucas5_add_two 0
  simp only [zero_add] at this
  rw [this, lucas5_one, lucas5_zero]; norm_num

theorem one_le_lucas5 (n : ℕ) : 1 ≤ lucas5 n ∧ 1 ≤ lucas5 (n + 1) := by
  induction n with
  | zero => rw [lucas5_zero, zero_add, lucas5_one]; norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [lucas5_add_two]
    linarith [ih.1, ih.2]

theorem lucas5_even_lt (k : ℕ) : lucas5 (2 * k) < lucas5 (2 * (k + 1)) := by
  have h := lucas5_add_two (2 * k)
  have e : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [e, h]
  linarith [(one_le_lucas5 (2 * k)).1, (one_le_lucas5 (2 * k + 1)).1]

/-- `Tr φ^(2k) ≥ 3` for `k ≥ 1`. -/
theorem three_le_lucas5_even (k : ℕ) (hk : 1 ≤ k) : 3 ≤ lucas5 (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [mul_one, lucas5_two]
  | succ k hk ih => linarith [lucas5_even_lt k]

end QuadUnits

end Formalization
