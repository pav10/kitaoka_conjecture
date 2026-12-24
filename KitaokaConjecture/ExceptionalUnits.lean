/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.QuadraticUnits
public import KitaokaConjecture.ParameterSign
public import KitaokaConjecture.UnitParameter
import Mathlib.NumberTheory.NumberField.Units.Basic

/-! # From integral coordinates to the exceptional unit groups

The integral-basis model transports the computations with ordered pairs to the
actual ring of integers of an arbitrary presentation of the quadratic field. The
chosen generator is retained: replacing `√5` by its conjugate also changes the
unit `(1+√5)/2` in the description of the mixed-sign case. -/

public section

open NumberField Formalization.QuadUnits

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace QuadUnits.IntModel

variable {a b : ℤ} (M : IntModel K a b)

/-- Compare positivity in the integral-basis model with positivity at the roots used
in the calculation of the fundamental unit. -/
theorem isPos_iff_at_roots (R : RealRootData a b) (hp : M.rp = R.rp) (hm : M.rm = R.rm)
    (z : QuadraticAlgebra ℤ a b) : M.IsPos z ↔ R.IsPos z := by
  simp [IntModel.IsPos, IntModel.evalP, IntModel.evalM, RealRootData.IsPos,
    RealRootData.evalP_apply, RealRootData.evalM_apply, hp, hm]

/-- A unit group of the form `±ε^ℤ` in integral coordinates has the same description
in the number field itself. -/
theorem exists_signed_power (g : (QuadraticAlgebra ℤ a b)ˣ)
    (hgen : ∀ v : (QuadraticAlgebra ℤ a b)ˣ, ∃ n : ℤ, v = g ^ n ∨ v = -g ^ n)
    (w : 𝓞 K) (hw : IsUnit w) : ∃ d n : ℤ, (d = 1 ∨ d = -1) ∧
      (w : K) = (d : K) * ((M.e (g : QuadraticAlgebra ℤ a b) : 𝓞 K) : K) ^ n := by
  obtain ⟨u,rfl⟩ := hw
  obtain ⟨v,hv⟩ := M.exists_unit_eq u
  rw [← hv]
  have hg : (M.unitEquiv g : K) = ((M.e (g : QuadraticAlgebra ℤ a b) : 𝓞 K) : K) := by
    rw [← NumberField.Units.coe_coe, M.coe_unitEquiv]
  have hneg (v : (QuadraticAlgebra ℤ a b)ˣ) : M.unitEquiv (-v) = -(M.unitEquiv v) := by
    apply Units.ext
    simp only [M.coe_unitEquiv, Units.val_neg, map_neg]
  obtain ⟨n, hv | hv⟩ := hgen v
  · refine ⟨1,n,Or.inl rfl,?_⟩
    simp only [hv, map_zpow, NumberField.Units.coe_coe, NumberField.Units.coe_zpow,
      hg, Int.cast_one, one_mul]
  · refine ⟨-1,n,Or.inr rfl,?_⟩
    rw [hv,hneg,map_zpow]
    simp [Units.val_neg, NumberField.Units.coe_zpow, hg]

theorem positive_units_square_of_even_powers (R : RealRootData a b)
    (hp : M.rp = R.rp) (hm : M.rm = R.rm) (g : (QuadraticAlgebra ℤ a b)ˣ)
    (hgen : ∀ v : (QuadraticAlgebra ℤ a b)ˣ, R.IsPos (v : QuadraticAlgebra ℤ a b) ↔
      ∃ k : ℤ, v = g ^ (2 * k)) : PosUnitsSquare K := by
  apply M.posUnitsSquare_iff.mpr
  intro v hv
  obtain ⟨k, hk⟩ := (hgen v).1 ((M.isPos_iff_at_roots R hp hm _).1 hv)
  exact ⟨g^k, by rw [hk,two_mul,zpow_add]⟩

end QuadUnits.IntModel

/-- The full group of units for the specified generator of `ℚ(√3)` [KKOY, §6]. -/
theorem signed_powers_sqrt_three (hb : QuadraticIntegralBasis.{u}) (t : K) :
    SqrtThreeUnitClassification K t := by
  intro ht htop w hw
  obtain ⟨M,hω,_,_⟩ := exists_intModel_three hb ht htop
  have hg : ((M.e (eps3 : QuadraticAlgebra ℤ 3 0) : 𝓞 K) : K) = 2 + t := by
    rw [M.coe_e, coe_eps3, hω]; simp
  simpa only [hg] using M.exists_signed_power eps3 units3 w hw

/-- The full group of units for the specified generator of `ℚ(√5)` [KKOY, §6]. -/
theorem signed_powers_sqrt_five (hb : QuadraticIntegralBasis.{u}) (t : K) :
    SqrtFiveUnitClassification K t := by
  intro ht htop w hw
  obtain ⟨M,hω,_,_⟩ := exists_intModel_five hb ht htop
  have hg : ((M.e (phi5 : QuadraticAlgebra ℤ 1 1) : 𝓞 K) : K) = (1+t)/2 := by
    rw [M.coe_e, coe_phi5, hω]; simp
  simpa only [hg] using M.exists_signed_power phi5 units5 w hw

/-- In `ℚ(√5)` the totally positive units are precisely squares of units. -/
theorem posUnitsSquare_of_rootField_five (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 5) : PosUnitsSquare K := by
  obtain ⟨_,M,_,_,hp,hm⟩ := exists_intModel_five_of_rootField hb hK
  exact M.positive_units_square_of_even_powers rd5 (hp.trans rd5_rp.symm)
    (hm.trans rd5_rm.symm) phi5 isPos_iff_units5

/-- In `ℚ(√2)` the totally positive units are precisely squares of units. -/
theorem posUnitsSquare_of_rootField_two (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 2) : PosUnitsSquare K := by
  obtain ⟨M,_,hp,hm⟩ := exists_intModel_two_of_rootField hb hK
  exact M.positive_units_square_of_even_powers rd2 (hp.trans rd2_rp.symm)
    (hm.trans rd2_rm.symm) eps2 isPos_iff_units2

/-- A positive nonsquare unit of `ℚ(√3)` is an odd power of `2+√3`, hence twice it
is a square in the ring of integers [KKOY, proof of Theorem 6.3, case `m = 2`, p. 12]. -/
theorem double_isSquare_of_positive_nonsquare_unit (hb : QuadraticIntegralBasis.{u}) :
    UnitParameter.PosUnitFactsSqrtThree K := by
  intro hK u hpos hns
  obtain ⟨M,_,hp,hm⟩ := exists_intModel_three_of_rootField hb hK
  obtain ⟨v, hv⟩ := M.exists_unit_eq u
  have hvpos := (M.pos_unitEquiv_iff v).1 (hv.symm ▸ hpos)
  obtain ⟨n, hn⟩ := (isPos_iff_units3 v).1 ((M.isPos_iff_at_roots rd3
    (hp.trans rd3_rp.symm) (hm.trans rd3_rm.symm) _).1 hvpos)
  rcases Int.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · exfalso
    apply hns
    refine ⟨(M.unitEquiv (eps3^k) : 𝓞 K), ?_⟩
    rw [← hv,hn,hk,zpow_add,map_mul,Units.val_mul]
  · let g := M.unitEquiv eps3
    have hd : (2 : 𝓞 K) * (g : 𝓞 K) = (M.e (⟨1,1⟩ : QuadraticAlgebra ℤ 3 0))^2 := by
      have he := congrArg M.e two_mul_eps3
      have htwo : (⟨2,0⟩ : QuadraticAlgebra ℤ 3 0) = 2 := by
        apply QuadraticAlgebra.ext <;> decide
      rw [htwo, map_mul, map_ofNat, map_pow] at he
      exact he
    have hpow : u = g * (g ^ k * g ^ k) := by
      rw [← hv, hn, hk, zpow_add_one, two_mul, zpow_add, map_mul, map_mul, map_zpow]
      exact mul_comm _ _
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨M.e (⟨1,1⟩ : QuadraticAlgebra ℤ 3 0) * ((g^k : (𝓞 K)ˣ) : 𝓞 K), ?_⟩
    rw [hpow, Units.val_mul, Units.val_mul, mul_pow, ← hd]
    ring

end Formalization
