/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.QuadraticIntegerModel
public import KitaokaConjecture.QuadraticUnits
import KitaokaConjecture.UnitSignature
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.LinearCombination

/-! # Unit normalization in the two exceptional fields

For the forward direction, reduce the ratio of the two real embeddings modulo the
ratio of a positive unit. The reduced element belongs to the cone spanned by `1`
and that unit; these form an integral basis in both fields. This gives a direct
proof of the two descriptions used in [KKOY, proof of Theorem 6.3, "if" part, p. 11], in
place of the manuscript's appeal to [DS, Theorem 2].
-/

public section

open NumberField

namespace Formalization
open QuadUnits

universe u
variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
private theorem eval_unit_zpow (f : 𝓞 K →+* ℝ) (v : (𝓞 K)ˣ) (n : ℤ) :
    f ((v ^ n : (𝓞 K)ˣ) : 𝓞 K) = f v ^ n := by
  have h := congrArg (fun w : ℝˣ => (w : ℝ)) (map_zpow (Units.map f.toMonoidHom) v n)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

omit [NumberField K] in
private theorem pos_unit_zpow (v : (𝓞 K)ˣ) (hv : Pos (v : 𝓞 K)) (n : ℤ) :
    Pos ((v ^ n : (𝓞 K)ˣ) : 𝓞 K) :=
  (posUnits K).zpow_mem hv n

/-- The basis `1, ε` is obtained from `1, ω` by replacing `ω` by `c + ω`. -/
private theorem basis_coords {a b : ℤ} (M : IntModel K a b) (c : ℤ) (x : 𝓞 K) :
    ∃ p q : ℤ, x = (p : 𝓞 K) + (q : 𝓞 K) * M.e ⟨c, 1⟩ := by
  obtain ⟨⟨p, q⟩, rfl⟩ := M.e.surjective x
  refine ⟨p - q*c, q, ?_⟩
  apply RingOfIntegers.ext
  simp [M.coe_e]
  ring

/-- In the half-open cone between `1` and `ε`, the integral coefficients in that
basis satisfy `p ≥ 1` and `q ≥ 0`. Subtracting `1` thus gives a positive remainder
unless the element is `1`. -/
private theorem eq_one_of_in_unit_cone {a b c : ℤ} (M : IntModel K a b)
    (ε : (𝓞 K)ˣ) (hε : (ε : 𝓞 K) = M.e ⟨c, 1⟩) (hpos : Pos (ε : 𝓞 K))
    (f g : 𝓞 K →+* ℝ) (hfg : g ε < f ε) (w : 𝓞 K) (hw : Indecomp w)
    (hl : g w ≤ f w) (hu : f w * g ε < f ε * g w) : w = 1 := by
  obtain ⟨p, q, hcoord⟩ := basis_coords M c w
  rw [← hε] at hcoord
  have hf : f w = p + q * f ε := by rw [hcoord]; simp
  have hg : g w = p + q * g ε := by rw [hcoord]; simp
  have hdiff : 0 < f ε - g ε := sub_pos.mpr hfg
  have hq : 0 ≤ q := by
    have h : 0 ≤ (q : ℝ) * (f ε - g ε) := by linarith
    exact_mod_cast (nonneg_of_mul_nonneg_left h hdiff)
  have hp : 0 < p := by
    rw [hf, hg] at hu
    have h : 0 < (p : ℝ) * (f ε - g ε) := by nlinarith only [hu]
    exact_mod_cast (pos_of_mul_pos_left h hdiff.le)
  by_contra hne
  have hrem : Pos ((↑(p - 1) : 𝓞 K) + (q : 𝓞 K) * (ε : 𝓞 K)) := by
    intro σ
    change 0 < (σ.comp (algebraMap (𝓞 K) K)) _
    simp only [map_add, map_intCast, map_mul]
    have hεσ := hpos σ
    have hp' : (0 : ℝ) ≤ ((p - 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ p - 1 by omega)
    have hq' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    by_cases hp1 : p = 1
    · have hq0 : 0 < q := by
        by_contra! hh
        have : q = 0 := le_antisymm hh hq
        exact hne (by simpa [hp1, this] using hcoord)
      have hq'' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
      simpa [hp1] using mul_pos hq'' hεσ
    · have hp'' : (0 : ℝ) < ((p - 1 : ℤ) : ℝ) := by
        exact_mod_cast (show 0 < p - 1 by omega)
      exact add_pos_of_pos_of_nonneg hp'' (mul_nonneg hq' hεσ.le)
  exact hw.2 1 _ Pos.one hrem (by rw [hcoord]; push_cast; ring)

/-- Reduction to the cone between `1` and `ε` by an integer power of `ε`. -/
private theorem exists_unit_power_of_indecomp {a b c : ℤ} (M : IntModel K a b)
    (v : (QuadraticAlgebra ℤ a b)ˣ) (hv : (v : QuadraticAlgebra ℤ a b) = ⟨c, 1⟩)
    (hlarge : 1 < M.evalP v) (hnorm : (v : QuadraticAlgebra ℤ a b).norm = 1)
    (x : 𝓞 K) (hx : Indecomp x) :
    ∃ n : ℤ, x = ((M.unitEquiv v ^ n : (𝓞 K)ˣ) : 𝓞 K) := by
  obtain ⟨σ, hσ⟩ := M.emb_p
  obtain ⟨τ, hτ⟩ := M.emb_m
  let f := σ.comp (algebraMap (𝓞 K) K)
  let g := τ.comp (algebraMap (𝓞 K) K)
  let ε := M.unitEquiv v
  have hf : f ε = M.evalP v := M.eval_e_p hσ _
  have hg : g ε = M.evalM v := M.eval_e_m hτ _
  have hA : 1 < f ε := hf.symm ▸ hlarge
  have hAB : f ε * g ε = 1 := by rw [hf, hg, M.evalP_mul_evalM, hnorm]; norm_num
  have ha : 0 < f ε := by linarith
  have hb : 0 < g ε := pos_of_mul_pos_right (hAB.symm ▸ zero_lt_one) ha.le
  have hBA : g ε < f ε := by
    have : g ε < 1 := by nlinarith [mul_pos (sub_pos.mpr hA) hb]
    exact this.trans hA
  have hpos : Pos (ε : 𝓞 K) := (M.pos_unitEquiv_iff v).2 ⟨by rwa [← hf], by rwa [← hg]⟩
  have hxg : 0 < g x := hx.pos τ
  have hr : 1 < f ε / g ε := (one_lt_div hb).2 hBA
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_zpow (div_pos (hx.pos σ) hxg) hr
  let w : 𝓞 K := ((ε ^ (-n) : (𝓞 K)ˣ) : 𝓞 K) * x
  have hw : Indecomp w := hx.unit_mul (pos_unit_zpow ε hpos (-n))
  have hwg : 0 < g w := hw.pos τ
  have hratio : f w / g w = (f x / g x) / (f ε / g ε) ^ n := by
    simp only [w, map_mul, eval_unit_zpow]
    rw [mul_comm (f ε ^ (-n)), mul_comm (g ε ^ (-n)), ← div_mul_div_comm,
      ← div_zpow, zpow_neg]
    simp only [div_eq_mul_inv]
  have hd := zpow_pos (div_pos ha hb) n
  have hlo : 1 ≤ f w / g w := by
    rw [hratio, le_div_iff₀ hd, one_mul]
    exact hn₁
  have hhi : f w / g w < f ε / g ε := by
    rw [hratio, div_lt_iff₀ hd, mul_comm, ← zpow_add_one₀ (ne_of_gt (div_pos ha hb))]
    exact hn₂
  have hw1 := eq_one_of_in_unit_cone M ε ((M.coe_unitEquiv v).trans (congrArg M.e hv)) hpos
    f g hBA w hw (by simpa only [one_mul] using (le_div_iff₀ hwg).mp hlo)
    ((div_lt_div_iff₀ hwg hb).mp hhi)
  refine ⟨n, ?_⟩
  change x = (↑(ε ^ n) : 𝓞 K)
  calc x = (↑(ε ^ n) : 𝓞 K) * w := by
         rw [show w = (↑(ε ^ (-n)) : 𝓞 K) * x from rfl, ← mul_assoc, ← Units.val_mul,
           ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
    _ = _ := by rw [hw1, mul_one]

/-- The unit converse needs no norm superadditivity input. A decomposition of `1`
would have summands with both real embeddings in `(0,1)`, hence with nonintegral norm. -/
private theorem indecomp_one_of_intModel {a b : ℤ} (M : IntModel K a b) :
    Indecomp (1 : 𝓞 K) := by
  refine ⟨Pos.one, fun x y hx hy he => ?_⟩
  obtain ⟨z, rfl⟩ := M.e.surjective x
  obtain ⟨σ, hσ⟩ := M.emb_p
  obtain ⟨τ, hτ⟩ := M.emb_m
  have hlt (ρ : K →+* ℝ) : ρ ((M.e z : 𝓞 K) : K) < 1 := by
    have h := congrArg (ρ.comp (algebraMap (𝓞 K) K)) he
    simp only [map_one, map_add, RingHom.comp_apply] at h
    linarith [hy ρ]
  have hp : M.evalP z < 1 := (M.eval_e_p hσ z) ▸ hlt σ
  have hm : M.evalM z < 1 := (M.eval_e_m hτ z) ▸ hlt τ
  obtain ⟨hp0, hm0⟩ := (M.pos_e_iff z).1 hx
  have h0 : (0 : ℝ) < z.norm := by rw [← M.evalP_mul_evalM]; exact mul_pos hp0 hm0
  have h1 : (z.norm : ℝ) < 1 := by
    rw [← M.evalP_mul_evalM]
    calc M.evalP z * M.evalM z ≤ 1 * M.evalM z :=
           mul_le_mul_of_nonneg_right hp.le hm0.le
      _ < 1 := by simpa using hm
  have h0' : 0 < z.norm := by exact_mod_cast h0
  have h1' : z.norm < 1 := by exact_mod_cast h1
  omega

private theorem indecomp_unit_of_intModel {a b : ℤ} (M : IntModel K a b)
    (v : (𝓞 K)ˣ) (hv : Pos (v : 𝓞 K)) : Indecomp (v : 𝓞 K) := by
  simpa using (indecomp_one_of_intModel M).unit_mul hv

/-- **The indecomposables of `ℚ(√3)`** (both inclusions): the elements `(2 + s)^m`, `m ≥ 0`,
where `s` is either square root of `3` in `𝓞 K`. -/
theorem indecomp_iff_rootField_three (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 3) (x : 𝓞 K) :
    Indecomp x ↔ ∃ s : 𝓞 K, s * s = 3 ∧ ∃ m : ℕ, x = (2 + s) ^ m := by
  obtain ⟨M, _, hp, _⟩ := exists_intModel_three_of_rootField hb hK
  let s := M.e (⟨0, 1⟩ : QuadraticAlgebra ℤ 3 0)
  have hs : s * s = 3 := by
    rw [← map_mul, ← map_ofNat M.e]
    congr 1
  have hε : (M.unitEquiv eps3 : 𝓞 K) = 2 + s := by
    rw [M.coe_unitEquiv, coe_eps3, ← map_ofNat M.e, ← map_add]
    congr 1
  constructor
  · intro hx
    have hlarge : 1 < M.evalP eps3 := by
      rw [coe_eps3, IntModel.evalP, hp]
      change 1 < ((2 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 3
      norm_num
      linarith [Real.sqrt_nonneg 3]
    obtain ⟨n, hn⟩ := exists_unit_power_of_indecomp M eps3 coe_eps3 hlarge (units3_norm _) x hx
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact ⟨s, hs, m, by simpa [zpow_natCast, Units.val_pow_eq_pow_val, hε] using hn⟩
    · have hv : (((M.unitEquiv eps3)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 2 + -s := by
        apply Units.inv_eq_of_mul_eq_one_right
        rw [hε]
        linear_combination -hs
      refine ⟨-s, by simpa using hs, m, ?_⟩
      simpa [zpow_neg, zpow_natCast, inv_pow, Units.val_pow_eq_pow_val, hv] using hn
  · rintro ⟨s, hs, m, rfl⟩
    have hunit : IsUnit (2 + s) := IsUnit.of_mul_eq_one (2 - s) (by linear_combination -hs)
    have hpos : Pos (2 + s) := by
      intro σ
      let f := σ.comp (algebraMap (𝓞 K) K)
      have h := congrArg f hs
      simp only [map_mul, map_ofNat] at h
      change 0 < f (2 + s)
      rw [map_add, map_ofNat]
      by_contra! hbad
      have h₁ : 0 ≤ -f s - 2 := by linarith
      have h₂ : 0 ≤ -f s + 2 := by linarith
      nlinarith [mul_nonneg h₁ h₂]
    obtain ⟨v, hv⟩ := hunit
    rw [← hv]
    change Indecomp (↑(v ^ m) : 𝓞 K)
    exact indecomp_unit_of_intModel M _ (by
      simpa only [zpow_natCast] using pos_unit_zpow v (hv.symm ▸ hpos) (m : ℤ))

/-- **The indecomposables of `ℚ(√5)`** (both inclusions): the squares of natural powers
of either root of `s² = 1 + s` in `𝓞 K`. -/
theorem indecomp_iff_rootField_five (hb : QuadraticIntegralBasis.{u})
    (hK : RootField K 5) (x : 𝓞 K) :
    Indecomp x ↔ ∃ s : 𝓞 K, s * s = 1 + s ∧ ∃ m : ℕ, x = (s ^ m) ^ 2 := by
  obtain ⟨_, M, _, _, hp, _⟩ := exists_intModel_five_of_rootField hb hK
  let s : 𝓞 K := M.unitEquiv phi5
  have hs : s * s = 1 + s := by
    have h := congrArg M.e phi5_sq
    simpa [s, M.coe_unitEquiv, pow_two, add_comm] using h
  constructor
  · intro hx
    have hε : ((phi5 ^ 2 : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1) = ⟨1, 1⟩ := by
      rw [Units.val_pow_eq_pow_val, phi5_sq, coe_phi5]
      apply QuadraticAlgebra.ext <;> decide
    have hlarge : 1 < M.evalP (↑(phi5 ^ 2 : (QuadraticAlgebra ℤ 1 1)ˣ)) := by
      rw [hε, IntModel.evalP, hp]
      change 1 < ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2)
      norm_num
      linarith [Real.sqrt_nonneg 5]
    have hnorm : ((phi5 ^ 2 : (QuadraticAlgebra ℤ 1 1)ˣ) : QuadraticAlgebra ℤ 1 1).norm = 1 := by
      rw [hε]; simp [QuadraticAlgebra.norm_def]
    obtain ⟨n, hn⟩ := exists_unit_power_of_indecomp M _ hε hlarge hnorm x hx
    have hpow : x = (((M.unitEquiv phi5 ^ n : (𝓞 K)ˣ) : 𝓞 K)) ^ 2 := by
      rw [hn, map_pow, ← zpow_natCast (M.unitEquiv phi5) 2, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact ⟨s, hs, m, by simpa [s, zpow_natCast, Units.val_pow_eq_pow_val] using hpow⟩
    · have hi : (((M.unitEquiv phi5)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = s - 1 := by
        apply Units.inv_eq_of_mul_eq_one_right
        change s * (s - 1) = 1
        linear_combination hs
      have hpow' : x = ((s - 1) ^ m) ^ 2 := by
        simpa [zpow_neg, zpow_natCast, inv_pow, Units.val_pow_eq_pow_val, hi] using hpow
      refine ⟨1 - s, by linear_combination hs, m, ?_⟩
      rw [hpow', show 1 - s = -(s - 1) by ring]
      calc
        ((s - 1) ^ m) ^ 2 = ((s - 1) ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = ((-(s - 1)) ^ 2) ^ m := by rw [neg_sq]
        _ = ((-(s - 1)) ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  · rintro ⟨s, hs, m, rfl⟩
    have hunit : IsUnit s := IsUnit.of_mul_eq_one (s - 1) (by linear_combination hs)
    obtain ⟨v, rfl⟩ := hunit
    change Indecomp (↑((v ^ m) ^ 2) : 𝓞 K)
    apply indecomp_unit_of_intModel M
    exact pos_sq_of_ne_zero (embedding_unit_ne_zero (v ^ m))

end Formalization
