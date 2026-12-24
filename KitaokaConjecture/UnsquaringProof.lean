/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.HalfSquareDescent
public import KitaokaConjecture.UnitSignatureIndexProof

/-! # Norm descent to a nonsquare positive associate -/

public section

open NumberField
namespace Formalization

universe u
variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

private def Unsquared (x : 𝓞 K) : Prop :=
  ∃ (μ : (𝓞 K)ˣ) (β : 𝓞 K) (k : ℕ),
    Pos β ∧ ¬ IsSquare β ∧ x = (μ : 𝓞 K) * β ^ (2 ^ k) ∧ (Indecomp x → Indecomp β)

private theorem unsquare_positive (hs : UnitSignatureIndex.{u}) (hK : PosUnitsSquare K) :
    ∀ (n : ℕ) (x : 𝓞 K), (Algebra.norm ℤ x).natAbs = n →
      Pos x → ¬ IsUnit x → Unsquared x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hnorm hx hnu
    by_cases hsq : IsSquare x
    · obtain ⟨r, hxr⟩ := hsq
      have hr : x = r ^ 2 := by simpa [pow_two] using hxr
      have hr0 : r ≠ 0 := by rintro rfl; simp_all [hx.ne_zero]
      have hrnu : ¬ IsUnit r := fun h => hnu (hr ▸ h.pow 2)
      obtain ⟨η, hy⟩ := exists_unit_mul_pos hs hK hr0
      let y : 𝓞 K := η * r
      have hη : (Algebra.norm ℤ (η : 𝓞 K)).natAbs = 1 :=
        Int.isUnit_iff_natAbs_eq.mp ((Descent.isUnit_iff_isUnit_norm _).mp η.isUnit)
      have hny : (Algebra.norm ℤ y).natAbs = (Algebra.norm ℤ r).natAbs := by
        simp [y, Int.natAbs_mul, hη]
      have hlt : (Algebra.norm ℤ y).natAbs < n := by
        rw [hny, ← hnorm, hr, map_pow, Int.natAbs_pow]
        have h0 := one_le_natAbs_norm hr0
        have h1 : (Algebra.norm ℤ r).natAbs ≠ 1 :=
          fun h => hrnu ((Descent.isUnit_iff_isUnit_norm r).mpr (Int.isUnit_iff_natAbs_eq.mpr h))
        have : 2 ≤ (Algebra.norm ℤ r).natAbs := by omega
        nlinarith
      obtain ⟨ν, β, k, hβ, hns, he, hi⟩ := ih _ hlt y rfl hy
        (fun h => hrnu (isUnit_of_mul_isUnit_right h))
      have hundo : r = (η⁻¹ : (𝓞 K)ˣ) * y := by simp [y, ← mul_assoc]
      refine ⟨(η⁻¹ * ν) ^ 2, β, k + 1, hβ, hns, ?_, ?_⟩
      · calc
          x = (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((ν : 𝓞 K) * β ^ (2 ^ k))) ^ 2 := by
            calc x = r ^ 2 := hr
                 _ = _ := congrArg (fun t : 𝓞 K => t ^ 2) (hundo.trans (congrArg _ he))
          _ = _ := by simp only [Units.val_pow_eq_pow_val, Units.val_mul, pow_succ 2 k, pow_mul]; ring
      · intro hd
        apply hi
        have hp : η ^ 2 ∈ posUnits K := unitSquares_le_posUnits ⟨η, rfl⟩
        have hd' := hd.unit_mul (mem_posUnits.mp hp)
        apply indecomp_of_sq_div hy Pos.one (by norm_num : (1 : 𝓞 K) * 2 = 2) _ hd'
        simp [hr, mul_pow]
    · exact ⟨1, x, 0, hx, hsq, by simp, id⟩

/-- Successively remove squares from a positive associate. Each step strictly decreases
the absolute norm and preserves indecomposability when the original element has it. -/
theorem unsquaringNonunits_of_signature (hs : UnitSignatureIndex.{u}) : UnsquaringNonunits.{u} := by
  intro K _ _ _ hK x hx hnu
  obtain ⟨η, hy⟩ := exists_unit_mul_pos hs hK hx
  obtain ⟨ν, β, k, hβ, hns, he, hi⟩ := unsquare_positive hs hK _ _ rfl hy
    (fun h => hnu (isUnit_of_mul_isUnit_right h))
  refine ⟨η⁻¹ * ν, β, k, hβ, hns, ?_, ?_⟩
  · calc x = ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((η : 𝓞 K) * x) := by simp [← mul_assoc]
         _ = _ := by rw [he]; simp [mul_assoc]
  · intro hd
    apply hi
    apply hd.unit_mul
    intro σ
    have h := hy σ
    simp only [map_mul] at h
    exact pos_of_mul_pos_left h (hd.pos σ).le

/-- Square descent using the unit-signature index proved above. -/
theorem unsquaringNonunits_proved : UnsquaringNonunits.{u} :=
  unsquaringNonunits_of_signature unitSignatureIndex_proved

/-- Any ideal containing every nonsquare indecomposable contains every nonunit
indecomposable when `U⁺ = U²` [KKOY, Lemma 3.3, p. 5]. -/
theorem indecomp_mem_ideal_of_not_isUnit (hK : PosUnitsSquare K) (P : Ideal (𝓞 K))
    (hPsq : ∀ x : 𝓞 K, Indecomp x → ¬ IsSquare x → x ∈ P)
    {x : 𝓞 K} (hx : Indecomp x) (hnu : ¬ IsUnit x) : x ∈ P := by
  by_contra hP
  exact hnu (isUnit_of_indecomp_not_mem_ideal unsquaringNonunits_proved hK P hPsq x hx hP)

end Formalization
