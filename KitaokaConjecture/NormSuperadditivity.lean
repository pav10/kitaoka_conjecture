/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TraceNorm

/-! # Superadditivity of the geometric mean of totally positive conjugates -/

public section

open NumberField
namespace Formalization

private theorem amgm_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ^ ((Fintype.card ι : ℝ)⁻¹) = (∑ i, z i) / Fintype.card ι ↔
      ∀ i j, z i = z j := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
    (fun _ => ((Fintype.card ι : ℝ)⁻¹)) z (fun _ _ => by positivity)
    (by simp [Finset.sum_const, hn.ne']) (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i), ← Finset.mul_sum] at h
  simpa [div_eq_inv_mul] using h

private theorem geom_add {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    let g := fun (x : ι → ℝ) => (∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹)
    g a + g b ≤ g (a + b) ∧ (g a + g b = g (a + b) ↔ ∀ i j, a i / b i = a j / b j) := by
  classical
  let c := a + b
  let g := fun (x : ι → ℝ) => (∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹)
  let avg := fun (x : ι → ℝ) => (∑ i, x i) / Fintype.card ι
  change g a + g b ≤ g c ∧ (g a + g b = g c ↔ _)
  have hc (i) : 0 < c i := add_pos (ha i) (hb i)
  have hg : 0 < g c := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hc i) _
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have norm (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : g (x / c) = g x / g c := by
    dsimp [g]
    rw [Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun i _ => hx i)
      (Finset.prod_nonneg fun i _ => (hc i).le)]
  have hsum : avg (a / c) + avg (b / c) = 1 := by
    dsimp [avg]
    rw [← add_div, ← Finset.sum_add_distrib]
    have h (i) : a i / c i + b i / c i = 1 := by
      exact (add_div _ _ _).symm.trans (div_self (hc i).ne')
    simp [h, hn.ne']
  have hA := prod_rpow_inv_card_le_sum_div (a / c) (fun i => (div_pos (ha i) (hc i)).le)
  have hB := prod_rpow_inv_card_le_sum_div (b / c) (fun i => (div_pos (hb i) (hc i)).le)
  change g (a / c) ≤ avg (a / c) at hA
  change g (b / c) ≤ avg (b / c) at hB
  have na := norm a (fun i => (ha i).le)
  have nb := norm b (fun i => (hb i).le)
  have hratio (i j : ι) : a i / c i = a j / c j ↔ a i / b i = a j / b j := by
    rw [div_eq_div_iff (hc i).ne' (hc j).ne', div_eq_div_iff (hb i).ne' (hb j).ne']
    change a i * (a j + b j) = a j * (a i + b i) ↔ _
    constructor <;> intro h <;> nlinarith
  have total : (g a + g b) / g c = g (a / c) + g (b / c) := by rw [na, nb, add_div]
  constructor
  · apply (div_le_one hg).mp
    rw [total]
    linarith
  · constructor
    · intro he
      have hh : (g a + g b) / g c = 1 := (div_eq_one_iff_eq hg.ne').mpr he
      rw [total] at hh
      have heA : g (a / c) = avg (a / c) := by linarith
      have hhA := (amgm_eq_iff (a / c) fun i => (div_pos (ha i) (hc i)).le).mp heA
      exact fun i j => (hratio i j).mp (hhA i j)
    · intro hr
      have heA : g (a / c) = avg (a / c) :=
        (amgm_eq_iff (a / c) fun i => (div_pos (ha i) (hc i)).le).mpr
          (fun i j => (hratio i j).mpr (hr i j))
      have heB : g (b / c) = avg (b / c) := by
        apply (amgm_eq_iff (b / c) fun i => (div_pos (hb i) (hc i)).le).mpr
        intro i j
        have hh := (hratio i j).mpr (hr i j)
        change b i / c i = b j / c j
        rw [div_eq_div_iff (hc i).ne' (hc j).ne']
        rw [div_eq_div_iff (hc i).ne' (hc j).ne'] at hh
        change a i * (a j + b j) = a j * (a i + b i) at hh
        change b i * (a j + b j) = b j * (a i + b i)
        nlinarith
      apply (div_eq_one_iff_eq hg.ne').mp
      rw [total, heA, heB, hsum]

universe u

/-- Lemma 2.1, including the rational proportionality characterization of equality. -/
theorem normSuperadditivity_proved : NormSuperadditivity.{u} := by
  intro K _ _ _ a b ha hb
  let x : K := (a : K) / (b : K)
  let I := K →+* ℝ
  let f : 𝓞 K → I → ℝ := fun t σ => σ (t : K)
  have h := geom_add (f a) (f b) ha hb
  have convertNorm (t : 𝓞 K) : (∏ σ, f t σ) ^ ((Fintype.card I : ℝ)⁻¹) =
      ((Algebra.norm ℤ t : ℤ) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [norm_eq_prod_realEmbeddings, ← card_realEmbeddings (K := K)]
  have hadd : f a + f b = f (a+b) := by ext σ; simp [f]
  dsimp only at h ⊢
  rw [hadd, convertNorm, convertNorm, convertNorm] at h
  refine ⟨h.1, h.2.trans ?_⟩
  change (∀ σ τ : I, σ (a : K) / σ (b : K) = τ (a : K) / τ (b : K)) ↔ _
  simp_rw [← map_div₀]
  change (∀ σ τ : I, σ x = τ x) ↔ x ∈ Set.range (algebraMap ℚ K)
  constructor
  · intro he
    let σ : I := Classical.choice inferInstance
    let d := Module.finrank ℚ K
    have hd0 : 0 < d := Module.finrank_pos
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    refine ⟨Algebra.trace ℚ K x / d, σ.injective ?_⟩
    have htr := absoluteTrace_eq_sum_realEmbeddings x
    rw [Finset.sum_congr rfl (fun τ _ => he τ σ)] at htr
    simp [I, card_realEmbeddings, nsmul_eq_mul] at htr
    change σ (((Algebra.trace ℚ K x / d : ℚ) : K)) = σ x
    rw [map_ratCast, Rat.cast_div, Rat.cast_natCast]
    apply (div_eq_iff hd).mpr
    simpa [d, mul_comm] using htr
  · rintro ⟨q, hq⟩ σ τ
    rw [← hq]
    simp

end Formalization
