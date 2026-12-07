/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.TraceNorm
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # The rational case of the square or half-square property

A number field is presented abstractly, so the case `K = ℚ` is expressed by
`Module.finrank ℚ K = 1`. The canonical map from `ℤ` onto its ring of integers
is then a bijection. -/

public section

open NumberField

namespace Formalization

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

omit [IsTotallyReal K] in
/-- In degree one, every integer is the image of a rational integer. -/
theorem bijective_intMap_of_degree_one (hd : Module.finrank ℚ K = 1) :
    Function.Bijective (algebraMap ℤ (𝓞 K)) :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (by rwa [RingOfIntegers.rank])

theorem pos_intMap_iff (n : ℤ) : Pos ((algebraMap ℤ (𝓞 K)) n) ↔ 0 < n := by
  have e (σ : K →+* ℝ) : σ (((algebraMap ℤ (𝓞 K)) n : 𝓞 K) : K) = (n : ℝ) := by
    change ((σ.comp (algebraMap (𝓞 K) K)).comp (algebraMap ℤ (𝓞 K))) n = _
    simp
  constructor
  · intro h
    obtain ⟨σ⟩ := nonempty_realEmbedding (K := K)
    have h' := h σ
    rw [e] at h'
    exact_mod_cast h'
  · intro h σ
    rw [e]
    exact_mod_cast h

/-- `1` cannot split into two positive integers: its trace is `d`, while a
sum of two such integers has trace at least `2d`. -/
theorem indecomp_one : Indecomp (1 : 𝓞 K) := by
  refine ⟨pos_one, fun b c hb hc he => ?_⟩
  have h := congrArg (Algebra.trace ℤ (𝓞 K)) he
  rw [trace_one_eq_finrank, map_add] at h
  have hpos : 0 < (Module.finrank ℚ K : ℤ) := by exact_mod_cast Module.finrank_pos
  linarith [hb.finrank_le_trace, hc.finrank_le_trace]

/-- In the rational field, `1` is the unique indecomposable [KKOY, Theorem 6.3, converse]. -/
theorem indecomp_iff_eq_one_of_degree_one (hd : Module.finrank ℚ K = 1) (x : 𝓞 K) :
    Indecomp x ↔ x = 1 := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := (bijective_intMap_of_degree_one hd).surjective x
    have hpos : 0 < n := (pos_intMap_iff (K := K) n).mp (hn.symm ▸ hx.1)
    by_cases h1 : n = 1
    · simpa [h1] using hn.symm
    have hrem : Pos ((algebraMap ℤ (𝓞 K)) (n - 1)) := (pos_intMap_iff _).2 (by omega)
    exact False.elim (hx.2 1 _ pos_one hrem (by rw [← hn, map_sub, map_one]; ring))
  · rintro rfl
    exact indecomp_one

theorem squareOrHalfSquares_of_degree_one (hd : Module.finrank ℚ K = 1) :
    SquareOrHalfSquares K := by
  intro x hx
  rw [(indecomp_iff_eq_one_of_degree_one hd x).1 hx]
  exact Or.inl ⟨1, by simp⟩

/-- The rational field has no nonsquare totally positive unit [KKOY, Corollary 6.4]. -/
theorem posUnitsSquare_of_degree_one (hd : Module.finrank ℚ K = 1) : PosUnitsSquare K := by
  intro u hu
  obtain ⟨n, hn⟩ := (bijective_intMap_of_degree_one hd).surjective (u : 𝓞 K)
  have hpos : 0 < n := (pos_intMap_iff (K := K) n).mp (hn.symm ▸ hu)
  have hunit : IsUnit (Algebra.norm ℤ (algebraMap ℤ (𝓞 K) n)) :=
    (hn.symm ▸ u.isUnit).map (Algebra.norm ℤ)
  rw [Algebra.norm_algebraMap, RingOfIntegers.rank, hd, pow_one] at hunit
  have hn1 : n = 1 := (Int.isUnit_iff.mp hunit).resolve_right (by omega)
  have hu1 : u = 1 := Units.ext (by simpa [hn1] using hn.symm)
  exact ⟨1, by simp [hu1]⟩

end Formalization
