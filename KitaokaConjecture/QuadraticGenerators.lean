/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Recovering generators from a normalized minimal polynomial -/

public section

namespace Formalization

variable {K : Type*} [Field K] [CharZero K]

/-- For `u = 1`, the quadratic equation for `y` gives either `√3 = ±(y+1)` or
`√5 = ±(2y+1)` [KKOY, proof of Theorem 6.3, after (6.1)]. -/
theorem root_outside_of_normalized_quadratic {F : IntermediateField ℚ K} {y : K}
    (hy : y ∉ F) {A : ℕ} (hA : A = 1 ∨ A = 2) (h : y ^ 2 = (A : K) * (1 - y)) :
    (∃ t : K, t ∉ F ∧ t ^ 2 = 3) ∨ (∃ t : K, t ∉ F ∧ t ^ 2 = 5) := by
  rcases hA with rfl | rfl
  · right
    refine ⟨2 * y + 1, fun hf => hy ?_, ?_⟩
    · have ht : (2 : K) ∈ F := by simp
      have he : (2 * y + 1 - 1) / 2 = y := by ring
      exact he ▸ F.div_mem (F.sub_mem hf F.one_mem) ht
    · norm_num at h
      linear_combination 4 * h
  · left
    refine ⟨y + 1, fun hf => hy ?_, ?_⟩
    · simpa using F.sub_mem hf F.one_mem
    · norm_num at h
      linear_combination h

/-- If a subfield contains one root of `T² - n`, it contains both. -/
theorem mem_of_sq_eq_sq_in_subfield {F : IntermediateField ℚ K} {x y : K}
    (hx : x ∈ F) (hy : y ^ 2 = x ^ 2) : y ∈ F := by
  rcases eq_or_eq_neg_of_sq_eq_sq y x hy with rfl | rfl
  · exact hx
  · exact F.neg_mem hx

/-- Final contradiction of [KKOY, Theorem 6.3]. A subfield containing one of
`√3,√5` cannot omit the normalized quadratic parameter if the two radicals
do not coexist in `K`. -/
theorem normalized_quadratic_mem_of_not_both_roots (F : IntermediateField ℚ K)
    (hF : (∃ s : K, s ∈ F ∧ s ^ 2 = 3) ∨ (∃ s : K, s ∈ F ∧ s ^ 2 = 5))
    (hexcl : ¬ ((∃ s : K, s ^ 2 = 3) ∧ (∃ s : K, s ^ 2 = 5)))
    {A : ℕ} (hA : A = 1 ∨ A = 2) {y : K} (h : y ^ 2 = (A : K) * (1 - y)) : y ∈ F := by
  by_contra hy
  rcases root_outside_of_normalized_quadratic hy hA h with ⟨t, ht, h3⟩ | ⟨t, ht, h5⟩
  · rcases hF with ⟨s, hs, hs3⟩ | ⟨s, _, hs5⟩
    · exact ht (mem_of_sq_eq_sq_in_subfield hs (h3.trans hs3.symm))
    · exact hexcl ⟨⟨t, h3⟩, ⟨s, hs5⟩⟩
  · rcases hF with ⟨s, _, hs3⟩ | ⟨s, hs, hs5⟩
    · exact hexcl ⟨⟨s, hs3⟩, ⟨t, h5⟩⟩
    · exact ht (mem_of_sq_eq_sq_in_subfield hs (h5.trans hs5.symm))

end Formalization
