/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# The hyperplane `z₁ + ⋯ + z_d = 0`

Section 7 of [KKOY] uses the hyperplane `ℝ^d_0 = {z ∈ ℝ^d | z₁ + ⋯ + z_d = 0}` with the measure
`dz₁ ⋯ dz_{d-1}`. We parametrize it by the coordinates `z_i` with `i ≠ i₀` for a distinguished
index `i₀`; the measure `dz₁ ⋯ dz_{d-1}` is the image of Lebesgue measure under this
parametrization, so the integral of `Φ` over `ℝ^d_0` is `∫ z, Φ (hyperplaneEmbed i₀ z)`.
-/

public section

namespace Formalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point of `ℝ^d_0` with coordinates `z_i` for `i ≠ i₀`; its `i₀`-th coordinate is
`-∑_{i ≠ i₀} z_i`. -/
noncomputable def hyperplaneEmbed (i₀ : ι) (z : {i // i ≠ i₀} → ℝ) : ι → ℝ :=
  fun i => if h : i = i₀ then -∑ j, z j else z ⟨i, h⟩

theorem hyperplaneEmbed_of_ne (i₀ : ι) (z : {i // i ≠ i₀} → ℝ) {i : ι} (h : i ≠ i₀) :
    hyperplaneEmbed i₀ z i = z ⟨i, h⟩ := by
  simp [hyperplaneEmbed, h]

theorem hyperplaneEmbed_self (i₀ : ι) (z : {i // i ≠ i₀} → ℝ) :
    hyperplaneEmbed i₀ z i₀ = -∑ j, z j := by
  simp [hyperplaneEmbed]

theorem sum_hyperplaneEmbed (i₀ : ι) (z : {i // i ≠ i₀} → ℝ) :
    ∑ i, hyperplaneEmbed i₀ z i = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hyperplaneEmbed_self]
  have : ∑ i ∈ Finset.univ.erase i₀, hyperplaneEmbed i₀ z i = ∑ j, z j := by
    refine Finset.sum_bij' (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩) (fun j _ => j.1)
      (fun _ _ => Finset.mem_univ _) (fun j _ => Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro i hi
    exact hyperplaneEmbed_of_ne i₀ z (Finset.ne_of_mem_erase hi)
  rw [this, neg_add_cancel]

end Formalization
