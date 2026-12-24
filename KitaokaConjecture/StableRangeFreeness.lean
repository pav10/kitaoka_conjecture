/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.External
public import KitaokaConjecture.Vendor.StableRange.FiniteFree

/-! # Stable freeness above the Krull dimension -/

public section

namespace Formalization

/-- Weibel I.1.3, applied to the finite stabilization in the project's statement. -/
theorem stableRangeFreeness_proved : StableRangeFreeness := by
  intro R _ _ _ M _ _ d m n hdim hmn h
  have := hdim
  obtain ⟨e⟩ := h
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
  have hn : n = r + m := by omega
  rw [hn] at e
  exact Module.Free.of_finProdEquiv_of_krullDimLE R M (d := d) (n := r) (m := m) (by omega) e

end Formalization
