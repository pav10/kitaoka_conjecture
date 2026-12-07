/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic

public section

open NumberField

namespace Formalization

variable {K : Type*} [Field K]

/-! ### Positivity -/

theorem pos_def (x : 𝓞 K) : Pos x ↔ ∀ σ : K →+* ℝ, 0 < σ (x : K) := Iff.rfl

theorem Pos.add {x y : 𝓞 K} (hx : Pos x) (hy : Pos y) : Pos (x + y) := by
  intro σ
  simpa using add_pos (hx σ) (hy σ)

theorem Pos.mul {x y : 𝓞 K} (hx : Pos x) (hy : Pos y) : Pos (x * y) := by
  intro σ
  simpa using mul_pos (hx σ) (hy σ)

theorem Pos.pow {x : 𝓞 K} (hx : Pos x) (n : ℕ) : Pos (x ^ n) := by
  intro σ
  simpa using pow_pos (hx σ) n

theorem pos_one : Pos (1 : 𝓞 K) := by
  intro σ
  simp

theorem pos_natCast {n : ℕ} (hn : 0 < n) : Pos (n : 𝓞 K) := by
  intro σ
  simpa using hn

end Formalization
