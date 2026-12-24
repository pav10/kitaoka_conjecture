/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The weight in Zimmert's argument

The rational function `R`, its residue `κ`, the gamma quotient `T` and the quantity `τ_N`
defined before Lemma 8.3 of [KKOY], together with the constants `P`, `H` and `ω_r` of the
proof of Proposition 8.5. The parameters are a rank `r`, real numbers `0 < β < η`, and `Y > 0`.
-/

public section

namespace Formalization

namespace ZimmertWeight

open Complex

/-- The rational function `R(s) = s / ((s + β)(s + 2η)(s + 2η - β))`. -/
noncomputable def weight (β η : ℝ) (s : ℂ) : ℂ :=
  s / ((s + β) * (s + 2 * η) * (s + 2 * η - β))

/-- The real restriction of `R`. -/
noncomputable def weightReal (β η s : ℝ) : ℝ :=
  s / ((s + β) * (s + 2 * η) * (s + 2 * η - β))

/-- `κ = -Res_{s = -β} R(s) = β / (2 (η - β) (2η - β))`. -/
noncomputable def residue (β η : ℝ) : ℝ :=
  β / (2 * (η - β) * (2 * η - β))

/-- The gamma quotient `T(s) = Γ((r - s)/2) / Γ((r + s)/2 + η)`. -/
noncomputable def gammaRatio (r : ℕ) (η : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma ((r - s) / 2) / Complex.Gamma ((r + s) / 2 + η)

/-- The real number `T(-β) = Γ((r + β)/2) / Γ((r - β)/2 + η)`. -/
noncomputable def gammaRatioAt (r : ℕ) (β η : ℝ) : ℝ :=
  Real.Gamma ((r + β) / 2) / Real.Gamma ((r - β) / 2 + η)

/-- `τ_N = ((2η - β)/β) (Y^(β - η) / T(-β))^N`. -/
noncomputable def tau (r : ℕ) (β η Y : ℝ) (N : ℕ) : ℝ :=
  (2 * η - β) / β * (Y ^ (β - η) / gammaRatioAt r β η) ^ N

/-- The constant `P = R(r) / ((1 - τ_2000) κ)` of the proof of Proposition 8.5. -/
noncomputable def zetaConst (r : ℕ) (β η Y : ℝ) : ℝ :=
  weightReal β η r / ((1 - tau r β η Y 2000) * residue β η)

/-- The base `H = 2 Y^ρ / (Γ(r + η) T(-β))`, `ρ = r + β`, of the proof of Proposition 8.5. -/
noncomputable def zetaBase (r : ℕ) (β η Y : ℝ) : ℝ :=
  2 * Y ^ ((r : ℝ) + β) / (Real.Gamma (r + η) * gammaRatioAt r β η)

/-- `ω_r = (Y/√π) (Γ((r - β)/2 + η) / Γ(r + η))^(1/ρ)`, `ρ = r + β`, of the proof of
Proposition 8.5. -/
noncomputable def omega (r : ℕ) (β η Y : ℝ) : ℝ :=
  Y / Real.sqrt Real.pi *
    (Real.Gamma ((r - β) / 2 + η) / Real.Gamma (r + η)) ^ (1 / ((r : ℝ) + β))

theorem weight_def (β η : ℝ) (s : ℂ) :
    weight β η s = s / ((s + β) * (s + 2 * η) * (s + 2 * η - β)) := (rfl)

theorem residue_def (β η : ℝ) : residue β η = β / (2 * (η - β) * (2 * η - β)) := (rfl)

theorem gammaRatio_def (r : ℕ) (η : ℝ) (s : ℂ) :
    gammaRatio r η s = Complex.Gamma ((r - s) / 2) / Complex.Gamma ((r + s) / 2 + η) := (rfl)

theorem gammaRatioAt_def (r : ℕ) (β η : ℝ) :
    gammaRatioAt r β η = Real.Gamma ((r + β) / 2) / Real.Gamma ((r - β) / 2 + η) := (rfl)

theorem tau_def (r : ℕ) (β η Y : ℝ) (N : ℕ) :
    tau r β η Y N = (2 * η - β) / β * (Y ^ (β - η) / gammaRatioAt r β η) ^ N := (rfl)

theorem weight_ofReal (β η s : ℝ) : weight β η s = (weightReal β η s : ℂ) := by
  simp [weight, weightReal]

theorem gammaRatio_neg_ofReal (r : ℕ) (β η : ℝ) :
    gammaRatio r η (-(β : ℂ)) = (gammaRatioAt r β η : ℂ) := by
  have h1 : ((r : ℂ) - -(β : ℂ)) / 2 = (((r + β) / 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((r : ℂ) + -(β : ℂ)) / 2 + η = (((r - β) / 2 + η : ℝ) : ℂ) := by push_cast; ring
  simp only [gammaRatio, gammaRatioAt, h1, h2, Complex.Gamma_ofReal]
  push_cast
  rfl

end ZimmertWeight

end Formalization
