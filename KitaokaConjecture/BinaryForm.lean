/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Arithmetic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Integral binary Gram data and the identities of §4 (Lemmas 4.1 and 4.2)

A binary lattice `M` with a chosen basis `b₁, b₂` is recorded by its Gram coordinates
`a = B(b₁,b₁)`, `b = B(b₁,b₂)`, `d = B(b₂,b₂)`; vectors are pairs of coordinates.  The
ring-theoretic identities (4.1), (4.2), (4.3) are proved over an arbitrary commutative ring,
and are then used over `𝓞 K` (the lattice `M`) and over `K` (the quadratic space `V`).
-/

public section

open NumberField

namespace Formalization

/-! ### Generic binary Gram data over a commutative ring -/

/-- Gram coordinates `a, b, d` of a binary quadratic form, i.e. the symmetric matrix
`[[a, b], [b, d]]`; vectors are pairs `(v₁, v₂)` of coordinates. -/
structure BinaryGram (A : Type*) [CommRing A] where
  /-- The entry `B(b₁, b₁)`. -/
  a : A
  /-- The entry `B(b₁, b₂)`. -/
  b : A
  /-- The entry `B(b₂, b₂)`. -/
  d : A

/-- The alternating form `[v, w] = v₁ w₂ - v₂ w₁`. -/
@[expose] def bracket {A : Type*} [CommRing A] (v w : A × A) : A := v.1 * w.2 - v.2 * w.1

namespace BinaryGram

variable {A : Type*} [CommRing A] (g : BinaryGram A)

/-- The quadratic map `Q(v) = a v₁² + 2 b v₁ v₂ + d v₂²`. -/
@[expose] def Q (v : A × A) : A := g.a * v.1 ^ 2 + 2 * g.b * v.1 * v.2 + g.d * v.2 ^ 2

/-- The bilinear form `B(v, w) = a v₁ w₁ + b (v₁ w₂ + v₂ w₁) + d v₂ w₂`. -/
@[expose] def B (v w : A × A) : A :=
  g.a * v.1 * w.1 + g.b * (v.1 * w.2 + v.2 * w.1) + g.d * v.2 * w.2

/-- The determinant `det B(bᵢ, bⱼ) = a d - b²`. -/
@[expose] def det : A := g.a * g.d - g.b ^ 2

/-- The linear form `ℓ(v) = [v, f]`. -/
@[expose] def ell (f v : A × A) : A := bracket v f

/-- The Gram data of `R = Q₀ - ℓ²`, where `ℓ = [·, f]`.  Its entries are `B(bᵢ,bⱼ) - ℓ(bᵢ)ℓ(bⱼ)`. -/
@[expose] def reduced (f : A × A) : BinaryGram A :=
  ⟨g.a - f.2 ^ 2, g.b + f.1 * f.2, g.d - f.1 ^ 2⟩

/-- The form `R = Q₀ - ℓ²` (as the quadratic map of `reduced`). -/
@[expose] def R (f v : A × A) : A := (g.reduced f).Q v

/-- The alternating form `ω(v, w) = c [v, w]`. -/
@[expose] def omega (c : A) (v w : A × A) : A := c * bracket v w

/-- A ring homomorphism applied to the Gram coordinates. -/
@[expose] def map {A' : Type*} [CommRing A'] (φ : A →+* A') : BinaryGram A' :=
  ⟨φ g.a, φ g.b, φ g.d⟩

/-- A ring homomorphism applied to both coordinates of a vector. -/
@[expose] def mapVec {A' : Type*} [CommRing A'] (φ : A →+* A') (v : A × A) : A' × A' :=
  (φ v.1, φ v.2)

theorem Q_eq_B_self (v : A × A) : g.Q v = g.B v v := by
  simp only [Q, B]; ring

theorem B_comm (v w : A × A) : g.B v w = g.B w v := by
  simp only [B]; ring

theorem Q_smul (t : A) (v : A × A) : g.Q (t * v.1, t * v.2) = t ^ 2 * g.Q v := by
  simp only [Q]; ring

/-- The polarization identity `Q(v + w) = Q(v) + Q(w) + 2 B(v, w)`. -/
theorem Q_add (v w : A × A) : g.Q (v + w) = g.Q v + g.Q w + 2 * g.B v w := by
  simp only [Q, B, Prod.fst_add, Prod.snd_add]; ring

theorem map_Q {A' : Type*} [CommRing A'] (φ : A →+* A') (v : A × A) :
    (g.map φ).Q (mapVec φ v) = φ (g.Q v) := by
  simp [Q, map, mapVec, map_ofNat]

theorem map_B {A' : Type*} [CommRing A'] (φ : A →+* A') (v w : A × A) :
    (g.map φ).B (mapVec φ v) (mapVec φ w) = φ (g.B v w) := by
  simp [B, map, mapVec]

theorem map_det {A' : Type*} [CommRing A'] (φ : A →+* A') :
    (g.map φ).det = φ g.det := by
  simp [det, map]

theorem map_reduced {A' : Type*} [CommRing A'] (φ : A →+* A') (f : A × A) :
    (g.map φ).reduced (mapVec φ f) = (g.reduced f).map φ := by
  simp [reduced, map, mapVec]

theorem map_R {A' : Type*} [CommRing A'] (φ : A →+* A') (f v : A × A) :
    (g.map φ).R (mapVec φ f) (mapVec φ v) = φ (g.R f v) := by
  rw [R, R, map_reduced, map_Q]

theorem map_ell {A' : Type*} [CommRing A'] (φ : A →+* A') (f v : A × A) :
    ell (mapVec φ f) (mapVec φ v) = φ (ell f v) := by
  simp [ell, bracket, mapVec]

theorem map_bracket {A' : Type*} [CommRing A'] (φ : A →+* A') (v w : A × A) :
    bracket (mapVec φ v) (mapVec φ w) = φ (bracket v w) := by
  simp [bracket, mapVec]

theorem map_omega {A' : Type*} [CommRing A'] (φ : A →+* A') (c : A) (v w : A × A) :
    omega (φ c) (mapVec φ v) (mapVec φ w) = φ (omega c v w) := by
  simp [omega, bracket, mapVec]

/-- **Identity (4.1)**: `H(v) H(w) - B_H(v,w)² = (det H) [v, w]²`. -/
theorem Q_mul_Q_sub_B_sq (v w : A × A) :
    g.Q v * g.Q w - g.B v w ^ 2 = g.det * bracket v w ^ 2 := by
  simp only [Q, B, det, bracket]; ring

/-- `R = Q₀ - ℓ²`. -/
theorem R_eq (f v : A × A) : g.R f v = g.Q v - ell f v ^ 2 := by
  simp only [R, Q, reduced, ell, bracket]; ring

/-- The bilinear form of `R` is `B - ℓ ⊗ ℓ`. -/
theorem B_reduced (f v w : A × A) :
    (g.reduced f).B v w = g.B v w - ell f v * ell f w := by
  simp only [B, reduced, ell, bracket]; ring

theorem ell_self (f : A × A) : ell f f = 0 := by
  simp only [ell, bracket]; ring

/-- The determinant of `R` is `det Q₀ - Q₀(f)`. -/
theorem det_reduced (f : A × A) : (g.reduced f).det = g.det - g.Q f := by
  simp only [det, reduced, Q]; ring

/-- `R(f) = Q₀(f)` as `ℓ(f) = 0`. -/
theorem R_self (f : A × A) : g.R f f = g.Q f := by
  rw [R_eq, ell_self]; ring

section Representation

variable {g} {c : A} {f : A × A}

/-- **Identity (4.2)**: if `Δ = c² + Q₀(f)` then `Δ R(v) = c² Q₀(v) + B(v, f)²`. -/
theorem det_mul_R (hcf : g.det = c ^ 2 + g.Q f) (v : A × A) :
    g.det * g.R f v = c ^ 2 * g.Q v + g.B v f ^ 2 := by
  have h41 := g.Q_mul_Q_sub_B_sq v f
  have hℓ : bracket v f = ell f v := rfl
  rw [hℓ] at h41
  rw [R_eq]
  have : g.det * ell f v ^ 2 = g.Q v * g.Q f - g.B v f ^ 2 := by linear_combination -h41
  linear_combination (g.Q v) * hcf - this

/-- `det R = c²`. -/
theorem det_reduced_eq (hcf : g.det = c ^ 2 + g.Q f) : (g.reduced f).det = c ^ 2 := by
  rw [det_reduced]; linear_combination hcf

/-- **Identity (4.3)**: `R(v) R(w) = B_R(v,w)² + ω(v,w)²`. -/
theorem R_mul_R (hcf : g.det = c ^ 2 + g.Q f) (v w : A × A) :
    g.R f v * g.R f w = (g.reduced f).B v w ^ 2 + omega c v w ^ 2 := by
  have h := (g.reduced f).Q_mul_Q_sub_B_sq v w
  rw [det_reduced_eq hcf] at h
  simp only [R, omega]
  linear_combination h

/-- **Identity (4.4)**: if `ℓ(e) = 0` and `Q₀(e) = α` then `α R(v) = B(e,v)² + ω(e,v)²`. -/
theorem mul_R_of_ell_eq_zero (hcf : g.det = c ^ 2 + g.Q f) {e : A × A} {α : A}
    (hℓ : ell f e = 0) (hα : g.Q e = α) (v : A × A) :
    α * g.R f v = g.B e v ^ 2 + omega c e v ^ 2 := by
  have h := R_mul_R hcf e v
  have hRe : g.R f e = α := by rw [R_eq, hℓ, ← hα]; ring
  rw [B_reduced, hℓ, zero_mul, sub_zero, hRe] at h
  exact h

end Representation

/-- The element `α` is of the form `X² + Q(v)` for some `X` and some vector `v`, i.e. it is
represented by the ternary form `⟨1⟩ ⊥ Q`. -/
@[expose] def Represents (α : A) : Prop := ∃ (X : A) (v : A × A), α = X ^ 2 + g.Q v

end BinaryGram

/-! ### Positivity helpers over a number field -/

namespace BinaryForm

variable {K : Type*} [Field K]

/-- Nonnegativity at every real embedding of an element of `𝓞 K`. -/
@[expose] def TotallyNonneg (x : 𝓞 K) : Prop := ∀ σ : K →+* ℝ, 0 ≤ σ (x : K)

theorem Pos.totallyNonneg {x : 𝓞 K} (hx : Pos x) : TotallyNonneg x := fun σ => (hx σ).le

theorem TotallyNonneg.add {x y : 𝓞 K} (hx : TotallyNonneg x) (hy : TotallyNonneg y) :
    TotallyNonneg (x + y) := fun σ => by
  have := add_nonneg (hx σ) (hy σ)
  simpa using this

theorem totallyNonneg_sq (x : 𝓞 K) : TotallyNonneg (x ^ 2) := fun σ => by
  simpa using sq_nonneg (σ (x : K))

/-- A totally nonnegative integer is zero or totally positive. -/
theorem eq_zero_or_pos {x : 𝓞 K} (h : TotallyNonneg x) : x = 0 ∨ Pos x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · refine Or.inr fun σ => lt_of_le_of_ne (h σ) fun h0 => hx ?_
    have h1 : (x : K) = 0 := (map_eq_zero σ).mp h0.symm
    exact RingOfIntegers.coe_injective (by simpa using h1)

theorem pos_sq {x : 𝓞 K} (hx : x ≠ 0) : Pos (x ^ 2) := by
  rcases eq_zero_or_pos (totallyNonneg_sq x) with h | h
  · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h) hx
  · exact h

end BinaryForm

/-! ### The binary lattice `M`, hypothesis (L), and Lemmas 4.1, 4.2 -/

variable (K : Type*) [Field K]

/-- A positive definite integral binary lattice `M` with a chosen basis, recorded by its
Gram coordinates `a, b, d ∈ 𝓞 K` (so `M` is classical): `Q₀(v) ∈ 𝓞 K⁺` for every nonzero
`v ∈ 𝓞 K × 𝓞 K`. -/
structure PositiveBinaryGram where
  /-- The Gram coordinates of `M` in the chosen basis. -/
  gram : BinaryGram (𝓞 K)
  /-- Positive definiteness of `M`. -/
  posDef : ∀ v : 𝓞 K × 𝓞 K, v ≠ 0 → Pos (gram.Q v)

/-- A positive definite binary lattice `M` such that `L = ⟨1⟩ ⊥ M` is universal, i.e.
`X² + Q₀(v)` represents every totally positive integer. -/
structure UniversalBinary extends PositiveBinaryGram K where
  /-- Universality of `⟨1⟩ ⊥ M`. -/
  universal : ∀ α : 𝓞 K, Pos α → gram.Represents α

/-- A positive definite binary lattice together with `c ∈ 𝓞 K`, `f ∈ M` such that
`Δ = c² + Q₀(f)` where `Δ = det Q₀`.  This is the data needed for Lemma 4.1 (which does not use
universality). -/
structure BinaryDetData extends PositiveBinaryGram K where
  /-- The integer `c`. -/
  c : 𝓞 K
  /-- The vector `f ∈ M`. -/
  f : 𝓞 K × 𝓞 K
  /-- `Δ = c² + Q₀(f)`. -/
  det_eq : gram.det = c ^ 2 + gram.Q f

/-- **Hypothesis (L)** of §4 in split coordinates: `L = ⟨1⟩ ⊥ M` is universal with `M` a
positive definite binary lattice with basis `b₁, b₂` (Gram coordinates `a,b,d`), and `c, f` are
fixed with `Δ = c² + Q₀(f)` (these exist by universality, see
`UniversalBinary.toSplitLattice`). -/
structure SplitLattice extends BinaryDetData K where
  /-- Universality of `⟨1⟩ ⊥ M`. -/
  universal : ∀ α : 𝓞 K, Pos α → gram.Represents α

variable {K}

/-- The embedding `M → V = M ⊗ K` on coordinates. -/
@[expose] def vec (v : 𝓞 K × 𝓞 K) : K × K := BinaryGram.mapVec (algebraMap (𝓞 K) K) v

theorem vec_fst (v : 𝓞 K × 𝓞 K) : (vec v).1 = (v.1 : K) := rfl

theorem vec_snd (v : 𝓞 K × 𝓞 K) : (vec v).2 = (v.2 : K) := rfl

namespace PositiveBinaryGram

variable (P : PositiveBinaryGram K)

/-- The Gram data of the quadratic space `V = M ⊗ K`. -/
@[expose] def gramV : BinaryGram K := P.gram.map (algebraMap (𝓞 K) K)

theorem vec_eq_zero {v : 𝓞 K × 𝓞 K} (h : vec v = 0) : v = 0 := by
  have h1 : (v.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (v.2 : K) = 0 := congrArg Prod.snd h
  exact Prod.ext (RingOfIntegers.coe_injective (by simpa using h1))
    (RingOfIntegers.coe_injective (by simpa using h2))

theorem Q_nonneg (v : 𝓞 K × 𝓞 K) : BinaryForm.TotallyNonneg (P.gram.Q v) := by
  by_cases hv : v = 0
  · subst hv
    intro σ
    simp [BinaryGram.Q]
  · exact BinaryForm.Pos.totallyNonneg (P.posDef v hv)

/-- Positivity of `Δ = det Q₀` (the manuscript's `Δ ∈ 𝓞⁺`): `a Δ = Q₀(-b, a)`. -/
theorem det_pos : Pos P.gram.det := by
  intro σ
  have ha : Pos P.gram.a := by
    have h := P.posDef (1, 0) (by simp)
    simpa [BinaryGram.Q] using h
  have hσa := ha σ
  have hne : (-P.gram.b, P.gram.a) ≠ (0 : 𝓞 K × 𝓞 K) := by
    intro h
    have : P.gram.a = 0 := congrArg Prod.snd h
    rw [this] at hσa
    simp at hσa
  have hq := P.posDef _ hne σ
  have heq : P.gram.Q (-P.gram.b, P.gram.a) = P.gram.a * P.gram.det := by
    simp only [BinaryGram.Q, BinaryGram.det]; ring
  rw [heq] at hq
  push_cast at hq
  rw [map_mul] at hq
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hσa.le h
  linarith

end PositiveBinaryGram

namespace BinaryDetData

variable (D : BinaryDetData K)

/-! #### Notation of §4 on the lattice `M = 𝓞 K × 𝓞 K` -/

/-- `Δ = det Q₀`. -/
@[expose] def Delta : 𝓞 K := D.gram.det

/-- The quadratic map `Q₀` of `M`. -/
@[expose] def Q0 (v : 𝓞 K × 𝓞 K) : 𝓞 K := D.gram.Q v

/-- The bilinear form `B` of `M`. -/
@[expose] def B (v w : 𝓞 K × 𝓞 K) : 𝓞 K := D.gram.B v w

/-- The linear form `ℓ(v) = [v, f]`. -/
@[expose] def ell (v : 𝓞 K × 𝓞 K) : 𝓞 K := BinaryGram.ell D.f v

/-- The form `R = Q₀ - ℓ²`. -/
@[expose] def R (v : 𝓞 K × 𝓞 K) : 𝓞 K := D.gram.R D.f v

/-- The bilinear form `B_R(v, w) = B(v, w) - ℓ(v) ℓ(w)` of `R`. -/
@[expose] def BR (v w : 𝓞 K × 𝓞 K) : 𝓞 K := (D.gram.reduced D.f).B v w

/-- `det R`, the determinant of the Gram matrix of `R`. -/
@[expose] def detR : 𝓞 K := (D.gram.reduced D.f).det

/-- The alternating form `ω(v, w) = c [v, w]`. -/
@[expose] def omega (v w : 𝓞 K × 𝓞 K) : 𝓞 K := BinaryGram.omega D.c v w

/-! #### The same forms on the quadratic space `V = M ⊗ K = K × K` -/

/-- The Gram data of `V`. -/
@[expose] def gramV : BinaryGram K := D.gram.map (algebraMap (𝓞 K) K)

/-- The vector `f ∈ M ⊂ V`. -/
@[expose] def fV : K × K := vec D.f

/-- The quadratic map `Q₀` on `V`. -/
@[expose] def Q0V (v : K × K) : K := D.gramV.Q v

/-- The bilinear form `B` on `V`. -/
@[expose] def BV (v w : K × K) : K := D.gramV.B v w

/-- The linear form `ℓ` on `V`. -/
@[expose] def ellV (v : K × K) : K := BinaryGram.ell D.fV v

/-- The form `R = Q₀ - ℓ²` on `V`. -/
@[expose] def RV (v : K × K) : K := D.gramV.R D.fV v

/-- The bilinear form of `R` on `V`. -/
@[expose] def BRV (v w : K × K) : K := (D.gramV.reduced D.fV).B v w

/-- The alternating form `ω = c [·,·]` on `V`. -/
@[expose] def omegaV (v w : K × K) : K := BinaryGram.omega (D.c : K) v w

theorem hcfV : D.gramV.det = (D.c : K) ^ 2 + D.gramV.Q D.fV := by
  have h := congrArg (algebraMap (𝓞 K) K) D.det_eq
  simpa [gramV, fV, vec, BinaryGram.map_det, BinaryGram.map_Q] using h

theorem Q0V_vec (v : 𝓞 K × 𝓞 K) : D.Q0V (vec v) = (D.Q0 v : K) :=
  BinaryGram.map_Q D.gram _ v

theorem BV_vec (v w : 𝓞 K × 𝓞 K) : D.BV (vec v) (vec w) = (D.B v w : K) :=
  BinaryGram.map_B D.gram _ v w

theorem ellV_vec (v : 𝓞 K × 𝓞 K) : D.ellV (vec v) = (D.ell v : K) :=
  BinaryGram.map_ell (algebraMap (𝓞 K) K) D.f v

theorem RV_vec (v : 𝓞 K × 𝓞 K) : D.RV (vec v) = (D.R v : K) :=
  BinaryGram.map_R D.gram _ D.f v

theorem BRV_vec (v w : 𝓞 K × 𝓞 K) : D.BRV (vec v) (vec w) = (D.BR v w : K) := by
  simp only [BRV, BR, gramV, fV, vec, BinaryGram.map_reduced]
  exact BinaryGram.map_B _ _ v w

theorem omegaV_vec (v w : 𝓞 K × 𝓞 K) : D.omegaV (vec v) (vec w) = (D.omega v w : K) :=
  BinaryGram.map_omega (algebraMap (𝓞 K) K) D.c v w

section

variable [NumberField K]

/-! #### Positivity of `Q₀` on `V` -/

/-- Denominators of a vector of `V` can be cleared. -/
theorem exists_clear_denominators (v : K × K) :
    ∃ (n : 𝓞 K) (w : 𝓞 K × 𝓞 K), n ≠ 0 ∧ vec w = ((n : K) * v.1, (n : K) * v.2) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (𝓞 K)) ({v.1, v.2} : Finset K)
  obtain ⟨x1, hx1⟩ := hb v.1 (by simp)
  obtain ⟨x2, hx2⟩ := hb v.2 (by simp)
  refine ⟨b, (x1, x2), nonZeroDivisors.coe_ne_zero b, ?_⟩
  refine Prod.ext ?_ ?_
  · simpa [vec, BinaryGram.mapVec, Algebra.smul_def] using hx1
  · simpa [vec, BinaryGram.mapVec, Algebra.smul_def] using hx2

/-- `Q₀` is totally positive on nonzero vectors of `V`. -/
theorem Q0V_pos {v : K × K} (hv : v ≠ 0) (σ : K →+* ℝ) : 0 < σ (D.Q0V v) := by
  obtain ⟨n, w, hn, hw⟩ := exists_clear_denominators v
  have hn' : (n : K) ≠ 0 := by
    intro h; exact hn (RingOfIntegers.coe_injective (by simpa using h))
  have hw0 : w ≠ 0 := by
    intro h
    subst h
    apply hv
    have h1 : (n : K) * v.1 = 0 := by simpa [vec, BinaryGram.mapVec] using congrArg Prod.fst hw.symm
    have h2 : (n : K) * v.2 = 0 := by simpa [vec, BinaryGram.mapVec] using congrArg Prod.snd hw.symm
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hn') ((mul_eq_zero.mp h2).resolve_left hn')
  have h1 : 0 < σ (D.Q0 w : K) := D.posDef w hw0 σ
  have h2 : D.Q0V (vec w) = (n : K) ^ 2 * D.Q0V v := by
    rw [hw]; exact BinaryGram.Q_smul D.gramV _ v
  rw [← D.Q0V_vec, h2, map_mul, map_pow] at h1
  have hσn : 0 < σ (n : K) ^ 2 := by
    have : σ (n : K) ≠ 0 := by simpa using hn'
    positivity
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hσn.le h
  linarith

theorem Q0V_nonneg (v : K × K) (σ : K →+* ℝ) : 0 ≤ σ (D.Q0V v) := by
  by_cases hv : v = 0
  · subst hv; simp [Q0V, gramV, BinaryGram.Q, BinaryGram.map]
  · exact (D.Q0V_pos hv σ).le

end

theorem Delta_pos : Pos D.Delta := D.toPositiveBinaryGram.det_pos

theorem sigma_DeltaV_pos (σ : K →+* ℝ) : 0 < σ D.gramV.det := by
  have h := D.Delta_pos σ
  simpa [Delta, gramV, BinaryGram.map_det] using h

/-! #### Lemma 4.1 -/

/-- **(4.1)** for `Q₀` on `V`: `Q₀(v) Q₀(w) - B(v,w)² = Δ [v,w]²`. -/
theorem Q0V_mul_Q0V_sub_BV_sq (v w : K × K) :
    D.Q0V v * D.Q0V w - D.BV v w ^ 2 = D.gramV.det * bracket v w ^ 2 :=
  D.gramV.Q_mul_Q_sub_B_sq v w

/-- **(4.1)** for `Q₀` on `M`. -/
theorem Q0_mul_Q0_sub_B_sq (v w : 𝓞 K × 𝓞 K) :
    D.Q0 v * D.Q0 w - D.B v w ^ 2 = D.Delta * bracket v w ^ 2 :=
  D.gram.Q_mul_Q_sub_B_sq v w

/-- **(4.1)** for `R` on `V`: `R(v) R(w) - B_R(v,w)² = (det R) [v,w]²`. -/
theorem RV_mul_RV_sub_BRV_sq (v w : K × K) :
    D.RV v * D.RV w - D.BRV v w ^ 2 = (D.gramV.reduced D.fV).det * bracket v w ^ 2 :=
  (D.gramV.reduced D.fV).Q_mul_Q_sub_B_sq v w

/-- `R = Q₀ - ℓ²` on `M`. -/
theorem R_eq (v : 𝓞 K × 𝓞 K) : D.R v = D.Q0 v - D.ell v ^ 2 := D.gram.R_eq D.f v

/-- `R = Q₀ - ℓ²` on `V`. -/
theorem RV_eq (v : K × K) : D.RV v = D.Q0V v - D.ellV v ^ 2 := D.gramV.R_eq D.fV v

/-- `B_R(v,w) = B(v,w) - ℓ(v) ℓ(w)` on `M`: in particular `R` is classical, its Gram entries
`B_R(bᵢ,bⱼ)` lying in `𝓞 K`. -/
theorem BR_eq (v w : 𝓞 K × 𝓞 K) : D.BR v w = D.B v w - D.ell v * D.ell w :=
  D.gram.B_reduced D.f v w

/-- `ℓ(M) ⊂ 𝓞 K` is automatic; `ℓ(f) = 0`. -/
theorem ell_f : D.ell D.f = 0 := BinaryGram.ell_self D.f

/-- **(4.2)** on `M`: `Δ R(v) = c² Q₀(v) + B(v,f)²`. -/
theorem Delta_mul_R (v : 𝓞 K × 𝓞 K) :
    D.Delta * D.R v = D.c ^ 2 * D.Q0 v + D.B v D.f ^ 2 :=
  BinaryGram.det_mul_R D.det_eq v

/-- **(4.2)** on `V`: `Δ R(v) = c² Q₀(v) + B(v,f)²`. -/
theorem DeltaV_mul_RV (v : K × K) :
    D.gramV.det * D.RV v = (D.c : K) ^ 2 * D.Q0V v + D.BV v D.fV ^ 2 :=
  BinaryGram.det_mul_R D.hcfV v

/-- **`det R = c²`** (Lemma 4.1). -/
theorem detR_eq : D.detR = D.c ^ 2 := BinaryGram.det_reduced_eq D.det_eq

/-- `det R = c²` on `V`. -/
theorem detRV_eq : (D.gramV.reduced D.fV).det = (D.c : K) ^ 2 :=
  BinaryGram.det_reduced_eq D.hcfV

/-- **(4.3)** on `M`: `R(v) R(w) = B_R(v,w)² + ω(v,w)²`. -/
theorem R_mul_R (v w : 𝓞 K × 𝓞 K) :
    D.R v * D.R w = D.BR v w ^ 2 + D.omega v w ^ 2 :=
  BinaryGram.R_mul_R D.det_eq v w

/-- **(4.3)** on `V`: `R(v) R(w) = B_R(v,w)² + ω(v,w)²`. -/
theorem RV_mul_RV (v w : K × K) :
    D.RV v * D.RV w = D.BRV v w ^ 2 + D.omegaV v w ^ 2 :=
  BinaryGram.R_mul_R D.hcfV v w

section

variable [NumberField K]

/-- `R` is positive semidefinite on `V`: `σ(R(v)) ≥ 0` for all `v ∈ V` and all embeddings. -/
theorem RV_nonneg (v : K × K) (σ : K →+* ℝ) : 0 ≤ σ (D.RV v) := by
  have h := congrArg σ (D.DeltaV_mul_RV v)
  have hΔ := D.sigma_DeltaV_pos σ
  have hQ := D.Q0V_nonneg v σ
  rw [map_mul, map_add, map_mul, map_pow, map_pow] at h
  by_contra hneg
  push Not at hneg
  have h1 := mul_neg_of_pos_of_neg hΔ hneg
  have h2 : 0 ≤ σ (D.c : K) ^ 2 * σ (D.Q0V v) + σ (D.BV v D.fV) ^ 2 := by positivity
  linarith

/-- If `c ≠ 0`, `R` is positive definite on `V`. -/
theorem RV_pos (hc : D.c ≠ 0) {v : K × K} (hv : v ≠ 0) (σ : K →+* ℝ) : 0 < σ (D.RV v) := by
  have h := congrArg σ (D.DeltaV_mul_RV v)
  have hΔ := D.sigma_DeltaV_pos σ
  have hQ := D.Q0V_pos hv σ
  have hc' : σ (D.c : K) ≠ 0 := by
    have : (D.c : K) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
    simpa using this
  rw [map_mul, map_add, map_mul, map_pow, map_pow] at h
  by_contra hneg
  push Not at hneg
  have h1 := mul_nonpos_of_nonneg_of_nonpos hΔ.le hneg
  have h3 : 0 < σ (D.c : K) ^ 2 := by positivity
  have h2 : 0 < σ (D.c : K) ^ 2 * σ (D.Q0V v) + σ (D.BV v D.fV) ^ 2 := by positivity
  linarith

/-- `R(v) ∈ 𝓞 K` is totally nonnegative for `v ∈ M`. -/
theorem R_totallyNonneg (v : 𝓞 K × 𝓞 K) : BinaryForm.TotallyNonneg (D.R v) := fun σ => by
  have := D.RV_nonneg (vec v) σ
  rwa [D.RV_vec] at this

/-- `R` is positive semidefinite on `M`: `R(v) ∈ 𝓞⁺ ∪ {0}`. -/
theorem R_eq_zero_or_pos (v : 𝓞 K × 𝓞 K) : D.R v = 0 ∨ Pos (D.R v) :=
  BinaryForm.eq_zero_or_pos (D.R_totallyNonneg v)

/-- If `c ≠ 0`, then `R` is positive definite on `M`. -/
theorem R_pos (hc : D.c ≠ 0) {v : 𝓞 K × 𝓞 K} (hv : v ≠ 0) : Pos (D.R v) := fun σ => by
  have hv' : vec v ≠ 0 := fun h => hv (PositiveBinaryGram.vec_eq_zero h)
  have := D.RV_pos hc hv' σ
  rwa [D.RV_vec] at this

/-- **Lemma 4.1.** `R` is classical (its Gram coordinates `B_R(bᵢ,bⱼ) = B(bᵢ,bⱼ) - ℓ(bᵢ)ℓ(bⱼ)`
lie in `𝓞 K`), positive semidefinite, with `det R = c²`; (4.2) and (4.3) hold on `V`; and `R` is
positive definite if `c ≠ 0`. -/
theorem reducedForm_properties :
    (∀ v w : 𝓞 K × 𝓞 K, D.BR v w = D.B v w - D.ell v * D.ell w) ∧
    (∀ v : 𝓞 K × 𝓞 K, D.R v = 0 ∨ Pos (D.R v)) ∧
    (∀ (v : K × K) (σ : K →+* ℝ), 0 ≤ σ (D.RV v)) ∧
    D.detR = D.c ^ 2 ∧
    (∀ v : K × K, D.gramV.det * D.RV v = (D.c : K) ^ 2 * D.Q0V v + D.BV v D.fV ^ 2) ∧
    (∀ v w : K × K, D.RV v * D.RV w = D.BRV v w ^ 2 + D.omegaV v w ^ 2) ∧
    (D.c ≠ 0 → ∀ v : 𝓞 K × 𝓞 K, v ≠ 0 → Pos (D.R v)) ∧
    (D.c ≠ 0 → ∀ (v : K × K), v ≠ 0 → ∀ σ : K →+* ℝ, 0 < σ (D.RV v)) :=
  ⟨D.BR_eq, D.R_eq_zero_or_pos, D.RV_nonneg, D.detR_eq, D.DeltaV_mul_RV, D.RV_mul_RV,
    fun hc _ hv => D.R_pos hc hv, fun hc _ hv σ => D.RV_pos hc hv σ⟩

/-! #### Lemma 4.2 -/

/-- **Lemma 4.2 (existence), weak form (Remark 4.5).**  If `α` is an indecomposable that is
not a square and is represented by `⟨1⟩ ⊥ M` (i.e. `α = X² + Q₀(e)`), then there is `e ∈ M`
with `ℓ(e) = 0` and `Q₀(e) = R(e) = α`.  Only the representation of `α` is used. -/
theorem exists_ell_eq_zero_of_represents {α : 𝓞 K} (hα : Indecomp α) (hsq : ¬ IsSquare α)
    (hrep : D.gram.Represents α) :
    ∃ e : 𝓞 K × 𝓞 K, D.ell e = 0 ∧ D.Q0 e = α ∧ D.R e = α := by
  obtain ⟨X, e, hXe⟩ := hrep
  have hQ : D.Q0 e = D.ell e ^ 2 + D.R e := by rw [D.R_eq]; ring
  have hsum : α = X ^ 2 + (D.ell e ^ 2 + D.R e) := by rw [← hQ]; exact hXe
  have hnn : BinaryForm.TotallyNonneg (D.ell e ^ 2 + D.R e) :=
    (BinaryForm.totallyNonneg_sq _).add (D.R_totallyNonneg e)
  -- the summand `X²` vanishes
  have hX : X = 0 := by
    by_contra hX
    rcases BinaryForm.eq_zero_or_pos hnn with h0 | hpos
    · exact hsq ⟨X, by rw [hsum, h0]; ring⟩
    · exact hα.2 _ _ (BinaryForm.pos_sq hX) hpos hsum
  subst hX
  have hα' : α = D.ell e ^ 2 + D.R e := by rw [hsum]; ring
  -- the summand `ℓ(e)²` vanishes
  have hℓ : D.ell e = 0 := by
    by_contra hℓ
    rcases D.R_eq_zero_or_pos e with h0 | hpos
    · exact hsq ⟨D.ell e, by rw [hα', h0]; ring⟩
    · exact hα.2 _ _ (BinaryForm.pos_sq hℓ) hpos hα'
  have hR : D.R e = α := by rw [hα', hℓ]; ring
  exact ⟨e, hℓ, by rw [hQ, hℓ, hR]; ring, hR⟩

end

/-- **Lemma 4.2, identity (4.4) on `M`**: for `e ∈ M` with `ℓ(e) = 0` and `Q₀(e) = α`,
`α R(v) = B(e, v)² + ω(e, v)²` for all `v ∈ M`. -/
theorem mul_R_eq_of_ell_eq_zero {e : 𝓞 K × 𝓞 K} {α : 𝓞 K} (hℓ : D.ell e = 0)
    (hQ : D.Q0 e = α) (v : 𝓞 K × 𝓞 K) :
    α * D.R v = D.B e v ^ 2 + D.omega e v ^ 2 :=
  BinaryGram.mul_R_of_ell_eq_zero D.det_eq hℓ hQ v

/-- **Lemma 4.2, identity (4.4) on `V`**: for `e ∈ M` with `ℓ(e) = 0` and `Q₀(e) = α`,
`α R(v) = B(e, v)² + ω(e, v)²` for all `v ∈ V`. -/
theorem mul_RV_eq_of_ell_eq_zero {e : 𝓞 K × 𝓞 K} {α : 𝓞 K} (hℓ : D.ell e = 0)
    (hQ : D.Q0 e = α) (v : K × K) :
    (α : K) * D.RV v = D.BV (vec e) v ^ 2 + D.omegaV (vec e) v ^ 2 := by
  have hℓV : BinaryGram.ell D.fV (vec e) = 0 := by
    have := D.ellV_vec e
    rw [hℓ] at this
    simpa [ellV] using this
  have hQV : D.gramV.Q (vec e) = (α : K) := by
    have := D.Q0V_vec e
    rw [hQ] at this
    exact this
  exact BinaryGram.mul_R_of_ell_eq_zero D.hcfV hℓV hQV v

/-- **Lemma 4.2.**  Let `α` be an indecomposable that is not a square and is represented by
`⟨1⟩ ⊥ M`.  Then there is `e ∈ M` with `ℓ(e) = 0` and `Q₀(e) = R(e) = α`, and every such `e`
satisfies `α R(v) = B(e,v)² + ω(e,v)²` for all `v ∈ V` (and in particular for `v ∈ M`, where all
terms lie in `𝓞 K`). -/
theorem representation_and_product_identity [NumberField K] {α : 𝓞 K} (hα : Indecomp α) (hsq : ¬ IsSquare α)
    (hrep : D.gram.Represents α) :
    (∃ e : 𝓞 K × 𝓞 K, D.ell e = 0 ∧ D.Q0 e = α ∧ D.R e = α) ∧
    ∀ e : 𝓞 K × 𝓞 K, D.ell e = 0 → D.Q0 e = α →
      (∀ v : 𝓞 K × 𝓞 K, α * D.R v = D.B e v ^ 2 + D.omega e v ^ 2) ∧
      ∀ v : K × K, (α : K) * D.RV v = D.BV (vec e) v ^ 2 + D.omegaV (vec e) v ^ 2 :=
  ⟨D.exists_ell_eq_zero_of_represents hα hsq hrep,
    fun _ hℓ hQ => ⟨D.mul_R_eq_of_ell_eq_zero hℓ hQ, D.mul_RV_eq_of_ell_eq_zero hℓ hQ⟩⟩

end BinaryDetData

namespace SplitLattice

variable (L : SplitLattice K)

/-- **Lemma 4.2 under (L).**  Universality supplies the representation of `α`. -/
theorem representation_and_product_identity [NumberField K] {α : 𝓞 K} (hα : Indecomp α) (hsq : ¬ IsSquare α) :
    (∃ e : 𝓞 K × 𝓞 K, L.ell e = 0 ∧ L.Q0 e = α ∧ L.R e = α) ∧
    ∀ e : 𝓞 K × 𝓞 K, L.ell e = 0 → L.Q0 e = α →
      (∀ v : 𝓞 K × 𝓞 K, α * L.R v = L.B e v ^ 2 + L.omega e v ^ 2) ∧
      ∀ v : K × K, (α : K) * L.RV v = L.BV (vec e) v ^ 2 + L.omegaV (vec e) v ^ 2 :=
  L.toBinaryDetData.representation_and_product_identity hα hsq (L.universal α hα.1)

/-- Under universality, `Δ`, being totally positive, is represented. -/
theorem represents_Delta : L.gram.Represents L.Delta := L.universal _ L.Delta_pos

end SplitLattice

namespace UniversalBinary

variable (U : UniversalBinary K)

/-- Universality yields `c, f` with `Δ = c² + Q₀(f)`, hence hypothesis (L). -/
theorem exists_det_representation :
    ∃ (c : 𝓞 K) (f : 𝓞 K × 𝓞 K), U.gram.det = c ^ 2 + U.gram.Q f := by
  obtain ⟨X, v, h⟩ := U.universal _ U.toPositiveBinaryGram.det_pos
  exact ⟨X, v, h⟩

/-- A universal positive definite binary lattice gives the data of hypothesis (L). -/
noncomputable def toSplitLattice : SplitLattice K :=
  { U.toPositiveBinaryGram with
    c := U.exists_det_representation.choose
    f := U.exists_det_representation.choose_spec.choose
    det_eq := U.exists_det_representation.choose_spec.choose_spec
    universal := U.universal }

end UniversalBinary

end Formalization
