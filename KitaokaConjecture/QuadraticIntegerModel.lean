/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.External
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Canonical integer coordinates for the exceptional fields `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)`

For a number field `K` with an element `ω` satisfying `ω² = a + bω`, an `IntModel K a b` is an
algebra isomorphism `e : ℤ[ω] = QuadraticAlgebra ℤ a b ≃ₐ[ℤ] 𝓞 K` with `((e z : 𝓞 K) : K) = z.re +
z.im ω`, together with the two real roots `rp > rm` of `X² = a + bX`; the real embeddings of `K`
are exactly those sending `ω` to `rp` or `rm`.

Transport lemmas: total positivity (`pos_e_iff`), norm and trace (`norm_e`, `trace_e`), units
(`unitEquiv`), indecomposables (`indecomp_e_iff`) and `PosUnitsSquare` (`posUnitsSquare_iff`).

The concrete models use the general quadratic integral basis theorem
[MilneANT, Example 2.41].
-/

public section

open NumberField

namespace Formalization
namespace QuadUnits

section Generic

variable {K : Type*} [Field K] [CharZero K] {a b : ℤ} {ω : K}

omit [CharZero K] in
theorem isIntegral_of_sq (hsq : ω * ω = (a : K) + (b : K) * ω) : IsIntegral ℤ ω := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · monicity!
  · have h1 : ∀ n : ℤ, Polynomial.eval₂ (Int.castRingHom K) ω (n : Polynomial ℤ) = n :=
      fun n => map_intCast (Polynomial.eval₂RingHom (Int.castRingHom K) ω) n
    simp [h1]
    linear_combination hsq

/-- Uniqueness of rational coordinates with respect to `1, ω`. -/
theorem coords_unique_rat (hnon : ¬ ∃ r : ℚ, r ^ 2 = (a : ℚ) + (b : ℚ) * r)
    (hsq : ω * ω = (a : K) + (b : K) * ω) {p q p' q' : ℚ}
    (he : (p : K) + q * ω = p' + q' * ω) : p = p' ∧ q = q' := by
  by_cases hq : q = q'
  · subst hq
    refine ⟨?_, rfl⟩
    have h1 : (p : K) = p' := by linear_combination he
    exact_mod_cast h1
  · exfalso
    have hne : ((q' : K) - q) ≠ 0 := by
      intro h0
      apply hq
      have h1 : (q : K) = q' := by linear_combination -h0
      exact_mod_cast h1
    set r : ℚ := (p - p') / (q' - q) with hr
    have hω : ω = (r : K) := by
      rw [hr]
      push_cast
      rw [eq_div_iff hne]
      linear_combination (-1 : K) * he
    apply hnon
    refine ⟨r, ?_⟩
    apply Rat.cast_injective (α := K)
    rw [hω] at hsq
    push_cast
    linear_combination hsq


theorem exists_algEquiv_rat (hnon : ¬ ∃ r : ℚ, r ^ 2 = (a : ℚ) + (b : ℚ) * r)
    (hsq : ω * ω = (a : K) + (b : K) * ω) (hadj : Algebra.adjoin ℚ ({ω} : Set K) = ⊤) :
    ∃ f : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) ≃ₐ[ℚ] K, f QuadraticAlgebra.omega = ω := by
  have hsq' : ω * ω = (a : ℚ) • (1 : K) + (b : ℚ) • ω := by rw [hsq]; simp [Rat.smul_def]
  let g : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨ω, hsq'⟩
  have hg : ∀ z, g z = (z.re : K) + (z.im : K) * ω := fun z => by
    simp [g, QuadraticAlgebra.lift_apply_apply, Rat.smul_def]
  have hsurj : Function.Surjective g := (QuadraticAlgebra.lift_surjective_iff hsq').2 hadj
  have hinj : Function.Injective g := by
    intro z w h
    rw [hg, hg] at h
    obtain ⟨h1, h2⟩ := coords_unique_rat hnon hsq h
    exact QuadraticAlgebra.ext h1 h2
  refine ⟨AlgEquiv.ofBijective g ⟨hinj, hsurj⟩, ?_⟩
  change g QuadraticAlgebra.omega = ω
  rw [hg]
  simp [QuadraticAlgebra.omega]

theorem exists_embedding_real (hnon : ¬ ∃ r : ℚ, r ^ 2 = (a : ℚ) + (b : ℚ) * r)
    (hsq : ω * ω = (a : K) + (b : K) * ω) (hadj : Algebra.adjoin ℚ ({ω} : Set K) = ⊤)
    (r : ℝ) (hr : r * r = (a : ℝ) + (b : ℝ) * r) : ∃ σ : K →+* ℝ, σ ω = r := by
  obtain ⟨f, hf⟩ := exists_algEquiv_rat hnon hsq hadj
  let g : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] ℝ :=
    QuadraticAlgebra.lift ⟨r, by simpa [Rat.smul_def] using hr⟩
  refine ⟨(g.comp f.symm.toAlgHom).toRingHom, ?_⟩
  have h1 : f.symm ω = QuadraticAlgebra.omega := by
    rw [← hf]; simp
  simp [h1, g, QuadraticAlgebra.lift_apply_apply, QuadraticAlgebra.omega]

theorem embedding_root (hsq : ω * ω = (a : K) + (b : K) * ω) (σ : K →+* ℝ) :
    σ ω * σ ω = (a : ℝ) + (b : ℝ) * σ ω := by
  have := congrArg σ hsq
  simpa using this

theorem nonroot_of_irrational {rp rm : ℝ} (hsum : rp + rm = (b : ℝ)) (hmul : rp * rm = -(a : ℝ))
    (hirr : Irrational rp) : ¬ ∃ r : ℚ, r ^ 2 = (a : ℚ) + (b : ℚ) * r := by
  rintro ⟨r, hr⟩
  have hr2 : (r : ℝ) ^ 2 = (a : ℝ) + (b : ℝ) * r := by exact_mod_cast hr
  have hr' : ((r : ℝ) - rp) * ((r : ℝ) - rm) = 0 := by
    linear_combination hr2 - (r : ℝ) * hsum + hmul
  rcases mul_eq_zero.1 hr' with h | h
  · exact hirr ⟨r, by linarith⟩
  · exact hirr ⟨b - r, by push_cast; linarith⟩

end Generic

/-! ## The model -/

/-- A model of `𝓞 K` as `ℤ[ω]`, `ω² = a + bω`: see the module docstring. -/
structure IntModel (K : Type*) [Field K] [NumberField K] (a b : ℤ) where
  rp : ℝ
  rm : ℝ
  rp_add_rm : rp + rm = (b : ℝ)
  rp_mul_rm : rp * rm = -(a : ℝ)
  irrational_rp : Irrational rp
  rm_lt_rp : rm < rp
  ω : K
  e : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] 𝓞 K
  coe_e : ∀ z : QuadraticAlgebra ℤ a b, ((e z : 𝓞 K) : K) = z.re + z.im * ω
  emb_p : ∃ σ : K →+* ℝ, σ ω = rp
  emb_m : ∃ σ : K →+* ℝ, σ ω = rm
  emb_cases : ∀ σ : K →+* ℝ, σ ω = rp ∨ σ ω = rm

section Build

variable {K : Type*} [Field K] [NumberField K] {a b : ℤ} {ω : K}

/-- `ω` as an algebraic integer. -/
@[expose] def omegaInt (hsq : ω * ω = (a : K) + (b : K) * ω) : 𝓞 K :=
  ⟨ω, isIntegral_of_sq hsq⟩

omit [NumberField K] in
theorem coe_omegaInt (hsq : ω * ω = (a : K) + (b : K) * ω) :
    ((omegaInt hsq : 𝓞 K) : K) = ω := rfl

omit [NumberField K] in
theorem omegaInt_sq (hsq : ω * ω = (a : K) + (b : K) * ω) :
    omegaInt hsq * omegaInt hsq = (a : ℤ) • (1 : 𝓞 K) + (b : ℤ) • omegaInt hsq := by
  apply NumberField.RingOfIntegers.ext
  simpa [coe_omegaInt, zsmul_eq_mul] using hsq

/-- The ring map `ℤ[ω] → 𝓞 K`. -/
@[expose] noncomputable def liftOmega (hsq : ω * ω = (a : K) + (b : K) * ω) :
    QuadraticAlgebra ℤ a b →ₐ[ℤ] 𝓞 K :=
  QuadraticAlgebra.lift ⟨omegaInt hsq, omegaInt_sq hsq⟩

omit [NumberField K] in
theorem coe_liftOmega (hsq : ω * ω = (a : K) + (b : K) * ω) (z : QuadraticAlgebra ℤ a b) :
    ((liftOmega hsq z : 𝓞 K) : K) = z.re + z.im * ω := by
  simp [liftOmega, QuadraticAlgebra.lift_apply_apply, coe_omegaInt, zsmul_eq_mul]

theorem coords_unique_int (hnon : ¬ ∃ r : ℚ, r ^ 2 = (a : ℚ) + (b : ℚ) * r)
    (hsq : ω * ω = (a : K) + (b : K) * ω) {p q p' q' : ℤ}
    (he : (p : K) + q * ω = p' + q' * ω) : p = p' ∧ q = q' := by
  have h := coords_unique_rat hnon hsq (p := (p : ℚ)) (q := (q : ℚ)) (p' := (p' : ℚ))
    (q' := (q' : ℚ)) (by simpa using he)
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem root_sq_of_data {rp rm : ℝ} (hsum : rp + rm = (b : ℝ)) (hmul : rp * rm = -(a : ℝ)) :
    rp * rp = (a : ℝ) + (b : ℝ) * rp ∧ rm * rm = (a : ℝ) + (b : ℝ) * rm :=
  ⟨by linear_combination rp * hsum - hmul, by linear_combination rm * hsum - hmul⟩

/-- Build the model from the integral basis `1, ω` of `𝓞 K`. -/
@[expose] noncomputable def IntModel.build (rp rm : ℝ) (hsum : rp + rm = (b : ℝ))
    (hmul : rp * rm = -(a : ℝ)) (hirr : Irrational rp) (hlt : rm < rp)
    (hsq : ω * ω = (a : K) + (b : K) * ω) (hadj : Algebra.adjoin ℚ ({ω} : Set K) = ⊤)
    (hint : ∀ x : 𝓞 K, ∃ p q : ℤ, (x : K) = p + q * ω) : IntModel K a b :=
  have hnon := nonroot_of_irrational hsum hmul hirr
  have hroots := root_sq_of_data hsum hmul
  have hinj : Function.Injective (liftOmega hsq) := by
    intro z w h
    have h1 := congrArg (fun x : 𝓞 K => (x : K)) h
    simp only [coe_liftOmega] at h1
    obtain ⟨h2, h3⟩ := coords_unique_int hnon hsq h1
    exact QuadraticAlgebra.ext h2 h3
  have hsurj : Function.Surjective (liftOmega hsq) := by
    intro x
    obtain ⟨p, q, hx⟩ := hint x
    refine ⟨⟨p, q⟩, ?_⟩
    apply NumberField.RingOfIntegers.ext
    rw [coe_liftOmega, hx]
  { rp := rp
    rm := rm
    rp_add_rm := hsum
    rp_mul_rm := hmul
    irrational_rp := hirr
    rm_lt_rp := hlt
    ω := ω
    e := AlgEquiv.ofBijective (liftOmega hsq) ⟨hinj, hsurj⟩
    coe_e := fun z => coe_liftOmega hsq z
    emb_p := exists_embedding_real hnon hsq hadj rp hroots.1
    emb_m := exists_embedding_real hnon hsq hadj rm hroots.2
    emb_cases := fun σ => by
      have h1 := embedding_root hsq σ
      have h2 : (σ ω - rp) * (σ ω - rm) = 0 := by
        linear_combination h1 - σ ω * hsum + hmul
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith) }

end Build

/-! ## Norm and trace of `ℤ[ω]` -/

section NormTrace

variable {a b : ℤ}


theorem algebra_norm_quadratic (z : QuadraticAlgebra ℤ a b) :
    Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis a b), Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply,
    QuadraticAlgebra.norm_def]
  ring

theorem algebra_trace_quadratic (z : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) z = 2 * z.re + b * z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply]
  ring

end NormTrace

/-! ## Transport along the model -/

namespace IntModel

variable {K : Type*} [Field K] [NumberField K] {a b : ℤ} (m : IntModel K a b)

/-- Evaluation at the larger real root. -/
@[expose] def evalP (z : QuadraticAlgebra ℤ a b) : ℝ := z.re + z.im * m.rp

/-- Evaluation at the smaller real root. -/
@[expose] def evalM (z : QuadraticAlgebra ℤ a b) : ℝ := z.re + z.im * m.rm

/-- Total positivity of an element of `ℤ[ω]` in terms of the two real roots. -/
@[expose] def IsPos (z : QuadraticAlgebra ℤ a b) : Prop := 0 < m.evalP z ∧ 0 < m.evalM z

theorem eval_e (σ : K →+* ℝ) (z : QuadraticAlgebra ℤ a b) :
    σ ((m.e z : 𝓞 K) : K) = z.re + z.im * σ m.ω := by
  rw [m.coe_e]; simp

theorem eval_e_p {σ : K →+* ℝ} (hσ : σ m.ω = m.rp) (z : QuadraticAlgebra ℤ a b) :
    σ ((m.e z : 𝓞 K) : K) = m.evalP z := by
  rw [m.eval_e, hσ]; rfl

theorem eval_e_m {σ : K →+* ℝ} (hσ : σ m.ω = m.rm) (z : QuadraticAlgebra ℤ a b) :
    σ ((m.e z : 𝓞 K) : K) = m.evalM z := by
  rw [m.eval_e, hσ]; rfl

theorem pos_e_iff (z : QuadraticAlgebra ℤ a b) : Pos (m.e z) ↔ m.IsPos z := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := m.emb_p
    obtain ⟨τ, hτ⟩ := m.emb_m
    exact ⟨by simpa [m.eval_e_p hσ] using h σ, by simpa [m.eval_e_m hτ] using h τ⟩
  · rintro ⟨h1, h2⟩ σ
    rcases m.emb_cases σ with h | h
    · have := m.eval_e_p h z
      change 0 < σ ((m.e z : 𝓞 K) : K)
      rw [this]; exact h1
    · have := m.eval_e_m h z
      change 0 < σ ((m.e z : 𝓞 K) : K)
      rw [this]; exact h2

theorem norm_e (z : QuadraticAlgebra ℤ a b) : Algebra.norm ℤ (m.e z) = z.norm := by
  rw [Algebra.norm_eq_of_algEquiv, algebra_norm_quadratic]

theorem trace_e (z : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (𝓞 K) (m.e z) = 2 * z.re + b * z.im := by
  rw [Algebra.trace_eq_of_algEquiv, algebra_trace_quadratic]

theorem evalP_mul_evalM (z : QuadraticAlgebra ℤ a b) :
    m.evalP z * m.evalM z = (z.norm : ℝ) := by
  unfold evalP evalM
  rw [QuadraticAlgebra.norm_def]
  push_cast
  linear_combination ((z.re : ℝ) * z.im) * m.rp_add_rm + ((z.im : ℝ) * z.im) * m.rp_mul_rm

theorem evalP_add_evalM (z : QuadraticAlgebra ℤ a b) :
    m.evalP z + m.evalM z = ((2 * z.re + b * z.im : ℤ) : ℝ) := by
  unfold evalP evalM
  push_cast
  linear_combination (z.im : ℝ) * m.rp_add_rm

/-- The unit group isomorphism. -/
@[expose] def unitEquiv : (QuadraticAlgebra ℤ a b)ˣ ≃* (𝓞 K)ˣ :=
  Units.mapEquiv m.e.toRingEquiv.toMulEquiv

theorem coe_unitEquiv (u : (QuadraticAlgebra ℤ a b)ˣ) :
    ((m.unitEquiv u : (𝓞 K)ˣ) : 𝓞 K) = m.e (u : QuadraticAlgebra ℤ a b) := rfl

theorem pos_unitEquiv_iff (u : (QuadraticAlgebra ℤ a b)ˣ) :
    Pos ((m.unitEquiv u : (𝓞 K)ˣ) : 𝓞 K) ↔ m.IsPos (u : QuadraticAlgebra ℤ a b) := by
  rw [coe_unitEquiv]; exact m.pos_e_iff _

theorem exists_unit_eq (u : (𝓞 K)ˣ) :
    ∃ v : (QuadraticAlgebra ℤ a b)ˣ, m.unitEquiv v = u :=
  ⟨m.unitEquiv.symm u, m.unitEquiv.apply_symm_apply u⟩

theorem indecomp_e_iff (z : QuadraticAlgebra ℤ a b) :
    Indecomp (m.e z) ↔
      m.IsPos z ∧ ∀ y w : QuadraticAlgebra ℤ a b, m.IsPos y → m.IsPos w → z ≠ y + w := by
  constructor
  · rintro ⟨hz, hdec⟩
    refine ⟨(m.pos_e_iff z).1 hz, fun y w hy hw hyw => ?_⟩
    exact hdec (m.e y) (m.e w) ((m.pos_e_iff y).2 hy) ((m.pos_e_iff w).2 hw)
      (by rw [← map_add, hyw])
  · rintro ⟨hz, hdec⟩
    refine ⟨(m.pos_e_iff z).2 hz, fun x y hx hy hxy => ?_⟩
    obtain ⟨x', rfl⟩ := m.e.surjective x
    obtain ⟨y', rfl⟩ := m.e.surjective y
    exact hdec x' y' ((m.pos_e_iff x').1 hx) ((m.pos_e_iff y').1 hy)
      (m.e.injective (by rw [map_add]; exact hxy))

theorem posUnitsSquare_iff :
    PosUnitsSquare K ↔
      ∀ u : (QuadraticAlgebra ℤ a b)ˣ, m.IsPos (u : QuadraticAlgebra ℤ a b) → IsSquare u := by
  constructor
  · intro h u hu
    obtain ⟨r, hr⟩ := h (m.unitEquiv u) ((m.pos_unitEquiv_iff u).2 hu)
    refine ⟨m.unitEquiv.symm r, ?_⟩
    apply m.unitEquiv.injective
    rw [map_mul, MulEquiv.apply_symm_apply, hr]
  · intro h u hu
    obtain ⟨v, rfl⟩ := m.exists_unit_eq u
    obtain ⟨r, hr⟩ := h v ((m.pos_unitEquiv_iff v).1 hu)
    exact ⟨m.unitEquiv r, by rw [← map_mul, ← hr]⟩

end IntModel


/-! ## Cited input: integral bases of quadratic fields -/

end QuadUnits

universe u


namespace QuadUnits

section Concrete

theorem adjoin_top_of_intermediate {K : Type*} [Field K] [NumberField K] {t : K}
    (htop : IntermediateField.adjoin ℚ ({t} : Set K) = ⊤) :
    Algebra.adjoin ℚ ({t} : Set K) = ⊤ := by
  have h := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsIntegral.isIntegral (R := ℚ) t).isAlgebraic
  rw [← h, htop]; rfl

theorem irr3 : Irrational (Real.sqrt 3) := by
  simpa using Nat.prime_three.irrational_sqrt

theorem irr5 : Irrational (Real.sqrt 5) := by
  simpa using Nat.prime_five.irrational_sqrt

theorem irr5' : Irrational ((1 + Real.sqrt 5) / 2) := by
  rintro ⟨q, hq⟩
  apply irr5
  refine ⟨2 * q - 1, ?_⟩
  push_cast
  linarith

theorem squarefree_two : Squarefree (2 : ℤ) := by
  have h : Squarefree ((2 : ℕ) : ℤ) :=
    Int.squarefree_natCast.2 Nat.prime_two.prime.irreducible.squarefree
  exact_mod_cast h

theorem squarefree_three : Squarefree (3 : ℤ) := by
  have h : Squarefree ((3 : ℕ) : ℤ) :=
    Int.squarefree_natCast.2 Nat.prime_three.prime.irreducible.squarefree
  exact_mod_cast h

theorem squarefree_five : Squarefree (5 : ℤ) := by
  have h : Squarefree ((5 : ℕ) : ℤ) :=
    Int.squarefree_natCast.2 Nat.prime_five.prime.irreducible.squarefree
  exact_mod_cast h

variable {K : Type u} [Field K] [NumberField K]

/-- Integer coordinates of integers, from the cited integral basis theorem. -/
theorem int_coords_of_basis (h : QuadraticIntegralBasis.{u}) {m : ℤ} (hm : Squarefree m)
    (hm1 : m ≠ 1) {t : K} (ht : t ^ 2 = (m : K))
    (htop : IntermediateField.adjoin ℚ ({t} : Set K) = ⊤) {ω : K}
    (hω : ω = if m % 4 = 1 then (1 + t) / 2 else t) (x : 𝓞 K) :
    ∃ p q : ℤ, (x : K) = p + q * ω := by
  obtain ⟨pq, hpq, -⟩ := (h m hm hm1 K t ht htop (x : K)).1
    (NumberField.RingOfIntegers.isIntegral_coe x)
  exact ⟨pq.1, pq.2, by rw [hω]; exact hpq⟩

/-- **The model for `ℚ(√2)`**, `ω = t`, `ω² = 2`. -/
theorem exists_intModel_two (h : QuadraticIntegralBasis.{u}) {t : K} (ht : t ^ 2 = 2)
    (htop : IntermediateField.adjoin ℚ ({t} : Set K) = ⊤) :
    ∃ M : IntModel K 2 0, M.ω = t ∧ M.rp = Real.sqrt 2 ∧ M.rm = -Real.sqrt 2 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hm : t ^ 2 = ((2 : ℤ) : K) := by simpa using ht
  refine ⟨IntModel.build (Real.sqrt 2) (-Real.sqrt 2) (by simp) ?_ irrational_sqrt_two
    (by linarith) (by push_cast; linear_combination ht) (adjoin_top_of_intermediate htop)
    (int_coords_of_basis h squarefree_two (by norm_num) hm htop (by norm_num)), rfl, rfl, rfl⟩
  push_cast
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **The model for `ℚ(√3)`**, `ω = t`, `ω² = 3`. -/
theorem exists_intModel_three (h : QuadraticIntegralBasis.{u}) {t : K} (ht : t ^ 2 = 3)
    (htop : IntermediateField.adjoin ℚ ({t} : Set K) = ⊤) :
    ∃ M : IntModel K 3 0, M.ω = t ∧ M.rp = Real.sqrt 3 ∧ M.rm = -Real.sqrt 3 := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hm : t ^ 2 = ((3 : ℤ) : K) := by simpa using ht
  refine ⟨IntModel.build (Real.sqrt 3) (-Real.sqrt 3) (by simp) ?_ irr3
    (by linarith) (by push_cast; linear_combination ht) (adjoin_top_of_intermediate htop)
    (int_coords_of_basis h squarefree_three (by norm_num) hm htop (by norm_num)), rfl, rfl, rfl⟩
  push_cast
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- **The model for `ℚ(√5)`**, `ω = (1+t)/2`, `ω² = 1 + ω`. -/
theorem exists_intModel_five (h : QuadraticIntegralBasis.{u}) {t : K} (ht : t ^ 2 = 5)
    (htop : IntermediateField.adjoin ℚ ({t} : Set K) = ⊤) :
    ∃ M : IntModel K 1 1, M.ω = (1 + t) / 2 ∧ M.rp = (1 + Real.sqrt 5) / 2 ∧
      M.rm = (1 - Real.sqrt 5) / 2 := by
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hm : t ^ 2 = ((5 : ℤ) : K) := by simpa using ht
  have hadj : Algebra.adjoin ℚ ({(1 + t) / 2} : Set K) = ⊤ := by
    have hmem : t ∈ Algebra.adjoin ℚ ({(1 + t) / 2} : Set K) := by
      have h2 : (1 + t) / 2 + (1 + t) / 2 - 1 = t := by ring
      have h3 : (1 + t) / 2 + (1 + t) / 2 - 1 ∈ Algebra.adjoin ℚ ({(1 + t) / 2} : Set K) :=
        Subalgebra.sub_mem _
          (Subalgebra.add_mem _ (Algebra.self_mem_adjoin_singleton ℚ _)
            (Algebra.self_mem_adjoin_singleton ℚ _)) (Subalgebra.one_mem _)
      rwa [h2] at h3
    refine eq_top_iff.2 ?_
    rw [← adjoin_top_of_intermediate htop]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hmem)
  refine ⟨IntModel.build ((1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) (by push_cast; ring) ?_
    irr5' (by linarith) (by push_cast; linear_combination (1 / 4 : K) * ht) hadj
    (int_coords_of_basis h squarefree_five (by norm_num) hm htop (by norm_num)), rfl, rfl, rfl⟩
  push_cast
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- Model of `K` with `RootField K 2` (the generator `ω² = 2` is chosen by the model). -/
theorem exists_intModel_two_of_rootField (h : QuadraticIntegralBasis.{u}) (hK : RootField K 2) :
    ∃ M : IntModel K 2 0, M.ω ^ 2 = 2 ∧ M.rp = Real.sqrt 2 ∧ M.rm = -Real.sqrt 2 := by
  obtain ⟨t, ht, htop⟩ := hK
  obtain ⟨M, h1, h2, h3⟩ := exists_intModel_two h (t := t) (by simpa using ht) htop
  exact ⟨M, by rw [h1]; simpa using ht, h2, h3⟩

/-- Model of `K` with `RootField K 3`. -/
theorem exists_intModel_three_of_rootField (h : QuadraticIntegralBasis.{u}) (hK : RootField K 3) :
    ∃ M : IntModel K 3 0, M.ω ^ 2 = 3 ∧ M.rp = Real.sqrt 3 ∧ M.rm = -Real.sqrt 3 := by
  obtain ⟨t, ht, htop⟩ := hK
  obtain ⟨M, h1, h2, h3⟩ := exists_intModel_three h (t := t) (by simpa using ht) htop
  exact ⟨M, by rw [h1]; simpa using ht, h2, h3⟩

/-- Model of `K` with `RootField K 5`; here `ω = (1+t)/2` with `t² = 5`. -/
theorem exists_intModel_five_of_rootField (h : QuadraticIntegralBasis.{u}) (hK : RootField K 5) :
    ∃ (t : K) (M : IntModel K 1 1), t ^ 2 = 5 ∧ M.ω = (1 + t) / 2 ∧
      M.rp = (1 + Real.sqrt 5) / 2 ∧ M.rm = (1 - Real.sqrt 5) / 2 := by
  obtain ⟨t, ht, htop⟩ := hK
  have ht' : t ^ 2 = 5 := by simpa using ht
  obtain ⟨M, h1, h2, h3⟩ := exists_intModel_five h ht' htop
  exact ⟨t, M, ht', h1, h2, h3⟩

end Concrete

end QuadUnits
end Formalization
