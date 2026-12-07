/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.RamifiedRoot
public import KitaokaConjecture.QuadraticIntegerModel
public import Mathlib.NumberTheory.Real.Irrational

/-! # Ramified rigidity: Lemma 5.3, Proposition 5.4 and Corollary 5.5 -/

public section

open NumberField Polynomial IntermediateField

namespace Formalization
namespace RamifiedRigidity

universe u

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
theorem minpoly_eq_of_quadratic_aux {L M : Type*} [Field L] [Field M] [Algebra L M] {y : M}
    (hint : IsIntegral L y) (hy : y ∉ Set.range (algebraMap L M)) (a b : L)
    (h : y ^ 2 + algebraMap L M a * y + algebraMap L M b = 0) :
    minpoly L y = X ^ 2 + C a * X + C b := by
  have hmon : (X ^ 2 + C a * X + C b : L[X]).Monic := by
    monicity!
  have hdeg : (X ^ 2 + C a * X + C b : L[X]).natDegree = 2 := by compute_degree!
  have hdvd : minpoly L y ∣ (X ^ 2 + C a * X + C b : L[X]) := by
    apply minpoly.dvd
    simpa using h
  have hge : 2 ≤ (minpoly L y).natDegree := by
    have h1 : 0 < (minpoly L y).natDegree := minpoly.natDegree_pos hint
    have h2 : (minpoly L y).natDegree ≠ 1 := by
      intro h1'
      rw [minpoly.natDegree_eq_one_iff] at h1'
      exact hy h1'
    omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd
    (by omega)).symm

theorem minpoly_eq_of_quadratic (F : IntermediateField ℚ K) {y : K} (hy : y ∉ F) (a b : F)
    (h : y ^ 2 + (a : K) * y + (b : K) = 0) :
    minpoly F y = X ^ 2 + C a * X + C b :=
  minpoly_eq_of_quadratic_aux (Algebra.IsIntegral.isIntegral y)
    (fun ⟨c, hc⟩ => hy (hc ▸ c.2)) a b h

theorem trace_eq_zero_of_sq_mem (F : IntermediateField ℚ K) {w : K} (hw : w ∉ F)
    (hw2 : w ^ 2 ∈ F) : Algebra.trace ℚ K w = 0 := by
  have hmp : minpoly F w = X ^ 2 + C (0 : F) * X + C (-(⟨w ^ 2, hw2⟩ : F)) :=
    minpoly_eq_of_quadratic F hw 0 (-(⟨w ^ 2, hw2⟩ : F)) (by simp)
  have h1 : Algebra.trace F K w = 0 := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hmp]
    have : (X ^ 2 + C (0 : F) * X + C (-(⟨w ^ 2, hw2⟩ : F)) : F[X]).nextCoeff = 0 := by
      rw [Polynomial.nextCoeff]
      have : (X ^ 2 + C (0 : F) * X + C (-(⟨w ^ 2, hw2⟩ : F)) : F[X]).natDegree = 2 := by
        compute_degree!
      rw [this]; simp
    rw [this]; simp
  rw [← Algebra.trace_trace (S := F), h1, map_zero]

/-! ### Basic facts on total positivity and traces -/

theorem Pos.add {a b : 𝓞 K} (ha : Pos a) (hb : Pos b) : Pos (a + b) := by
  intro σ
  have := add_pos (ha σ) (hb σ)
  simpa using this

omit [NumberField K] in
theorem pos_sq {y : 𝓞 K} (hy : y ≠ 0) : Pos (y ^ 2) := by
  intro σ
  have h : σ (y : K) ≠ 0 := by
    intro h0
    have := (map_eq_zero σ).1 h0
    exact hy (by exact_mod_cast this)
  have h2 : 0 < (σ (y : K)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  simpa using h2

/-- The additive subgroup underlying an intermediate field. -/
@[expose] def fieldSubgroup (F : IntermediateField ℚ K) : AddSubgroup K :=
  F.toSubfield.toAddSubgroup

theorem mem_fieldSubgroup {F : IntermediateField ℚ K} {x : K} :
    x ∈ fieldSubgroup F ↔ x ∈ F := Iff.rfl

omit [NumberField K] in
theorem traceMinimal_of_pair {S : AddSubgroup K} {x a b : 𝓞 K} (hx : TraceMinimal S x)
    (ha : Pos a) (hb : Pos b) (haS : (a : K) ∉ S) (hbS : (b : K) ∉ S)
    (hab : a + b = 2 * x) : TraceMinimal S a := by
  obtain ⟨hxp, hxS, hxmin⟩ := hx
  have h1 := hxmin a ha haS
  have h2 := hxmin b hb hbS
  have h3 : Algebra.trace ℤ (𝓞 K) a + Algebra.trace ℤ (𝓞 K) b
      = Algebra.trace ℤ (𝓞 K) x + Algebra.trace ℤ (𝓞 K) x := by
    rw [← map_add, hab, two_mul, map_add]
  refine ⟨ha, haS, fun z hz hzS => ?_⟩
  have := hxmin z hz hzS
  omega

/-- Core of Lemma 5.3: the case where the two squares `r²` and `r'²` lie in `F`. -/
theorem exists_minimal_square_core (F : IntermediateField ℚ K) (T : 𝓞 K) (hT : T ^ 2 = 2)
    (hTF : (T : K) ∈ F) {x r s r' : 𝓞 K}
    (hx2 : 2 * x = r ^ 2 + s ^ 2) (hrr' : T * r' = r + s)
    (hr : ((r : K)) ^ 2 ∈ F) (hr' : ((r' : K)) ^ 2 ∈ F)
    (hmin : TraceMinimal (fieldSubgroup F) x) :
    ∃ y : 𝓞 K, TraceMinimal (fieldSubgroup F) (y ^ 2) := by
  have hxF : (x : K) ∉ F := hmin.2.1
  have hs : s = T * r' - r := by rw [hrr']; ring
  have hxe : x = r ^ 2 + r' ^ 2 - T * (r * r') := by
    have h2 : (2 : 𝓞 K) * x = 2 * (r ^ 2 + r' ^ 2 - T * (r * r')) := by
      rw [hx2, hs]; linear_combination (r' ^ 2) * hT
    exact mul_left_cancel₀ two_ne_zero h2
  have hTrr : ((T * (r * r') : 𝓞 K) : K) ∉ F := by
    intro h
    apply hxF
    have : (x : K) = (r : K) ^ 2 + (r' : K) ^ 2 - ((T * (r * r') : 𝓞 K) : K) := by
      rw [hxe]; push_cast; ring
    rw [this]
    exact F.sub_mem (F.add_mem hr hr') h
  have hw : ((r * r' : 𝓞 K) : K) ∉ F := by
    intro h
    apply hTrr
    push_cast at h ⊢
    exact F.mul_mem hTF h
  have hw2 : (((r * r' : 𝓞 K) : K)) ^ 2 ∈ F := by
    push_cast; rw [mul_pow]; exact F.mul_mem hr hr'
  have hw' : (((T * (r * r') : 𝓞 K) : K)) ^ 2 ∈ F := by
    have : (((T * (r * r') : 𝓞 K) : K)) ^ 2 = (T : K) ^ 2 * ((r * r' : 𝓞 K) : K) ^ 2 := by
      push_cast; ring
    rw [this]
    exact F.mul_mem (by rw [sq]; exact F.mul_mem hTF hTF) hw2
  have tr1 := trace_eq_zero_of_sq_mem F hw hw2
  have tr2 := trace_eq_zero_of_sq_mem F hTrr hw'
  have hyF : (((r + r') ^ 2 : 𝓞 K) : K) ∉ F := by
    intro h
    apply hw
    have e : (((r * r' : 𝓞 K)) : K) = ((1 / 2 : ℚ) : K) * ((((r + r') ^ 2 : 𝓞 K) : K)
        - ((r : K) ^ 2 + (r' : K) ^ 2)) := by
      push_cast; ring
    rw [e]
    exact F.mul_mem (SubfieldClass.ratCast_mem F _) (F.sub_mem h (F.add_mem hr hr'))
  have htr : Algebra.trace ℤ (𝓞 K) ((r + r') ^ 2) = Algebra.trace ℤ (𝓞 K) x := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_trace_int, Algebra.coe_trace_int]
    have e1 : (((r + r') ^ 2 : 𝓞 K) : K)
        = ((r ^ 2 + r' ^ 2 : 𝓞 K) : K) + (((r * r' : 𝓞 K) : K) + ((r * r' : 𝓞 K) : K)) := by
      push_cast; ring
    have e2 : (x : K) = ((r ^ 2 + r' ^ 2 : 𝓞 K) : K) - ((T * (r * r') : 𝓞 K) : K) := by
      rw [hxe]; push_cast; ring
    rw [e1, e2, map_add, map_add, map_sub, tr1, tr2]
    simp
  have hy0 : ((r + r') ^ 2 : 𝓞 K) ≠ 0 := by
    intro h
    apply hyF
    rw [h]
    exact F.zero_mem
  refine ⟨r + r', pos_sq ?_, hyF, fun z hz hzS => ?_⟩
  · intro h
    apply hy0
    rw [h]; ring
  · rw [htr]
    exact hmin.2.2 z hz hzS

/-! ### Square roots of integers and integrality -/

omit [NumberField K] in
theorem coe_two : ((2 : 𝓞 K) : K) = 2 := rfl

omit [NumberField K] in
theorem coe_pow_two (a : 𝓞 K) : ((a ^ 2 : 𝓞 K) : K) = (a : K) ^ 2 := rfl

omit [NumberField K] in
theorem exists_integral_of_sq {e : K} {a : 𝓞 K} (h : e ^ 2 = (a : K)) :
    ∃ e' : 𝓞 K, (e' : K) = e := by
  have : IsIntegral ℤ e :=
    IsIntegral.of_pow (n := 2) (by norm_num) (h ▸ RingOfIntegers.isIntegral_coe a)
  exact ⟨⟨e, this⟩, rfl⟩

omit [NumberField K] in
theorem exists_ringOfIntegers_sqrt_two {t : K} (ht : t ^ 2 = 2) :
    ∃ T : 𝓞 K, (T : K) = t ∧ T ^ 2 = 2 := by
  obtain ⟨T, hT⟩ := exists_integral_of_sq (e := t) (a := 2) (by rw [coe_two]; exact ht)
  refine ⟨T, hT, ?_⟩
  apply RingOfIntegers.ext
  rw [coe_pow_two, coe_two, hT, ht]

theorem sqrt_two_ne_zero {T : 𝓞 K} (hT : T ^ 2 = 2) : T ≠ 0 := by
  rintro rfl
  simp at hT

theorem exists_half_sum {T x r s : 𝓞 K} (hT : T ^ 2 = 2) (h : 2 * x = r ^ 2 + s ^ 2) :
    ∃ r' : 𝓞 K, T * r' = r + s ∧ r' ^ 2 = x + r * s := by
  have hT0 : T ≠ 0 := sqrt_two_ne_zero hT
  have hTK : (T : K) ≠ 0 := fun h0 => hT0 (RingOfIntegers.ext (by simpa using h0))
  have hTK2 : (T : K) ^ 2 = 2 := by
    have := congrArg (fun z : 𝓞 K => (z : K)) hT
    simpa [coe_pow_two, coe_two] using this
  have hsq : (((r + s : 𝓞 K) : K) / (T : K)) ^ 2 = ((x + r * s : 𝓞 K) : K) := by
    rw [div_pow, hTK2]
    have h1 : (((r + s) ^ 2 : 𝓞 K)) = 2 * (x + r * s) := by linear_combination -h
    rw [← coe_pow_two, h1]
    have h3 : ((2 * (x + r * s) : 𝓞 K) : K) = 2 * ((x + r * s : 𝓞 K) : K) := rfl
    rw [h3]
    ring
  obtain ⟨r', hr'⟩ := exists_integral_of_sq hsq
  refine ⟨r', ?_, ?_⟩
  · apply RingOfIntegers.ext
    have : ((T * r' : 𝓞 K) : K) = (T : K) * (r' : K) := rfl
    rw [this, hr']
    field_simp
  · apply RingOfIntegers.ext
    rw [coe_pow_two, hr', hsq]

theorem not_all_mem_of_ne_top {F : IntermediateField ℚ K} (hF : F ≠ ⊤) :
    ¬ ∀ x : 𝓞 K, (x : K) ∈ F := by
  intro h
  apply hF
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  rw [← hab]
  exact F.div_mem (h a) (h b)

omit [NumberField K] in
theorem coe_mul' (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * b := rfl

theorem ne_zero_of_sq_not_mem {F : IntermediateField ℚ K} {r : 𝓞 K}
    (h : (r : K) ^ 2 ∉ F) : r ≠ 0 := by
  rintro rfl
  apply h
  simp

/-- Lemma 5.3 (in terms of an integral square root `T` of `2`): if `K ≠ ℚ(√2)`, there is
`y ∈ 𝓞 K` such that `y²` is `ℚ(√2)`-minimal. -/
theorem exists_minimal_square [IsTotallyReal K] (hDy : Dy K) {T : 𝓞 K} (hT : T ^ 2 = 2)
    (hne : IntermediateField.adjoin ℚ ({(T : K)} : Set K) ≠ ⊤) :
    ∃ y : 𝓞 K, TraceMinimal (fieldSubgroup (IntermediateField.adjoin ℚ ({(T : K)} : Set K)))
      (y ^ 2) := by
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({(T : K)} : Set K) with hFdef
  have hTF : (T : K) ∈ F := IntermediateField.mem_adjoin_simple_self ℚ _
  have h1 : (1 : K) ∈ fieldSubgroup F := F.one_mem
  have hO : ¬ ∀ x : 𝓞 K, (x : K) ∈ fieldSubgroup F := not_all_mem_of_ne_top hne
  obtain ⟨x, hx⟩ := exists_traceMinimal h1 hO
  by_cases hsq : IsSquare x
  · obtain ⟨y, hy⟩ := hsq
    exact ⟨y, by rw [sq, ← hy]; exact hx⟩
  have hind : Indecomp x := traceMinimal_indecomp h1 hO hx
  obtain ⟨r, s, h2x⟩ := hDy.2.1 x hind
  obtain ⟨r', hr'1, hr'2⟩ := exists_half_sum hT h2x
  have h2x' : 2 * x = r ^ 2 + (-s) ^ 2 := by rw [h2x]; ring
  obtain ⟨s', hs'1, hs'2⟩ := exists_half_sum hT h2x'
  have hxF : (x : K) ∉ F := hx.2.1
  -- first alternative: `r²` and `s²` both outside `F`
  by_cases hA : (r : K) ^ 2 ∉ F ∧ (s : K) ^ 2 ∉ F
  · exact ⟨r, traceMinimal_of_pair hx (pos_sq (ne_zero_of_sq_not_mem hA.1))
      (pos_sq (ne_zero_of_sq_not_mem hA.2)) hA.1 hA.2 h2x.symm⟩
  by_cases hB : (r' : K) ^ 2 ∉ F ∧ (s' : K) ^ 2 ∉ F
  · exact ⟨r', traceMinimal_of_pair hx (pos_sq (ne_zero_of_sq_not_mem hB.1))
      (pos_sq (ne_zero_of_sq_not_mem hB.2)) hB.1 hB.2 (by rw [hr'2, hs'2]; ring)⟩
  have hA' : (r : K) ^ 2 ∈ F ∨ (s : K) ^ 2 ∈ F := by
    by_contra h; push Not at h; exact hA h
  have hB' : (r' : K) ^ 2 ∈ F ∨ (s' : K) ^ 2 ∈ F := by
    by_contra h; push Not at h; exact hB h
  have hneg : ∀ a : 𝓞 K, ((-a : 𝓞 K) : K) ^ 2 = (a : K) ^ 2 := fun a => by
    have : ((-a : 𝓞 K) : K) = -(a : K) := rfl
    rw [this]; ring
  rcases hA' with ha | ha <;> rcases hB' with hb | hb
  · exact exists_minimal_square_core F T hT hTF h2x hr'1 ha hb hx
  · exact exists_minimal_square_core F T hT hTF h2x' hs'1 ha hb hx
  · exact exists_minimal_square_core F T hT hTF (by rw [h2x]; ring) (by rw [hr'1]; ring) ha hb hx
  · refine exists_minimal_square_core F T hT hTF (s := -r) (r' := -s') (by rw [h2x]; ring)
      (by rw [mul_neg, hs'1]; ring) ha ?_ hx
    rw [hneg]; exact hb

/-! ### Applying the integral basis of `ℚ(√2)` inside `K` -/

theorem coords_unique {t : K} (ht : t ^ 2 = 2) {p q : ℚ} (h : (p : K) + q * t = 0) :
    p = 0 ∧ q = 0 := by
  have hs : t*t = ((2 : ℤ) : K) + (0 : ℤ)*t := by simpa [← sq] using ht
  have hn := QuadUnits.nonroot_of_irrational (a := (2 : ℤ)) (b := (0 : ℤ))
    (rp := Real.sqrt 2) (rm := -Real.sqrt 2) (by simp)
    (by simp [mul_neg, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) irrational_sqrt_two
  exact QuadUnits.coords_unique_rat hn hs (p' := 0) (q' := 0) (by simpa using h)

/-- Apply [MilneANT, Example 2.41] in the generated subfield, not in the ambient field. -/
theorem exists_int_coords (hb : QuadraticIntegralBasis.{u}) {t : K} (ht : t ^ 2 = 2) {v : K}
    (hv : v ∈ IntermediateField.adjoin ℚ ({t} : Set K)) (hint : IsIntegral ℤ v) :
    ∃ a b : ℤ, v = a + b * t := by
  let F : IntermediateField ℚ K := ℚ⟮t⟯
  let T : F := IntermediateField.AdjoinSimple.gen ℚ t
  let V : F := ⟨v,hv⟩
  have hT : T ^ 2 = ((2 : ℤ) : F) := by
    apply (algebraMap F K).injective
    rw [map_pow, map_intCast]
    change t ^ 2 = _
    norm_num [ht]
  have hgen : IntermediateField.adjoin ℚ ({T} : Set F) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rfl
  have hV : IsIntegral ℤ V := (isIntegral_algebraMap_iff (A := F) (B := K)).mp hint
  obtain ⟨ab, he, _⟩ := (hb 2 QuadUnits.squarefree_two (by norm_num) F T hT hgen V).mp hV
  refine ⟨ab.1,ab.2,?_⟩
  have he' := congrArg (algebraMap F K) he
  simpa [V,T] using he'

/-! ### The conjugate of a unit satisfying a quadratic relation over `F` -/

/-- If `y ∉ F` is a unit of the integers with `y² + k y = u`, `k, u ∈ F`, then `u` is a unit
(this is the claim `u = -N_{F(y)/F}(y)` in the proof of Proposition 5.4). -/
theorem isIntegral_inv_of_quadratic (F : IntermediateField ℚ K) {y : K} (hy : y ∉ F)
    (hyinv : IsIntegral ℤ y⁻¹) {k u : K} (hk : k ∈ F) (hu : u ∈ F)
    (h : y ^ 2 + k * y = u) : IsIntegral ℤ u⁻¹ := by
  have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hmp : minpoly F y = X ^ 2 + C (⟨k, hk⟩ : F) * X + C (⟨-u, F.neg_mem hu⟩ : F) :=
    minpoly_eq_of_quadratic F hy ⟨k, hk⟩ ⟨-u, F.neg_mem hu⟩ (by simp; linear_combination h)
  have hroot : (-k - y) ∈ (minpoly F y).aroots K := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [hmp]
    simp
    linear_combination h
  set σ := (IntermediateField.algHomAdjoinIntegralEquiv F hint).symm ⟨-k - y, hroot⟩ with hσ
  have hσg : σ (IntermediateField.AdjoinSimple.gen F y) = -k - y :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hint _
  have hgi : IsIntegral ℤ (IntermediateField.AdjoinSimple.gen F y)⁻¹ := by
    rw [← isIntegral_algebraMap_iff (A := F⟮y⟯) (B := K) (R := ℤ)]
    simpa using hyinv
  have h1 : IsIntegral ℤ (σ (IntermediateField.AdjoinSimple.gen F y)⁻¹) :=
    hgi.map σ.toRingHom.toIntAlgHom
  rw [map_inv₀, hσg] at h1
  have hu : u = -(y * (-k - y)) := by linear_combination -h
  rw [hu, ← neg_inv, mul_inv]
  exact (hyinv.mul h1).neg

/-! ### The final step of Proposition 5.4: a unit of `ℤ[√2]` is `≡ 1 (mod √2)` -/

theorem mem_of_unit_quadratic (hbasis : QuadraticIntegralBasis.{u}) {F : IntermediateField ℚ K} {T : 𝓞 K} (hT : T ^ 2 = 2)
    (hF : F = IntermediateField.adjoin ℚ ({(T : K)} : Set K))
    {P : Ideal (𝓞 K)} (hTP : T ∈ P) {y k : 𝓞 K} (hyU : IsUnit y) (hyF : (y : K) ∉ F)
    (hkF : (k : K) ∈ F) (hzF : ((y ^ 2 + k * y + 1 : 𝓞 K) : K) ∈ F) :
    y ^ 2 + k * y + 1 ∈ P := by
  have hTK : (T : K) ^ 2 = 2 := by
    have := congrArg (fun z : 𝓞 K => (z : K)) hT
    simpa [coe_pow_two, coe_two] using this
  obtain ⟨w, hw⟩ := hyU.exists_right_inv
  have hwinv : (w : K) = (y : K)⁻¹ := by
    have : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : 𝓞 K => (z : K)) hw
      simpa using this
    exact eq_inv_of_mul_eq_one_right this
  have hyinv : IsIntegral ℤ (y : K)⁻¹ := hwinv ▸ RingOfIntegers.isIntegral_coe w
  set u0 : 𝓞 K := y ^ 2 + k * y with hu0
  have hu0K : (u0 : K) = (y : K) ^ 2 + (k : K) * y := by simp [hu0]
  have hu0F : (u0 : K) ∈ F := by
    have : (u0 : K) = ((y ^ 2 + k * y + 1 : 𝓞 K) : K) - 1 := by simp [hu0]
    rw [this]; exact F.sub_mem hzF F.one_mem
  have hyne : (y : K) ≠ 0 := by
    intro h0
    apply hyF; rw [h0]; exact F.zero_mem
  have hu0ne : (u0 : K) ≠ 0 := by
    intro h0
    apply hyF
    have : (y : K) * ((y : K) + k) = 0 := by rw [← h0, hu0K]; ring
    have h3 : (y : K) = -(k : K) := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hyne
      · linear_combination h
    rw [h3]; exact F.neg_mem hkF
  have hinvint := isIntegral_inv_of_quadratic F hyF hyinv hkF hu0F hu0K.symm
  have hinvF : (u0 : K)⁻¹ ∈ F := F.inv_mem hu0F
  rw [hF] at hu0F hinvF
  obtain ⟨a, b, hab⟩ := exists_int_coords hbasis hTK hu0F (RingOfIntegers.isIntegral_coe u0)
  obtain ⟨c, d, hcd⟩ := exists_int_coords hbasis hTK hinvF hinvint
  have hprod : ((u0 : K)) * (u0 : K)⁻¹ = 1 := mul_inv_cancel₀ hu0ne
  rw [hcd, hab] at hprod
  have hcoords : (((a * c + 2 * b * d - 1 : ℤ) : ℚ) : K) + ((a * d + b * c : ℤ) : ℚ) * (T : K) = 0 := by
    push_cast
    linear_combination hprod - (b * d : K) * hTK
  obtain ⟨h1, -⟩ := coords_unique hTK hcoords
  have h1' : a * c + 2 * b * d - 1 = 0 := by exact_mod_cast h1
  have hodd : Odd a := by
    by_contra hne
    rw [Int.not_odd_iff_even] at hne
    obtain ⟨m, hm⟩ := hne
    have h2 : (2 : ℤ) ∣ 1 := ⟨m * c + b * d, by rw [hm] at h1'; linarith⟩
    omega
  obtain ⟨m, hm⟩ := hodd
  have hu0O : u0 = (a : 𝓞 K) + (b : 𝓞 K) * T := by
    apply RingOfIntegers.ext
    rw [hab]; push_cast; rfl
  have hz : y ^ 2 + k * y + 1 = T * (T * ((m : 𝓞 K) + 1) + b) := by
    have : y ^ 2 + k * y + 1 = u0 + 1 := rfl
    rw [this, hu0O, hm]; push_cast
    linear_combination (-( (m : 𝓞 K) + 1)) * hT
  rw [hz]
  exact P.mul_mem_right _ hTP

/-! ### Proposition 5.4 -/

theorem exists_shift_of_minimal_square [IsTotallyReal K] {F : IntermediateField ℚ K} (hO : ¬ ∀ x : 𝓞 K, (x : K) ∈ F)
    {y : 𝓞 K} (hmin : TraceMinimal (fieldSubgroup F) (y ^ 2)) (d₀ : 𝓞 K) (A : ℕ)
    (hA : A = 1 ∨ A = 2) (hd : (A : 𝓞 K) * y ^ 2 = (d₀ * y) ^ 2) :
    ∃ c : 𝓞 K, (c = d₀ ∨ c = -d₀) ∧ ¬ IsUnit (y ^ 2 + c * y + 1) ∧
      (((y ^ 2 + c * y + 1 : 𝓞 K) : K) ∈ F ∨ Indecomp (y ^ 2 + c * y + 1)) := by
  obtain ⟨⟨-, -, hn1, hn2⟩, hdisj⟩ := sq_traceMinimal F.one_mem hO hA hd hmin
  have e : y ^ 2 + (-d₀) * y + 1 = y ^ 2 - d₀ * y + 1 := by ring
  rcases hdisj with h | h | h | h
  · exact ⟨d₀, Or.inl rfl, hn1, Or.inl h⟩
  · exact ⟨d₀, Or.inl rfl, hn1, Or.inr h⟩
  · exact ⟨-d₀, Or.inr rfl, by rw [e]; exact hn2, Or.inl (by rw [e]; exact h)⟩
  · exact ⟨-d₀, Or.inr rfl, by rw [e]; exact hn2, Or.inr (by rw [e]; exact h)⟩

theorem no_good_pair (hbasis : QuadraticIntegralBasis.{u}) {F : IntermediateField ℚ K} {T : 𝓞 K} (hT : T ^ 2 = 2)
    (hF : F = IntermediateField.adjoin ℚ ({(T : K)} : Set K)) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hTP : T ∈ P)
    (hPind : ∀ x : 𝓞 K, Indecomp x → ¬ IsUnit x → x ∈ P)
    {y b c : 𝓞 K} (hy2 : Indecomp (y ^ 2)) (hyF : (y : K) ∉ F)
    (hbF : (b : K) ∈ F) (hcF : (c : K) ∈ F) (hbc : IsUnit (b - c))
    (hzb : ((y ^ 2 + b * y + 1 : 𝓞 K) : K) ∈ F ∨ y ^ 2 + b * y + 1 ∈ P)
    (hzc : ((y ^ 2 + c * y + 1 : 𝓞 K) : K) ∈ F ∨ y ^ 2 + c * y + 1 ∈ P) : False := by
  obtain ⟨w, hw⟩ := hbc.exists_right_inv
  have hdiff : (y ^ 2 + b * y + 1) - (y ^ 2 + c * y + 1) = (b - c) * y := by ring
  have notBothP : ¬ (y ^ 2 + b * y + 1 ∈ P ∧ y ^ 2 + c * y + 1 ∈ P) := by
    rintro ⟨h1, h2⟩
    have h3 : (b - c) * y ∈ P := hdiff ▸ P.sub_mem h1 h2
    have h4 : y ∈ P := by
      have := P.mul_mem_left w h3
      have e : w * ((b - c) * y) = y := by linear_combination y * hw
      rwa [e] at this
    have h5 : (1 : 𝓞 K) ∈ P := by
      have := P.sub_mem h1 (P.add_mem (P.mul_mem_left y h4) (P.mul_mem_left b h4))
      have e : (y ^ 2 + b * y + 1) - (y * y + b * y) = 1 := by ring
      rwa [e] at this
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h5 isUnit_one)
  have notBothF : ¬ (((y ^ 2 + b * y + 1 : 𝓞 K) : K) ∈ F ∧
      ((y ^ 2 + c * y + 1 : 𝓞 K) : K) ∈ F) := by
    rintro ⟨h1, h2⟩
    have h3 : (((b - c) * y : 𝓞 K) : K) ∈ F := by rw [← hdiff]; exact F.sub_mem h1 h2
    have hbc0 : ((b - c : 𝓞 K) : K) ≠ 0 := by
      intro h0
      have : b - c = 0 := RingOfIntegers.ext (by simpa using h0)
      exact hbc.ne_zero this
    have hbcF : ((b - c : 𝓞 K) : K) ∈ F := F.sub_mem hbF hcF
    apply hyF
    have : (y : K) = (((b - c) * y : 𝓞 K) : K) / ((b - c : 𝓞 K) : K) := by
      rw [coe_mul']; field_simp
    rw [this]
    exact F.div_mem h3 hbcF
  have hone : y ^ 2 + b * y + 1 ∈ P ∨ y ^ 2 + c * y + 1 ∈ P := by
    rcases hzb with h | h
    · rcases hzc with h' | h'
      · exact absurd ⟨h, h'⟩ notBothF
      · exact Or.inr h'
    · exact Or.inl h
  have hyP : y ∉ P := by
    intro hy
    have h5 : (1 : 𝓞 K) ∈ P := by
      rcases hone with h | h
      · have := P.sub_mem h (P.add_mem (P.mul_mem_left y hy) (P.mul_mem_left b hy))
        have e : (y ^ 2 + b * y + 1) - (y * y + b * y) = 1 := by ring
        rwa [e] at this
      · have := P.sub_mem h (P.add_mem (P.mul_mem_left y hy) (P.mul_mem_left c hy))
        have e : (y ^ 2 + c * y + 1) - (y * y + c * y) = 1 := by ring
        rwa [e] at this
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h5 isUnit_one)
  have hy2P : y ^ 2 ∉ P := fun h => hyP (hP.mem_of_pow_mem 2 h)
  have hy2U : IsUnit (y ^ 2) := by
    by_contra hn
    exact hy2P (hPind _ hy2 hn)
  have hyU : IsUnit y := (isUnit_pow_iff two_ne_zero).1 hy2U
  have hbP : y ^ 2 + b * y + 1 ∈ P := by
    rcases hzb with h | h
    · exact mem_of_unit_quadratic hbasis hT hF hTP hyU hyF hbF h
    · exact h
  have hcP : y ^ 2 + c * y + 1 ∈ P := by
    rcases hzc with h | h
    · exact mem_of_unit_quadratic hbasis hT hF hTP hyU hyF hcF h
    · exact h
  exact notBothP ⟨hbP, hcP⟩

/-- Proposition 5.4: under (Dy), `K = ℚ(√2)`. -/
theorem rootField_two_of_dy [IsTotallyReal K] (hbasis : QuadraticIntegralBasis.{u}) (hN : NormSuperadditivity.{u})
    (hsig : UnitSignatureIndex.{u})
    (hDy : Dy K) : RootField K 2 := by
  obtain ⟨t, ht⟩ := exists_sqrt_two_of_Dy hN hsig hDy
  obtain ⟨T, hTt, hT⟩ := exists_ringOfIntegers_sqrt_two ht
  by_contra hnot
  have hne : IntermediateField.adjoin ℚ ({(T : K)} : Set K) ≠ ⊤ := by
    intro htop
    apply hnot
    exact ⟨(T : K), by rw [hTt, ht]; norm_num, htop⟩
  obtain ⟨y, hy⟩ := exists_minimal_square hDy hT hne
  obtain ⟨P, ⟨⟨hPp, h2P⟩, h2P2⟩, hPind⟩ := hDy.2.2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({(T : K)} : Set K) with hF
  have hTF : (T : K) ∈ F := IntermediateField.mem_adjoin_simple_self ℚ _
  have hO : ¬ ∀ x : 𝓞 K, (x : K) ∈ F := not_all_mem_of_ne_top hne
  have hTP : T ∈ P := hPp.mem_of_pow_mem 2 (by rw [hT]; exact h2P)
  have hyF : (y : K) ∉ F := fun h => hy.2.1 (by
    change (((y ^ 2 : 𝓞 K)) : K) ∈ F
    rw [coe_pow_two, sq]; exact F.mul_mem h h)
  have hy2 : Indecomp (y ^ 2) := traceMinimal_indecomp F.one_mem hO hy
  obtain ⟨b, hb, hbU, hbF⟩ := exists_shift_of_minimal_square hO hy 1 1 (Or.inl rfl) (by simp)
  obtain ⟨c, hc, hcU, hcF⟩ := exists_shift_of_minimal_square hO hy T 2 (Or.inr rfl)
    (by push_cast; rw [mul_pow, hT])
  have hbmem : (b : K) ∈ F := by
    rcases hb with rfl | rfl
    · simp
    · simp
  have hcmem : (c : K) ∈ F := by
    rcases hc with rfl | rfl
    · exact hTF
    · simpa using F.neg_mem hTF
  have hbc : IsUnit (b - c) := by
    rcases hb with hb | hb <;> rcases hc with hc | hc <;> rw [hb, hc]
    · exact IsUnit.of_mul_eq_one (-1 - T) (by linear_combination hT)
    · exact IsUnit.of_mul_eq_one (T - 1) (by linear_combination hT)
    · exact IsUnit.of_mul_eq_one (1 - T) (by linear_combination hT)
    · exact IsUnit.of_mul_eq_one (1 + T) (by linear_combination hT)
  have hzb : ((y ^ 2 + b * y + 1 : 𝓞 K) : K) ∈ F ∨ y ^ 2 + b * y + 1 ∈ P := by
    rcases hbF with h | h
    · exact Or.inl h
    · exact Or.inr (hPind _ h hbU)
  have hzc : ((y ^ 2 + c * y + 1 : 𝓞 K) : K) ∈ F ∨ y ^ 2 + c * y + 1 ∈ P := by
    rcases hcF with h | h
    · exact Or.inl h
    · exact Or.inr (hPind _ h hcU)
  exact no_good_pair hbasis hT hF hPp hTP hPind hy2 hyF hbmem hcmem hbc hzb hzc

/-! ### Corollary 5.5 -/

theorem two_not_isUnit : ¬ IsUnit (2 : 𝓞 K) := by
  rintro ⟨u, hu⟩
  have h1 : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  have h2 : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * 2 = 1 := by
    have := congrArg (fun z : 𝓞 K => (z : K)) h1
    simpa [coe_two] using this
  have h3 : ((((1 : ℚ) / 2 : ℚ)) : K) = (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    push_cast; field_simp; linear_combination -h2
  have h4 : IsIntegral ℤ (((1 : ℚ) / 2 : ℚ) : K) := h3 ▸ RingOfIntegers.isIntegral_coe _
  have h5 : IsIntegral ℤ ((1 : ℚ) / 2) := isIntegral_algebraMap_iff (A := ℚ) (B := K) |>.1 h4
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h5
  have : (z : ℚ) = 1 / 2 := by simpa using hz
  have h6 : (2 * z : ℚ) = 1 := by rw [this]; norm_num
  have h7 : 2 * z = 1 := by exact_mod_cast h6
  omega

omit [NumberField K] in
theorem norm_unit_natAbs {u : 𝓞 K} (hu : IsUnit u) : (Algebra.norm ℤ u).natAbs = 1 := by
  have : IsUnit (Algebra.norm ℤ u) := hu.map (Algebra.norm ℤ)
  exact Int.isUnit_iff_natAbs_eq.1 this

/-- Corollary 5.5: if `√2 ∈ K` and every indecomposable has the form `x²` or `(2 + √2) x²`
with `x ∈ 𝓞 K`, then `K = ℚ(√2)`. -/
theorem rootField_two_of_indecomp_shapes [IsTotallyReal K] (hbasis : QuadraticIntegralBasis.{u}) (hN : NormSuperadditivity.{u})
    (hsig : UnitSignatureIndex.{u}) (hdesc : UnsquaringNonunits.{u}) {t : K} (ht : t ^ 2 = 2)
    (hind : ∀ α : 𝓞 K, Indecomp α →
      (∃ x : 𝓞 K, α = x ^ 2) ∨ ∃ x : 𝓞 K, (α : K) = (2 + t) * (x : K) ^ 2) :
    RootField K 2 := by
  obtain ⟨T, hTt, hT⟩ := exists_ringOfIntegers_sqrt_two ht
  have hind' : ∀ α : 𝓞 K, Indecomp α →
      (∃ x : 𝓞 K, α = x ^ 2) ∨ ∃ x : 𝓞 K, α = (2 + T) * x ^ 2 := by
    intro α hα
    rcases hind α hα with h | ⟨x, hx⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, RingOfIntegers.ext ?_⟩
      rw [hx, coe_mul', coe_pow_two, ← hTt]
      rfl
  -- a dyadic prime `P`
  have hspan : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    intro h
    exact two_not_isUnit ((Ideal.span_singleton_eq_top).1 h)
  obtain ⟨P, hPmax, hPle⟩ := Ideal.exists_le_maximal _ hspan
  have hPp : P.IsPrime := hPmax.isPrime
  have h2P : (2 : 𝓞 K) ∈ P := hPle (Ideal.mem_span_singleton_self _)
  have hTP : T ∈ P := hPp.mem_of_pow_mem 2 (by rw [hT]; exact h2P)
  have h2P2 : (2 : 𝓞 K) ∈ P ^ 2 := by
    rw [sq, ← hT, sq]; exact Ideal.mul_mem_mul hTP hTP
  have hlamP : (2 + T : 𝓞 K) ∈ P := P.add_mem h2P hTP
  -- `U⁺ = U²`
  have hunits : PosUnitsSquare K := by
    intro u hu
    have hind_u : Indecomp (u : 𝓞 K) := by
      apply hu.indecomp_of_natAbs_norm_lt hN
      rw [norm_unit_natAbs u.isUnit]
      exact Nat.one_lt_two_pow (Module.finrank_pos.ne')
    rcases hind' _ hind_u with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hxu : IsUnit x := by
        apply isUnit_of_mul_isUnit_left (y := x)
        rw [← sq, ← hx]; exact u.isUnit
      refine ⟨hxu.unit, ?_⟩
      apply Units.ext
      simp [hx, sq]
    · exfalso
      have : (u : 𝓞 K) ∈ P := by rw [hx]; exact P.mul_mem_right _ hlamP
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P this u.isUnit)
  have hnonsq : ∀ α : 𝓞 K, Indecomp α → ¬ IsSquare α → α ∈ P := by
    intro α hα hns
    rcases hind' α hα with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact absurd ⟨x, by rw [hx, sq]⟩ hns
    · rw [hx]; exact P.mul_mem_right _ hlamP
  have hDy : Dy K := by
    refine ⟨hunits, ?_, P, ⟨⟨hPp, h2P⟩, h2P2⟩, ?_⟩
    · intro α hα
      rcases hind' α hα with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨x, x, by rw [hx]; ring⟩
      · refine ⟨x, (1 + T) * x, ?_⟩
        rw [hx]; linear_combination (-(x ^ 2)) * hT
    · intro α hα hnu
      by_contra hn
      exact hnu (isUnit_of_indecomp_not_mem hdesc hunits P hPp hnonsq α hα hn)
  exact rootField_two_of_dy hbasis hN hsig hDy

end RamifiedRigidity

end Formalization
