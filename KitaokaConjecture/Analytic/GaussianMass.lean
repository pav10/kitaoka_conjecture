/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.PoissonSummation

/-!
# Gaussian mass of a lattice and a primitive sublattice

We prove the inequality `ρₛ(𝓛) ≤ ρₛ(𝓛') ρₛ(π(𝓛))` of [RS, Lemma 2.3, arXiv:1611.05979], where
`𝓛' = 𝓛 ∩ V` is a primitive sublattice spanning `V` and `π` is the orthogonal projection onto
`Vᗮ`. Grouping `𝓛` along the fibres of `π`, each fibre is a translate of `𝓛'`, and the Gaussian
mass of a translate `𝓛' + t` is at most that of `𝓛'` by Poisson summation over `𝓛'`, the
Fourier transform of the Gaussian being nonnegative.
-/

public section

namespace Formalization

open MeasureTheory Module Submodule
open scoped FourierTransform RealInnerProductSpace

universe u

section Gaussian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem exp_neg_mul_norm_add_sq_le {b : ℝ} (hb : 0 ≤ b) (x t : F) :
    Real.exp (-b * ‖x + t‖ ^ 2) ≤ Real.exp (b * ‖t‖ ^ 2) * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
  rw [← Real.exp_add]
  gcongr
  have h : ‖x‖ ≤ ‖x + t‖ + ‖t‖ := by
    simpa using norm_sub_le (x + t) t
  have h0 := norm_nonneg x
  have h1 := norm_nonneg (x + t)
  have h2 := norm_nonneg t
  have h3 : ‖x‖ ^ 2 ≤ 2 * ‖x + t‖ ^ 2 + 2 * ‖t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x + t‖ - ‖t‖)]
  nlinarith

theorem summable_exp_neg_mul_norm_add_sq (M : Submodule ℤ F) [DiscreteTopology M]
    [IsZLattice ℝ M] {b : ℝ} (hb : 0 < b) (t : F) :
    Summable fun z : M => Real.exp (-b * ‖(z : F) + t‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun z => exp_neg_mul_norm_add_sq_le hb.le _ t)
    ((summable_exp_neg_mul_norm_sq M (by positivity : 0 < b / 2)).mul_left _)

/-- Every point of `F` lies within a fixed distance of a full lattice. -/
theorem exists_norm_add_le (M : Submodule ℤ F) [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ R : ℝ, ∀ t : F, ∃ z : M, ‖(z : F) + t‖ ≤ R := by
  set B := (Module.Free.chooseBasis ℤ M).ofZLatticeBasis ℝ M
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (ZSpan.fundamentalDomain_isBounded B)
  refine ⟨R, fun t => ?_⟩
  have hmem : -((ZSpan.floor B t : F)) ∈ M := by
    have h := Module.Basis.ofZLatticeBasis_span ℝ M (Module.Free.chooseBasis ℤ M)
    have h2 : -((ZSpan.floor B t : F)) ∈ span ℤ (Set.range B) := neg_mem (ZSpan.floor B t).2
    exact h.le h2
  refine ⟨⟨_, hmem⟩, ?_⟩
  have := hR _ (ZSpan.fract_mem_fundamentalDomain B t)
  rwa [ZSpan.fract_apply, sub_eq_neg_add] at this

variable [MeasurableSpace F] [BorelSpace F]

theorem norm_fourier_comp_add_right (f : F → ℂ) (t w : F) :
    ‖𝓕 (fun v => f (v + t)) w‖ = ‖𝓕 f w‖ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h : ∫ v, 𝐞 (-⟪v, w⟫) • f (v + t) =
      ∫ v, ((𝐞 ⟪t, w⟫ : Circle) : ℂ) * (𝐞 (-⟪v, w⟫) • f v) := by
    refine Eq.trans ?_
      (integral_add_right_eq_self (fun v => ((𝐞 ⟪t, w⟫ : Circle) : ℂ) * (𝐞 (-⟪v, w⟫) • f v)) t)
    congr 1
    ext v
    simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_add_left]
    congr 3
    ring
  rw [h, integral_const_mul, norm_mul, Circle.norm_coe, one_mul]

theorem fourier_cexp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (w : F) :
    𝓕 (fun v : F => Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      (((Real.pi / b) ^ ((finrank ℝ F : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2 / b) * ‖w‖ ^ 2) : ℝ) : ℂ) := by
  rw [fourier_gaussian_innerProductSpace (by simpa using hb) w, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **Gaussian mass of a translate.** For a full lattice `M`, `b > 0` and any `t`,
`∑_{z ∈ M} e^{-b‖z + t‖²} ≤ ∑_{z ∈ M} e^{-b‖z‖²}`: by Poisson summation both sides are
`vol(M)⁻¹ ∑_{y ∈ M*}` of the Fourier transform, which for `t` differs from the one for `0`
by a phase, and the latter is nonnegative. -/
theorem tsum_exp_neg_mul_norm_add_sq_le (M : Submodule ℤ F)
    [DiscreteTopology M] [IsZLattice ℝ M] {b : ℝ} (hb : 0 < b) (t : F) :
    ∑' z : M, Real.exp (-b * ‖(z : F) + t‖ ^ 2) ≤ ∑' z : M, Real.exp (-b * ‖(z : F)‖ ^ 2) := by
  set G : F → ℂ := fun v => Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) with hG
  set A : F → ℝ := fun w =>
    (Real.pi / b) ^ ((finrank ℝ F : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / b) * ‖w‖ ^ 2) with hA
  have hGA : ∀ w, 𝓕 G w = (A w : ℂ) := fun w => fourier_cexp_neg_mul_norm_sq hb w
  have hA0 : ∀ w, 0 ≤ A w := fun w => by positivity
  have hnorm : ∀ u : F, ‖G u‖ = Real.exp (-b * ‖u‖ ^ 2) := fun u => by
    rw [hG, Complex.norm_exp]
    congr 1
    norm_cast
  have hGreal : ∀ u : F, G u = (Real.exp (-b * ‖u‖ ^ 2) : ℂ) := fun u => by
    rw [hG, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hsumA : Summable fun y : dualLattice M => A y :=
    (summable_exp_neg_mul_norm_sq (dualLattice M) (by positivity : 0 < Real.pi ^ 2 / b)).mul_left _
  obtain ⟨C, hC⟩ := exists_exp_neg_mul_sq_le (by positivity : 0 < b / 2) (finrank ℝ F + 1)
  have key : ∀ t : F, ∑' x : M, G (x + t) =
      (ZLattice.covolume M : ℂ)⁻¹ * ∑' y : dualLattice M, 𝓕 (fun v => G (v + t)) y := by
    intro t
    refine tsum_eq_covolume_inv_mul_tsum_fourier M (fun v => G (v + t)) (by fun_prop)
      ⟨Real.exp (b * ‖t‖ ^ 2) * C, 1, one_pos, fun x => ?_⟩ ?_
    · rw [hnorm, show -(finrank ℝ F : ℝ) - 1 = -((finrank ℝ F + 1 : ℕ) : ℝ) by push_cast; ring,
        mul_assoc]
      refine (exp_neg_mul_norm_add_sq_le hb.le x t).trans ?_
      gcongr
      rw [neg_mul]
      exact hC _ (norm_nonneg _)
    · refine hsumA.congr fun y => ?_
      rw [norm_fourier_comp_add_right, hGA, Complex.norm_real, Real.norm_of_nonneg (hA0 _)]
  have hcov : 0 < ZLattice.covolume M := ZLattice.covolume_pos M volume
  have h0 := key 0
  simp only [add_zero, hGA] at h0
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h0
  have hreal : ∀ t : F, ((∑' z : M, Real.exp (-b * ‖(z : F) + t‖ ^ 2) : ℝ) : ℂ) =
      ∑' x : M, G (x + t) := fun t => by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun z => (hGreal _).symm
  have hrhs : ∑' z : M, Real.exp (-b * ‖(z : F)‖ ^ 2) =
      (ZLattice.covolume M)⁻¹ * ∑' y : dualLattice M, A y := by
    apply Complex.ofReal_injective
    rw [← h0, Complex.ofReal_tsum]
    exact tsum_congr fun z => (hGreal _).symm
  rw [hrhs]
  calc ∑' z : M, Real.exp (-b * ‖(z : F) + t‖ ^ 2)
      ≤ ‖((∑' z : M, Real.exp (-b * ‖(z : F) + t‖ ^ 2) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact Real.le_norm_self _
    _ = (ZLattice.covolume M)⁻¹ *
          ‖∑' y : dualLattice M, 𝓕 (fun v => G (v + t)) y‖ := by
        rw [hreal, key, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcov.le]
    _ ≤ (ZLattice.covolume M)⁻¹ * ∑' y : dualLattice M, A y := by
        gcongr
        refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun y => ?_))
        · refine hsumA.congr fun y => ?_
          rw [norm_fourier_comp_add_right, hGA, Complex.norm_real, Real.norm_of_nonneg (hA0 _)]
        · rw [norm_fourier_comp_add_right, hGA, Complex.norm_real, Real.norm_of_nonneg (hA0 _)]
  exact le_rfl

end Gaussian

section Primitive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intersection `L ∩ V` as a `ℤ`-submodule of `V`. -/
noncomputable def latticeInter (L : Submodule ℤ E) (V : Submodule ℝ E) : Submodule ℤ V :=
  L.comap (V.subtype.restrictScalars ℤ)

theorem mem_latticeInter {L : Submodule ℤ E} {V : Submodule ℝ E} {z : V} :
    z ∈ latticeInter L V ↔ (z : E) ∈ L :=
  Iff.rfl

instance discreteTopology_latticeInter (L : Submodule ℤ E) (V : Submodule ℝ E)
    [DiscreteTopology L] : DiscreteTopology (latticeInter L V) :=
  DiscreteTopology.of_continuous_injective
    (f := fun z : latticeInter L V => (⟨(z : V), mem_latticeInter.1 z.2⟩ : L))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    fun z w h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)

theorem isZLattice_latticeInter [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    (V : Submodule ℝ E) [DiscreteTopology L] (hV : span ℝ ((L : Set E) ∩ V) = V) :
    IsZLattice ℝ (latticeInter L V) where
  span_top := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert hV using 2
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.2⟩
    · rintro ⟨hxL, hxV⟩
      exact ⟨⟨x, hxV⟩, hxL, rfl⟩

variable [FiniteDimensional ℝ E]

/-- The orthogonal projection `L → π(L)` onto `Vᗮ`. -/
noncomputable def projLattice (L : Submodule ℤ E) (V : Submodule ℝ E) :
    ↥(L : Set E) → ↥(Vᗮ.starProjection '' (L : Set E)) :=
  fun x => ⟨Vᗮ.starProjection x, Set.mem_image_of_mem _ x.2⟩

/-- Each fibre of `L → π(L)` is a translate of `L ∩ V`, and the Gaussian factors along
`E = V ⊕ Vᗮ`. -/
theorem exists_tsum_fiber_eq (L : Submodule ℤ E) (V : Submodule ℝ E) (b : ℝ)
    (y : (Vᗮ.starProjection '' (L : Set E) : Set E)) :
    ∃ t : V, ∑' x : projLattice L V ⁻¹' {y}, ENNReal.ofReal (Real.exp (-b * ‖x.1.1‖ ^ 2)) =
      ENNReal.ofReal (Real.exp (-b * ‖(y : E)‖ ^ 2)) *
        ∑' z : latticeInter L V, ENNReal.ofReal (Real.exp (-b * ‖(z : V) + t‖ ^ 2)) := by
  obtain ⟨x0, hx0, hy⟩ := y.2
  have hPV : ∀ v ∈ V, Vᗮ.starProjection v = 0 := fun v hv => by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.2 hv,
      sub_self]
  have hVP : ∀ u, Vᗮ.starProjection u = 0 → u ∈ V := fun u hu => by
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at hu
    rw [hu]
    exact V.starProjection_apply_mem u
  refine ⟨⟨V.starProjection x0, V.starProjection_apply_mem x0⟩, ?_⟩
  have hfib : ∀ x : projLattice L V ⁻¹' {y}, Vᗮ.starProjection x.1.1 = y :=
    fun x => congrArg Subtype.val x.2
  let e : latticeInter L V ≃ projLattice L V ⁻¹' {y} :=
    { toFun := fun z => ⟨⟨((z : V) : E) + x0, L.add_mem (mem_latticeInter.1 z.2) hx0⟩, by
        apply Subtype.ext
        simp [projLattice, map_add, hPV _ (z : V).2, hy]⟩
      invFun := fun x => ⟨⟨x.1.1 - x0, hVP _ (by rw [map_sub, hfib, hy, sub_self])⟩,
        L.sub_mem x.1.2 hx0⟩
      left_inv := fun z => by ext; simp
      right_inv := fun x => by ext; simp }
  rw [← e.tsum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  change -b * ‖((z : V) : E) + x0‖ ^ 2 =
    -b * ‖(y : E)‖ ^ 2 + -b * ‖((z : V) : E) + V.starProjection x0‖ ^ 2
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (((z : V) : E) + x0) V, map_add,
    Submodule.starProjection_eq_self_iff.2 (z : V).2, map_add, hPV _ (z : V).2, zero_add, hy]
  ring

end Primitive

open scoped ENNReal in
/-- **Gaussian mass of a lattice and a primitive sublattice** [RS, Lemma 2.3,
arXiv:1611.05979]: `ρₛ(L) ≤ ρₛ(L ∩ V) ρₛ(π(L))` with `π` the orthogonal projection onto `Vᗮ`,
for `V` spanned by `L ∩ V`; RS's characterization of equality is omitted. The proof uses Poisson
summation over `ℤⁿ` (`tsum_add_intPoint_eq_tsum_fourier`). -/
theorem gaussianMass_le_mul
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (hL : DiscreteTopology L)
    (V : Submodule ℝ E) (hV : Submodule.span ℝ ((L : Set E) ∩ V) = V) (s : ℝ) (hs : 0 < s) :
    let ρ : Set E → ℝ := fun A => ∑' x : A, Real.exp (-(Real.pi * ‖(x : E)‖ ^ 2) / s ^ 2)
    ρ L ≤ ρ ((L : Set E) ∩ V) * ρ (Vᗮ.starProjection '' L) := by
  intro ρ
  set b : ℝ := Real.pi / s ^ 2 with hb_def
  have hb : 0 < b := by positivity
  set γ : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) with hγ
  have hρ : ∀ A : Set E, ρ A = (∑' x : A, γ x).toReal := fun A => by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, hb_def]
    congr 1
    ring
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have : IsZLattice ℝ (latticeInter L V) := isZLattice_latticeInter L V hV
  set S : V → ℝ≥0∞ := fun t =>
    ∑' z : latticeInter L V, ENNReal.ofReal (Real.exp (-b * ‖(z : V) + t‖ ^ 2)) with hS
  -- the Gaussian mass of a translate of `L ∩ V` is at most that of `L ∩ V`
  have hS_le : ∀ t, S t ≤ ∑' x : ((L : Set E) ∩ V : Set E), γ x := fun t => by
    let e : latticeInter L V ≃ ((L : Set E) ∩ V : Set E) :=
      { toFun := fun z => ⟨(z : V), mem_latticeInter.1 z.2, (z : V).2⟩
        invFun := fun x => ⟨⟨x, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.tsum_eq, hS]
    simp only
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (summable_exp_neg_mul_norm_add_sq _ hb t)]
    have h0 := ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (summable_exp_neg_mul_norm_sq (latticeInter L V) hb)
    refine (ENNReal.ofReal_le_ofReal
      (tsum_exp_neg_mul_norm_add_sq_le (latticeInter L V) hb t)).trans (le_of_eq ?_)
    rw [h0]
    rfl
  -- and at least a fixed positive constant
  obtain ⟨R, hR⟩ := exists_norm_add_le (latticeInter L V)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-b * R ^ 2)) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hS_ge : ∀ t, c ≤ S t := fun t => by
    obtain ⟨z, hz⟩ := hR t
    refine le_trans ?_ (ENNReal.le_tsum z)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith
  -- fibres of the projection
  choose T hT using exists_tsum_fiber_eq L V b
  have hsplit : ∑' x : (L : Set E), γ x =
      ∑' y : (Vᗮ.starProjection '' (L : Set E) : Set E), γ y * S (T y) := by
    rw [← ENNReal.tsum_fiberwise (fun x : (L : Set E) => γ x) (projLattice L V)]
    exact tsum_congr hT
  have hup : ∑' x : (L : Set E), γ x ≤ (∑' x : ((L : Set E) ∩ V : Set E), γ x) *
      ∑' y : (Vᗮ.starProjection '' (L : Set E) : Set E), γ y := by
    rw [hsplit, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [mul_comm _ (γ y)]
    exact mul_le_mul_right (hS_le _) _
  have hlow : (∑' y : (Vᗮ.starProjection '' (L : Set E) : Set E), γ y) * c ≤
      ∑' x : (L : Set E), γ x := by
    rw [hsplit, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hS_ge _) _
  rw [hρ, hρ, hρ, ← ENNReal.toReal_mul]
  by_cases htop : ∑' x : (L : Set E), γ x = ⊤
  · rw [htop, ENNReal.toReal_top]
    exact ENNReal.toReal_nonneg
  · refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ ?_) hup
    · exact ne_top_of_le_ne_top htop (ENNReal.tsum_mono_subtype γ Set.inter_subset_left)
    · intro h
      rw [h, ENNReal.top_mul hc0] at hlow
      exact htop (top_le_iff.1 hlow)

end Formalization
