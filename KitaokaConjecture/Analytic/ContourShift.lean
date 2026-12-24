/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifting a line of integration past simple poles

The contour shift in the proof of [KKOY, Lemma 8.4], for an abstract function `f`:

* `rectBoundaryIntegral_inv_sub`: the integral of `(s - p)⁻¹` over the boundary of a rectangle
  containing `p` in its interior is `2πi`, computed with explicit branches of the logarithm;
* `rectBoundaryIntegral_eq_sum`: the residue theorem for a rectangle and finitely many simple
  poles in its interior, deduced from the Cauchy–Goursat theorem
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`;
* `integral_vertical_eq_sum_add_integral_vertical`: if `f` is holomorphic on the closed strip
  `a ≤ Re s ≤ b` except for simple poles `p` with residues `c p`, grows at most exponentially in
  `|Im s|` there, and is integrable on both boundary lines, then
  `(2π)⁻¹ ∫ f(b + it) dt = ∑ c p + (2π)⁻¹ ∫ f(a + it) dt`. As in the manuscript, one multiplies
  by `exp(δ s²)`, applies the residue theorem on rectangles, lets their height tend to infinity,
  and then lets `δ → 0⁺` by dominated convergence.
-/

public section

namespace Formalization

open Complex MeasureTheory Set Filter Topology
open scoped Interval

/-- The integral of `f` over the boundary of the rectangle with opposite corners `z` and `w`
(counterclockwise when `z.re ≤ w.re` and `z.im ≤ w.im`), in the form of
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • ∫ y : ℝ in z.im..w.im, f (z.re + y * I)

private theorem log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    Complex.log u - Complex.log (-u) = Real.pi * I := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]

private theorem log_sub_log_neg_of_im_neg {u : ℂ} (hu : u.im < 0) :
    Complex.log u - Complex.log (-u) = -(Real.pi * I) := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]

/-- Integral of `(s - p)⁻¹` along a horizontal segment `Im s = t ≠ Im p`. -/
private theorem integral_inv_sub_horizontal {p : ℂ} {t : ℝ} (ht : t ≠ p.im) (x₀ x₁ : ℝ) :
    ∫ x : ℝ in x₀..x₁, ((x : ℂ) + t * I - p)⁻¹ =
      Complex.log ((x₁ : ℂ) + t * I - p) - Complex.log ((x₀ : ℂ) + t * I - p) := by
  have hne : ∀ x : ℝ, (x : ℂ) + t * I - p ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; exact ht (by linarith)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Complex.log ((x : ℂ) + t * I - p)) (fun x _ => ?_) ?_
  · have h := (((hasDerivAt_id x).ofReal_comp).add_const ((t : ℂ) * I - p)).clog_real
      (by
        rw [Complex.mem_slitPlane_iff]; right
        simp only [id_eq, add_im, ofReal_im, sub_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add, ne_eq]
        exact fun h => ht (by linarith))
    convert h using 1
    · ext y; simp [add_sub_assoc]
    · simp [add_sub_assoc]
  · exact (Continuous.inv₀ (by fun_prop) hne).intervalIntegrable _ _

/-- `I` times the integral of `(s - p)⁻¹` along a vertical segment `Re s = σ > Re p`. -/
private theorem integral_inv_sub_vertical_right {p : ℂ} {σ : ℝ} (hσ : p.re < σ) (y₀ y₁ : ℝ) :
    I • ∫ y : ℝ in y₀..y₁, ((σ : ℂ) + y * I - p)⁻¹ =
      Complex.log ((σ : ℂ) + y₁ * I - p) - Complex.log ((σ : ℂ) + y₀ * I - p) := by
  have hne : ∀ y : ℝ, (σ : ℂ) + y * I - p ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => Complex.log ((σ : ℂ) + y * I - p)) (fun y _ => ?_) ?_
  · have hd : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I - p) I y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (σ : ℂ)
      simpa using this.sub_const p
    have h := hd.clog_real (by rw [Complex.mem_slitPlane_iff]; left; simp; linarith)
    convert h using 1
    simp [div_eq_mul_inv]
  · exact ((Continuous.inv₀ (by fun_prop) hne).const_smul I).intervalIntegrable _ _

/-- `I` times the integral of `(s - p)⁻¹` along a vertical segment `Re s = σ < Re p`, with the
branch `log(-(s - p))`. -/
private theorem integral_inv_sub_vertical_left {p : ℂ} {σ : ℝ} (hσ : σ < p.re) (y₀ y₁ : ℝ) :
    I • ∫ y : ℝ in y₀..y₁, ((σ : ℂ) + y * I - p)⁻¹ =
      Complex.log (-((σ : ℂ) + y₁ * I - p)) - Complex.log (-((σ : ℂ) + y₀ * I - p)) := by
  have hne : ∀ y : ℝ, (σ : ℂ) + y * I - p ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => Complex.log (-((σ : ℂ) + y * I - p))) (fun y _ => ?_) ?_
  · have hd : HasDerivAt (fun y : ℝ => -((σ : ℂ) + y * I - p)) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (σ : ℂ)
      have h2 := (this.sub_const p).neg
      simp only [id_eq, Complex.ofReal_one, one_mul] at h2
      exact h2
    have h := hd.clog_real (by rw [Complex.mem_slitPlane_iff]; left; simp; linarith)
    convert h using 1
    rw [neg_div_neg_eq]
    simp [div_eq_mul_inv]
  · exact ((Continuous.inv₀ (by fun_prop) hne).const_smul I).intervalIntegrable _ _

/-- The integral of `(s - p)⁻¹` over the boundary of a rectangle with `p` in its interior is
`2πi`. -/
theorem rectBoundaryIntegral_inv_sub {z w p : ℂ} (h₁ : z.re < p.re) (h₂ : p.re < w.re)
    (h₃ : z.im < p.im) (h₄ : p.im < w.im) :
    rectBoundaryIntegral (fun s => (s - p)⁻¹) z w = 2 * Real.pi * I := by
  rw [rectBoundaryIntegral, integral_inv_sub_horizontal h₃.ne, integral_inv_sub_horizontal h₄.ne',
    integral_inv_sub_vertical_right h₂, integral_inv_sub_vertical_left h₁]
  have e1 := log_sub_log_neg_of_im_pos (u := (z.re : ℂ) + w.im * I - p) (by simp; linarith)
  have e2 := log_sub_log_neg_of_im_neg (u := (z.re : ℂ) + z.im * I - p) (by simp; linarith)
  linear_combination e1 - e2

/-- A point of the closed rectangle lying on one of its four sides. -/
private def OnRectBoundary (z w s : ℂ) : Prop :=
  s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] ∧
    (s.re = z.re ∨ s.re = w.re ∨ s.im = z.im ∨ s.im = w.im)

private theorem onRectBoundary_horizontal {z w : ℂ} {x y : ℝ} (hx : x ∈ [[z.re, w.re]])
    (hy : y = z.im ∨ y = w.im) : OnRectBoundary z w ((x : ℂ) + y * I) := by
  refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
  · rcases hy with rfl | rfl <;> simp
  · rcases hy with rfl | rfl <;> simp

private theorem onRectBoundary_vertical {z w : ℂ} {x y : ℝ} (hy : y ∈ [[z.im, w.im]])
    (hx : x = z.re ∨ x = w.re) : OnRectBoundary z w ((x : ℂ) + y * I) := by
  refine ⟨⟨?_, by simpa using hy⟩, ?_⟩
  · rcases hx with rfl | rfl <;> simp
  · rcases hx with rfl | rfl <;> simp

/-- Two functions agreeing on the boundary of a rectangle have the same boundary integral. -/
private theorem rectBoundaryIntegral_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h : ∀ s, OnRectBoundary z w s → f s = g s) :
    rectBoundaryIntegral f z w = rectBoundaryIntegral g z w := by
  have h1 : (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) = ∫ x : ℝ in z.re..w.re, g (x + z.im * I) :=
    intervalIntegral.integral_congr fun x hx => h _ (onRectBoundary_horizontal hx (Or.inl rfl))
  have h2 : (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) = ∫ x : ℝ in z.re..w.re, g (x + w.im * I) :=
    intervalIntegral.integral_congr fun x hx => h _ (onRectBoundary_horizontal hx (Or.inr rfl))
  have h3 : (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) = ∫ y : ℝ in z.im..w.im, g (w.re + y * I) :=
    intervalIntegral.integral_congr fun y hy => h _ (onRectBoundary_vertical hy (Or.inr rfl))
  have h4 : (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = ∫ y : ℝ in z.im..w.im, g (z.re + y * I) :=
    intervalIntegral.integral_congr fun y hy => h _ (onRectBoundary_vertical hy (Or.inl rfl))
  unfold rectBoundaryIntegral
  rw [h1, h2, h3, h4]

/-- Integrability of `f` along the four sides of a rectangle. -/
private def BoundaryIntegrable (f : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im

private theorem boundaryIntegrable_of_continuousAt {f : ℂ → ℂ} {z w : ℂ}
    (h : ∀ s, OnRectBoundary z w s → ContinuousAt f s) : BoundaryIntegrable f z w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable fun t ht => ?_ <;>
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := f) ?_ (by fun_prop))
  · exact h _ (onRectBoundary_horizontal ht (Or.inl rfl))
  · exact h _ (onRectBoundary_horizontal ht (Or.inr rfl))
  · exact h _ (onRectBoundary_vertical ht (Or.inr rfl))
  · exact h _ (onRectBoundary_vertical ht (Or.inl rfl))

private theorem rectBoundaryIntegral_sub {f g : ℂ → ℂ} {z w : ℂ} (hf : BoundaryIntegrable f z w)
    (hg : BoundaryIntegrable g z w) :
    rectBoundaryIntegral (fun s => f s - g s) z w =
      rectBoundaryIntegral f z w - rectBoundaryIntegral g z w := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

private theorem rectBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectBoundaryIntegral (fun s => c * f s) z w = c * rectBoundaryIntegral f z w := by
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private theorem intervalIntegrable_finset_sum' {ι : Type*} (P : Finset ι) {g : ι → ℝ → ℂ}
    {a b : ℝ} (h : ∀ i ∈ P, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ P, g i x) volume a b := by
  have := IntervalIntegrable.sum P h
  convert this using 1
  ext x
  simp [Finset.sum_apply]

private theorem boundaryIntegrable_finset_sum {ι : Type*} (P : Finset ι) {f : ι → ℂ → ℂ}
    {z w : ℂ} (hf : ∀ i ∈ P, BoundaryIntegrable (f i) z w) :
    BoundaryIntegrable (fun s => ∑ i ∈ P, f i s) z w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine intervalIntegrable_finset_sum' P fun i hi => ?_
  · exact (hf i hi).1
  · exact (hf i hi).2.1
  · exact (hf i hi).2.2.1
  · exact (hf i hi).2.2.2

private theorem rectBoundaryIntegral_finset_sum {ι : Type*} (P : Finset ι) {f : ι → ℂ → ℂ}
    {z w : ℂ} (hf : ∀ i ∈ P, BoundaryIntegrable (f i) z w) :
    rectBoundaryIntegral (fun s => ∑ i ∈ P, f i s) z w =
      ∑ i ∈ P, rectBoundaryIntegral (f i) z w := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_finsetSum fun i hi => (hf i hi).1,
    intervalIntegral.integral_finsetSum fun i hi => (hf i hi).2.1,
    intervalIntegral.integral_finsetSum fun i hi => (hf i hi).2.2.1,
    intervalIntegral.integral_finsetSum fun i hi => (hf i hi).2.2.2]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- **Residue theorem for a rectangle with simple poles.** Let `P` be a finite set of points in
the open rectangle with opposite corners `z` and `w`, and let `f` be complex differentiable at
every other point of the closed rectangle. If at each `p ∈ P` we have
`f(s) = c(p)/(s - p) + g(s)` on a punctured neighbourhood of `p`, with `g` continuous at `p`,
then the boundary integral of `f` is `2πi ∑_{p ∈ P} c(p)`. -/
theorem rectBoundaryIntegral_eq_sum {f : ℂ → ℂ} {z w : ℂ} (P : Finset ℂ) (c : ℂ → ℂ)
    (hP : ∀ p ∈ P, z.re < p.re ∧ p.re < w.re ∧ z.im < p.im ∧ p.im < w.im)
    (hf : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], s ∉ P → DifferentiableAt ℂ f s)
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = c p / (s - p) + g s) :
    rectBoundaryIntegral f z w = 2 * Real.pi * I * ∑ p ∈ P, c p := by
  classical
  set S : ℂ → ℂ := fun s => ∑ p ∈ P, c p * (s - p)⁻¹
  set h : ℂ → ℂ := fun s => f s - S s
  set H : ℂ → ℂ := fun s => if s ∈ P then limUnder (𝓝[≠] s) h else h s
  have hPclosed : IsClosed (P : Set ℂ) := P.finite_toSet.isClosed
  -- boundary points are not poles
  have hbd : ∀ s, OnRectBoundary z w s → s ∉ P := by
    intro s hs hsP
    obtain ⟨h1, h2, h3, h4⟩ := hP s hsP
    rcases hs.2 with h | h | h | h <;> linarith
  -- away from the poles, `H = h` near the point and `h` is differentiable
  have hdiff : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], s ∉ P → DifferentiableAt ℂ H s := by
    intro s hs hsP
    have hev : H =ᶠ[𝓝 s] h := by
      filter_upwards [hPclosed.isOpen_compl.mem_nhds hsP] with t ht
      have ht' : t ∉ P := ht
      simp only [H, ht', ↓reduceIte]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine (hf s hs hsP).sub (DifferentiableAt.fun_sum fun p hp => ?_)
    refine (differentiableAt_const _).mul ((differentiableAt_id.sub_const p).inv ?_)
    exact sub_ne_zero.mpr fun h' => hsP (by rwa [show s = p from h'])
  -- at a pole, `H` agrees near the pole with a function continuous there
  have hcontP : ∀ p ∈ P, ContinuousAt H p := by
    intro p hp
    obtain ⟨g, hgc, hg⟩ := hpole p hp
    set G : ℂ → ℂ := fun s => g s - ∑ q ∈ P.erase p, c q * (s - q)⁻¹
    have hGc : ContinuousAt G p := by
      refine hgc.sub (DifferentiableAt.fun_sum (𝕜 := ℂ) fun q hq => ?_).continuousAt
      refine (differentiableAt_const _).mul ((differentiableAt_id.sub_const q).inv ?_)
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm
    have hhG : h =ᶠ[𝓝[≠] p] G := by
      filter_upwards [hg, self_mem_nhdsWithin] with s hs hsp
      simp only [h, S, G, hs]
      rw [← Finset.add_sum_erase P _ hp, div_eq_mul_inv]
      ring
    have hlim : limUnder (𝓝[≠] p) h = G p :=
      ((hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' hhG.symm).limUnder_eq
    have hoff : ∀ᶠ s in 𝓝[≠] p, s ∉ P := by
      have : IsClosed ((P.erase p : Finset ℂ) : Set ℂ) := (P.erase p).finite_toSet.isClosed
      filter_upwards [nhdsWithin_le_nhds (this.isOpen_compl.mem_nhds
        (by simp : p ∉ ((P.erase p : Finset ℂ) : Set ℂ))), self_mem_nhdsWithin] with s hs hsp
      intro hsP
      exact hs (Finset.mem_erase.mpr ⟨hsp, hsP⟩)
    refine hGc.congr ?_
    have hev : ∀ᶠ s in 𝓝[≠] p, G s = H s := by
      filter_upwards [hhG, hoff] with s hs hsP
      simp only [H, hsP, ↓reduceIte, hs]
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with s hs
    by_cases hsp : s = p
    · subst hsp; simp only [H, hp, ↓reduceIte, hlim]
    · exact hs hsp
  have hcont : ContinuousOn H ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    intro s hs
    by_cases hsP : s ∈ P
    · exact (hcontP s hsP).continuousWithinAt
    · exact (hdiff s hs hsP).continuousAt.continuousWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable H z w
    (P : Set ℂ) P.countable_toSet hcont fun s hs => hdiff s
      ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩ hs.2
  -- compare the boundary integrals of `H`, `f` and the principal parts
  have hfi : BoundaryIntegrable f z w := boundaryIntegrable_of_continuousAt fun s hs =>
    (hf s hs.1 (hbd s hs)).continuousAt
  have hpi : ∀ p ∈ P, BoundaryIntegrable (fun s => c p * (s - p)⁻¹) z w := fun p hp =>
    boundaryIntegrable_of_continuousAt fun s hs =>
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr fun h' => hbd s hs (by rwa [show s = p from h'])))
  have hHf : rectBoundaryIntegral H z w = rectBoundaryIntegral f z w -
      ∑ p ∈ P, c p * rectBoundaryIntegral (fun s => (s - p)⁻¹) z w := by
    have hcongr : rectBoundaryIntegral H z w = rectBoundaryIntegral (fun s => f s - S s) z w :=
      rectBoundaryIntegral_congr fun s hs => by simp only [H, hbd s hs, ↓reduceIte, h]
    rw [hcongr]
    rw [rectBoundaryIntegral_sub hfi (boundaryIntegrable_finset_sum P hpi),
      rectBoundaryIntegral_finset_sum P hpi]
    simp only [rectBoundaryIntegral_const_mul]
  have hsum : ∑ p ∈ P, c p * rectBoundaryIntegral (fun s => (s - p)⁻¹) z w =
      2 * Real.pi * I * ∑ p ∈ P, c p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hP p hp
    rw [rectBoundaryIntegral_inv_sub h1 h2 h3 h4]
    ring
  have h0 : rectBoundaryIntegral H z w = 0 := hcauchy
  rw [hHf, hsum] at h0
  exact sub_eq_zero.mp h0

/-- `‖exp(δ s²)‖ = exp(δ (Re s² - Im s²))` for real `δ`. -/
private theorem norm_exp_mul_sq (δ : ℝ) (s : ℂ) :
    ‖Complex.exp (δ * s ^ 2)‖ = Real.exp (δ * (s.re ^ 2 - s.im ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul,
    sub_zero]

/-- The standing hypotheses of the contour shift: `f` is holomorphic on the closed strip
`a ≤ Re s ≤ b` except at the points of `P`, where it has simple poles with residues `c p`. -/
private structure StripData (f : ℂ → ℂ) (a b : ℝ) (P : Finset ℂ) (c : ℂ → ℂ) : Prop where
  mem : ∀ p ∈ P, a < p.re ∧ p.re < b
  diff : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∉ P → DifferentiableAt ℂ f s
  pole : ∀ p ∈ P, ∃ g : ℂ → ℂ, ContinuousAt g p ∧ ∀ᶠ s in 𝓝[≠] p, f s = c p / (s - p) + g s

/-- The residue theorem for `f(s) exp(δ s²)` on the rectangle `[a, b] × [-T, T]`. -/
private theorem rect_identity {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) {P : Finset ℂ} {c : ℂ → ℂ}
    (hD : StripData f a b P c) (δ : ℝ) {T : ℝ} (hT : ∀ p ∈ P, |p.im| < T) :
    ((∫ x : ℝ in a..b, f (x + (-T : ℝ) * I) * Complex.exp (δ * (x + (-T : ℝ) * I) ^ 2)) -
        ∫ x : ℝ in a..b, f (x + T * I) * Complex.exp (δ * (x + T * I) ^ 2)) +
      (I • (∫ y : ℝ in -T..T, f (b + y * I) * Complex.exp (δ * (b + y * I) ^ 2)) -
        I • ∫ y : ℝ in -T..T, f (a + y * I) * Complex.exp (δ * (a + y * I) ^ 2)) =
      2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (δ * p ^ 2) := by
  set E : ℂ → ℂ := fun s => Complex.exp (δ * s ^ 2)
  have hE : Differentiable ℂ E := by fun_prop
  have h := rectBoundaryIntegral_eq_sum (f := fun s => f s * E s) (z := ⟨a, -T⟩) (w := ⟨b, T⟩)
    P (fun p => c p * E p) (fun p hp => ?_) (fun s hs hsP => ?_) (fun p hp => ?_)
  · rw [← h, rectBoundaryIntegral]
    ring
  · obtain ⟨h1, h2⟩ := hD.mem p hp
    obtain ⟨h3, h4⟩ := abs_lt.mp (hT p hp)
    exact ⟨h1, h2, h3, h4⟩
  · rw [uIcc_of_le hab] at hs
    exact (hD.diff s hs.1.1 hs.1.2 hsP).mul (hE s)
  · obtain ⟨g, hgc, hg⟩ := hD.pole p hp
    refine ⟨fun s => c p * dslope E p s + g s * E s, ?_, ?_⟩
    · exact (continuousAt_const.mul (continuousAt_dslope_same.mpr (hE p))).add
        (hgc.mul (hE p).continuousAt)
    · filter_upwards [hg, self_mem_nhdsWithin] with s hs hsp
      have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
      rw [hs, dslope_of_ne _ hsp, slope_def_field]
      field_simp
      ring

/-- The horizontal integrals of `f(s) exp(δ s²)` tend to `0` as their height tends to `∞`. -/
private theorem tendsto_horizontal {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) {C c₀ : ℝ}
    (hC : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| → ‖f s‖ ≤ C * Real.exp (c₀ * |s.im|))
    {δ : ℝ} (hδ : 0 < δ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b,
      f (x + (σ * T : ℝ) * I) * Complex.exp (δ * (x + (σ * T : ℝ) * I) ^ 2)) atTop (𝓝 0) := by
  set M : ℝ := a ^ 2 + b ^ 2
  set K : ℝ → ℝ := fun T => C * Real.exp (δ * M) * Real.exp (c₀ * T - δ * T ^ 2) * |b - a|
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine squeeze_zero_norm' ?_ ?_ (a := K)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have him : |(((x : ℂ) + (σ * T : ℝ) * I)).im| = T := by
      simp [abs_mul, hσabs, abs_of_nonneg hT0]
    have hre : ((x : ℂ) + (σ * T : ℝ) * I).re = x := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hfx := hC ((x : ℂ) + (σ * T : ℝ) * I) (by rw [hre]; linarith [hx.1])
      (by rw [hre]; exact hx.2) (by rw [him]; exact hT)
    rw [him] at hfx
    have hx2 : x ^ 2 ≤ M := by
      have : x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
        rcases le_or_gt 0 x with h0 | h0
        · exact le_max_of_le_right (pow_le_pow_left₀ h0 hx.2 2)
        · exact le_max_of_le_left (by nlinarith [hx.1])
      exact this.trans (max_le (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg a]))
    have hE : ‖Complex.exp (δ * ((x : ℂ) + (σ * T : ℝ) * I) ^ 2)‖ ≤
        Real.exp (δ * M) * Real.exp (-(δ * T ^ 2)) := by
      rw [norm_exp_mul_sq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : ((x : ℂ) + (σ * T : ℝ) * I).im ^ 2 = T ^ 2 := by
        rw [← sq_abs, him]
      rw [this]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      nlinarith
    rw [norm_mul]
    calc ‖f ((x : ℂ) + (σ * T : ℝ) * I)‖ *
          ‖Complex.exp (δ * ((x : ℂ) + (σ * T : ℝ) * I) ^ 2)‖
        ≤ (C * Real.exp (c₀ * T)) * (Real.exp (δ * M) * Real.exp (-(δ * T ^ 2))) :=
          mul_le_mul hfx hE (norm_nonneg _) ((norm_nonneg _).trans hfx)
      _ = C * Real.exp (δ * M) * Real.exp (c₀ * T - δ * T ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  · have hlim : Tendsto (fun T : ℝ => c₀ * T - δ * T ^ 2) atTop atBot := by
      refine tendsto_atBot_mono' _ ?_ tendsto_neg_atTop_atBot
      filter_upwards [eventually_ge_atTop ((|c₀| + 1) / δ), eventually_ge_atTop (0 : ℝ)]
        with T hT hT0
      have h1 : |c₀| + 1 ≤ δ * T := by rwa [div_le_iff₀ hδ, mul_comm] at hT
      have h2 : c₀ ≤ |c₀| := le_abs_self c₀
      change c₀ * T - δ * T ^ 2 ≤ -T
      nlinarith
    have := (Real.tendsto_exp_atBot.comp hlim).const_mul (C * Real.exp (δ * M))
    have := this.mul_const |b - a|
    simpa [K, mul_assoc] using this

/-- `f(x + iy) exp(δ (x + iy)²)` is integrable in `y` when `f(x + iy)` is and `δ ≥ 0`. -/
private theorem integrable_mul_exp {f : ℂ → ℂ} {x δ : ℝ} (hδ : 0 ≤ δ)
    (hi : Integrable fun y : ℝ => f (x + y * I)) :
    Integrable fun y : ℝ => f (x + y * I) * Complex.exp (δ * (x + y * I) ^ 2) := by
  refine (hi.norm.mul_const (Real.exp (δ * x ^ 2))).mono'
    (hi.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (δ * (x + y * I) ^ 2)).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_exp_mul_sq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  nlinarith [sq_nonneg y]

/-- As `δ → 0⁺`, `∫ f(x + iy) exp(δ (x + iy)²) dy → ∫ f(x + iy) dy`, by dominated
convergence. -/
private theorem tendsto_integral_mul_exp {f : ℂ → ℂ} {x : ℝ}
    (hi : Integrable fun y : ℝ => f (x + y * I)) :
    Tendsto (fun δ : ℝ => ∫ y : ℝ, f (x + y * I) * Complex.exp (δ * (x + y * I) ^ 2))
      (𝓝[>] 0) (𝓝 (∫ y : ℝ, f (x + y * I))) := by
  have hlim : ∫ y : ℝ, f (x + y * I) =
      ∫ y : ℝ, f (x + y * I) * Complex.exp (((0 : ℝ) : ℂ) * (x + y * I) ^ 2) := by
    simp
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖f (x + y * I)‖ * Real.exp (x ^ 2)) ?_ ?_ (hi.norm.mul_const _) ?_
  · exact Eventually.of_forall fun δ => hi.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (δ * (x + y * I) ^ 2)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, norm_exp_mul_sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [sq_nonneg y, sq_nonneg x, hδ.1, hδ.2, mul_nonneg hδ.1.le (sq_nonneg y)]
  · refine ae_of_all _ fun y => ?_
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((by fun_prop : Continuous fun δ : ℝ =>
      f (x + y * I) * Complex.exp (δ * (x + y * I) ^ 2)).tendsto 0)

/-- **Shifting the line of integration** (the step in the proof of [KKOY, Lemma 8.4]).
Let `a < b`, let `P` be a finite set of points `p` with `a < Re p < b`, and let `f` be complex
differentiable at every point of the closed strip `a ≤ Re s ≤ b` outside `P`, with
`f(s) = c(p)/(s - p) + g(s)` near each `p ∈ P` for some `g` continuous at `p`. Assume that
`‖f(s)‖ ≤ C exp(c₀ |Im s|)` on the strip where `|Im s| ≥ 1`, and that `f` is integrable on the
lines `Re s = a` and `Re s = b`. Then
`(2π)⁻¹ ∫ f(b + it) dt = ∑_{p ∈ P} c(p) + (2π)⁻¹ ∫ f(a + it) dt`, i.e.
`(2πi)⁻¹ ∫_{Re s = b} f = ∑_p Res_p f + (2πi)⁻¹ ∫_{Re s = a} f`. -/
theorem integral_vertical_eq_sum_add_integral_vertical {f : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (P : Finset ℂ) (c : ℂ → ℂ) (hP : ∀ p ∈ P, a < p.re ∧ p.re < b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∉ P → DifferentiableAt ℂ f s)
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = c p / (s - p) + g s)
    (hgrowth : ∃ C c₀ : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖f s‖ ≤ C * Real.exp (c₀ * |s.im|))
    (hia : Integrable fun t : ℝ => f (a + t * I))
    (hib : Integrable fun t : ℝ => f (b + t * I)) :
    (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f (b + t * I) =
      ∑ p ∈ P, c p + (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f (a + t * I) := by
  have hD : StripData f a b P c := ⟨hP, hf, hpole⟩
  obtain ⟨C, c₀, hC⟩ := hgrowth
  set J : ℝ → ℝ → ℂ := fun x δ => ∫ y : ℝ, f (x + y * I) * Complex.exp (δ * (x + y * I) ^ 2)
  -- for each `δ > 0`, the identity with the factor `exp(δ s²)`
  have hδid : ∀ δ : ℝ, 0 < δ →
      I • J b δ - I • J a δ = 2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (δ * p ^ 2) := by
    intro δ hδ
    set T₀ : ℝ := 1 + ∑ p ∈ P, |p.im|
    have hT₀ : ∀ T, T₀ ≤ T → ∀ p ∈ P, |p.im| < T := fun T hT p hp => by
      have := Finset.single_le_sum (f := fun q : ℂ => |q.im|) (fun q _ => abs_nonneg _) hp
      linarith
    have hhor1 := tendsto_horizontal hab.le hC hδ (σ := -1) (Or.inr rfl)
    have hhor2 := tendsto_horizontal hab.le hC hδ (σ := 1) (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hhor1 hhor2
    have hver : ∀ x : ℝ, Integrable (fun y : ℝ => f (x + y * I)) →
        Tendsto (fun T : ℝ => ∫ y : ℝ in -T..T,
          f (x + y * I) * Complex.exp (δ * (x + y * I) ^ 2)) atTop (𝓝 (J x δ)) :=
      fun x hx => MeasureTheory.intervalIntegral_tendsto_integral (integrable_mul_exp hδ.le hx)
        tendsto_neg_atTop_atBot tendsto_id
    have hlim := ((hhor1.sub hhor2).add (((hver b hib).const_smul I).sub
      ((hver a hia).const_smul I)))
    rw [sub_zero, zero_add] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact (rect_identity hab.le hD δ (hT₀ T hT)).symm
  -- let `δ → 0⁺`
  have hlim1 : Tendsto (fun δ : ℝ => I • J b δ - I • J a δ) (𝓝[>] 0)
      (𝓝 (I • (∫ t : ℝ, f (b + t * I)) - I • ∫ t : ℝ, f (a + t * I))) :=
    ((tendsto_integral_mul_exp hib).const_smul I).sub
      ((tendsto_integral_mul_exp hia).const_smul I)
  have hlim2 : Tendsto (fun δ : ℝ => 2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (δ * p ^ 2))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * I * ∑ p ∈ P, c p)) := by
    have : Tendsto (fun δ : ℝ => 2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (δ * p ^ 2))
        (𝓝 0) (𝓝 (2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (((0 : ℝ) : ℂ) * p ^ 2))) :=
      ((by fun_prop : Continuous fun δ : ℝ =>
        2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (δ * p ^ 2)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : (fun δ : ℝ => I • J b δ - I • J a δ) =ᶠ[𝓝[>] 0]
      fun δ : ℝ => 2 * Real.pi * I * ∑ p ∈ P, c p * Complex.exp (δ * p ^ 2) :=
    eventually_nhdsWithin_of_forall fun δ hδ => hδid δ hδ
  have hkey := tendsto_nhds_unique (hlim1.congr' hev) hlim2
  simp only [smul_eq_mul] at hkey
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : I ≠ 0 := Complex.I_ne_zero
  have hkey' : (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I) =
      2 * Real.pi * ∑ p ∈ P, c p := by
    apply mul_left_cancel₀ hI
    linear_combination hkey
  have hinv : (2 * (Real.pi : ℂ))⁻¹ * (2 * Real.pi) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpi)
  linear_combination (2 * (Real.pi : ℂ))⁻¹ * hkey' + (∑ p ∈ P, c p) * hinv

end Formalization
