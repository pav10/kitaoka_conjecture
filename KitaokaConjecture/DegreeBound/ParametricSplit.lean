/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.DegreeBound.UpperBound
import KitaokaConjecture.Analytic.DualCovolume

/-!
# The variable split in the ternary theta factorization

The geometric part of [KKOY, Lemma 9.2] with the split at `b / ν(L)`, as in
[KKOY, Remark 9.5]. No analytic estimates on the resulting factors are needed here.
-/

public section

noncomputable section

open NumberField TensorProduct

namespace Formalization

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

namespace MetrizedLattice

variable {V : Type u} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [FiniteDimensional K V]

/-- The rank-two step of [KKOY, Lemma 9.2] with variable split `b / ν(M)`
([KKOY, Remark 9.5]). The restriction to the kernel of a minimizing dual vector
has covolume less than `b`; the quotient has covolume at most `2 ν(M)`.
Their duals therefore meet the respective lower bounds `t / b` and `t / (2 ν(M))`. -/
theorem exists_dual_split_of_minimum_lt_cutoff
    (M : MetrizedLattice K V) (hfM : Module.finrank K V = 2)
    (hM4 : ∀ y ∈ M.lattice, ∃ c : K, (∃ a : 𝓞 K, 4 * c = algebraMap (𝓞 K) K a) ∧
      ∀ w, ‖M.toSpace w y‖ ^ 2 = realEmbedding K w c)
    {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hcase : rootDiscriminant K * M.dual.minimum < b / M.normalizedCovolume) :
    ∃ Λ₂ Λ₃ : BundledMetrizedLattice K,
      (Module.finrank K Λ₂.W = 1 ∧ t / b ≤ rootDiscriminant K * t * Λ₂.lattice.minimum) ∧
      (Module.finrank K Λ₃.W = 1 ∧
        t / (2 * M.normalizedCovolume) ≤ rootDiscriminant K * t * Λ₃.lattice.minimum) ∧
      ∀ u, IsTorusPoint K u → M.dual.theta (rootDiscriminant K * t) u ≤
        Λ₂.lattice.theta (rootDiscriminant K * t) u *
          Λ₃.lattice.theta (rootDiscriminant K * t) u := by
  set ν := M.normalizedCovolume
  set D := rootDiscriminant K
  have hD : 0 < D := rootDiscriminant_pos K
  have hq : 0 < D * t := mul_pos hD ht
  have hrankM : Module.finrank K (Module.Dual K V) = 2 :=
    (Subspace.dual_finrank_eq (V := V)).trans hfM
  obtain ⟨ℓ, hℓ, hℓ0, hℓm⟩ := M.dual.exists_prodNorm_rpow_eq_minimum
    fun h => absurd (hrankM.symm.trans h) (by norm_num)
  have hmin : 0 ≤ M.dual.minimum := by
    rw [← hℓm]
    exact Real.rpow_nonneg (EuclideanStructure.prodNorm_nonneg _ _) _
  have hν0 : 0 < ν := by
    rcases div_pos_iff.mp ((mul_nonneg hD.le hmin).trans_lt hcase) with h | h
    · exact h.2
    · exact (not_lt_of_ge hb.le h.1).elim
  set W₂ := LinearMap.ker ℓ with hW₂
  set M' := M.restrict W₂
  set M'' := M.quotient W₂
  have hrange : Module.finrank K (LinearMap.range ℓ) = 1 := by
    have hle := Submodule.finrank_le (LinearMap.range ℓ)
    rw [Module.finrank_self] at hle
    have hne : Module.finrank K (LinearMap.range ℓ) ≠ 0 := by
      rw [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact hℓ0
    omega
  have hfW₂ : Module.finrank K W₂ = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [← hW₂] at this
    omega
  have hfM'' : Module.finrank K (V ⧸ W₂) = 1 := by
    have := Submodule.finrank_quotient_add_finrank W₂
    omega
  have hrank₂ : Module.finrank K (Module.Dual K W₂) = 1 :=
    (Subspace.dual_finrank_eq (V := W₂)).trans hfW₂
  have hrank'' : Module.finrank K (Module.Dual K (V ⧸ W₂)) = 1 :=
    (Subspace.dual_finrank_eq (V := V ⧸ W₂)).trans hfM''
  have hW₂0 : W₂ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfW₂
    exact zero_ne_one hfW₂
  have hW₂1 : W₂ ≠ ⊤ := by
    rw [hW₂, ne_eq, LinearMap.ker_eq_top]
    exact hℓ0
  -- Quarter-integrality of the restriction gives the lower bound on its covolume.
  have hνM' : 1 / 2 ≤ M'.normalizedCovolume := by
    refine M'.one_half_le_normalizedCovolume_of_finrank_eq_one hfW₂ ?_
    intro y hy
    rw [mem_restrict_lattice] at hy
    obtain ⟨c, hc4, hc⟩ := hM4 _ hy
    refine ⟨c, hc4, fun w => ?_⟩
    rw [restrict_toEuclideanStructure, EuclideanStructure.norm_restrict_toSpace]
    exact hc w
  have hprod : ν = M'.normalizedCovolume * M''.normalizedCovolume :=
    M.normalizedCovolume_eq_mul W₂
  have hν''0 : 0 < M''.normalizedCovolume := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- The functional descends to the quotient with no increase of product norm.
  have hℓ''mem := M.liftQ_mem_dual_quotient_lattice hℓ
  have hℓ''0 : W₂.liftQ ℓ le_rfl ≠ 0 := by
    intro h0
    apply hℓ0
    refine LinearMap.ext fun z => ?_
    have := congrArg (fun f : Module.Dual K (V ⧸ W₂) =>
      f (Submodule.Quotient.mk z)) h0
    simpa using this
  have hm'' : M''.dual.minimum ≤ M.dual.minimum := by
    rw [← hℓm]
    refine (M''.dual.minimum_le hℓ''mem hℓ''0).trans ?_
    exact Real.rpow_le_rpow (EuclideanStructure.prodNorm_nonneg _ _)
      (M.prodNorm_dual_quotient_liftQ_le ℓ) (by positivity)
  have hν''dual : 1 / (D * M''.normalizedCovolume) ≤ M''.dual.minimum := by
    have h := M''.dual.normalizedCovolume_le_minimum hrank''
    rwa [M''.normalizedCovolume_dual, hfM'', pow_one] at h
  have hνM'lt : M'.normalizedCovolume < b := by
    have hinv : 1 / M''.normalizedCovolume < b / ν := by
      calc 1 / M''.normalizedCovolume = D * (1 / (D * M''.normalizedCovolume)) := by
            field_simp
        _ ≤ D * M.dual.minimum := mul_le_mul_of_nonneg_left (hν''dual.trans hm'') hD.le
        _ < b / ν := hcase
    rw [div_lt_div_iff₀ hν''0 hν0, one_mul, hprod] at hinv
    exact lt_of_mul_lt_mul_right hinv hν''0.le
  have hνM'0 : 0 < M'.normalizedCovolume := by linarith
  have hνM''le : M''.normalizedCovolume ≤ 2 * ν := by
    rw [hprod]
    nlinarith
  have hm' : t / M'.normalizedCovolume ≤ D * t * M'.dual.minimum := by
    have h := M'.dual.normalizedCovolume_le_minimum hrank₂
    rw [M'.normalizedCovolume_dual, hfW₂, pow_one] at h
    calc t / M'.normalizedCovolume = D * t * (1 / (D * M'.normalizedCovolume)) := by
          field_simp
      _ ≤ D * t * M'.dual.minimum := mul_le_mul_of_nonneg_left h hq.le
  have hm''' : t / M''.normalizedCovolume ≤ D * t * M''.dual.minimum := by
    calc t / M''.normalizedCovolume = D * t * (1 / (D * M''.normalizedCovolume)) := by
          field_simp
      _ ≤ D * t * M''.dual.minimum := mul_le_mul_of_nonneg_left hν''dual hq.le
  have hb' : t / b ≤ t / M'.normalizedCovolume := by
    rw [div_le_div_iff₀ hb hνM'0]
    exact mul_le_mul_of_nonneg_left hνM'lt.le ht.le
  have hb'' : t / (2 * ν) ≤ t / M''.normalizedCovolume := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * ν) hν''0]
    exact mul_le_mul_of_nonneg_left hνM''le ht.le
  exact ⟨⟨Module.Dual K W₂, M'.dual⟩, ⟨Module.Dual K (V ⧸ W₂), M''.dual⟩,
    ⟨hrank₂, hb'.trans hm'⟩, ⟨hrank'', hb''.trans hm'''⟩,
    fun u hu => M.theta_dual_le_mul W₂ hW₂0 hW₂1 hq hu⟩

end MetrizedLattice

namespace QuadLattice

variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L] [Module.Finite (𝓞 K) L]
  [Module.IsTorsionFree (𝓞 K) L]

/-- The factorization in [KKOY, Lemma 9.2] with the variable cutoff of [KKOY, Remark 9.5].
At `t = x ν(L)`, splitting the projected rank-two lattice only below `b / ν(L)` makes the
rank-one bounds `x / 2` and `x / (2 b)` and the rank-two bound `x b` available. -/
theorem exists_theta_dual_le_prod_of_minimum_cutoffs
    (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (h3 : Module.finrank (𝓞 K) L = 3) (h1 : Represents Q 1) {x b a₁ a₂ : ℝ}
    (hx : 0 < x) (hb : 1 ≤ b) (hcut₁ : 2 * a₁ ≤ x) (hcutSplit : 2 * b * a₁ ≤ x)
    (hcut₂ : a₂ / b ≤ x) :
    let t := x * (toMetrized Q hQ).normalizedCovolume
    ∃ Λs : List (BundledMetrizedLattice K), Λs.length ≤ 3 ∧
      (∀ Λ ∈ Λs, (Module.finrank K Λ.W = 1 ∧ a₁ ≤ rootDiscriminant K * t * Λ.lattice.minimum) ∨
        (Module.finrank K Λ.W = 2 ∧ a₂ ≤ rootDiscriminant K * t * Λ.lattice.minimum)) ∧
      ∀ u, IsTorusPoint K u → (toMetrized Q hQ).dual.theta (rootDiscriminant K * t) u ≤
        (Λs.map fun Λ => Λ.lattice.theta (rootDiscriminant K * t) u).prod := by
  intro t
  obtain ⟨v, hv⟩ := h1
  set Λ := toMetrized Q hQ
  set ν := Λ.normalizedCovolume
  have htdef : t = x * ν := rfl
  set D := rootDiscriminant K
  have hD : 0 < D := rootDiscriminant_pos K
  have hb0 : 0 < b := by linarith
  have hν : 1 / 2 ≤ ν := one_half_le_normalizedCovolume Q hQ h3
  have hν0 : 0 < ν := by linarith
  have ht : 0 < t := htdef ▸ mul_pos hx hν0
  have htLower : x / 2 ≤ t := by
    rw [htdef, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hν hx.le
  have hq : 0 < D * t := mul_pos hD ht
  -- First split off the norm-one line and project onto its orthogonal complement.
  set W₁ : Submodule K (K ⊗[𝓞 K] L) := K ∙ ((1 : K) ⊗ₜ[𝓞 K] v)
  set Λ₁ := Λ.restrict W₁ with hΛ₁
  set M := Λ.quotient W₁ with hM
  have hfW : Module.finrank K (K ⊗[𝓞 K] L) = 3 := (finrank_space Q).trans h3
  have hfW₁ : Module.finrank K W₁ = 1 := finrank_span_singleton (one_tmul_ne_zero Q hv)
  have hfM : Module.finrank K ((K ⊗[𝓞 K] L) ⧸ W₁) = 2 := by
    have := Submodule.finrank_quotient_add_finrank W₁
    omega
  have hW₁0 : W₁ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfW₁
    exact zero_ne_one hfW₁
  have hW₁1 : W₁ ≠ ⊤ := by
    intro h
    rw [h, finrank_top, hfW] at hfW₁
    exact absurd hfW₁ (by norm_num)
  have hν₁ : Λ₁.normalizedCovolume = 1 := normalizedCovolume_restrict_span_singleton Q hQ hv
  have hνM : M.normalizedCovolume = ν := by
    have := Λ.normalizedCovolume_eq_mul W₁
    rw [← hΛ₁, ← hM, hν₁, one_mul] at this
    exact this.symm
  have hrank₁ : Module.finrank K (Module.Dual K W₁) = 1 :=
    (Subspace.dual_finrank_eq (V := W₁)).trans hfW₁
  have hrankM : Module.finrank K (Module.Dual K ((K ⊗[𝓞 K] L) ⧸ W₁)) = 2 :=
    (Subspace.dual_finrank_eq (V := (K ⊗[𝓞 K] L) ⧸ W₁)).trans hfM
  have hm₁ : a₁ ≤ D * t * Λ₁.dual.minimum := by
    have h := Λ₁.dual.normalizedCovolume_le_minimum hrank₁
    rw [Λ₁.normalizedCovolume_dual, hfW₁, hν₁, pow_one, mul_one] at h
    calc a₁ ≤ x / 2 := by linarith
      _ ≤ t := htLower
      _ = D * t * (1 / D) := by field_simp
      _ ≤ D * t * Λ₁.dual.minimum := mul_le_mul_of_nonneg_left h hq.le
  have hθ₁ : ∀ u, IsTorusPoint K u →
      Λ.dual.theta (D * t) u ≤ Λ₁.dual.theta (D * t) u * M.dual.theta (D * t) u :=
    fun u hu => Λ.theta_dual_le_mul W₁ hW₁0 hW₁1 hq hu
  by_cases hcase : b / ν ≤ D * M.dual.minimum
  · refine ⟨[⟨Module.Dual K W₁, Λ₁.dual⟩, ⟨Module.Dual K ((K ⊗[𝓞 K] L) ⧸ W₁), M.dual⟩],
      by simp, ?_, ?_⟩
    · intro Λ' hΛ'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hΛ'
      rcases hΛ' with rfl | rfl
      · exact Or.inl ⟨hrank₁, hm₁⟩
      · refine Or.inr ⟨hrankM, ?_⟩
        calc a₂ ≤ x * b := by simpa only [mul_comm] using (div_le_iff₀ hb0).mp hcut₂
          _ = t * (b / ν) := by rw [htdef]; field_simp
          _ ≤ t * (D * M.dual.minimum) := mul_le_mul_of_nonneg_left hcase ht.le
          _ = D * t * M.dual.minimum := by ring
    · intro u hu
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hθ₁ u hu
  · rw [not_le, ← hνM] at hcase
    have hM4 : ∀ y ∈ M.lattice, ∃ c : K, (∃ a : 𝓞 K, 4 * c = algebraMap (𝓞 K) K a) ∧
        ∀ w, ‖M.toSpace w y‖ ^ 2 = realEmbedding K w c :=
      fun y hy => exists_quarter_integral_of_mem_quotient Q hQ hv hy
    obtain ⟨Λ₂, Λ₃, h₂, h₃, hθ⟩ :=
      M.exists_dual_split_of_minimum_lt_cutoff hfM hM4 ht hb0 hcase
    have hb₂ : a₁ ≤ t / b := by
      rw [le_div_iff₀ hb0]
      linarith only [hcutSplit, htLower, mul_comm a₁ b]
    have hb₃ : a₁ ≤ t / (2 * M.normalizedCovolume) := by
      calc a₁ ≤ x / 2 := by linarith
        _ = t / (2 * M.normalizedCovolume) := by rw [hνM, htdef]; field_simp
    refine ⟨[⟨Module.Dual K W₁, Λ₁.dual⟩, Λ₂, Λ₃], by simp, ?_, ?_⟩
    · intro Λ' hΛ'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hΛ'
      rcases hΛ' with rfl | rfl | rfl
      · exact Or.inl ⟨hrank₁, hm₁⟩
      · exact Or.inl ⟨h₂.1, hb₂.trans h₂.2⟩
      · exact Or.inl ⟨h₃.1, hb₃.trans h₃.2⟩
    · intro u hu
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h₁ := Λ₁.dual.one_le_theta hq hu.pos
      calc Λ.dual.theta (D * t) u ≤ Λ₁.dual.theta (D * t) u * M.dual.theta (D * t) u := hθ₁ u hu
        _ ≤ Λ₁.dual.theta (D * t) u * (Λ₂.lattice.theta (D * t) u * Λ₃.lattice.theta (D * t) u) :=
          mul_le_mul_of_nonneg_left (hθ u hu) (by linarith)

end QuadLattice

end Formalization
