/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.DegreeBound.CovolumeBound
public import KitaokaConjecture.Analytic.ThetaSeries
public import KitaokaConjecture.Analytic.ThetaSubquotient
public import KitaokaConjecture.DegreeBound.OrthogonalProjection
public import KitaokaConjecture.Numerics.DegreeBoundNumerics
public import KitaokaConjecture.Analytic.AverageBound
import KitaokaConjecture.Analytic.DualCovolume

/-!
# Bounding the theta series of the dual of a ternary lattice

[KKOY, Lemma 9.2]: if `d ≥ 2000` and the ternary lattice `L` represents `1`, then with
`t = 0.3162 ν(L)` the theta series `Θ_{L^∨}(Dt, ·)` is bounded by a product of at most three
theta series of metrized lattices of rank `1` or `2`, each with `A_{Λ_j}(Dt) < 1.05`.
The lattices `Λ_j` live in different vector spaces, so we bundle them.
-/

public section

noncomputable section

open NumberField TensorProduct

namespace Formalization

universe u

variable (K : Type u) [Field K] [NumberField K] [IsTotallyReal K]

/-- A metrized lattice together with its ambient `K`-vector space. -/
structure BundledMetrizedLattice where
  /-- The vector space `W`. -/
  W : Type u
  [instAddCommGroup : AddCommGroup W]
  [instModule : Module K W]
  [instModuleInt : Module (𝓞 K) W]
  [instTower : IsScalarTower (𝓞 K) K W]
  [instFinite : FiniteDimensional K W]
  /-- The metrized lattice in `W`. -/
  lattice : MetrizedLattice K W

attribute [instance] BundledMetrizedLattice.instAddCommGroup BundledMetrizedLattice.instModule
  BundledMetrizedLattice.instModuleInt BundledMetrizedLattice.instTower
  BundledMetrizedLattice.instFinite

variable {K}

namespace MetrizedLattice

variable {V : Type u} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [FiniteDimensional K V]

/-- The second step of the construction in the proof of [KKOY, Lemma 9.2]. Let `M` be a
metrized lattice of rank two whose squared norms are the conjugates of elements of `¼ 𝓞`, let
`t = 0.3162 ν(M) ≥ 0.1581`, and assume `D m(M^∨) < 1.045/ν(M)`. Take a nonzero `ℓ ∈ M^∨` with
`D p(ℓ)^{1/d} < 1.045/ν(M)`, and let `M' = M ∩ ker ℓ` and `M''` the image of `M` in
`KM / ker ℓ`. Then `ν(M') ≥ 1/2`, `ν(M') < 1.045` and `ν(M'') ≤ 2 ν(M)`, so the rank-one
lattices `M'^∨` and `M''^∨` have `D t m ≥ 0.15125`, and `Θ_{M^∨} ≤ Θ_{M'^∨} Θ_{M''^∨}`. -/
theorem exists_dual_split_of_minimum_lt
    (M : MetrizedLattice K V) (hfM : Module.finrank K V = 2)
    (hM4 : ∀ y ∈ M.lattice, ∃ c : K, (∃ a : 𝓞 K, 4 * c = algebraMap (𝓞 K) K a) ∧
      ∀ w, ‖M.toSpace w y‖ ^ 2 = realEmbedding K w c)
    {t : ℝ} (htdef : t = 0.3162 * M.normalizedCovolume) (ht : 0.1581 ≤ t)
    (hcase : rootDiscriminant K * M.dual.minimum < 1.045 / M.normalizedCovolume) :
    ∃ Λ₂ Λ₃ : BundledMetrizedLattice K,
      (Module.finrank K Λ₂.W = 1 ∧ 0.15125 ≤ rootDiscriminant K * t * Λ₂.lattice.minimum) ∧
      (Module.finrank K Λ₃.W = 1 ∧ 0.15125 ≤ rootDiscriminant K * t * Λ₃.lattice.minimum) ∧
      ∀ u, IsTorusPoint K u → M.dual.theta (rootDiscriminant K * t) u ≤
        Λ₂.lattice.theta (rootDiscriminant K * t) u *
          Λ₃.lattice.theta (rootDiscriminant K * t) u := by
  set ν := M.normalizedCovolume with hνdef
  set D := rootDiscriminant K with hDdef
  have hD : 0 < D := rootDiscriminant_pos K
  have hν0 : 0 < ν := by linarith
  have hq : 0 < D * t := mul_pos hD (by linarith)
  have hrankM : Module.finrank K (Module.Dual K V) = 2 :=
    (Subspace.dual_finrank_eq (V := V)).trans hfM
  -- a nonzero `ℓ ∈ M^∨` with `p(ℓ)^{1/d} = m(M^∨)`
  obtain ⟨ℓ, hℓ, hℓ0, hℓm⟩ := M.dual.exists_prodNorm_rpow_eq_minimum
    fun h => absurd (hrankM.symm.trans h) (by norm_num)
  set W₂ := LinearMap.ker ℓ with hW₂
  set M' := M.restrict W₂ with hM'
  set M'' := M.quotient W₂ with hM''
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
  -- `ν(M') ≥ 1/2`, as `4 Q(M') ⊂ 𝓞`
  have hνM' : 1 / 2 ≤ M'.normalizedCovolume := by
    refine M'.one_half_le_normalizedCovolume_of_finrank_eq_one hfW₂ ?_
    intro y hy
    rw [mem_restrict_lattice] at hy
    obtain ⟨c, hc4, hc⟩ := hM4 _ hy
    refine ⟨c, hc4, fun w => ?_⟩
    rw [restrict_toEuclideanStructure, EuclideanStructure.norm_restrict_toSpace]
    exact hc w
  -- `ν(M') ν(M'') = ν(M)`
  have hprod : ν = M'.normalizedCovolume * M''.normalizedCovolume :=
    M.normalizedCovolume_eq_mul W₂
  have hν''0 : 0 < M''.normalizedCovolume := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- the functional `ℓ''` on `KM / ker ℓ` induced by `ℓ` lies in `M''^∨`, with `p(ℓ'') ≤ p(ℓ)`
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
  -- hence `ν(M'') > ν(L)/1.045`, so `ν(M') < 1.045`; and `ν(M'') ≤ 2 ν(L)`
  have key : ν < 1.045 * M''.normalizedCovolume := by
    have h2 : 1 / M''.normalizedCovolume < 1.045 / ν := by
      calc 1 / M''.normalizedCovolume = D * (1 / (D * M''.normalizedCovolume)) := by
            field_simp
        _ ≤ D * M.dual.minimum := mul_le_mul_of_nonneg_left (hν''dual.trans hm'') hD.le
        _ < 1.045 / ν := hcase
    rw [div_lt_div_iff₀ hν''0 hν0] at h2
    linarith
  have hνM'lt : M'.normalizedCovolume < 1.045 := by
    rw [hprod] at key
    exact lt_of_mul_lt_mul_right key hν''0.le
  have hνM'0 : 0 < M'.normalizedCovolume := by linarith
  have hνM''le : M''.normalizedCovolume ≤ 2 * ν := by
    rw [hprod]
    nlinarith
  -- `D t m(M'^∨) ≥ t/ν(M')` and `D t m(M''^∨) ≥ t/ν(M'')`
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
  have hb' : 0.15125 ≤ t / M'.normalizedCovolume := by
    have h1' : (0.1581 : ℝ) / 1.045 < t / M'.normalizedCovolume := by
      rw [div_lt_div_iff₀ (by norm_num) hνM'0]
      nlinarith
    linarith [Numerics.rankOne_threshold_lt]
  have hb'' : 0.15125 ≤ t / M''.normalizedCovolume := by
    rw [le_div_iff₀ hν''0]
    nlinarith
  refine ⟨⟨Module.Dual K W₂, M'.dual⟩, ⟨Module.Dual K (V ⧸ W₂), M''.dual⟩,
    ⟨hrank₂, by linarith⟩, ⟨hrank'', by linarith⟩, fun u hu => ?_⟩
  exact M.theta_dual_le_mul W₂ hW₂0 hW₂1 hq hu

end MetrizedLattice

namespace QuadLattice

variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L] [Module.Finite (𝓞 K) L]
  [Module.IsTorsionFree (𝓞 K) L]

/-- The construction in the proof of [KKOY, Lemma 9.2]: with `t = 0.3162 ν(L)`, there are at most
three metrized lattices of rank `1` or `2` whose theta series bound `Θ_{L^∨}(Dt, ·)` and with
`D t m(Λ_j) ≥ 0.15125` (rank one) or `≥ 0.3302` (rank two); Proposition 8.5(a) then gives
`A_{Λ_j}(Dt) < 1.05`. -/
theorem exists_theta_dual_le_prod_of_minimum
    (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (h3 : Module.finrank (𝓞 K) L = 3) (h1 : Represents Q 1) :
    let t := 0.3162 * (toMetrized Q hQ).normalizedCovolume
    ∃ Λs : List (BundledMetrizedLattice K), Λs.length ≤ 3 ∧
      (∀ Λ ∈ Λs, (Module.finrank K Λ.W = 1 ∧ 0.15125 ≤ rootDiscriminant K * t * Λ.lattice.minimum) ∨
        (Module.finrank K Λ.W = 2 ∧ 0.3302 ≤ rootDiscriminant K * t * Λ.lattice.minimum)) ∧
      ∀ u, IsTorusPoint K u → (toMetrized Q hQ).dual.theta (rootDiscriminant K * t) u ≤
        (Λs.map fun Λ => Λ.lattice.theta (rootDiscriminant K * t) u).prod := by
  intro t
  obtain ⟨v, hv⟩ := h1
  set Λ := toMetrized Q hQ with hΛ
  set ν := Λ.normalizedCovolume with hνdef
  have htdef : t = 0.3162 * ν := rfl
  set D := rootDiscriminant K with hDdef
  have hD : 0 < D := rootDiscriminant_pos K
  -- `t ≥ 0.1581` by Lemma 9.1
  have hν : 1 / 2 ≤ ν := one_half_le_normalizedCovolume Q hQ h3
  have hν0 : 0 < ν := by linarith
  have ht : 0.1581 ≤ t := by rw [htdef]; linarith
  have hq : 0 < D * t := mul_pos hD (by linarith)
  -- the line `W₁ = K e₀`, the rank-one lattice `𝓞 e₀ = L ∩ K e₀` and the projection `M` of `L`
  set W₁ : Submodule K (K ⊗[𝓞 K] L) := K ∙ ((1 : K) ⊗ₜ[𝓞 K] v) with hW₁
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
  -- `D t m((𝓞 e₀)^∨) ≥ D t ν((𝓞 e₀)^∨) = t`, by (7.2) and (7.3)
  have hm₁ : t ≤ D * t * Λ₁.dual.minimum := by
    have h := Λ₁.dual.normalizedCovolume_le_minimum hrank₁
    rw [Λ₁.normalizedCovolume_dual, hfW₁, hν₁, pow_one, mul_one] at h
    calc t = D * t * (1 / D) := by field_simp
      _ ≤ D * t * Λ₁.dual.minimum := mul_le_mul_of_nonneg_left h hq.le
  -- `Θ_{L^∨} ≤ Θ_{(𝓞 e₀)^∨} Θ_{M^∨}` by Lemma 7.1(b)
  have hθ₁ : ∀ u, IsTorusPoint K u →
      Λ.dual.theta (D * t) u ≤ Λ₁.dual.theta (D * t) u * M.dual.theta (D * t) u :=
    fun u hu => Λ.theta_dual_le_mul W₁ hW₁0 hW₁1 hq hu
  by_cases hcase : 1.045 / ν ≤ D * M.dual.minimum
  · -- `n = 2`: `Λ₁ = (𝓞 e₀)^∨`, `Λ₂ = M^∨`
    refine ⟨[⟨Module.Dual K W₁, Λ₁.dual⟩, ⟨Module.Dual K ((K ⊗[𝓞 K] L) ⧸ W₁), M.dual⟩],
      by simp, ?_, ?_⟩
    · intro Λ' hΛ'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hΛ'
      rcases hΛ' with rfl | rfl
      · exact Or.inl ⟨hrank₁, by linarith⟩
      · refine Or.inr ⟨hrankM, ?_⟩
        have h := mul_le_mul_of_nonneg_left hcase (by positivity : (0 : ℝ) ≤ 0.3162 * ν)
        have h' : 0.3162 * 1.045 ≤ D * t * M.dual.minimum := by
          calc (0.3162 : ℝ) * 1.045 = 0.3162 * ν * (1.045 / ν) := by field_simp
            _ ≤ 0.3162 * ν * (D * M.dual.minimum) := h
            _ = D * t * M.dual.minimum := by rw [htdef]; ring
        linarith [Numerics.rankTwo_threshold_lt]
    · intro u hu
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hθ₁ u hu
  · -- `n = 3`: split `M^∨` further
    rw [not_le] at hcase
    have hM4 : ∀ y ∈ M.lattice, ∃ c : K, (∃ a : 𝓞 K, 4 * c = algebraMap (𝓞 K) K a) ∧
        ∀ w, ‖M.toSpace w y‖ ^ 2 = realEmbedding K w c :=
      fun y hy => exists_quarter_integral_of_mem_quotient Q hQ hv hy
    rw [← hνM] at hcase htdef
    obtain ⟨Λ₂, Λ₃, h₂, h₃, hθ⟩ :=
      M.exists_dual_split_of_minimum_lt hfM hM4 htdef ht hcase
    refine ⟨[⟨Module.Dual K W₁, Λ₁.dual⟩, Λ₂, Λ₃], by simp, ?_, ?_⟩
    · intro Λ' hΛ'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hΛ'
      rcases hΛ' with rfl | rfl | rfl
      · exact Or.inl ⟨hrank₁, by linarith⟩
      · exact Or.inl h₂
      · exact Or.inl h₃
    · intro u hu
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h₁ := Λ₁.dual.one_le_theta hq hu.pos
      calc Λ.dual.theta (D * t) u ≤ Λ₁.dual.theta (D * t) u * M.dual.theta (D * t) u := hθ₁ u hu
        _ ≤ Λ₁.dual.theta (D * t) u * (Λ₂.lattice.theta (D * t) u * Λ₃.lattice.theta (D * t) u) :=
          mul_le_mul_of_nonneg_left (hθ u hu) (by linarith)

/-- [KKOY, Lemma 9.2]. -/
theorem exists_theta_dual_le_prod (hZ : ZimmertPositivity)
    (hd : 2000 ≤ Module.finrank ℚ K) (Q : QuadraticForm (𝓞 K) L) (hQ : PosDef Q)
    (h3 : Module.finrank (𝓞 K) L = 3) (h1 : Represents Q 1) :
    let t := 0.3162 * (toMetrized Q hQ).normalizedCovolume
    ∃ Λs : List (BundledMetrizedLattice K), Λs.length ≤ 3 ∧
      (∀ Λ ∈ Λs, Module.finrank K Λ.W = 1 ∨ Module.finrank K Λ.W = 2) ∧
      (∀ Λ ∈ Λs, Λ.lattice.thetaAverage (rootDiscriminant K * t) < 1.05) ∧
      ∀ u, IsTorusPoint K u → (toMetrized Q hQ).dual.theta (rootDiscriminant K * t) u ≤
        (Λs.map fun Λ => Λ.lattice.theta (rootDiscriminant K * t) u).prod := by
  intro t
  obtain ⟨Λs, hlen, hmin, htheta⟩ := exists_theta_dual_le_prod_of_minimum Q hQ h3 h1
  have hν := one_half_le_normalizedCovolume Q hQ h3
  have hq : 0 < rootDiscriminant K * t :=
    mul_pos (rootDiscriminant_pos K) (by simp only [t]; linarith)
  exact ⟨Λs, hlen, fun Λ hΛ => (hmin Λ hΛ).imp And.left And.left,
    fun Λ hΛ => Λ.lattice.thetaAverage_lt hZ hd hq (hmin Λ hΛ), htheta⟩

end QuadLattice

end Formalization
