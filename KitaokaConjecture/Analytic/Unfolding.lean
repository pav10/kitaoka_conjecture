/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.Analytic.MetrizedLattice

/-!
# Unfolding averages over `𝕋` [KKOY, Lemma 7.2]

For a metrized lattice `Λ` and a measurable `Φ ≥ 0`,
`av_u ∑_{x ∈ Λ ∖ 0} Φ(u_1 ‖x_1‖, …, u_d ‖x_d‖) =
  (2 / Reg_K) ∑_{x ∈ (Λ ∖ 0)/U} ∫_{ℝ^d_0} Φ(e^{z_1} ‖x_1‖, …, e^{z_d} ‖x_d‖) dz`.

The proof follows [KKOY, Lemma 7.2]: the units act freely on `Λ ∖ 0`, so the sum over `Λ ∖ 0` is
a sum over the orbits of sums over `U`; since `ε` and `-ε` give the same summand and `U/{±1}` is
the unit lattice in logarithmic coordinates, the sum over `U` is twice the periodization over the
unit lattice; finally the integral over a fundamental domain of a periodization is the integral
over `ℝ^d_0`, and Tonelli's theorem interchanges the average and the sum over the orbits.
-/

public section

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory

namespace Formalization

attribute [local instance] Classical.propDecidable

universe u v

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

section Units

variable (K)

/-- In a totally real field, two units have the same image under the logarithmic embedding if and
only if they agree up to sign: the torsion of `(𝓞 K)ˣ` is `{±1}`. -/
theorem logEmbedding_eq_logEmbedding_iff {ε η : (𝓞 K)ˣ} :
    logEmbedding K (Additive.ofMul ε) = logEmbedding K (Additive.ofMul η) ↔ ε = η ∨ ε = -η := by
  constructor
  · intro h
    have hker : logEmbedding K (Additive.ofMul (ε * η⁻¹)) = 0 := by
      rw [ofMul_mul, map_add, h, ofMul_inv, map_neg, add_neg_cancel]
    have htor := (mem_torsion K).1 (logEmbedding_eq_zero_iff.1 hker) w₀
    rw [← abs_realEmbedding] at htor
    have hinj := (realEmbedding K w₀).injective
    have key : ((ε * η⁻¹ : (𝓞 K)ˣ) : K) = 1 ∨ ((ε * η⁻¹ : (𝓞 K)ˣ) : K) = -1 := by
      rcases (abs_eq zero_le_one).1 htor with h1 | h1
      · exact Or.inl (hinj (by rw [h1, map_one]))
      · exact Or.inr (hinj (by rw [h1, map_neg, map_one]))
    rcases key with h1 | h1
    · left
      have : ε * η⁻¹ = 1 := coe_injective K (by simpa using h1)
      exact mul_inv_eq_one.1 this
    · right
      have : ε * η⁻¹ = -1 := coe_injective K (by simpa using h1)
      rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at this
      exact this
  · rintro (rfl | rfl)
    · rfl
    · funext w
      simp only [logEmbedding_component, Units.val_neg, map_neg,
        ← InfinitePlace.norm_embedding_eq, norm_neg]

omit [IsTotallyReal K] in
theorem unit_ne_neg (ε : (𝓞 K)ˣ) : ε ≠ -ε := by
  intro h
  have h' : ((ε : 𝓞 K) : K) = -((ε : 𝓞 K) : K) := by
    rw [← map_neg, ← Units.val_neg, ← h]
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := by simp
  have : (2 : K) * ((ε : 𝓞 K) : K) = 0 := by linear_combination h'
  exact hε ((mul_eq_zero.1 this).resolve_left two_ne_zero)

/-- A sum over the units of a function of their logarithmic embedding is twice the sum over the
unit lattice. -/
theorem tsum_units_eq_two_mul_tsum_unitLattice (h : logSpace K → ENNReal) :
    ∑' ε : (𝓞 K)ˣ, h (logEmbedding K (Additive.ofMul ε)) =
      2 * ∑' g : unitLattice K, h g := by
  let L : (𝓞 K)ˣ → unitLattice K := fun ε =>
    ⟨logEmbedding K (Additive.ofMul ε), Submodule.mem_map_of_mem Submodule.mem_top⟩
  rw [← ENNReal.tsum_fiberwise _ L, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  obtain ⟨x, -, hx⟩ := Submodule.mem_map.1 g.2
  set ε₀ : (𝓞 K)ˣ := x.toMul
  have hε₀ : logEmbedding K (Additive.ofMul ε₀) = g := hx
  have hfib : L ⁻¹' {g} = {ε₀, -ε₀} := by
    ext ε
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, L]
    rw [← logEmbedding_eq_logEmbedding_iff, hε₀, Subtype.ext_iff]
  have hconst : ∀ b : L ⁻¹' {g}, h (logEmbedding K (Additive.ofMul (b : (𝓞 K)ˣ))) = h g :=
    fun b => by
      have := congrArg Subtype.val (b.2 : L b = g)
      exact congrArg h this
  rw [tsum_congr hconst, ENNReal.tsum_set_const, hfib, Set.encard_pair (unit_ne_neg K ε₀)]
  rfl

end Units

section Countable

variable (K)

omit [IsTotallyReal K] in
theorem countable_ringOfIntegers : Countable (𝓞 K) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ (𝓞 K)
  exact hf.countable

end Countable

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [FiniteDimensional K W] (Λ : MetrizedLattice K W)

instance instCountableSubtypeMemSubmoduleRingOfIntegersLattice : Countable Λ.lattice := by
  have := countable_ringOfIntegers K
  have : Module.Finite (𝓞 K) Λ.lattice := Module.Finite.iff_fg.2 Λ.fg
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (𝓞 K) Λ.lattice
  exact hf.countable

omit [NumberField K] [FiniteDimensional K W] in
theorem coe_smul_nonzeroVectors (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) :
    (((ε • x).1 : Λ.lattice) : W) = ((ε : 𝓞 K) : K) • ((x.1 : Λ.lattice) : W) :=
  (rfl)

omit [NumberField K] [FiniteDimensional K W] in
/-- `‖(ε x)_w‖ = w(ε) ‖x_w‖`. -/
theorem norm_toSpace_smul (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) (w : InfinitePlace K) :
    ‖Λ.toSpace w (((ε • x).1 : Λ.lattice) : W)‖ =
      w ((ε : 𝓞 K) : K) * ‖Λ.toSpace w ((x.1 : Λ.lattice) : W)‖ := by
  rw [coe_smul_nonzeroVectors, map_smulₛₗ, norm_smul, Real.norm_eq_abs, abs_realEmbedding]

omit [NumberField K] [FiniteDimensional K W] in
/-- The units act freely on `Λ ∖ 0`. -/
theorem smul_injective (x : Λ.NonzeroVectors) :
    Function.Injective fun ε : (𝓞 K)ˣ => ε • x := by
  intro ε η h
  have h' := congrArg (fun y : Λ.NonzeroVectors => ((y.1 : Λ.lattice) : W)) h
  simp only [coe_smul_nonzeroVectors] at h'
  have hx : ((x.1 : Λ.lattice) : W) ≠ 0 := by
    intro h0
    exact x.2 (Subtype.ext h0)
  have : (((ε : 𝓞 K) : K) - ((η : 𝓞 K) : K)) • ((x.1 : Λ.lattice) : W) = 0 := by
    rw [sub_smul, h', sub_self]
  have := (smul_eq_zero.1 this).resolve_right hx
  exact Units.ext (RingOfIntegers.coe_injective (sub_eq_zero.1 this))

omit [NumberField K] [FiniteDimensional K W] in
/-- A sum over `Λ ∖ 0` is a sum over the orbits of `U` of sums over `U`. -/
theorem tsum_nonzeroVectors_eq_tsum_orbits (f : Λ.NonzeroVectors → ENNReal) :
    ∑' x, f x = ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
      ∑' ε : (𝓞 K)ˣ, f (ε • o.out) := by
  rw [← ENNReal.tsum_fiberwise f (Quotient.mk (MulAction.orbitRel (𝓞 K)ˣ Λ.NonzeroVectors))]
  refine tsum_congr fun o => ?_
  let e : (𝓞 K)ˣ → (Quotient.mk (MulAction.orbitRel (𝓞 K)ˣ Λ.NonzeroVectors)) ⁻¹' {o} :=
    fun ε => ⟨ε • o.out, by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit _ ε))).trans
        (Quotient.out_eq o)⟩
  have he : Function.Bijective e := by
    refine ⟨fun ε η h => Λ.smul_injective o.out (congrArg Subtype.val h), fun b => ?_⟩
    have hb : Quotient.mk _ b.1 = o := b.2
    obtain ⟨ε, hε⟩ :=
      MulAction.orbitRel_apply.1 (Quotient.exact (hb.trans (Quotient.out_eq o).symm))
    exact ⟨ε, Subtype.ext hε⟩
  exact ((Equiv.ofBijective e he).tsum_eq (fun b => f b.1)).symm

end MetrizedLattice

open MetrizedLattice in
/-- [KKOY, Lemma 7.2]: for a metrized lattice `Λ` and a measurable `Φ : ℝ^d → [0, ∞]`,
`av_u ∑_{x ∈ Λ ∖ 0} Φ(u_1 ‖x_1‖, …, u_d ‖x_d‖) =
  (2 / Reg_K) ∑_{x ∈ (Λ ∖ 0)/U} ∫_{ℝ^d_0} Φ(e^{z_1} ‖x_1‖, …, e^{z_d} ‖x_d‖) dz`,
where `x` runs over representatives of the orbits and `ℝ^d_0` is parametrized by the coordinates
`z_w`, `w ≠ w₀`, as in `hyperplaneEmbed`. -/
theorem torusLAverage_tsum_nonzeroVectors {W : Type v} [AddCommGroup W] [Module K W]
    [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [FiniteDimensional K W] (Λ : MetrizedLattice K W)
    {Φ : (InfinitePlace K → ℝ) → ENNReal} (hΦ : Measurable Φ) :
    torusLAverage K (fun u => ∑' x : Λ.NonzeroVectors, Φ (fun w => u w * ‖Λ.toSpace w x.1‖)) =
      ENNReal.ofReal (2 / regulator K) *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          ∫⁻ z, Φ (fun w => Real.exp (hyperplaneEmbed w₀ z w) * ‖Λ.toSpace w o.out.1‖) := by
  -- the integrand attached to an orbit, in logarithmic coordinates
  let φ : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors → logSpace K → ENNReal :=
    fun o y => Φ (fun w => torusPoint K y w * ‖Λ.toSpace w o.out.1‖)
  have hφ : ∀ o, Measurable (φ o) := fun o =>
    hΦ.comp (continuous_pi fun w =>
      ((continuous_apply w).comp (continuous_torusPoint K)).mul continuous_const).measurable
  -- unfolding the sum over `Λ ∖ 0` at a point `exp z`
  have hpt : ∀ z : logSpace K,
      ∑' x : Λ.NonzeroVectors, Φ (fun w => torusPoint K z w * ‖Λ.toSpace w x.1‖) =
        ∑' o, 2 * ∑' g : unitLattice K, φ o (g + z) := by
    intro z
    rw [tsum_nonzeroVectors_eq_tsum_orbits]
    refine tsum_congr fun o => ?_
    rw [← tsum_units_eq_two_mul_tsum_unitLattice K (fun g => φ o (g + z))]
    refine tsum_congr fun ε => ?_
    simp only [φ]
    congr 1
    funext w
    rw [norm_toSpace_smul, add_comm, torusPoint_add_logEmbedding, unitScale_apply, mul_assoc]
  rw [torusLAverage_def]
  simp only [hpt]
  have hmeas : ∀ o (g : unitLattice K), Measurable fun z : logSpace K => φ o (g + z) :=
    fun o g => (hφ o).comp (measurable_const_add _)
  rw [lintegral_tsum fun o =>
    ((Measurable.tsum fun g => hmeas o g).const_mul _).aemeasurable]
  have hfd := isAddFundamentalDomain_unitFundamentalDomain K
  have hint : ∀ o, ∫⁻ z in unitFundamentalDomain K, 2 * ∑' g : unitLattice K, φ o (g + z) =
      2 * ∫⁻ z, φ o z := by
    intro o
    rw [lintegral_const_mul _ (Measurable.tsum fun g => hmeas o g),
      lintegral_tsum fun g => (hmeas o g).aemeasurable, hfd.lintegral_eq_tsum'' (φ o)]
    rfl
  simp only [hint]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.ofReal_div_of_pos (regulator_pos K),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm (2 : ENNReal)]
  congr 1
  refine tsum_congr fun o => ?_
  simp only [φ, torusPoint_apply]

/-- The positive orthant of the infinite-place coordinate space. -/
abbrev PositiveOrthant (K : Type u) [Field K] := {u : InfinitePlace K → ℝ // ∀ w, 0 < u w}

namespace MetrizedLattice

variable {W : Type v} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  (Λ : MetrizedLattice K W)

/-- The point of the positive orthant with coordinates `e^{z_w} ‖x_w‖`, for `x ≠ 0`. -/
def unfoldingPoint (z : logSpace K) (x : Λ.NonzeroVectors) : PositiveOrthant K :=
  ⟨fun w => torusPoint K z w * ‖Λ.toSpace w x.1‖, fun w => by
    have := Λ.finiteDimensional
    refine mul_pos ((torusPoint_apply K z w).symm ▸ Real.exp_pos _) (norm_pos_iff.2 fun h => x.2 ?_)
    exact Subtype.ext (Λ.toSpace_injective w (h.trans (map_zero _).symm))⟩

/-- Changing the vector by a unit translates the variable in its unfolded integral. -/
theorem unfoldingPoint_smul (z : logSpace K) (ε : (𝓞 K)ˣ) (x : Λ.NonzeroVectors) :
    Λ.unfoldingPoint z (ε • x) =
      Λ.unfoldingPoint (z + logEmbedding K (Additive.ofMul ε)) x := by
  apply Subtype.ext
  funext w
  change torusPoint K z w * ‖Λ.toSpace w (ε • x).1‖ =
    torusPoint K (z + logEmbedding K (Additive.ofMul ε)) w * ‖Λ.toSpace w x.1‖
  rw [Λ.norm_toSpace_smul, torusPoint_add_logEmbedding, unitScale_apply, mul_assoc]

/-- The unfolded integral in [KKOY, Lemma 7.2] does not depend on the orbit representative. -/
theorem lintegral_unfoldingPoint_eq_of_orbitRel (Φ : PositiveOrthant K → ENNReal)
    {x y : Λ.NonzeroVectors} (h : MulAction.orbitRel (𝓞 K)ˣ Λ.NonzeroVectors x y) :
    ∫⁻ z, Φ (Λ.unfoldingPoint z x) = ∫⁻ z, Φ (Λ.unfoldingPoint z y) := by
  obtain ⟨ε, rfl⟩ := MulAction.orbitRel_apply.1 h
  simp only [Λ.unfoldingPoint_smul]
  exact lintegral_add_right_eq_self (fun z => Φ (Λ.unfoldingPoint z y)) _

end MetrizedLattice

/-- [KKOY, Lemma 7.2], with the actual positive-orthant domain of `Φ`. The left integral,
normalized by the regulator, is the torus average in the omitted-place log coordinates. The sums
and integrals use `ENNReal`, so no finiteness or integrability assumption is necessary. -/
theorem torusLAverage_tsum_nonzeroVectors_positiveOrthant {W : Type v} [AddCommGroup W]
    [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [FiniteDimensional K W]
    (Λ : MetrizedLattice K W) {Φ : PositiveOrthant K → ENNReal} (hΦ : Measurable Φ) :
    (ENNReal.ofReal (regulator K))⁻¹ * (∫⁻ z in unitFundamentalDomain K,
      ∑' x : Λ.NonzeroVectors, Φ (Λ.unfoldingPoint z x)) =
      ENNReal.ofReal (2 / regulator K) *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          ∫⁻ z, Φ (Λ.unfoldingPoint z o.out) := by
  have hs : MeasurableSet {u : InfinitePlace K → ℝ | ∀ w, 0 < u w} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w => measurableSet_lt measurable_const (measurable_pi_apply w)
  have hcoe : MeasurableEmbedding (Subtype.val : PositiveOrthant K → InfinitePlace K → ℝ) :=
    MeasurableEmbedding.subtype_coe hs
  obtain ⟨Ψ, hΨ, hrestrict⟩ := hcoe.exists_measurable_extend hΦ (fun _ => ⟨0⟩)
  have hpoint (z : logSpace K) (x : Λ.NonzeroVectors) :
      Ψ (fun w => torusPoint K z w * ‖Λ.toSpace w x.1‖) = Φ (Λ.unfoldingPoint z x) :=
    congrFun hrestrict (Λ.unfoldingPoint z x)
  simpa only [torusLAverage_def, ← torusPoint_apply, hpoint] using
    (torusLAverage_tsum_nonzeroVectors Λ hΨ)

/-- [KKOY, Lemma 7.2] for finite-valued `Φ : (0, ∞)^d → [0, ∞)`. The two sides can still be
infinite, so the sums and integrals are taken in `ENNReal`. -/
theorem torusLAverage_tsum_nonzeroVectors_nnreal {W : Type v} [AddCommGroup W] [Module K W]
    [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [FiniteDimensional K W] (Λ : MetrizedLattice K W)
    {Φ : PositiveOrthant K → NNReal} (hΦ : Measurable Φ) :
    (ENNReal.ofReal (regulator K))⁻¹ * (∫⁻ z in unitFundamentalDomain K,
      ∑' x : Λ.NonzeroVectors, (Φ (Λ.unfoldingPoint z x) : ENNReal)) =
      ENNReal.ofReal (2 / regulator K) *
        ∑' o : MulAction.orbitRel.Quotient (𝓞 K)ˣ Λ.NonzeroVectors,
          ∫⁻ z, (Φ (Λ.unfoldingPoint z o.out) : ENNReal) :=
  torusLAverage_tsum_nonzeroVectors_positiveOrthant Λ (measurable_coe_nnreal_ennreal_iff.2 hΦ)

end Formalization
