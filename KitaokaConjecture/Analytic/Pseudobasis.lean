/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Pseudobases of lattices over a Dedekind domain

A finitely generated `R`-submodule `L` spanning a finite-dimensional vector space `V` over the
fraction field `F` of a Dedekind domain `R` has a pseudobasis `L = 𝔞₁ x₁ ⊕ ⋯ ⊕ 𝔞ᵣ xᵣ`
[Conrad, Theorem 6].

The proof is by induction on `finrank F V`: for a nonzero functional `φ`, the image `𝔞 = φ(L)`
is an invertible fractional ideal, which yields `x₀` with `φ x₀ = 1` and `𝔞 x₀ ⊆ L`, so that
`L = 𝔞 x₀ ⊕ (L ∩ ker φ)`.
-/

public section

namespace Formalization

universe u v w

open Module

/-- The pseudobasis theorem for a space of prescribed dimension `n`, by induction on `n`. -/
theorem exists_pseudobasis_aux (R : Type u) (F : Type v) [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) :
    ∀ (V : Type w) [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Module R V]
      [IsScalarTower R F V] (L : Submodule R V), finrank F V = n → L.FG →
      Submodule.span F (L : Set V) = ⊤ →
      ∃ (x : Basis (Fin n) F V) (𝔞 : Fin n → FractionalIdeal (nonZeroDivisors R) F),
        (∀ j, 𝔞 j ≠ 0) ∧
          ∀ v : V, v ∈ L ↔ ∃ c : Fin n → F, (∀ j, c j ∈ 𝔞 j) ∧ v = ∑ j, c j • x j := by
  induction n with
  | zero =>
    intro V _ _ _ _ _ L hn _ _
    let b := finBasisOfFinrankEq F V hn
    refine ⟨b, fun j => j.elim0, fun j => j.elim0, fun v => ?_⟩
    have hv : v = 0 := by rw [← b.sum_repr v]; simp
    subst hv
    simp [L.zero_mem]
  | succ n ih =>
    intro V _ _ _ _ _ L hn hfg hspan
    let b := finBasisOfFinrankEq F V hn
    let φ : V →ₗ[F] F := b.coord 0
    have hφ : φ (b 0) = 1 := by simp [φ]
    let A : Submodule R F := L.map (φ.restrictScalars R)
    let 𝔞 : FractionalIdeal (nonZeroDivisors R) F :=
      ⟨A, FractionalIdeal.isFractional_of_fg (hfg.map _)⟩
    have hmemA : ∀ l ∈ L, φ l ∈ 𝔞 := fun l hl =>
      Submodule.mem_map_of_mem (f := φ.restrictScalars R) hl
    have h𝔞 : 𝔞 ≠ 0 := by
      intro h0
      have hle : Submodule.span F (L : Set V) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        intro l hl
        have := hmemA l hl
        rw [h0, FractionalIdeal.mem_zero_iff] at this
        exact this
      rw [hspan] at hle
      have := hle (Submodule.mem_top : b 0 ∈ ⊤)
      rw [LinearMap.mem_ker, hφ] at this
      exact one_ne_zero this
    have key : ∀ c ∈ 𝔞 * 𝔞⁻¹, ∃ x : V, φ x = c ∧ ∀ a ∈ 𝔞, a • x ∈ L := by
      intro c hc
      refine FractionalIdeal.mul_induction_on hc ?_ ?_
      · intro a ha b' hb'
        obtain ⟨l, hl, rfl⟩ := (Submodule.mem_map).1 (show a ∈ A from ha)
        refine ⟨b' • l, by simp [mul_comm], fun a' ha' => ?_⟩
        obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1
          ((FractionalIdeal.mem_inv_iff h𝔞).1 hb' a' ha')
        rw [smul_smul, mul_comm, ← hr, algebraMap_smul]
        exact L.smul_mem r hl
      · rintro x y ⟨x', hx', hx''⟩ ⟨y', hy', hy''⟩
        exact ⟨x' + y', by simp [hx', hy'], fun a ha => by
          rw [smul_add]; exact L.add_mem (hx'' a ha) (hy'' a ha)⟩
    rw [mul_inv_cancel₀ h𝔞] at key
    obtain ⟨x₀, hx₀, hx₀L⟩ := key 1 (FractionalIdeal.one_mem_one _)
    let K := LinearMap.ker φ
    have hK : finrank F K = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have hr : LinearMap.range φ = ⊤ :=
        LinearMap.range_eq_top.2 fun c => ⟨c • x₀, by simp [hx₀]⟩
      rw [hr, finrank_top, Module.finrank_self, hn] at h1
      change finrank F (LinearMap.ker φ) = n
      omega
    let ψ : V →ₗ[F] K := LinearMap.codRestrict K (LinearMap.id - φ.smulRight x₀)
      (fun v => by simp [K, hx₀])
    have hψ : ∀ v, (ψ v : V) = v - φ v • x₀ := fun v => rfl
    have hψk : ∀ k : K, ψ k = k := fun k => Subtype.ext (by
      rw [hψ, LinearMap.mem_ker.1 k.2, zero_smul, sub_zero])
    let L₀ : Submodule R K := L.map (ψ.restrictScalars R)
    have hL₀ : ∀ k : K, k ∈ L₀ ↔ (k : V) ∈ L := by
      intro k
      constructor
      · rintro ⟨l, hl, rfl⟩
        change (ψ l : V) ∈ L
        rw [hψ]
        exact L.sub_mem hl (hx₀L _ (hmemA l hl))
      · intro hk
        exact ⟨k, hk, hψk k⟩
    have hL₀span : Submodule.span F (L₀ : Set K) = ⊤ := by
      have : (L₀ : Set K) = ψ '' (L : Set V) := Submodule.map_coe _ _
      rw [this, Submodule.span_image, hspan, Submodule.map_top, LinearMap.range_eq_top]
      exact fun k => ⟨k, hψk k⟩
    obtain ⟨y, 𝔟, h𝔟, hy⟩ := ih K L₀ hK (hfg.map _) hL₀span
    have hli : ∀ c : F, ∀ k ∈ K, c • x₀ + k = 0 → c = 0 := by
      intro c k hk h
      have := congrArg φ h
      simpa [hx₀, LinearMap.mem_ker.1 hk] using this
    have hsp : ∀ z : V, ∃ c : F, z + c • x₀ ∈ K := fun z => ⟨-φ z, by simp [K, hx₀]⟩
    refine ⟨Basis.mkFinCons x₀ y hli hsp, Fin.cons 𝔞 𝔟, ?_, fun v => ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using h𝔞
      · simpa using h𝔟 i
    rw [Basis.coe_mkFinCons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    constructor
    · intro hv
      obtain ⟨d, hd, hdk⟩ := (hy (ψ v)).1 ⟨v, hv, rfl⟩
      refine ⟨Fin.cons (φ v) d, fun j => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hmemA v hv
        · simpa using hd i
      · have h := congrArg Subtype.val hdk
        rw [hψ] at h
        simp only [Fin.cons_zero, Fin.cons_succ]
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        rw [← h]
        abel
    · rintro ⟨c, hc, rfl⟩
      refine L.add_mem (hx₀L _ (by simpa using hc 0)) ?_
      have hk := (hL₀ (∑ i, c i.succ • y i)).1
        ((hy _).2 ⟨fun i => c i.succ, fun i => by simpa using hc i.succ, rfl⟩)
      simpa using hk

/-- **Pseudobases of lattices** [Conrad, Theorem 6]. A finitely generated `R`-submodule `L`
spanning `V` is `𝔞₁ x₁ ⊕ ⋯ ⊕ 𝔞ᵣ xᵣ` for a basis `x` of `V` and nonzero fractional ideals `𝔞ⱼ`. -/
theorem exists_pseudobasis (R : Type u) (F : Type v) (V : Type w) [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Module R V] [IsScalarTower R F V] (L : Submodule R V)
    (hL : L.FG) (hspan : Submodule.span F (L : Set V) = ⊤) :
    ∃ (x : Module.Basis (Fin (Module.finrank F V)) F V)
      (𝔞 : Fin (Module.finrank F V) → FractionalIdeal (nonZeroDivisors R) F),
      (∀ j, 𝔞 j ≠ 0) ∧
        ∀ v : V, v ∈ L ↔
          ∃ c : Fin (Module.finrank F V) → F, (∀ j, c j ∈ 𝔞 j) ∧ v = ∑ j, c j • x j :=
  exists_pseudobasis_aux R F _ V L rfl hL hspan

end Formalization
