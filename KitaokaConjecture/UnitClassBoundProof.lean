/-
Assembled by AxiomProver.
-/
module

public import KitaokaConjecture.OrthogonalSplit
public import KitaokaConjecture.RationalIntegers
public import KitaokaConjecture.BinaryForm
public import KitaokaConjecture.HalfSquareDescent

/-! # Bounding totally positive unit square classes by orthogonal unit vectors -/

public section
open NumberField

namespace Formalization

universe u

namespace QuadLattice

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
variable {L : Type u} [AddCommGroup L] [Module (𝓞 K) L]
variable {Q : QuadraticForm (𝓞 K) L}

/-- Unit values in distinct square classes have orthogonal representing vectors. -/
theorem bilin_eq_zero_of_distinct_unit_classes (hc : IsClassical Q) (hp : PosDef Q)
    {e f : (𝓞 K)ˣ} (hf : Pos (f : 𝓞 K)) (he : Pos (e : 𝓞 K))
    (hd : f / e ∉ unitSquares K) {x y : L} (hx : Q x = e) (hy : Q y = f) :
    bilin hc x y = 0 := by
  classical
  let a : 𝓞 K := bilin hc x y * ↑(e⁻¹)
  let z : L := y - a • x
  have ha : a * (e : 𝓞 K) = bilin hc x y := by
    simp [a, mul_assoc]
  have hz : bilin hc x z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul, bilin_self, hx, ha, sub_self]
  have heq : (f : 𝓞 K) = a ^ 2 * (e : 𝓞 K) + Q z := by
    have hsplit : a • x + z = y := by simp [z]
    calc
      (f : 𝓞 K) = Q (a • x + z) := by rw [hsplit, hy]
      _ = _ := by
        rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
          ← two_mul_bilin hc, hz, hx]
        simp [smul_eq_mul, sq, mul_assoc]
  by_contra hn
  have han : a ≠ 0 := fun h => hn (by simpa [h] using ha.symm)
  have hinde : Indecomp (f : 𝓞 K) := by simpa using indecomp_one.unit_mul hf
  have hzero : z = 0 := by
    by_contra h
    exact hinde.2 _ _ ((BinaryForm.pos_sq han).mul he) (hp z h) heq
  have hval : (f : 𝓞 K) = a ^ 2 * (e : 𝓞 K) := by simpa [hzero] using heq
  apply hd
  apply Descent.unit_of_isSquare
  refine ⟨a, ?_⟩
  change (f : 𝓞 K) * ↑(e⁻¹) = a * a
  rw [hval, mul_assoc, Units.mul_inv]
  simp [sq]

end QuadLattice

/-- [KKK, Prop. 2.5]. Distinct unit classes yield a linearly independent orthogonal
family. Ternary rank bounds its cardinality by three, and exponent two excludes three. -/
theorem unitClassBoundOfUniversalLattice_proof : UnitClassBoundOfUniversalLattice.{u} := by
  classical
  intro K _ _ _ hl
  obtain ⟨L, iL, iM, iF, iT, Q, hp, hc, hr, hu⟩ := hl
  let := iL
  let := iM
  let := iF
  let := iT
  let H := (unitSquares K).subgroupOf (posUnits K)
  let C := (posUnits K) ⧸ H
  let rep : C → posUnits K := Quotient.out
  have repr_eq (c : C) : (QuotientGroup.mk (rep c) : C) = c := Quotient.out_eq _
  choose vec hv using fun c : C => hu (((rep c).val : (𝓞 K)ˣ) : 𝓞 K) (rep c).property
  let B := QuadLattice.bilin hc
  have orth {i j : C} (h : i ≠ j) : B (vec i) (vec j) = 0 := by
    apply QuadLattice.bilin_eq_zero_of_distinct_unit_classes hc hp (rep j).property
      (rep i).property _ (hv i) (hv j)
    intro hh
    apply h
    rw [← repr_eq i, ← repr_eq j]
    exact ((QuotientGroup.eq_iff_div_mem (N := H) (x := rep j) (y := rep i)).mpr hh).symm
  have hind : LinearIndependent (𝓞 K) vec := by
    rw [linearIndependent_iff']
    intro s g h i hi
    have hlin := congrArg (B (vec i)) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hlin
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by rw [orth hji.symm, mul_zero])] at hlin
    exact (mul_eq_zero.mp hlin).resolve_right (by
      change QuadLattice.bilin hc (vec i) (vec i) ≠ 0
      rw [QuadLattice.bilin_self, hv]
      exact Units.ne_zero _)
  let : Finite C := hind.finite
  let : Fintype C := Fintype.ofFinite _
  have hle : Nat.card C ≤ 3 := by
    rw [Nat.card_eq_fintype_card, ← hr]
    exact hind.fintype_card_le_finrank
  have htwo (c : C) : c ^ 2 = 1 := by
    rw [← repr_eq c, ← QuotientGroup.mk_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨(rep c).val, rfl⟩
  have hne : Nat.card C ≠ 3 := by
    intro hthree
    have hone (c : C) : c = 1 := by
      have h := pow_card_eq_one' (x := c)
      rw [hthree] at h
      calc c = 1 * c := (one_mul c).symm
           _ = c ^ 2 * c := by rw [htwo]
           _ = c ^ 3 := (pow_succ c 2).symm
           _ = 1 := h
    have : Subsingleton C := ⟨fun a b => (hone a).trans (hone b).symm⟩
    have : Nat.card C = 1 := Nat.card_unique
    omega
  change Nat.card C = 1 ∨ Nat.card C = 2
  have hp' : 0 < Nat.card C := Nat.card_pos
  omega

end Formalization
