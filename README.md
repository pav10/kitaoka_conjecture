# Kitaoka's conjecture on universal quadratic forms

**Assembled by AxiomProver.**

Formalization of *Kitaoka's conjecture on universal quadratic forms is true* by Vítězslav Kala, Scott Duke Kominers, Martí Oller and Pavlo Yatsyna [arXiv:2611.37744v1](https://arxiv.org/abs/2611.37744v1).

The tables below distinguish the literature results assumed by the public theorems from background results proved in Lean. Their statements are collected in [External.lean](KitaokaConjecture/External.lean).

## Main results

A totally real number field admits a universal positive definite classical ternary quadratic form on a free module of rank three precisely when it is `ℚ(√2)`, `ℚ(√3)` or `ℚ(√5)`. Consequently only finitely many such fields exist up to isomorphism, and the universal forms over them are, up to integral isometry, the forms of the list (1.1). The nonsquare-unit result also applies to nonfree lattices. Field names such as `ℚ(√3)` mean generation over `ℚ` by a root of the corresponding quadratic polynomial.

| Manuscript | Lean declaration |
| --- | --- |
| Field classification (Theorem 1.2) | `Formalization.exists_universal_classical_ternary_form_iff` |
| Finiteness up to isomorphism (Conjecture 1.1) | `Formalization.finite_universal_ternary_fields` |
| Isometry classes, including both signs in (1.1) | `Formalization.universal_iff_isListedForm` |
| Classification by square or half-square indecomposables (Theorem 6.3) | `Formalization.squareOrHalfSquares_iff` |
| Nonfree lattice case with a nonsquare positive unit (Corollary 6.4) | `Formalization.rootField_three_of_nonsquare_unit` |

### Conditional results

- **Theorem 1.2 and Conjecture 1.1.** The field classification and its finiteness consequence use three literature premises: the half-square theorem for lattices with two positive unit square classes, the classification for fields unramified at 2, and the real-quadratic field classification. The isometry classification of individual forms in (1.1) additionally uses the real-quadratic lists of Chan, Kim and Raghavan. [Classification.lean](KitaokaConjecture/Classification.lean)
- **Theorem 6.3.** The classification by indecomposables uses the proved norm, unit-signature and integral-basis results and has no remaining literature premise. Corollary 6.4 takes the half-square theorem for lattices with two positive unit square classes as its sole literature premise. [HalfSquareClassification.lean](KitaokaConjecture/HalfSquareClassification.lean) · [Classification.lean](KitaokaConjecture/Classification.lean)
- **Example after (Dy), p. 8.** The description of indecomposables in ℚ(√2) used here follows from [KK, Proposition 3.7] and [CKR]. The field classification is independent of that premise. [SqrtTwoArithmetic.lean](KitaokaConjecture/SqrtTwoArithmetic.lean)

#### Remaining literature premises

| Proposition | Source and content |
| --- | --- |
| `Formalization.HalfSquaresOfTwoUnitClasses` | [KKK, Theorem 3.1(d), p. 5 (arXiv v2)]: when the positive-unit square-class index is two, a universal positive definite classical ternary lattice, free or not, forces every indecomposable to be a square or a half-square. |
| `Formalization.UnramifiedTernaryClassification` | [KKK, Theorem 1.1, p. 2 (arXiv v2)]: a totally real field unramified at 2 admits a universal classical ternary form if and only if it is `ℚ(√5)`. |
| `Formalization.RealQuadraticTernaryClassification` | [CKR, Conventions, p. 263; Theorem 1.1, p. 264]: the real quadratic fields admitting universal classical ternary forms are precisely `ℚ(√2)`, `ℚ(√3)` and `ℚ(√5)`. |
| `Formalization.RealQuadraticIsometryClasses` | [CKR, Conventions, p. 263; lists (1)–(3), p. 264; Theorems 3.1, 4.1, 5.1, pp. 270–272]: over each of these three fields, the positive definite classical universal ternary forms are exactly the forms integrally isometric to members of the displayed list, with the chosen positive radical. |
| `Formalization.SqrtTwoIndecomposables` | [KK, Proposition 3.7, arXiv v1]: the indecomposables of `ℚ(√2)` are exactly the unit squares and `2+√2` times the unit squares. KK proves the general statement for fields containing √2 that admit one of its universal forms (3.1). The classification in [CKR] gives this condition for ℚ(√2). The example following (Dy) uses this specialization. |

#### Background results proved in Lean

| Proposition | Source, content and proof |
| --- | --- |
| `Formalization.NormSuperadditivity` | [KY2, Lemma 2.4, p. 6 (arXiv v2)], the integral restriction of [OMe2, §3.1, p. 125]: for totally positive algebraic integers in a totally real number field, the degree-normalized norm is superadditive, with equality precisely when the ratio is rational. [Lean proof](KitaokaConjecture/NormSuperadditivity.lean) |
| `Formalization.UnitSignatureIndex` | [KKK, Lemma 3.10(a), p. 7 (arXiv v2)]: the index of the subgroup of signatures of units equals the index of the unit squares in the totally positive units. [Lean proof](KitaokaConjecture/UnitSignatureIndexProof.lean) |
| `Formalization.UnsquaringNonunits` | [KK, §3.2, Lemma 3.5, p. 8 (arXiv v1)]: when positive units are unit squares, every nonzero nonunit is a unit times a power `β^(2^k)` of a totally positive nonsquare `β ∈ O_K⁺`, `k ≥ 0`, as printed in the lemma; `β` can be taken indecomposable if the original integer is indecomposable. [Lean proof](KitaokaConjecture/UnsquaringProof.lean) |
| `Formalization.PositiveUnitClassesMonotone` | [KK, §2.2, Lemma 2.2, p. 4 (arXiv v1)]: in an extension of totally real number fields the number of totally positive unit square classes does not decrease. [Lean proof](KitaokaConjecture/PositiveUnitClassesProof.lean) |
| `Formalization.UnitClassBoundOfUniversalLattice` | [KKK, Proposition 2.5, p. 5 (arXiv v2)]: a totally real number field admitting a universal classical positive definite ternary lattice, free or not, has one or two square classes of totally positive units. [Lean proof](KitaokaConjecture/UnitClassBoundProof.lean) |
| `Formalization.StableRangeFreeness` | [Weibel, Chapter I, p. 1 (nonzero-ring convention); Theorem 1.3, p. 3]: over a nonzero commutative Noetherian ring, a stably free module whose rank exceeds the Krull dimension is free, with a finite free stabilization exhibiting the rank. [Lean proof](KitaokaConjecture/StableRangeFreeness.lean) |
| `Formalization.QuadraticIntegralBasis` | [MilneANT, Example 2.41, p. 39]: for squarefree `m ≠ 1` of either sign, an algebraic integer of `ℚ(t)` with `t² = m` has unique integer coordinates in `1, t` or `1, (1+t)/2` according as `m` is not or is 1 modulo 4, and conversely. [Lean proof](KitaokaConjecture/QuadraticIntegralBasis.lean) |

#### Third-party code in the quadratic integral-basis proof

The integral-coordinate calculation in [QuadraticIntegralBasis.lean](KitaokaConjecture/QuadraticIntegralBasis.lean) is adapted from [Meta’s ATLAS Lean proof at commit `a854b94`](https://github.com/facebookresearch/atlas-lean/blob/a854b94e21225a9dbfac4338fdbd53d065202732/MathlibExt/NumberTheory/NumberField/QuadraticRingOfIntegers.lean). The [ATLAS license](licenses/atlas-lean-LICENSE) and [attribution notice](licenses/atlas-lean-NOTICE) are included for that adapted code. The final theorem in the same file adds the degree and uniqueness arguments for Kala’s statement.

## Minor departures from the manuscript

| Passage | Argument in the submitted manuscript | Argument in Lean |
| --- | --- | --- |
| Lemma 2.1, p. 4 | The authors cite [O’Meara’s §3.1, p. 125](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0317?tify=%7B%22pages%22%3A%5B129%5D%7D) for superadditivity of the degree-normalized norm and apply it to totally positive algebraic integers. | Lean proves the integral version of [KY2, Lemma 2.4] from the arithmetic–geometric mean inequality applied to the real embeddings. The trace estimate follows separately by the arithmetic–geometric mean inequality. [TraceNorm.lean](KitaokaConjecture/TraceNorm.lean) |
| Lemma 3.1, p. 4 | The authors derive the classification of integers whose conjugates all lie in [0, 3] from Siegel’s trace bound [Sie2, Theorem III]. | Lean puts `t = (w−1)(w−2)` and shows that the integral norm of `t(t−1)(t−2)` has absolute value less than one. The norm vanishes, and factoring gives 0, 1, 2, 3 and the two roots of `w²−3w+1`. [QuadraticIntegers.lean](KitaokaConjecture/QuadraticIntegers.lean) |
| §4, p. 5, orthogonal complement | The authors cite [OMe1, 82:15] to split off a vector of norm one. Additivity of the Steinitz class then shows that the binary complement is free. | Lean constructs the splitting isometry. It exhibits `M ⊕ O ≃ O³`, so the complement is stably free of rank two over a ring of dimension at most one. The formalized stable-range theorem from the pinned StableRange library gives freeness. [OrthogonalSplit.lean](KitaokaConjecture/OrthogonalSplit.lean) |
| Lemma 4.1, p. 6 | The determinant calculation treats the cases `f = 0` and `f ≠ 0` separately. | Lean expands the two-by-two determinant and substitutes `Δ = c² + Q₀(f)`. The resulting identity gives `det R = c²` in both cases. [BinaryForm.lean](KitaokaConjecture/BinaryForm.lean) |
| Proposition 4.4, p. 7 | To exclude a square root of 3, the authors compare the numbers of totally positive unit square classes in the field and in a subfield, citing [EMP, Theorem 2.1, p. 34](https://web.archive.org/web/20231117103135id_/https://www.ams.org/journals/proc/1986-098-01/S0002-9939-1986-0848870-X/S0002-9939-1986-0848870-X.pdf#page=2). | Lean uses the same cardinality inequality for the subfield generated by a putative square root of 3, citing [KK, Lemma 2.2]. [DyadicValues.lean](KitaokaConjecture/DyadicValues.lean) |
| Proposition 5.4, p. 9 | The last congruence in the proof is obtained by reduction modulo (√2). | Lean performs the reduction in the integral basis 1, √2 and proves that the unit’s constant coordinate is odd. [RamifiedRigidity.lean](KitaokaConjecture/RamifiedRigidity.lean) |
| Theorem 6.3, p. 10, sufficiency | The authors cite Dress and Scharlau [DS, Theorem 2] for the indecomposables in the two quadratic fields. | Lean proves the two cases directly. In each field it scales by a totally positive unit so that the element lies between two adjacent unit rays. Integral coordinates and indecomposability force the normalized element to be 1. [ExceptionalPowers.lean](KitaokaConjecture/ExceptionalPowers.lean) · [ExceptionalIndecomposables.lean](KitaokaConjecture/ExceptionalIndecomposables.lean) |

## Statement adjustments

- **Lemma 3.3, p. 4.** The manuscript quotes [KK, Lemma 3.5] with a totally positive unit multiplier. KK states the result for an arbitrary unit, and Lean uses that version. The sign of the multiplier is immaterial because the argument takes place in an ideal. [Indecomposable.lean](KitaokaConjecture/Indecomposable.lean)
- **Proposition 6.2, pp. 9–10.** The paper works under (Sq), which includes the assumption `K ≠ ℚ`. The proof that every indecomposable is a unit needs only the square-or-half-square condition, so the Lean statement also applies to ℚ. [HalfSquareDescent.lean](KitaokaConjecture/HalfSquareDescent.lean)

## Build

From the project root, use the pinned Lean 4.34.0 toolchain to fetch the Mathlib cache and compile the project.

```sh
lake exe cache get
lake build
```

Bibliographic details are in [references.bib](references.bib).
