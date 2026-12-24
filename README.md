# Kitaoka's conjecture on universal quadratic forms

**Assembled by AxiomProver.**

A Lean formalization of *Kitaoka's conjecture on universal quadratic forms is true* by Vítězslav Kala, Scott Duke Kominers, Martí Oller and Pavlo Yatsyna [KKOY, arXiv:2611.37744v2](https://arxiv.org/abs/2611.37744v2). Every result of the paper is proved, assuming eight theorems from the cited literature. These enter as explicit hypotheses, stated in [External.lean](KitaokaConjecture/External.lean). Lean names below are in the `Formalization` namespace.

## Main results

| Manuscript | Lean | Cited hypotheses |
| --- | --- | --- |
| Theorem 1.2: the fields are `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)` | [`exists_universal_classical_ternary_form_iff`](KitaokaConjecture/Classification.lean) | KKK 3.1(d), KKK 1.1, CKR 1.1 |
| Conjecture 1.1 | [`finite_universal_ternary_fields`](KitaokaConjecture/Classification.lean) | KKK 3.1(d), KKK 1.1, CKR 1.1 |
| The forms (1.1) | [`universal_iff_isListedForm`](KitaokaConjecture/Classification.lean) | the above and CKR lists |
| Theorem 6.3 | [`squareOrHalfSquares_iff`](KitaokaConjecture/HalfSquareClassification.lean) | none |
| Corollary 6.4 | [`rootField_three_of_nonsquare_unit`](KitaokaConjecture/Classification.lean) | KKK 3.1(d) |
| Theorem 1.3: `d < 2000` | [`finrank_lt_2000_of_universal`](KitaokaConjecture/DegreeBound/Main.lean) | Zimmert, Odlyzko |
| Finiteness after Theorem 1.3 | [`finite_universal_ternary_lattice_fields`](KitaokaConjecture/DegreeBound/Main.lean) | Zimmert, Odlyzko, KY23 |

## Sections 7–9

| Manuscript | Lean |
| --- | --- |
| (7.1), (7.2), (7.3) | [`normalizedCovolume_eq_of_eq_smul`, `normalizedCovolume_le_minimum`](KitaokaConjecture/Analytic/LatticeBasics.lean), [`covolume_dual`](KitaokaConjecture/Analytic/DualCovolume.lean) |
| Lemma 7.1 | [`theta_eq_theta_dual`](KitaokaConjecture/Analytic/ThetaSeries.lean), [`theta_dual_le_mul`](KitaokaConjecture/Analytic/ThetaSubquotient.lean) |
| Lemma 7.2 | [`torusLAverage_tsum_nonzeroVectors_positiveOrthant`](KitaokaConjecture/Analytic/Unfolding.lean) |
| Lemma 8.1, (8.1), (8.2) | [`xi_eq_xiIntegral`, `xi_dual`](KitaokaConjecture/Analytic/MellinContinuation.lean) |
| Lemma 8.2, (8.3) | [`thetaAverage_sub_one_le`](KitaokaConjecture/Analytic/AverageBound.lean) |
| Lemma 8.3 | [`positivityIntegral_nonneg`](KitaokaConjecture/Analytic/ZimmertPositivity.lean) |
| Lemma 8.4, Proposition 8.5, (8.6) | [`zetaReal_le`, `thetaAverage_lt`, `zetaReal_lt`, `thetaAverage_sub_one_le_rankOne`](KitaokaConjecture/Analytic/AverageBound.lean) |
| Table in the proof of Proposition 8.5 | [`tau_rankOne_lt` and companions](KitaokaConjecture/Numerics/ZimmertTable.lean) |
| (9.1), Lemma 9.1 | [`positiveThetaSum_le_theta`](KitaokaConjecture/DegreeBound/Comparison.lean), [`one_half_le_normalizedCovolume`](KitaokaConjecture/DegreeBound/CovolumeBound.lean) |
| Lemma 9.2 | [`exists_theta_dual_le_prod`](KitaokaConjecture/DegreeBound/UpperBound.lean) |
| Lemma 9.3, (9.2) | [`exists_error_smoothedCount`, `torusAverage_errorSum_inv_sq_le_sup`](KitaokaConjecture/DegreeBound/LowerBound.lean) |
| Remark 9.4 | [`rankOne_threshold_lt` and companions](KitaokaConjecture/Numerics/DegreeBoundNumerics.lean) |
| Remark 9.5 | [`threshold_rounds_to_298`](KitaokaConjecture/DegreeBound/AsymptoticThreshold.lean), [`exists_degree_bound_theta_dual_le_prod`](KitaokaConjecture/DegreeBound/AsymptoticComparison.lean) |

Lemmas 8.3, 8.4, 9.2 and 9.3, Proposition 8.5 and Remark 9.5 take `ZimmertPositivity`; Lemma 9.3 also takes `OdlyzkoDiscriminantBound`. The other items take no hypotheses.

## Cited hypotheses

| Lean | Source |
| --- | --- |
| `HalfSquaresOfTwoUnitClasses` | [KKK, Theorem 3.1(d)]: with two square classes of totally positive units, every indecomposable is a square or a half-square. |
| `UnramifiedTernaryClassification` | [KKK, Theorem 1.1]: among fields unramified at 2, only `ℚ(√5)` admits a universal classical ternary form. |
| `RealQuadraticTernaryClassification` | [CKR, Theorem 1.1]: the real quadratic fields with a universal classical ternary form are `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)`. |
| `RealQuadraticIsometryClasses` | [CKR, lists (1)–(3)]: the universal classical ternary forms over these fields. |
| `IndecomposablesOfUniversalSqrtTwoForm` | [KK, Proposition 3.7], used only for the example after (Dy). |
| `ZimmertPositivity` | [Zim, Lemma 1]: nonnegativity of Zimmert's contour integral. |
| `OdlyzkoDiscriminantBound` | [Od, Theorem 1, (4)]: `|disc K| ≥ 60.1^{r₁} 22.2^{2r₂} e^{-254}`. |
| `FiniteUniversalTernaryLatticeFieldsOfDegree` | [KY23, Theorem 3]: in each degree, finitely many totally real fields admit a universal ternary lattice. |

Other results the paper cites are proved in Lean: [KY2, Lemma 2.4], [KKK, Lemma 3.10(a) and Proposition 2.5], [KK, Lemmas 2.2 and 3.5], the stable-range theorem [Weibel, Theorem 1.3], integral bases of quadratic fields, pseudobases [OM, 81:5], Poisson summation, the Gaussian-mass inequality [RS, Lemma 2.3] and the Stirling remainder bound [DLMF, §5.11(ii)].

## Departures from the manuscript

- **Lemma 3.1.** Instead of Siegel's trace bound, Lean bounds the norm of `t(t−1)(t−2)` with `t = (w−1)(w−2)`. [QuadraticIntegers.lean](KitaokaConjecture/QuadraticIntegers.lean)
- **Section 4.** Instead of [OM, 82:15] and the Steinitz class, Lean shows the binary complement is stably free of rank two and applies the stable-range theorem. [OrthogonalSplit.lean](KitaokaConjecture/OrthogonalSplit.lean)
- **Theorem 6.3.** Instead of citing Dress and Scharlau, Lean proves the two quadratic cases directly. [ExceptionalIndecomposables.lean](KitaokaConjecture/ExceptionalIndecomposables.lean)
- **Lemmas 8.3 and 8.4.** Instead of Stirling's formula, Lean bounds the Gamma quotients by a beta integral and the reflection formula. [GammaBounds.lean](KitaokaConjecture/Analytic/GammaBounds.lean)
- **Remark 9.4.** Instead of a script, Lean proves each numerical inequality. [Numerics](KitaokaConjecture/Numerics)

## Third-party code

The quadratic integral-basis calculation is adapted from [Meta's ATLAS](https://github.com/facebookresearch/atlas-lean/blob/a854b94e21225a9dbfac4338fdbd53d065202732/MathlibExt/NumberTheory/NumberField/QuadraticRingOfIntegers.lean) ([license](licenses/atlas-lean-LICENSE), [notice](licenses/atlas-lean-NOTICE)). The StableRange and GeneralLinearGroups libraries are vendored under [KitaokaConjecture/Vendor](KitaokaConjecture/Vendor) ([license](licenses/stable-range-LICENSE), [license](licenses/general-linear-groups-LICENSE)).

## Build

With the pinned Lean 4.34.0 toolchain:

```sh
lake exe cache get
lake build
```

References are in [references.bib](references.bib).
