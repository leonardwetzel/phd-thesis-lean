# EnhancedAreaLaws

A Lean 4 formalization accompanying the PhD thesis

> O. L. Wetzel, *Enhanced Area Laws for Entanglement Entropies Corresponding to Half-Filled Lowest
> Landau Levels*, Ludwig-Maximilians-Universität München, 2025,

and its erratum (2026). The project is built on [mathlib](https://github.com/leanprover-community/mathlib4).

**Current state.** Both main results of the thesis are proved.

* **Theorem 3.2.2** (the second main result) is proved without any hypothesis:
  `EnhancedAreaLaws.anomalousEnhancement`.
* **Theorem 3.1.1, Theorem 3.1.3** (the first main result) and the enhanced area law (3.7) are
  proved from the five results which the thesis and the erratum quote from the literature:
  `EnhancedAreaLaws.szegoAsymptotics`, `EnhancedAreaLaws.szegoAsymptoticsDimensionless`,
  `EnhancedAreaLaws.enhancedAreaLaw`. The quoted results are stated as propositions
  (`def … : Prop`) and enter as explicit hypotheses, never as axioms.
* All four results are also stated and proved literally as printed, with `tr h(A)` the trace of
  the operator `h(A)` of the functional calculus (`…Trace` versions, e.g.
  `EnhancedAreaLaws.szegoAsymptoticsTrace`, `EnhancedAreaLaws.anomalousEnhancementTrace`).
* The printed arguments of Chapter 4 that the main proofs replace by other routes are formalized as
  well, for `Γ`, and Theorem 3.1.3 is proved a second time along them
  (`EnhancedAreaLaws.szegoAsymptoticsDimensionlessTrace_printedRoute`).
* Section 2.1 is formalized with the unbounded Landau Hamiltonian: `H_B` on the domain (2.3),
  which is also formalized literally as printed (with the weak derivatives up to the second
  order) and shown to be the same space, gauge transformations, Proposition 2.1.1 with domains (`σ(H_B) = σ_ess(H_B) = {B(2n+1)}`), the
  identification (2.23) and `P = 1_{{B}}(H_B)`, and Definition 2.3.1 with the Fermi projection.

Every file compiles without `sorry`, and the theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). The formalization follows the chain of lemmas of
the thesis, with the corrections of the erratum. The places where a formal proof takes another
route than the printed one, and the misprints and gaps found on the way, are listed below.

Four documents accompany the code:

* [`docs/erratum/erratum_v3.pdf`](docs/erratum/erratum_v3.pdf): the erratum of the thesis, extended by the
  errors and misprints found during the formalization (`erratum_v2.tex` and `erratum.pdf` are the
  earlier version);
* [`docs/notes/proof_routes.pdf`](docs/notes/proof_routes.pdf): where the formal proofs differ from the
  printed ones, why, and the formal proofs written out in ordinary mathematical language;
* [`docs/notes/literature_check.pdf`](docs/notes/literature_check.pdf): the comparison of the five results
  quoted from the literature with their sources;
* [`docs/notes/prerequisites_scope.pdf`](docs/notes/prerequisites_scope.pdf): the general theory that
  was missing for the printed arguments (unbounded operators, functional calculus, Fourier analysis
  on `L²`, the harmonic oscillator), its scope and its status.

## Working with the project

```bash
lake exe cache get                      # download the compiled mathlib (once)
lake build                              # build everything
scripts/check.sh EnhancedAreaLaws/MainResults/Statements.lean   # type-check a single file
lake exe runLinter EnhancedAreaLaws     # mathlib's environment linters
scripts/check_formathlib_imports.sh     # EnhancedAreaLaws/ForMathlib must not import the thesis
```

Lean and mathlib are pinned to `v4.37.0-rc1` (see `lean-toolchain` and `lakefile.toml`).

## Layout

General results that are candidates for mathlib are in `EnhancedAreaLaws/ForMathlib/`. Their
paths mirror mathlib's and their declarations use mathlib's namespaces. They import only mathlib
and each other, never the thesis; `scripts/check_formathlib_imports.sh` checks this, also in CI.
Outside the following table, file paths such as `FirstMainResult/MainTheorem.lean` or
`ForMathlib/…` are relative to `EnhancedAreaLaws/`.

| Directory | Content |
|---|---|
| `EnhancedAreaLaws/ForMathlib/` | General results that are candidates for mathlib. |
| `EnhancedAreaLaws/Preliminaries/` | Chapter 2 of the thesis. |
| `EnhancedAreaLaws/MainResults/` | Chapter 3: sets, test functions and the statements of the theorems. |
| `EnhancedAreaLaws/Auxiliary/` | Appendix A. |
| `EnhancedAreaLaws/Literature/` | Results quoted from the literature, as propositions (`def … : Prop`). |
| `EnhancedAreaLaws/FirstMainResult/` | Chapter 4 and the erratum: the proof of Theorems 3.1.1 and 3.1.3. |
| `EnhancedAreaLaws/SecondMainResult/` | Chapter 5: the proof of Theorem 3.2.2. |
| `docs/erratum/` | The erratum of the thesis: `erratum_v2.tex`, `erratum.pdf` (earlier version) and `erratum_v3.tex`, `erratum_v3.pdf` (extended). |
| `docs/notes/` | `proof_routes` (where the formal proofs differ from the printed ones), `literature_check` (comparison with the sources) and `prerequisites_scope` (the general theory added for the printed arguments of Chapter 2), each as `.tex` and `.pdf`. |
| `scripts/` | `check.sh`, which type-checks a single file with the options of `lakefile.toml`, and `check_formathlib_imports.sh`. |
| `sources/` | Copies of the cited papers and books; ignored by git. |

The final statements are in `FirstMainResult/MainTheorem.lean` and
`SecondMainResult/AnomalousEnhancement.lean`:

```lean
theorem szegoAsymptoticsDimensionless (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) :
    SzegoAsymptoticsDimensionless                       -- Theorem 3.1.3

theorem szegoAsymptotics (hLW : LandauWidomAsymptotics) … : SzegoAsymptotics   -- Theorem 3.1.1
theorem enhancedAreaLaw (hLW : LandauWidomAsymptotics) … : EnhancedAreaLaw     -- (3.7)
theorem anomalousEnhancement : AnomalousEnhancement                            -- Theorem 3.2.2
```

These statements express `tr h(A)` as the sum of `h` over the eigenvalues of `A`. The same
results with `tr h(A)` the trace of the operator `h(A)`, literally as printed, are
`szegoAsymptoticsDimensionlessTrace`, `szegoAsymptoticsTrace`, `enhancedAreaLawTrace` and
`anomalousEnhancementTrace`; `MainResults/PrintedStatements.lean` proves that each printed
statement is equivalent to the corresponding one above.

## What is formalized

| Thesis | Content | Lean | Status |
|---|---|---|---|
| §2.1.1–2.1.3 | Landau Hamiltonian, gauges, Proposition 2.1.1 | `Preliminaries/LandauHamiltonian.lean`, `MagneticHamiltonian.lean`, `MagneticSobolevRegularity.lean`, `LandauSpectrum.lean` | `H_A` as an operator on `L²(ℝ²)` with the domain (2.3), through weak magnetic derivatives; gauge transformations (2.4), (2.5) (corrected sign) including domains; Landau and symmetric gauge; the Poincaré lemma (2.6). Proposition 2.1.1 proved with domains: `T F₂ H_{A_L} F₂* T*` is the harmonic oscillator in `y`, so `H_B` is self-adjoint with `σ = σ_ess = {B(2n+1)}` and (2.11), for every `C¹` potential with curl `B`. The domain (2.3) is also formalized literally as printed, with the weak derivatives up to the second order, and shown to be the same space for every `C¹` potential (interior elliptic regularity; the second derivatives are locally square integrable). |
| — | unbounded operators | `ForMathlib/Analysis/InnerProductSpace/LinearPMap/{Spectrum,Diagonal,FunctionalCalculus}.lean` | resolvent, spectrum, discrete and essential spectrum, unitary conjugation; diagonal operators `∑ λ_n P_n`; the functional calculus of continuous functions vanishing at infinity and the spectral projections of compact, relatively open parts of the spectrum |
| — | Fourier analysis on `L²`, Hermite functions | `ForMathlib/Analysis/Fourier/{PartialFourier,L2Multiplier}.lean`, `ForMathlib/Analysis/SpecialFunctions/{HermiteFunction,HarmonicOscillator}.lean` | the partial Fourier transform `F₂`; multiplication operators, Fourier multipliers and their kernels, translations, modulations, dilations; the Hermite functions (2.16) as an orthonormal basis of `L²(ℝ)`; the harmonic oscillator, in one variable and in one variable of `ℝ²`, self-adjoint on its weak domain |
| — | weak derivatives, `H²` regularity | `ForMathlib/Analysis/Distribution/{TestFunctionApprox,LaplacianRegularity}.lean` | weak-derivative identities pass from smooth to `C¹` test functions (mollification); an `L²` function whose Laplacian is in `L²` lies in the Sobolev space `H²`, so its second derivatives are `L²` functions |
| §2.1.4 | Lemma 2.1.3, Proposition 2.1.2, (2.19)–(2.24), (2.27) | `Preliminaries/LandauLevel.lean`, `LandauProjection.lean`, `LandauLevelSpectral.lean` | proved, with `P_Γ` defined as `V 1_Γ V†`; the kernel formula is proved on `L¹ ∩ L²`; (2.20)–(2.21) and the identification (2.23) `ker (H_{A_L} - B) = range V` are proved, and `P_ℝ = 1_{{B}}(H_{A_L})`, so every `P_Γ` is a sub-projection of `1_{{B}}(H_B)` |
| §2.2.1–2.2.2 | singular values, compact operators | `ForMathlib/Analysis/Normed/Operator/ApproxNumber.lean`, `ForMathlib/Analysis/InnerProductSpace/{ApproxNumber,SchmidtBasis,Spectrum}.lean`, `Schatten/SingularValueSeq.lean` | proved; the singular values (2.39) as printed, `s_{j+1}(T) = a_j(T)`, and the singular value decomposition (2.40)–(2.42) |
| — | `h(A)` for compact self-adjoint `A` | `ForMathlib/Analysis/InnerProductSpace/EigenCalculus.lean` | proved: construction, algebra, agreement with mathlib's continuous functional calculus, `h(A)` trace class iff the eigenvalue sum converges, `tr h(A)` = eigenvalue sum |
| §2.2.3 | Schatten classes, trace, Proposition 2.2.1, (2.42) | `ForMathlib/Analysis/InnerProductSpace/Schatten/` | proved, with two exceptions below |
| (2.44) | `q`-triangle inequality | `Schatten/QuasiTriangle.lean`, `Schatten/OrthogonalSum.lean`, `ForMathlib/MeasureTheory/Function/LpSpace/IndicatorCLMSum.lean` | Proved for positive operators and for (countably many) operators with mutually orthogonal ranges, in particular for `1_{⋃ S_i} X = ∑ 1_{S_i} X`; for arbitrary operators only with the constant `2`. |
| (2.45) | Hölder inequality | `Schatten/Defs.lean`, `TraceClass.lean`, `Holder.lean` | Proved in the cases used in the thesis (`(p, ∞)` and `(2, 2; 1)`); in general only up to a factor `2`. |
| §2.2.4 | Sobolev and lattice norms, Remark 2.2.2 (ii) | `Preliminaries/SobolevNorms.lean`, `SobolevEmbedding.lean` | definitions; Remark 2.2.2 (ii) is proved in the case used in (4.104), `‖u‖_{H^s(I)} ≤ C ‖u‖_{H^{⌊s⌋+1}(I)}`, with a constant which does not depend on the interval `I` |
| Lemmas 2.2.3, 2.2.4 | estimates of Birman and Solomyak | `Literature/BirmanSolomyak.lean`, `FirstMainResult/RestrictedIntegralOperator.lean`, `LatticeBoundApplication.lean`, `FourierMultiplierOperators.lean` | the estimates (2.59), (2.63) of [BS80], [BS77] are stated as hypotheses; derived from them: (4.102), also for the operators `1_I Z` on `L²(ℝ)`, Lemma 2.2.4 as printed (for `f, g ∈ L²`), and (4.141) |
| — | integral operators with `L²` kernels | `Schatten/IntegralOperator.lean`, `Schatten/IntegralOperatorComp.lean` | proved (Hilbert–Schmidt norm = `L²` norm of the kernel, adjoint, composition, restriction by indicator functions) |
| — | further tools for Chapters 4 and 5 | `Schatten/{Exponent,Isometry,Defect}.lean`, `ForMathlib/Analysis/InnerProductSpace/EigenvalueSumComp.lean` | proved: monotonicity in the exponent, decay of singular values ⇒ Schatten bound, lower semicontinuity, invariance under isometries, `tr h(T†T) = tr h(TT†)`, `‖T†T - (T†T)²‖_p = ‖TT† - (TT†)²‖_p` |
| §2.3 | entropy functions, Definition 2.3.1, Remark 2.3.2 (i), Lemma 2.3.3 | `Preliminaries/EntropyFunctions.lean`, `EntanglementEntropy.lean`, `LandauLevelSpectral.lean` | proved; (2.66) with the Fermi projection `1_{]-∞,E_F[}(H_B)` of the self-adjoint Landau Hamiltonian, (2.68), (2.69), for every `C¹` gauge |
| Chapter 3 | `Γ`, `Γ_α`, test functions, Theorems 3.1.1, 3.1.3, 3.2.2 | `MainResults/Sets.lean`, `TestFunctions.lean`, `Statements.lean`, `PrintedStatements.lean` | stated here (through eigenvalue sums, and as printed with the operators `h(A)`; equivalence proved, as well as (3.11)); proved in `FirstMainResult/MainTheorem.lean` and `SecondMainResult/AnomalousEnhancement.lean`, see below |
| Remark 3.1.2 (i) | `h(1_Λ P_{B,κΓ} 1_Λ)` is trace class for every `L` | `FirstMainResult/TraceClass.lean` | proved from the bound of Leschke, Sobolev and Spitzer, for every measurable set of momenta (`LowestLandauLevelAreaLawBound.eigenvalueSummable_boxOperator`); it is part of the statements of Theorems 3.1.1 and 3.1.3 and of (3.7) |
| Remark 3.1.2 (iii) | `h_γ ∈ ℍ`; Theorem 3.1.1 implies the enhanced area law (3.7) | `MainResults/EnhancedAreaLaw.lean` | proved (as an implication between the two statements) |
| A.1 | Lemmas A.1.1, A.1.2 | `Auxiliary/SmoothedIndicator.lean`, `SmoothedIndicatorSums.lean` | proved |
| A.2 | Lemmas A.2.1, A.2.2 | `ForMathlib/Analysis/SpecialFunctions/Trigonometric/Sinc.lean`, `Auxiliary/KernelDifference.lean` | proved |
| A.3 | Lemmas A.3.1, A.3.2, A.3.3 | `Auxiliary/SmoothedIndicator.lean`, `SineKernelIntegral.lean`, `DecayingBands.lean` | proved; Lemma A.3.2 with a corrected constant |
| Appendix B | many-body entanglement entropy | — | not formalized (motivation only) |
| Lemma 4.1.1 | reduction to `L²(ℝ)`, in the corrected form of the erratum, and the kernel formula (4.4) | `FirstMainResult/Reduction.lean`, `CutoffKernel.lean`, `Kernel.lean` | proved |
| Lemmas 4.2.2, 4.2.4 | reduction of `s_J(A_l)`, `a_J(A_l)` to the diagonal blocks | `FirstMainResult/MomentumCut.lean`, `BandIntervals.lean`, `KernelBounds.lean`, `BlockKernelBounds.lean`, `OffDiagonalBound.lean`, `DiagonalBlocks.lean`, `BlockReduction.lean`, `OffDiagonalPrinted.lean` | proved, for every dilate `βΓ`; for `Γ` also with the printed estimates (4.21)–(4.40) |
| Lemma 4.2.3 | trace norm of an integral of rank one operators | `Schatten/RankOneIntegral.lean` | proved |
| Definitions 4.2.5, 4.2.9, Remark 4.2.10 | the operators `S_l`, `K_l` | `FirstMainResult/GaussSineKernel.lean`, `GaussSineOperator.lean`, `FourierMultiplierOperators.lean` | proved as printed (Fourier multipliers, (4.46), (4.73), `K_l` a projection, `0 ≤ S_l ≤ 1`); the proofs use the cut-offs `S_l 1_I`, see below |
| Lemma 4.2.7, (4.52)–(4.70), erratum (E16)–(E19) | traces of `s_J(B_l)`, `a_J(B_l)` | `ForMathlib/MeasureTheory/Constructions/PiFin.lean`, `PiFinProd.lean`, `Schatten/IntegralOperatorTracePower.lean`, `IntegralOperatorTraceCyclic.lean`, `FirstMainResult/BlockChainIntegrand.lean`, `BoundaryWeight.lean`, `BlockChainBounds.lean`, `BlockChainTraces.lean`, `BlockChainSums.lean` | proved as printed, in the corrected form of the erratum and for every `βΓ`; an earlier proof by block comparison is kept in `BlockTraces.lean` (with `GaussSineKernelBounds.lean`), see below |
| Lemmas 4.2.8, 4.2.11 | comparison with the sine kernel, Widom's formula | `FirstMainResult/SineKernel.lean`, `SineKernelScaling.lean`, `SineKernelComparison.lean`, `PolynomialAsymptotics.lean` | proved from the asymptotics of Landau and Widom |
| Theorem 4.2.1 | asymptotics for the polynomials `s_J`, `a_J` | `FirstMainResult/KeyTheorems.lean` (statement), `PolynomialAsymptotics.lean` | proved for every `βΓ` from the asymptotics of Landau and Widom |
| Lemma 4.3.2 | replacing `T_l` by `T_l'` | `FirstMainResult/LeftConvolution.lean`, `KernelDifferenceBounds.lean`, `KernelReplacement.lean`, `KernelReplacementPrinted.lean` | proved from Lemma 2.2.3, with the explicit bound `C l^(1-q/4) (log (1+l))^(q/2)` for `l ≥ 1`, `l β ≥ 1`; for `Γ` also along the printed estimates (4.103)–(4.122) |
| Proof of Theorem 4.3.1, Step (ii) | replacing `T_l'` by `T_l''` | `FirstMainResult/LatticeBoundApplication.lean`, `FourierMultiplierOperators.lean` | proved from the estimate (2.63) behind Lemma 2.2.4; Lemma 2.2.4 and (4.141), (4.142) also as printed |
| Lemma 4.3.3 | the estimate for `T_l''` | `Literature/Sobolev.lean`, `FirstMainResult/SobolevApplication.lean`, `PseudoDifferentialPrinted.lean` | proved from [Sob14, Theorem 4.6]; also as printed, with the pseudo-differential operators `Op_l(φ ⊗ χ)` and the identities (4.126)–(4.134) |
| Theorem 4.3.1 | Schatten bound for `1_Γ T_l 1_{Γᶜ}` | `FirstMainResult/KeyTheorems.lean` (statement), `SchattenBound.lean` | proved: for `βΓ` with `β ≥ 1` (in particular for `Γ`) from the estimates of Birman–Solomyak and Sobolev; for `β < 1` the bound of Leschke–Sobolev–Spitzer is used in addition, see below |
| Section 4.4 | from polynomials to all test functions | `FirstMainResult/Polynomials.lean`, `PolynomialStep.lean`, `Approximation.lean`, `BandOperator.lean`, `Compactness.lean`, `Closing.lean`, `ClosingPrinted.lean` | proved, with the corrections of the erratum; Steps (ii)–(iv) are organized differently in the main proof and are also proved as printed, see below |
| Section 4.5 | scaling (4.171), trace term (4.176)–(4.177), general version | `FirstMainResult/Scaling.lean`, `HalfFilling.lean`, `TraceFormula.lean`, `GeneralVersion.lean` | proved |
| Theorems 3.1.1, 3.1.3, (3.7) | the first main result | `FirstMainResult/MainTheorem.lean` | proved from the five results from the literature; the statements include that the operators are trace class for every `L` (Remark 3.1.2 (i)) |
| Erratum, Lemma 1 | `‖T_l - T_l²‖_p ^ p ≤ C l` | `FirstMainResult/ProjectionDefect.lean`, `TraceDefect.lean` | proved from the bound of Leschke, Sobolev and Spitzer; for `p = 1` proved without it |
| (5.2) | reduction for the second main result | `SecondMainResult/Reduction.lean` | proved in a corrected form, see below |
| (5.4), (5.5) | decomposition into bands and gaps | `SecondMainResult/BandGapIntegral.lean`, `BandGapDecomposition.lean` | proved |
| Lemma 5.1.1 | lower bound | `SecondMainResult/LowerBound.lean` | proved |
| Lemma 5.2.2 | integrals of the squared sine kernel | `SecondMainResult/SineIntegralBounds.lean` | proved |
| Lemma 5.2.1 | upper bound | `SecondMainResult/IndexSets.lean`, `UpperBoundFar.lean`, `UpperBoundDiag.lean`, `UpperBoundNear.lean`, `AnomalousEnhancement.lean` | proved |
| Theorem 3.2.2 | the second main result | `SecondMainResult/AnomalousEnhancement.lean` | proved, without hypotheses |

Results from the literature that are stated as propositions:

| Source | Used in | Lean |
|---|---|---|
| Birman–Solomyak 1980, Corollary 3.5 | Lemma 2.2.3 | `EnhancedAreaLaws.BirmanSolomyakSingularValueBound` |
| Birman–Solomyak 1977, Theorem 11.1 | Lemma 2.2.4 | `EnhancedAreaLaws.BirmanSolomyakLatticeBound` |
| Landau–Widom 1980 | (4.76) | `EnhancedAreaLaws.LandauWidomAsymptotics` |
| Leschke–Sobolev–Spitzer 2021, Theorem 13 | erratum, Lemma 1 | `EnhancedAreaLaws.LowestLandauLevelAreaLawBound` |
| Sobolev 2014, Theorem 4.6 | Lemma 4.3.3 | `EnhancedAreaLaws.SobolevSchattenBound` (dimension one, symbols `a(x, ξ) = φ(x) χ(ξ)`) |

The statements used in the thesis have been compared with the sources (copies in `sources/`,
which are not part of the repository): each of them is a special case of the cited result, and
each of the five propositions follows from its source. The details are in
[`docs/notes/literature_check.pdf`](docs/notes/literature_check.pdf).

## Where the formal proofs take another route than the printed ones

The statements of the numbered theorems and lemmas are those of the thesis (with the corrections
of the erratum), and the proofs follow its chain of lemmas. Where the formal proof of a statement
is not the printed one, the printed computation itself is *not* what has been checked. The note
[`docs/notes/proof_routes.pdf`](docs/notes/proof_routes.pdf) lists all such places, gives the reason for
each deviation and writes out the formal proofs in ordinary mathematical language. Only one
place remains where the printed text could not be followed for lack of theory in mathlib: (2.44),
(2.45) in full generality. Elsewhere the printed argument is formalized as well, or the formal
argument is the simpler one. In short:

* **Definitions.** `P_{B,Γ}` is defined as `V 1_Γ V†` with the isometry `V = U†` onto the lowest
  Landau level, and shown to be a sub-projection of the spectral projection `1_{{B}}(H_B)`, with
  equality for `Γ = ℝ`; the proofs work with approximation numbers and with `tr h(A)` as the sum
  of `h` over the eigenvalues of `A` with multiplicity. The singular values (2.39) and the
  operators `h(A)` as printed are also defined, and shown to give the same numbers.
* **Lemma 2.1.3, Proposition 2.1.2.** `V` is defined first and shown to be an isometry with
  Plancherel's theorem in one variable; the printed computation (2.31)–(2.35) is not used. This
  route is simpler; the printed one could now be formalized with the partial Fourier transform.
* **Domain (2.3).** `H_A` is defined through weak magnetic derivatives, without the clause of (2.3)
  that all weak derivatives up to second order exist. The space (2.3) as printed is formalized as
  well and, for every `C¹` potential, shown to be the same space by interior elliptic regularity
  (`Preliminaries/MagneticSobolevRegularity.lean`). With this domain, Proposition 2.1.1 is proved
  including the domains that the printed proof omits.
* **(2.44), (2.45).** Proved in the cases that are used; the `q`-triangle inequality for two
  arbitrary operators only with the constant `2`.
* **Lemma 2.3.3, Lemma A.3.2.** Other, simpler elementary arguments (the inequality quoted from
  [Top01] is proved; no cosine integral).
* **Lemma 1 of the erratum for `p = 1`.** `tr (T_l - T_l²) ≤ C l` is proved by computing
  `tr T_l - ‖T_l‖₂²` (`FirstMainResult/TraceDefect.lean`), without the bound of Leschke, Sobolev
  and Spitzer. Hence Theorem 4.2.1 depends only on the asymptotics of Landau and Widom, and
  Chapter 5 on no result from the literature.
* **Lemma 4.2.2, estimates (4.26)–(4.40).** The proof used for the main results takes one sum
  over blocks instead of a double sum over pairs and replaces the integrals (4.29), (4.35), (4.39)
  by distance bounds (it covers all dilates `βΓ`). The printed estimates (4.21)–(4.40) are also
  formalized as printed, for `Γ` (`FirstMainResult/OffDiagonalPrinted.lean`).
* **The operators `S_l` and `K_l`** are used in the proofs through their cut-offs `S_l 1_I`,
  `K_l 1_I` to bounded intervals. They are also defined as printed, as Fourier multipliers, with
  (4.46), (4.73) and Remark 4.2.10 proved, and shown to give these cut-offs
  (`FirstMainResult/FourierMultiplierOperators.lean`).
* **Lemma 4.2.7.** Proved as printed: the trace formulas behind (4.52) and (4.64) are proved in
  general for products of integral operators, the computations (4.53)–(4.70) and the steps
  (E16)–(E19) of the erratum follow the text; the expansion in (E17)/(E18) is replaced by an
  induction with the same constant `2^J - 1`. An earlier proof by comparing every block
  `1_{I_n} T_l 1_{I_n}` with the corresponding block of `S_l` in trace norm is kept in
  `FirstMainResult/BlockTraces.lean`; the main results do not use it.
* **Estimates (4.45), (4.92).** Proved by Hilbert–Schmidt bounds for the kernels, for all
  `l ≥ 2`, instead of from the trace asymptotics.
* **Lemma 2.2.4 and Step (ii) of the proof of Theorem 4.3.1.** The main proof uses
  `X X† = (2π)⁻¹ E E†` for `X = T_l' - T_l''` and the operator `E` of (2.62), by Parseval's
  identity. Lemma 2.2.4 (with the operator `f F g F*`, where the inner `F` acts on an `L¹`
  function) and the identity (4.141) are also proved as printed, with the factor `(2π)^(-1/2)` in
  `f F g F* = E_{f,g} F*` noted in the erratum, and give (4.145) along the printed route, up to
  the constant `2` of the `q`-triangle inequality (`FirstMainResult/FourierMultiplierOperators.lean`).
* **Lemma 4.3.2, estimates (4.104)–(4.121).** The proof used for the main results (for all
  dilates `βΓ`) works in the unscaled variables, with Gaussian weights per block and pointwise
  bounds instead of (4.117)–(4.119) and (A.29). The printed estimates (4.103)–(4.122), with (A.4),
  (A.5), (A.6) and the convolution identity (A.29), are also formalized as printed, for `Γ`
  (`FirstMainResult/KernelReplacementPrinted.lean`).
* **[Sob14, Theorem 4.6]** is stated only in the generality that is used: dimension one, symbols
  `a(x, ξ) = φ(x) χ(ξ)`, half-lines as basic domains. It is stated both for the kernel operators
  of the main proof and, as in the thesis, for the operators `Op_α(φ ⊗ χ) P_{Ω,α}`; the two forms
  are proved equivalent. With the operator form, Lemma 4.3.3 is also proved as printed, through
  the operator identities (4.126)–(4.134) (`FirstMainResult/PseudoDifferentialPrinted.lean`).
* **Theorems 4.2.1 and 4.3.1 for the dilates `βΓ`.** All of Sections 4.2 and 4.3 is formalized for
  `βΓ` directly. For `β < 1/2` and `2 ≤ l < 1/β` the bound of Theorem 4.3.1 is derived from
  `‖T_l‖_q ^ q ≤ C l²`, a consequence of Lemma 1 of the erratum. This is a choice of the
  formalization and not a gap in the thesis: with the remark that (2.59) holds for intervals
  shorter than `1` with the factor `1`, the printed proof applies.
* **Section 4.4.** In the proof used for the main results, Steps (ii) and (iii) are merged into one
  weighted polynomial approximation on eigenvalue sums. The printed Steps (ii)–(iv), with the
  operators `h(A)` and their traces, are formalized as well (`FirstMainResult/ClosingPrinted.lean`;
  the functions of Step (iv), whose existence the thesis asserts, are constructed); they give
  Theorem 3.1.3 in its printed form from Theorems 4.2.1, 4.3.1 and the area-law bound.
* **Chapter 5.** Lemmas 5.1.1 and 5.2.1 are proved for `0 ≤ α ≤ 1`, so that `α = 0` does not go
  through Theorem 3.1.3. For `1/2 ≤ α ≤ 1` the diagonal part is bounded by `C l²` directly; the
  sharper bounds (5.44), (5.49) and the exponentially small bounds (5.52), (5.53) are not
  formalized, and sums are estimated by telescoping instead of the integral comparison (5.61).
  The numerical constants differ from the printed ones throughout.

## Corrections to the printed text

The errors, gaps and misprints found while formalizing are collected in the extended erratum
[`docs/erratum/erratum_v3.pdf`](docs/erratum/erratum_v3.pdf); its Sections 1.3.6, 2 and 3 are new, and every
item was checked against the printed pages. None of them affects the main results. The
substantive ones:

* **Equation (5.2)** uses `T_l² = T_l`, the error corrected by the erratum for Chapter 4. The
  correct identity has the additional term `‖1_Γ (T_l - T_l²) 1_Γ‖₁ ∈ [0, C l]`
  (`SecondMainResult/Reduction.lean`). Likewise the error terms in (4.182), (4.183) are `O(l)`.
* **Lemma A.3.2** holds with the constant `1 / (4π²)` instead of `1 / 4`; the printed inequality
  fails for every `λ ≥ 8` (`Auxiliary/SineKernelIntegral.lean`). (5.15) changes accordingly.
* **Equation (3.6)** fails for `γ > 1`; it holds with the exponent `min {γ, 1}`
  (`Preliminaries/EntropyFunctions.lean`).
* **Equations (2.5), (2.7)**: sign of the symmetric gauge. **Equations (2.24)–(2.38)**: the
  complex conjugations are not consistent with (2.22), (2.23).
* **Remark 2.2.2 (ii) and (4.104)**: the constant has to be, and is, independent of the interval
  (`Preliminaries/SobolevEmbedding.lean`).
* **Lemma 4.3.2** is stated as `o(l)`, but (4.137) needs the bound for all `l ≥ 2` which its proof
  gives; **(4.92)** is claimed for all `l ≥ 2` from an asymptotic formula.
* **Equations (4.170), (4.171)**: normalization of the dilation, and `V`, `V*` are interchanged.
* **Remark 3.1.2 (i)**: the estimates of Chapter 4 give the trace class property for `√B L ≥ 2`;
  for every `L` it needs one more argument (`FirstMainResult/TraceClass.lean`).
* **Chapter 5**: a factor `2` in (5.17); the boundary case of (5.22); (5.40) is the decomposition
  for `α = 1` only; the case `m + 1 < n ≤ m + m^α + 1` announced before (5.55) is not treated in
  the printed proof; (5.69) fails for `n = m + 2`, while (5.70), which is used, is correct.

Section 3 of the erratum lists 63 misprints.

## Contributing parts to mathlib

The files under `EnhancedAreaLaws/ForMathlib/` are written in mathlib style. Most of them still
import all of `Mathlib`; the imports have to be minimized when a file is moved into a mathlib
branch. Mathlib does not have Schatten classes yet.

The general results stay in this repository until they are merged into mathlib; the thesis does
not depend on a fork of mathlib. A contribution is prepared as a small pull request from a branch
of a fork, one topic at a time, and once it is merged, the file here is replaced by the mathlib
version. At the time of writing (November 2026) there are open pull
requests by other contributors on approximation numbers, Hilbert–Schmidt operators and Schatten
classes, with which any contribution should be coordinated.

Large parts of the Lean code in this repository were written with AI assistance. Mathlib's policy
requires that this is disclosed in the description of a pull request (which then gets the label
`LLM-generated`) and that the author of the pull request understands and can vouch for all of
its code.
