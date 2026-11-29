/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.GeneralVersion
public import EnhancedAreaLaws.FirstMainResult.PolynomialAsymptotics
public import EnhancedAreaLaws.FirstMainResult.SchattenBound
public import EnhancedAreaLaws.MainResults.PrintedStatements

/-!
# The first main result (thesis, Theorem 3.1.1 and Theorem 3.1.3)

This file states the first main result of the thesis with the results from the literature as
its only hypotheses:

* `EnhancedAreaLaws.LandauWidomAsymptotics`: the asymptotics of Landau and Widom for the sine
  kernel operator on an interval, used in Section 4.2;
* `EnhancedAreaLaws.BirmanSolomyakSingularValueBound` and
  `EnhancedAreaLaws.BirmanSolomyakLatticeBound`: the estimates of Birman and Solomyak behind
  Lemma 2.2.3 and Lemma 2.2.4, used in Section 4.3;
* `EnhancedAreaLaws.SobolevSchattenBound`: [Sob14, Theorem 4.6], used in Section 4.3;
* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound`: the area-law bound of Leschke, Sobolev and
  Spitzer, used in the erratum.

Theorem 4.2.1 is proved in `FirstMainResult/PolynomialAsymptotics.lean`, Theorem 4.3.1 in
`FirstMainResult/SchattenBound.lean`, and the closing argument of Section 4.4 and Section 4.5
(with the corrections of the erratum) in `FirstMainResult/Closing.lean` and
`FirstMainResult/GeneralVersion.lean`.

## Main statements

* `EnhancedAreaLaws.szegoAsymptoticsDimensionless`: Theorem 3.1.3.
* `EnhancedAreaLaws.szegoAsymptotics`: Theorem 3.1.1.
* `EnhancedAreaLaws.enhancedAreaLaw`: the enhanced area law (3.7) for the entanglement entropies.
* `EnhancedAreaLaws.szegoAsymptoticsDimensionlessTrace`, `EnhancedAreaLaws.szegoAsymptoticsTrace`
  and `EnhancedAreaLaws.enhancedAreaLawTrace`: the same results as printed in the thesis, with
  `tr h(A)` the trace of the operator `h(A)` of the functional calculus.

The statements include the trace class property of the operators for every `L`
(Remark 3.1.2 (i) of the thesis), which is proved in `FirstMainResult/TraceClass.lean`.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal Real

namespace EnhancedAreaLaws

/-- **Theorem 3.1.3** of the thesis, given the results from the literature: for
`Γ = ⋃ n, [2n, 2n + 1]`, `B = 1` and every test function `h` with `h 1 = 0`, the operator
`h(1_{[-l,l]²} P_Γ 1_{[-l,l]²})` is trace class for every `l`, and
`tr h(1_{[-l,l]²} P_Γ 1_{[-l,l]²}) = I(h) l log l + o(l log l)` as `l → ∞`. -/
theorem szegoAsymptoticsDimensionless (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) :
    SzegoAsymptoticsDimensionless :=
  szegoAsymptoticsDimensionless_of_polynomialAsymptotics (hLW.polynomialAsymptotics one_pos)
    (schattenBound_of_one_le hBS hBSL hSob le_rfl) hLSS

/-- **Theorem 3.1.1** of the thesis, given the results from the literature: for
`Γ = ⋃ n, [2n, 2n + 1]`, `B > 0`, `κ > 0` and every test function `h`, the operator
`h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²})` is trace class for every `L`, and
`tr h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²}) = π⁻¹ h(1) B L² + I(h) (B / κ) L log (√B L) +
o(√B L log (√B L))` as `L → ∞`. -/
theorem szegoAsymptotics (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) : SzegoAsymptotics :=
  szegoAsymptotics_of_polynomialAsymptotics
    (fun _ hβ ↦ ⟨hLW.polynomialAsymptotics hβ, schattenBound hBS hBSL hSob hLSS hβ⟩) hLSS

/-- **The enhanced area law (3.7)** for the entanglement entropies, given the results from the
literature. -/
theorem enhancedAreaLaw (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) : EnhancedAreaLaw :=
  (szegoAsymptotics hLW hBS hBSL hSob hLSS).enhancedAreaLaw

/-- **Theorem 3.1.3** as printed, given the results from the literature: for
`Γ = ⋃ n, [2n, 2n + 1]`, `B = 1` and every test function `h` with `h 1 = 0`, the operator
`h(1_{[-l,l]²} P_Γ 1_{[-l,l]²})` of the functional calculus is trace class for every `l`, and its
trace satisfies `tr h(1_{[-l,l]²} P_Γ 1_{[-l,l]²}) = I(h) l log l + o(l log l)` as `l → ∞`. -/
theorem szegoAsymptoticsDimensionlessTrace (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) :
    SzegoAsymptoticsDimensionlessTrace :=
  szegoAsymptoticsDimensionlessTrace_iff.mpr
    (szegoAsymptoticsDimensionless hLW hBS hBSL hSob hLSS)

/-- **Theorem 3.1.1** as printed, given the results from the literature: for
`Γ = ⋃ n, [2n, 2n + 1]`, `B > 0`, `κ > 0` and every test function `h`, the operator
`h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²})` of the functional calculus is trace class for every `L`, and
its trace satisfies `tr h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²}) = π⁻¹ h(1) B L² +
I(h) (B / κ) L log (√B L) + o(√B L log (√B L))` as `L → ∞`. -/
theorem szegoAsymptoticsTrace (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) :
    SzegoAsymptoticsTrace :=
  szegoAsymptoticsTrace_iff.mpr (szegoAsymptotics hLW hBS hBSL hSob hLSS)

/-- **The enhanced area law (3.7)** as printed, given the results from the literature: the
entanglement entropy `S_γ(P_{B,κΓ}, [-L, L]²) = tr h_γ(1_Λ P_{B,κΓ} 1_Λ)` satisfies
`S_γ(P_{B,κΓ}, [-L, L]²) = I(h_γ) (B / κ) L log (√B L) + o(√B L log (√B L))` as `L → ∞`. -/
theorem enhancedAreaLawTrace (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) :
    EnhancedAreaLawTrace :=
  enhancedAreaLawTrace_iff.mpr (enhancedAreaLaw hLW hBS hBSL hSob hLSS)

end EnhancedAreaLaws
