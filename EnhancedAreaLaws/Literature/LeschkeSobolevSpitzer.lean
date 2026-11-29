/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Exponent
public import EnhancedAreaLaws.MainResults.Statements

/-!
# An area-law bound of Leschke, Sobolev and Spitzer (erratum, Lemma 1)

The erratum to the thesis uses the following bound of Leschke, Sobolev and Spitzer for the
projection `P₀` onto the lowest Landau level (for the magnetic field strength `B = 1`): for every
`p ∈ (0, 1/2]` there is a constant `C` such that
`‖1_{ℝ² \ [-l,l]²} P₀ 1_{[-l,l]²}‖_{2p} ^ (2p) ≤ C l` for all `l ≥ 1`.

This file contains this bound as a proposition. It is *not* proved here, and it is not assumed as
an axiom: a result which depends on it takes it as a hypothesis.

The operator `1_{ℝ² \ [-l,l]²} P₀ 1_{[-l,l]²}` is
`boxBoundaryOperator one_pos MeasurableSet.univ l`.

## Main definitions

* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound`: the statement of the bound.

## Main statements

* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound.exists_forall_le`: given the bound for
  `p ∈ (0, 1/2]`, it holds for all `p > 0`. This is the step (E10) of the erratum.

## References

* H. Leschke, A. V. Sobolev and W. Spitzer, *Asymptotic growth of the local ground-state entropy
  of the ideal Fermi gas in a constant magnetic field*, Commun. Math. Phys. 381 (2021),
  Theorem 13.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace EnhancedAreaLaws

/-- **Area-law bound for the lowest Landau level** (statement), due to Leschke, Sobolev and
Spitzer, in the form used in the erratum: for every `p ∈ (0, 1/2]` there is a constant `C` such
that `‖1_{ℝ² \ [-l,l]²} P₀ 1_{[-l,l]²}‖_{2p} ^ (2p) ≤ C l` for all `l ≥ 1`. -/
def LowestLandauLevelAreaLawBound : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → ∃ C : ℝ≥0, ∀ l : ℝ, 1 ≤ l →
    (boxBoundaryOperator one_pos MeasurableSet.univ l).eSchattenNorm
      (ENNReal.ofReal (2 * p)) ^ (2 * p) ≤ C * ENNReal.ofReal l

/-- Given the area-law bound for `p ∈ (0, 1/2]`, it holds for all `p > 0`, because the operator is
a contraction. This is the step (E10) of the erratum. -/
theorem LowestLandauLevelAreaLawBound.exists_forall_le (h : LowestLandauLevelAreaLawBound)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ l : ℝ, 1 ≤ l →
      (boxBoundaryOperator one_pos MeasurableSet.univ l).eSchattenNorm
        (ENNReal.ofReal (2 * p)) ^ (2 * p) ≤ C * ENNReal.ofReal l := by
  obtain hp' | hp' := le_or_gt p (1 / 2)
  · exact h p hp hp'
  obtain ⟨C, hC⟩ := h (1 / 2) (by norm_num) le_rfl
  refine ⟨C, fun l hl ↦ ?_⟩
  have h1 := hC l hl
  rw [mul_one_div_cancel two_ne_zero, ENNReal.ofReal_one, ENNReal.rpow_one] at h1
  have h2 := ContinuousLinearMap.eSchattenNorm_rpow_le_eSchattenNorm_rpow
    (norm_boxBoundaryOperator_le one_pos MeasurableSet.univ l) (p := 1)
    (q := ENNReal.ofReal (2 * p)) one_ne_zero (ENNReal.one_le_ofReal.mpr (by linarith))
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one, ENNReal.rpow_one] at h2
  exact h2.trans h1

end EnhancedAreaLaws
