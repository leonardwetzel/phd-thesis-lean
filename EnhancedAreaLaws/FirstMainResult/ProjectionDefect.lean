/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Reduction
public import EnhancedAreaLaws.Literature.LeschkeSobolevSpitzer

/-!
# The operator `T_l - T_l²` (erratum, Lemma 1)

The operator `T_l = V† 1_{[-l,l]²} V` of equation (4.3) of the thesis is not a projection. The
erratum to the thesis replaces the identity `T_l = T_l²` by the bound
`‖T_l - T_l²‖_p ^ p ≤ C l` for all `p > 0` and `l ≥ 1` (Lemma 1 of the erratum). This file proves
this bound from the area-law bound of Leschke, Sobolev and Spitzer, which enters as a hypothesis.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_momentumBoxOperator_sub`: the identity (E9),
  `‖T_l - T_l²‖_p = ‖1_{ℝ² \ [-l,l]²} P₀ 1_{[-l,l]²}‖_{2p} ^ 2`.
* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound.exists_forall_eSchattenNorm_sub_le`: Lemma 1 of
  the erratum.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

/-- The identity (E9) of the erratum:
`‖T_L - T_L²‖_p = ‖1_{ℝ² \ [-L,L]²} P₀ 1_{[-L,L]²}‖_{2p} ^ 2`, where `P₀` is the projection onto the
lowest Landau level. -/
theorem eSchattenNorm_momentumBoxOperator_sub {B : ℝ} (hB : 0 < B) (L : ℝ) (p : ℝ≥0∞) :
    (momentumBoxOperator hB L -
        momentumBoxOperator hB L ∘L momentumBoxOperator hB L).eSchattenNorm p =
      (boxBoundaryOperator hB MeasurableSet.univ L).eSchattenNorm (2 * p) ^ 2 := by
  rw [← adjoint_boxCutoff_comp,
    ContinuousLinearMap.eSchattenNorm_adjoint_comp_self_sub _ (norm_boxCutoff_le hB L),
    boxCutoff_comp_adjoint, boxOperator_sub_comp_self,
    ContinuousLinearMap.eSchattenNorm_adjoint_comp_self]

/-- **Lemma 1 of the erratum**, given the area-law bound of Leschke, Sobolev and Spitzer: for
every `p > 0` there is a constant `C` such that `‖T_l - T_l²‖_p ^ p ≤ C l` for all `l ≥ 1`. -/
theorem LowestLandauLevelAreaLawBound.exists_forall_eSchattenNorm_sub_le
    (h : LowestLandauLevelAreaLawBound) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ l : ℝ, 1 ≤ l →
      (momentumBoxOperator one_pos l -
        momentumBoxOperator one_pos l ∘L momentumBoxOperator one_pos l).eSchattenNorm
          (ENNReal.ofReal p) ^ p ≤ C * ENNReal.ofReal l := by
  obtain ⟨C, hC⟩ := h.exists_forall_le hp
  refine ⟨C, fun l hl ↦ ?_⟩
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal (2 * p) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [eSchattenNorm_momentumBoxOperator_sub, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  exact_mod_cast hC l hl

end EnhancedAreaLaws
