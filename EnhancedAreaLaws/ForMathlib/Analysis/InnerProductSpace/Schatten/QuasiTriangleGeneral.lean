/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Dilation
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.SelfAdjointQuasiTriangle

/-!
# The `p`-triangle inequality for Schatten quasi-norms

For `0 < p ≤ 1` the Schatten `p`-quasi-norm satisfies the `p`-triangle inequality
`‖S + T‖_p ^ p ≤ ‖S‖_p ^ p + ‖T‖_p ^ p` for all operators `S` and `T` between complex Hilbert
spaces (Rotfel'd, McCarthy). The case of self-adjoint operators is
`IsSelfAdjoint.eSchattenNorm_rpow_add_le`; arbitrary operators are reduced to it with the
self-adjoint dilation `ContinuousLinearMap.selfAdjointDilation`, whose `p`-th power of the Schatten
norm is twice that of the operator.

## Main statements

* `ContinuousLinearMap.eSchattenNorm_rpow_add_le`: the `p`-triangle inequality.
-/

public section

open scoped NNReal ENNReal

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The `p`-triangle inequality** for Schatten quasi-norms, `0 < p ≤ 1` (Rotfel'd, McCarthy):
`‖S + T‖_p ^ p ≤ ‖S‖_p ^ p + ‖T‖_p ^ p` for operators between complex Hilbert spaces. -/
theorem eSchattenNorm_rpow_add_le (S T : E →L[ℂ] F) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (S + T).eSchattenNorm p ^ p.toReal ≤
      S.eSchattenNorm p ^ p.toReal + T.eSchattenNorm p ^ p.toReal := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have h := (isSelfAdjoint_selfAdjointDilation S).eSchattenNorm_rpow_add_le
    (isSelfAdjoint_selfAdjointDilation T) hp₀ hp
  rw [← selfAdjointDilation_add, eSchattenNorm_rpow_selfAdjointDilation _ hp₀ hp',
    eSchattenNorm_rpow_selfAdjointDilation _ hp₀ hp',
    eSchattenNorm_rpow_selfAdjointDilation _ hp₀ hp', ← mul_add] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

end ContinuousLinearMap
