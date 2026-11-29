/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandOperator
public import EnhancedAreaLaws.FirstMainResult.CutoffKernel

/-!
# Compactness and trace class properties of the operators `T_L`, `A_L` and `1_Λ P_Γ 1_Λ`

The operator `W_L = 1_{[-L,L]²} V` is a Hilbert-Schmidt operator, because it is an integral
operator with a square-integrable kernel. Consequently the operators `T_L = W_L† W_L`,
`A_L = 1_Γ T_L 1_Γ` and `1_Λ P_Γ 1_Λ` are compact and trace class.

## Main statements

* `EnhancedAreaLaws.isCompactOperator_bandOperator`,
  `EnhancedAreaLaws.isCompactOperator_boxOperator`,
  `EnhancedAreaLaws.isCompactOperator_momentumBoxOperator`: compactness.
* `EnhancedAreaLaws.eSchattenNorm_one_bandOperator_le`: the trace norm of `A_L` is at most
  `B / (2π) * |Λ|`.
* `EnhancedAreaLaws.eigenvalueSum_bandOperator_rpow'`: `∑ (μ (1 - μ)) ^ r = ‖A_L - A_L²‖_r ^ r`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct Real

namespace EnhancedAreaLaws

variable {B : ℝ} {Γ : Set ℝ}

theorem isCompactOperator_boxIntertwiner (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    IsCompactOperator (boxIntertwiner hB hΓ L) :=
  (isCompactOperator_boxCutoff hB L).comp_clm (Lp.indicatorCLM ℂ 2 volume hΓ)

/-- The operator `A_L = 1_Γ T_L 1_Γ` is compact. -/
theorem isCompactOperator_bandOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    IsCompactOperator (bandOperator hB hΓ L) := by
  rw [← adjoint_boxIntertwiner_comp]
  exact (isCompactOperator_boxIntertwiner hB hΓ L).clm_comp _

/-- The operator `1_Λ P_Γ 1_Λ` is compact. -/
theorem isCompactOperator_boxOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    IsCompactOperator (boxOperator hB hΓ L) := by
  rw [← boxIntertwiner_comp_adjoint]
  exact (isCompactOperator_boxIntertwiner hB hΓ L).comp_clm _

/-- The operator `T_L` is compact. -/
theorem isCompactOperator_momentumBoxOperator (hB : 0 < B) (L : ℝ) :
    IsCompactOperator (momentumBoxOperator hB L) := by
  rw [← adjoint_boxCutoff_comp]
  exact (isCompactOperator_boxCutoff hB L).clm_comp _

/-- The Hilbert-Schmidt norm of `W = 1_Λ V 1_Γ` is at most the one of `1_Λ V`. -/
theorem eSchattenNorm_two_boxIntertwiner_le (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxIntertwiner hB hΓ L).eSchattenNorm 2 ≤ (boxCutoff hB L).eSchattenNorm 2 := by
  have hΓ1 : ‖(Lp.indicatorCLM ℂ 2 volume hΓ :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hΓ)
  have h : boxIntertwiner hB hΓ L = boxCutoff hB L ∘L Lp.indicatorCLM ℂ 2 volume hΓ := rfl
  rw [h]
  exact (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ _).trans (mul_le_of_le_one_right' hΓ1)

/-- The trace norm of `A_L = 1_Γ T_L 1_Γ` is the square of the Hilbert-Schmidt norm of
`W = 1_Λ V 1_Γ`. -/
theorem eSchattenNorm_one_bandOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (bandOperator hB hΓ L).eSchattenNorm 1 = (boxIntertwiner hB hΓ L).eSchattenNorm 2 ^ 2 := by
  rw [← adjoint_boxIntertwiner_comp, ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

/-- The trace norm of `1_Λ P_Γ 1_Λ` is the square of the Hilbert-Schmidt norm of
`W = 1_Λ V 1_Γ`. -/
theorem eSchattenNorm_one_boxOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxOperator hB hΓ L).eSchattenNorm 1 = (boxIntertwiner hB hΓ L).eSchattenNorm 2 ^ 2 := by
  rw [← boxIntertwiner_comp_adjoint, ContinuousLinearMap.eSchattenNorm_self_comp_adjoint,
    mul_one]

/-- The operator `A_L = 1_Γ T_L 1_Γ` is trace class, with trace norm at most `B / (2π) * |Λ|`. -/
theorem eSchattenNorm_one_bandOperator_le (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (bandOperator hB hΓ L).eSchattenNorm 1 ≤ ENNReal.ofReal (B / (2 * π)) * volume (box L) := by
  rw [eSchattenNorm_one_bandOperator, ← eSchattenNorm_two_boxCutoff_sq hB L]
  gcongr
  exact eSchattenNorm_two_boxIntertwiner_le hB hΓ L

theorem eSchattenNorm_one_bandOperator_ne_top (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (bandOperator hB hΓ L).eSchattenNorm 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (eSchattenNorm_one_bandOperator_le hB hΓ L)
  rw [volume_box]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem eSchattenNorm_one_boxOperator_ne_top (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxOperator hB hΓ L).eSchattenNorm 1 ≠ ∞ := by
  rw [eSchattenNorm_one_boxOperator, ← eSchattenNorm_one_bandOperator]
  exact eSchattenNorm_one_bandOperator_ne_top hB hΓ L

/-- The sum of `(μ (1 - μ)) ^ r` over the eigenvalues `μ` of `A_L = 1_Γ T_L 1_Γ` is the `r`-th
power of the Schatten `r`-norm of `A_L - A_L²`. -/
theorem eigenvalueSum_bandOperator_rpow' (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) {r : ℝ}
    (hr : 0 < r) :
    (bandOperator hB hΓ L).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) =
      (bandOperator hB hΓ L -
        bandOperator hB hΓ L ∘L bandOperator hB hΓ L).eSchattenNorm (ENNReal.ofReal r) ^ r :=
  eigenvalueSum_bandOperator_rpow hB hΓ L (isCompactOperator_bandOperator hB hΓ L) hr

end EnhancedAreaLaws
