/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Reduction
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.OrthogonalSum
public import EnhancedAreaLaws.MainResults.EnhancedAreaLaw

/-!
# The operator `A_L = 1_Γ T_L 1_Γ`: eigenvalues and Schatten norms of `A_L - A_L²`

This file collects properties of the operator `A_L = 1_Γ T_L 1_Γ` on `L²(ℝ)` which are used in the
approximation argument of Section 4.4 of the thesis: its eigenvalues lie in `[0, 1]`, the sum of
`(μ (1 - μ)) ^ r` over its eigenvalues `μ` is the `r`-th power of the Schatten `r`-norm of
`A_L - A_L²`, and this norm is controlled by the Schatten norms of `1_{Γᶜ} T_L 1_Γ` and of
`T_L - T_L²`, see equation (E20) of the erratum.

## Main statements

* `EnhancedAreaLaws.eigenvalue_bandOperator_mem_Icc`: the eigenvalues of `A_L` lie in `[0, 1]`.
* `EnhancedAreaLaws.eigenvalueSum_bandOperator_rpow`: for compact `A_L`,
  `∑ (μ (1 - μ)) ^ r = ‖A_L - A_L²‖_r ^ r`.
* `EnhancedAreaLaws.eSchattenNorm_bandOperator_sub_rpow_le`: equation (E20),
  `‖A_L - A_L²‖_r ^ r ≤ ‖1_{Γᶜ} T_L 1_Γ‖_{2r} ^ (2r) + ‖T_L - T_L²‖_r ^ r` for `0 < r ≤ 1`.
-/

public section

open MeasureTheory Set Module End
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

variable {B : ℝ} {Γ : Set ℝ}

/-- The operator `A_L = 1_Γ T_L 1_Γ` is a contraction. -/
theorem norm_bandOperator_le (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    ‖bandOperator hB hΓ L‖ ≤ 1 := by
  have h1 := norm_boxIntertwiner_le hB hΓ L
  have h2 : ‖(boxIntertwiner hB hΓ L)†‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact h1
  rw [← adjoint_boxIntertwiner_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- The eigenvalues of `A_L = 1_Γ T_L 1_Γ` lie in `[0, 1]`. -/
theorem eigenvalue_bandOperator_mem_Icc (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) {μ : ℝ}
    (hμ : HasEigenvalue
      (bandOperator hB hΓ L : End ℂ (Lp ℂ 2 (volume : Measure ℝ))) (μ : ℂ)) :
    μ ∈ Icc (0 : ℝ) 1 :=
  (isPositive_bandOperator hB hΓ L).eigenvalue_mem_Icc_of_norm_le (norm_bandOperator_le hB hΓ L) hμ

/-- If `A_L = 1_Γ T_L 1_Γ` is compact, then the sum of `(μ (1 - μ)) ^ r` over its eigenvalues `μ`
is the `r`-th power of the Schatten `r`-norm of `A_L - A_L²`. -/
theorem eigenvalueSum_bandOperator_rpow (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ)
    (hc : IsCompactOperator (bandOperator hB hΓ L)) {r : ℝ} (hr : 0 < r) :
    (bandOperator hB hΓ L).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) =
      (bandOperator hB hΓ L -
        bandOperator hB hΓ L ∘L bandOperator hB hΓ L).eSchattenNorm (ENNReal.ofReal r) ^ r := by
  have hp₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have h := ContinuousLinearMap.eSchattenNorm_rpow_eq_eigenvalueSum_of_apply_eq
    (isPositive_bandOperator hB hΓ L).isSelfAdjoint hc
    (B := bandOperator hB hΓ L - bandOperator hB hΓ L ∘L bandOperator hB hΓ L)
    (g := fun μ : ℝ ↦ ((μ * (1 - μ) : ℝ) : ℂ)) (by simp)
    (fun x μ hx ↦ by
      have hg : ((μ * (1 - μ) : ℝ) : ℂ) = (μ : ℂ) - (μ : ℂ) * (μ : ℂ) := by
        push_cast
        ring
      rw [sub_apply, ContinuousLinearMap.comp_apply, hx, map_smul, hx, smul_smul, ← sub_smul, hg]
      rfl) hp₀ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  rw [h]
  refine ContinuousLinearMap.eigenvalueSum_congr fun μ hμ ↦ ?_
  have hmem := eigenvalue_bandOperator_mem_Icc hB hΓ L hμ
  have h0 : 0 ≤ μ * (1 - μ) := mul_nonneg hmem.1 (sub_nonneg.mpr hmem.2)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0,
    ENNReal.ofReal_rpow_of_nonneg h0 hr.le]

/-- **Equation (E20) of the erratum**: for `0 < r ≤ 1`,
`‖A_L - A_L²‖_r ^ r ≤ ‖1_{Γᶜ} T_L 1_Γ‖_{2r} ^ (2r) + ‖T_L - T_L²‖_r ^ r`. -/
theorem eSchattenNorm_bandOperator_sub_rpow_le (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (bandOperator hB hΓ L -
        bandOperator hB hΓ L ∘L bandOperator hB hΓ L).eSchattenNorm (ENNReal.ofReal r) ^ r ≤
      (bandBoundaryOperator hB hΓ L).eSchattenNorm (ENNReal.ofReal (2 * r)) ^ (2 * r) +
        (momentumBoxOperator hB L -
          momentumBoxOperator hB L ∘L momentumBoxOperator hB L).eSchattenNorm
            (ENNReal.ofReal r) ^ r := by
  have hp₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hp : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr hr1
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hpos1 : ((bandBoundaryOperator hB hΓ L)† ∘L bandBoundaryOperator hB hΓ L).IsPositive :=
    ContinuousLinearMap.isPositive_adjoint_comp_self _
  have hpos2 : (Lp.indicatorCLM ℂ 2 volume hΓ ∘L
      (momentumBoxOperator hB L - momentumBoxOperator hB L ∘L momentumBoxOperator hB L) ∘L
        Lp.indicatorCLM ℂ 2 volume hΓ).IsPositive := by
    have h := (isPositive_momentumBoxOperator_sub_comp_self hB L).conj_adjoint
      (Lp.indicatorCLM ℂ 2 (volume : Measure ℝ) hΓ)
    rwa [Lp.adjoint_indicatorCLM] at h
  have hΓ1 : ‖(Lp.indicatorCLM ℂ 2 volume hΓ :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hΓ)
  have hr2 : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have h3 := hpos1.eSchattenNorm_rpow_add_le hpos2 hp₀ hp
  rw [ContinuousLinearMap.eSchattenNorm_adjoint_comp_self_rpow, h2, hr2,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * r)] at h3
  rw [bandOperator_sub_comp_self]
  refine h3.trans ?_
  gcongr
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ _).trans ?_
  refine (mul_le_of_le_one_left' hΓ1).trans ?_
  exact (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ _).trans (mul_le_of_le_one_right' hΓ1)

end EnhancedAreaLaws
