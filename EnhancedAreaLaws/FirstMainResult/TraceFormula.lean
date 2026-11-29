/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Compactness
public import EnhancedAreaLaws.FirstMainResult.HalfFilling
public import EnhancedAreaLaws.FirstMainResult.Kernel
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumReal

/-!
# The trace of `1_Λ P_Γ 1_Λ` (thesis, equations (4.176) and (4.177))

The operator `1_Λ P_Γ 1_Λ`, `Λ = [-L, L]²`, is trace class, and its trace is
`∫_Γ (L / π) f_{√B L}(k / √B) dk`. For `B = 1` and `Γ` replaced by a dilate `βΓ` of the set
`Γ = ⋃ n, [2n, 2n + 1]`, the trace is `l² / π`: the lowest Landau level is half filled.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_one_boxOperator_eq_lintegral`: equation (4.176).
* `EnhancedAreaLaws.eSchattenNorm_one_boxOperator_dilate_bandSet`: equation (4.177), the trace
  norm is `l² / π`.
* `EnhancedAreaLaws.eigenvalueSum_id_boxOperator_dilate_bandSet`: the sum of the eigenvalues of
  `1_Λ P_{βΓ} 1_Λ` converges and is equal to `l² / π`.
-/

public section

open MeasureTheory Set Module End
open scoped ENNReal Real InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

variable {B L : ℝ} {Γ : Set ℝ}

/-- **Equation (4.176)**: the trace norm of `1_Λ P_Γ 1_Λ`, `Λ = [-L, L]²`, is
`∫_Γ (L / π) f_{√B L}(k / √B) dk`. -/
theorem eSchattenNorm_one_boxOperator_eq_lintegral (hB : 0 < B) (hL : 0 ≤ L)
    (hΓ : MeasurableSet Γ) :
    (boxOperator hB hΓ L).eSchattenNorm 1 =
      ∫⁻ k in Γ, ENNReal.ofReal (L / π * smoothedIndicator (√B * L) (k / √B)) := by
  have h1 : boxIntertwiner hB hΓ L =
      Lp.indicatorCLM ℂ 2 volume MeasurableSet.univ ∘L
        integralOperator ((memLp_boxCutoffKernel hB L).toLp (boxCutoffKernel B L)) ∘L
          Lp.indicatorCLM ℂ 2 volume hΓ := by
    rw [Lp.indicatorCLM_univ, ContinuousLinearMap.id_comp, ← boxCutoff_eq_integralOperator hB L]
    rfl
  rw [eSchattenNorm_one_boxOperator, h1,
    eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' .univ hΓ
      (memLp_boxCutoffKernel hB L), Measure.restrict_univ,
    lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun k ↦ ?_
  rw [← lintegral_eNorm_landauWave_sq_box hB hL k, ← lintegral_indicator (measurableSet_box L)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ box L
  · rw [boxCutoffKernel_of_mem hx, indicator_of_mem hx]
  · rw [boxCutoffKernel_of_notMem hx, indicator_of_notMem hx]
    simp

/-- **Equation (4.177)**: for `B = 1` and the set `βΓ`, the trace norm of `1_Λ P_{βΓ} 1_Λ`,
`Λ = [-l, l]²`, is `l² / π`. -/
theorem eSchattenNorm_one_boxOperator_dilate_bandSet {β l : ℝ} (hβ : β ≠ 0) (hl : 0 ≤ l) :
    (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l).eSchattenNorm 1 =
      ENNReal.ofReal (l ^ 2 / π) := by
  have hint : Integrable (fun k ↦ l / π * smoothedIndicator (√1 * l) (k / √1))
      (volume.restrict (dilate β bandSet)) := by
    simp only [Real.sqrt_one, one_mul, div_one]
    exact ((integrable_smoothedIndicator l).const_mul _).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict (dilate β bandSet)]
      fun k ↦ l / π * smoothedIndicator (√1 * l) (k / √1) := by
    refine .of_forall fun k ↦ ?_
    simp only [Real.sqrt_one, one_mul, div_one]
    exact mul_nonneg (div_nonneg hl Real.pi_pos.le) (smoothedIndicator_nonneg hl k)
  rw [eSchattenNorm_one_boxOperator_eq_lintegral one_pos hl,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  simp only [Real.sqrt_one, one_mul, div_one]
  rw [integral_const_mul, setIntegral_dilate_bandSet_smoothedIndicator hβ]
  ring

/-- For `B = 1` and the set `βΓ`, the sum of the eigenvalues of `1_Λ P_{βΓ} 1_Λ`,
`Λ = [-l, l]²`, converges and is equal to `l² / π`. -/
theorem eigenvalueSum_id_boxOperator_dilate_bandSet {β l : ℝ} (hβ : β ≠ 0) (hl : 0 ≤ l) :
    (Summable fun μ : ℝ ↦ finrank ℂ (eigenspace
        (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l :
          End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) • (μ : ℂ)) ∧
      (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l).eigenvalueSum
        (fun t : ℝ ↦ (t : ℂ)) = ((l ^ 2 / π : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := (isPositive_boxOperator one_pos
    (measurableSet_dilate β measurableSet_bandSet) l).eigenvalueSum_id
    (isCompactOperator_boxOperator one_pos _ l) (eSchattenNorm_one_boxOperator_ne_top one_pos _ l)
  rw [eSchattenNorm_one_boxOperator_dilate_bandSet hβ hl,
    ENNReal.toReal_ofReal (by positivity)] at h2
  refine ⟨?_, by rw [ContinuousLinearMap.eigenvalueSum_ofReal, h2]⟩
  have h3 := Complex.summable_ofReal.mpr h1
  refine h3.congr fun μ ↦ ?_
  simp

end EnhancedAreaLaws
