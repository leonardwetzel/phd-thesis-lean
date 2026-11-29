/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.GaussSineOperator

/-!
# The operators `T_l'` and `T_l''` (thesis, Section 4.3)

The proof of Theorem 4.3.1 of the thesis replaces the operator `T_l` with kernel
`t_l (x, y) = s_l (x - y) * f_l ((x + y) / 2)` first by the operator `T_l'` with kernel
`s_l (x - y) * f_l (x)`, equation (4.94), and then by the operator `T_l''` with kernel
`k_l (x - y) * f_l (x)`, equation (4.95). Here `s_l` is the function `gaussSineKernel l`, `k_l` is
the sine kernel and `f_l = smoothedIndicator l`. Both operators are of the form
`u ↦ F * (G ⋆ u)`: a convolution followed by a multiplication. This file introduces these
operators as integral operators with square-integrable kernels.

## Main definitions

* `EnhancedAreaLaws.leftConvolutionOperator hF hG`: the integral operator on `L²(ℝ)` with kernel
  `(x, y) ↦ F x * G (x - y)`, for square-integrable functions `F` and `G`.
* `EnhancedAreaLaws.leftGaussOperator l`: the operator `T_l'` with kernel (4.94).
* `EnhancedAreaLaws.leftSineOperator l`: the operator `T_l''` with kernel (4.95).

## Main statements

* `EnhancedAreaLaws.memLp_mul_comp_sub`: the kernel `(x, y) ↦ F x * G (x - y)` is
  square-integrable if `F` and `G` are.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EnhancedAreaLaws

/-- The kernel `(x, y) ↦ F x * G (x - y)` is square-integrable if `F` and `G` are. -/
theorem memLp_mul_comp_sub {F G : ℝ → ℂ} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    MemLp (fun p : ℝ × ℝ ↦ F p.1 * G (p.1 - p.2)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hG' : MemLp (fun t ↦ G (-t)) 2 volume :=
    hG.comp_measurePreserving (Measure.measurePreserving_neg volume)
  convert (hF.mul_prod hG').comp_measurePreserving
    (measurePreserving_prod_neg_add (volume : Measure ℝ) (volume : Measure ℝ)) using 1
  ext p
  simp [sub_eq_neg_add]

/-- The integral operator `u ↦ F * (G ⋆ u)` on `L²(ℝ)` with the kernel
`(x, y) ↦ F x * G (x - y)`, for square-integrable functions `F` and `G`. -/
noncomputable def leftConvolutionOperator {F G : ℝ → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  integralOperator ((memLp_mul_comp_sub hF hG).toLp _)

/-- The function `f_l` is square-integrable. -/
theorem memLp_smoothedIndicator (l : ℝ) : MemLp (smoothedIndicator l) 2 volume :=
  (memLp_two_iff_integrable_sq (continuous_smoothedIndicator l).aestronglyMeasurable).2
    (integrable_smoothedIndicator_sq l)

/-- The operator `T_l'` of the thesis, the integral operator with the kernel
`(x, y) ↦ f_l (x) * s_l (x - y)` of equation (4.94). -/
noncomputable def leftGaussOperator (l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  leftConvolutionOperator (memLp_smoothedIndicator l).ofReal (memLp_gaussSineKernel l).ofReal

/-- The operator `T_l''` of the thesis, the integral operator with the kernel
`(x, y) ↦ f_l (x) * k_l (x - y)` of equation (4.95). -/
noncomputable def leftSineOperator (l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  leftConvolutionOperator (memLp_smoothedIndicator l).ofReal (memLp_sineKernel l).ofReal

end EnhancedAreaLaws
