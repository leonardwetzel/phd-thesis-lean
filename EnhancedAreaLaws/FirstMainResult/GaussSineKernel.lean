/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandIntervals

/-!
# The kernel `s_l` of the operator `S_l` (thesis, Definition 4.2.5)

The operator `S_l` of Definition 4.2.5 of the thesis is the convolution operator on `L²(ℝ)` with
the function `s_l (q) = sin (l q) / (π q) * exp (-q ^ 2 / 4)` of equation (4.47). This file
contains the function `s_l` and its elementary properties.

## Main definitions

* `EnhancedAreaLaws.gaussSineKernel l`: the function `s_l` of equation (4.47), the product of the
  sine kernel and a Gaussian, see Remark 4.2.10 (i).

## Main statements

* `EnhancedAreaLaws.momentumKernel_one_eq_gaussSineKernel_mul`: the kernel (4.4) of `T_l` is
  `t_l (x, y) = s_l (x - y) * f_l ((x + y) / 2)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace EnhancedAreaLaws

variable {l : ℝ}

/-- The function `s_l (q) = sin (l q) / (π q) * exp (-q ^ 2 / 4)` of equation (4.47) of the
thesis, with the value `l / π` at `q = 0`. It is the product of the sine kernel and a Gaussian,
see Remark 4.2.10 (i). -/
noncomputable def gaussSineKernel (l q : ℝ) : ℝ := sineKernel l q * Real.exp (-q ^ 2 / 4)

@[simp]
theorem gaussSineKernel_zero_right (l : ℝ) : gaussSineKernel l 0 = l / π := by
  simp [gaussSineKernel]

theorem gaussSineKernel_neg (l q : ℝ) : gaussSineKernel l (-q) = gaussSineKernel l q := by
  rw [gaussSineKernel, sineKernel_neg, neg_sq, gaussSineKernel]

theorem gaussSineKernel_of_ne (l : ℝ) {q : ℝ} (hq : q ≠ 0) :
    gaussSineKernel l q = Real.sin (l * q) / (π * q) * Real.exp (-q ^ 2 / 4) := by
  rw [gaussSineKernel, sineKernel_of_ne l hq]

@[fun_prop]
theorem continuous_gaussSineKernel (l : ℝ) : Continuous (gaussSineKernel l) := by
  unfold gaussSineKernel
  fun_prop

private theorem exp_neg_sq_div_four_le_one (q : ℝ) : Real.exp (-q ^ 2 / 4) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q])

/-- The function `s_l` is bounded by the sine kernel. -/
theorem abs_gaussSineKernel_le_abs_sineKernel (l q : ℝ) :
    |gaussSineKernel l q| ≤ |sineKernel l q| := by
  rw [gaussSineKernel, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_neg_sq_div_four_le_one q)

/-- The function `s_l` is bounded by a Gaussian. -/
theorem abs_gaussSineKernel_le (hl : 0 ≤ l) (q : ℝ) :
    |gaussSineKernel l q| ≤ l / π * Real.exp (-q ^ 2 / 4) := by
  rw [gaussSineKernel, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_sineKernel_le hl q) (Real.exp_pos _).le

/-- The square of `s_l` is the square of the sine kernel times a Gaussian. -/
theorem gaussSineKernel_sq (l q : ℝ) :
    gaussSineKernel l q ^ 2 = sineKernel l q ^ 2 * Real.exp (-q ^ 2 / 2) := by
  rw [gaussSineKernel, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

theorem gaussSineKernel_sq_le_sineKernel_sq (l q : ℝ) :
    gaussSineKernel l q ^ 2 ≤ sineKernel l q ^ 2 :=
  sq_le_sq.2 (abs_gaussSineKernel_le_abs_sineKernel l q)

/-- The kernel (4.4) of `T_l` is `t_l (x, y) = s_l (x - y) * f_l ((x + y) / 2)`, see the remark
before equation (4.52) of the thesis. -/
theorem momentumKernel_one_eq_gaussSineKernel_mul (l x y : ℝ) :
    momentumKernel 1 l (x, y) =
      ((gaussSineKernel l (x - y) * smoothedIndicator l ((x + y) / 2) : ℝ) : ℂ) := by
  rw [momentumKernel_one_apply, gaussSineKernel]

end EnhancedAreaLaws
