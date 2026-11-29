/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Derivatives of the sinc function

In this file we show that `Real.sinc` is real analytic and we bound its iterated derivatives. The
bounds follow from a representation of `sinc` as a parametric integral, which can be differentiated
under the integral sign, and from a recurrence relation for the iterated derivatives.

## Main statements

* `Real.analyticAt_sinc`, `Real.contDiff_sinc`: the function `sinc` is real analytic, in particular
  it is smooth.
* `Real.mul_iteratedDeriv_add_one_sinc`: the recurrence relation
  `x * iteratedDeriv (k + 1) sinc x = iteratedDeriv k cos x - (k + 1) * iteratedDeriv k sinc x`.
* `Real.sinc_eq_integral_cos_mul`: `sinc x = ∫ t in 0..1, cos (x * t)`.
* `Real.iteratedDeriv_sinc_eq_integral`:
  `iteratedDeriv k sinc x = ∫ t in 0..1, t ^ k * iteratedDeriv k cos (x * t)`.
* `Real.abs_iteratedDeriv_sinc_le_one_div_add_one`: `|iteratedDeriv k sinc x| ≤ 1 / (k + 1)`.
* `Real.abs_iteratedDeriv_sinc_le_two_div_abs`: `|iteratedDeriv k sinc x| ≤ 2 / |x|` for `x ≠ 0`.
* `Real.abs_iteratedDeriv_sinc_le_three_div_one_add_abs`:
  `|iteratedDeriv k sinc x| ≤ 3 / (1 + |x|)`.
-/

public section

namespace Real

variable {x : ℝ}

lemma mul_sinc (x : ℝ) : x * sinc x = sin x := by
  simpa [sinc_eq_dslope] using sub_smul_dslope sin 0 x

/-! ### Smoothness -/

/-- The function `Real.sinc` is real analytic. -/
@[fun_prop]
lemma analyticAt_sinc : AnalyticAt ℝ sinc x := by
  rw [sinc_eq_dslope]
  exact analyticAt_sin.dslope 0

/-- The function `Real.sinc` is real analytic. -/
@[fun_prop]
lemma analyticOnNhd_sinc {s : Set ℝ} : AnalyticOnNhd ℝ sinc s :=
  fun _ _ ↦ analyticAt_sinc

/-- The function `Real.sinc` is smooth. -/
@[fun_prop]
lemma contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  analyticOnNhd_sinc.contDiff

@[simp, fun_prop]
lemma differentiable_sinc : Differentiable ℝ sinc :=
  contDiff_sinc.differentiable_one

@[simp, fun_prop]
lemma differentiableAt_sinc : DifferentiableAt ℝ sinc x :=
  differentiable_sinc x

/-! ### Iterated derivatives -/

/-- A recurrence relation for the iterated derivatives of `Real.sinc`, obtained by applying the
Leibniz rule to `x * sinc x = sin x`. -/
theorem mul_iteratedDeriv_add_one_sinc (k : ℕ) (x : ℝ) :
    x * iteratedDeriv (k + 1) sinc x =
      iteratedDeriv k cos x - (k + 1) * iteratedDeriv k sinc x := by
  have h : iteratedDeriv (k + 1) (id * sinc) x = _ :=
    iteratedDeriv_mul contDiffAt_id contDiff_sinc.contDiffAt
  rw [show id * sinc = sin from funext mul_sinc, iteratedDeriv_add_one_sin] at h
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [iteratedDeriv_id]

/-- The function `Real.sinc` as a parametric integral. -/
theorem sinc_eq_integral_cos_mul (x : ℝ) : sinc x = ∫ t in (0 : ℝ)..1, cos (x * t) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [intervalIntegral.integral_comp_mul_left _ hx, sinc_of_ne_zero hx, div_eq_inv_mul]

/-- The iterated derivatives of `Real.sinc` as parametric integrals, obtained by differentiating
`Real.sinc_eq_integral_cos_mul` under the integral sign. -/
theorem iteratedDeriv_sinc_eq_integral (k : ℕ) (x : ℝ) :
    iteratedDeriv k sinc x = ∫ t in (0 : ℝ)..1, t ^ k * iteratedDeriv k cos (x * t) := by
  induction k generalizing x with
  | zero => simp [sinc_eq_integral_cos_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y t ↦ t ^ k * iteratedDeriv k cos (y * t))
      (F' := fun y t ↦ t ^ (k + 1) * iteratedDeriv (k + 1) cos (y * t))
      (bound := fun t ↦ |t| ^ (k + 1)) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2.deriv
    · exact .of_forall fun y ↦ by fun_prop
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · fun_prop
    · refine .of_forall fun t _ y _ ↦ ?_
      rw [norm_mul, norm_pow, norm_eq_abs, norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (abs_iteratedDeriv_cos_le_one _ _)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · refine .of_forall fun t _ y _ ↦ ?_
      have h := (differentiable_iteratedDeriv_cos k (y * t)).hasDerivAt
      rw [← iteratedDeriv_succ] at h
      exact ((h.comp y (hasDerivAt_mul_const t)).const_mul (t ^ k)).congr_deriv (by ring)

/-! ### Bounds on the iterated derivatives -/

/-- The `k`-th derivative of `Real.sinc` is bounded by `1 / (k + 1)`. -/
theorem abs_iteratedDeriv_sinc_le_one_div_add_one (k : ℕ) (x : ℝ) :
    |iteratedDeriv k sinc x| ≤ 1 / (k + 1) :=
  calc |iteratedDeriv k sinc x|
    _ = ‖∫ t in (0 : ℝ)..1, t ^ k * iteratedDeriv k cos (x * t)‖ := by
      rw [iteratedDeriv_sinc_eq_integral, norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ k := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun t ht ↦ ?_)
        (intervalIntegral.intervalIntegrable_pow k)
      rw [norm_mul, norm_pow, norm_of_nonneg ht.1.le, norm_eq_abs]
      exact mul_le_of_le_one_right (pow_nonneg ht.1.le k) (abs_iteratedDeriv_cos_le_one _ _)
    _ = 1 / (k + 1) := by simp

/-- All derivatives of `Real.sinc` are bounded by `1`. -/
theorem abs_iteratedDeriv_sinc_le_one (k : ℕ) (x : ℝ) : |iteratedDeriv k sinc x| ≤ 1 :=
  (abs_iteratedDeriv_sinc_le_one_div_add_one k x).trans <| div_le_self zero_le_one (by simp)

/-- The functions `x ↦ x * iteratedDeriv k sinc x` are bounded by `2`. See
`Real.abs_iteratedDeriv_sinc_le_two_div_abs` for a version stated with a division. -/
theorem abs_mul_iteratedDeriv_sinc_le_two (k : ℕ) (x : ℝ) :
    |x * iteratedDeriv k sinc x| ≤ 2 := by
  cases k with
  | zero => simpa [mul_sinc] using (abs_sin_le_one x).trans one_le_two
  | succ k =>
    calc |x * iteratedDeriv (k + 1) sinc x|
      _ = |iteratedDeriv k cos x - (k + 1) * iteratedDeriv k sinc x| := by
        rw [mul_iteratedDeriv_add_one_sinc]
      _ ≤ |iteratedDeriv k cos x| + |(k + 1 : ℝ) * iteratedDeriv k sinc x| := abs_sub _ _
      _ = |iteratedDeriv k cos x| + (k + 1) * |iteratedDeriv k sinc x| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
      _ ≤ 1 + (k + 1) * (1 / (k + 1)) := by
        gcongr
        exacts [abs_iteratedDeriv_cos_le_one k x, abs_iteratedDeriv_sinc_le_one_div_add_one k x]
      _ = 2 := by rw [mul_one_div_cancel k.cast_add_one_ne_zero, one_add_one_eq_two]

/-- The derivatives of `Real.sinc` decay like `1 / |x|`, uniformly in the order of the
derivative. -/
theorem abs_iteratedDeriv_sinc_le_two_div_abs (k : ℕ) (hx : x ≠ 0) :
    |iteratedDeriv k sinc x| ≤ 2 / |x| := by
  rw [le_div_iff₀ (abs_pos.mpr hx), ← abs_mul, mul_comm]
  exact abs_mul_iteratedDeriv_sinc_le_two k x

/-- A bound on the derivatives of `Real.sinc` which is uniform in the order of the derivative,
combining `Real.abs_iteratedDeriv_sinc_le_one` and `Real.abs_iteratedDeriv_sinc_le_two_div_abs`. -/
theorem abs_iteratedDeriv_sinc_le_three_div_one_add_abs (k : ℕ) (x : ℝ) :
    |iteratedDeriv k sinc x| ≤ 3 / (1 + |x|) := by
  rw [le_div_iff₀ (by positivity)]
  have h₁ := abs_iteratedDeriv_sinc_le_one k x
  have h₂ := abs_mul_iteratedDeriv_sinc_le_two k x
  rw [abs_mul] at h₂
  linarith

end Real
