/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Entropy functions (thesis, Section 2.3)

Pointwise facts about the entropy functions `h_γ` of equation (2.65).

* The von Neumann entropy function `h₁ (λ) = -λ log λ - (1 - λ) log (1 - λ)` already exists in
  mathlib as `Real.binEntropy`.
* The 2-Rényi entropy function is `h₂ (λ) = -log (λ ^ 2 + (1 - λ) ^ 2)`.

This file is the first smoke test of the project setup: it proves the first inequality of (2.72).
-/

public section

open Real

namespace EnhancedAreaLaws

/-- The von Neumann entropy function `h₁` of (2.65) is mathlib's `Real.binEntropy`. -/
example (x : ℝ) : binEntropy x = -x * log x - (1 - x) * log (1 - x) := by
  simp [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
  ring

/-- First inequality of (2.72): `2 λ (1 - λ) ≤ h₂ (λ)`.

The thesis proves this on `[0, 1]` by a monotonicity argument. Here it follows for *all* real `x`
from `log t ≤ t - 1`, because `x ^ 2 + (1 - x) ^ 2 - 1 = -2 x (1 - x)`. -/
theorem two_mul_mul_one_sub_le_neg_log (x : ℝ) :
    2 * x * (1 - x) ≤ -log (x ^ 2 + (1 - x) ^ 2) := by
  have hpos : 0 < x ^ 2 + (1 - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - 1)]
  have h := log_le_sub_one_of_pos hpos
  linarith

end EnhancedAreaLaws
