/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Hölder and Minkowski inequalities for infinite sums in `ℝ≥0∞`

Mathlib states the Hölder and Minkowski inequalities for `ℝ≥0∞`-valued functions for finite sums
(`ENNReal.inner_le_Lp_mul_Lq`, `ENNReal.Lp_add_le`) and for integrals. Here we record the versions
for unconditional sums `∑'`, which need no summability hypotheses.

## Main statements

* `ENNReal.inner_le_Lp_mul_Lq_tsum`: Hölder's inequality for `∑'`.
* `ENNReal.tsum_mul_le_sqrt_tsum_sq_mul`: the Cauchy-Schwarz inequality for `∑'`.
* `ENNReal.Lp_add_le_tsum`: Minkowski's inequality for `∑'`.
* `ENNReal.tsum_add_rpow_le`: the reverse-type inequality
  `∑' i, (f i + g i) ^ p ≤ ∑' i, f i ^ p + ∑' i, g i ^ p` for `p ≤ 1`.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {ι : Type*} (f g : ι → ℝ≥0∞) {p q : ℝ}

/-- **Hölder inequality**: the scalar product of two functions is bounded by the product of their
`L^p` and `L^q` norms when `p` and `q` are conjugate exponents. Version for infinite sums of
`ℝ≥0∞`-valued functions. -/
theorem inner_le_Lp_mul_Lq_tsum (hpq : p.HolderConjugate q) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q) := by
  have hp : 0 ≤ 1 / p := one_div_nonneg.mpr hpq.nonneg
  have hq : 0 ≤ 1 / q := one_div_nonneg.mpr hpq.symm.nonneg
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (inner_le_Lp_mul_Lq s f g hpq).trans ?_
  gcongr <;> exact sum_le_tsum s

/-- The **Cauchy-Schwarz inequality** for infinite sums of `ℝ≥0∞`-valued functions. -/
theorem tsum_mul_le_sqrt_tsum_sq_mul :
    ∑' i, f i * g i ≤ (∑' i, f i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, g i ^ 2) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.rpow_two] using inner_le_Lp_mul_Lq_tsum f g Real.HolderConjugate.two_two

/-- **Minkowski inequality**: the `L_p` seminorm of the sum of two vectors is less than or equal
to the sum of the `L_p`-seminorms of the summands. Version for infinite sums of `ℝ≥0∞`-valued
functions. -/
theorem Lp_add_le_tsum (hp : 1 ≤ p) :
    (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤ (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 ≤ p⁻¹ := by positivity
  have h := fun s ↦ Lp_add_le s f g hp
  simp only [one_div] at h ⊢
  rw [ENNReal.rpow_inv_le_iff hp₀, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp₀]
  refine (h s).trans ?_
  gcongr <;> exact sum_le_tsum s

/-- For `p ≤ 1`, the sum of `p`-th powers is subadditive. Version for infinite sums of
`ℝ≥0∞`-valued functions. -/
theorem tsum_add_rpow_le (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑' i, (f i + g i) ^ p ≤ ∑' i, f i ^ p + ∑' i, g i ^ p := by
  rw [← tsum_add]
  exact tsum_le_tsum fun i ↦ rpow_add_le_add_rpow _ _ hp₀ hp₁

end ENNReal
