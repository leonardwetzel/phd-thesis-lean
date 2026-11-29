/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.DecayingBands
public import EnhancedAreaLaws.FirstMainResult.BandIntervals

/-!
# The integrals over bands and gaps (thesis, equations (5.4), (5.5) and (5.66))

The proof of the second main result of the thesis estimates the Hilbert-Schmidt norm of
`1_{Γ_α} T_l 1_{Γ_αᶜ}` by decomposing the set `Γ_α` into the bands `I_n` and its complement into
the gaps `J_m`, see equation (5.4). This file contains the notation for the resulting double
integrals.

## Main definitions

* `EnhancedAreaLaws.bandGapIntegral α l n m`: the quantity
  `𝒳_{n,m}(l) = ∫_{I_n} ∫_{J_m} |t_l (x, y)| ^ 2 dy dx` of equation (5.5).
* `EnhancedAreaLaws.bandGapSineIntegral α l n m`: the integral
  `g_{l,n,m} = ∫_{I_n} ∫_{J_m} sin (l (x - y)) ^ 2 / (π ^ 2 (x - y) ^ 2) dy dx` of equation (5.66).

## Main statements

* `EnhancedAreaLaws.eNorm_momentumKernel_one_sq`: the integrand of equation (5.5).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Real

namespace EnhancedAreaLaws

/-- The quantity `𝒳_{n,m}(l) = ‖1_{I_n} T_l 1_{J_m}‖₂ ^ 2` of equation (5.5) of the thesis: the
integral of the squared modulus of the kernel `t_l` of `T_l` over the band `I_n` in the first and
the gap `J_m` in the second variable. -/
noncomputable def bandGapIntegral (α l : ℝ) (n m : ℤ) : ℝ≥0∞ :=
  ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α m, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2

/-- The integral `g_{l,n,m}` of equation (5.66) of the thesis: the integral of the squared sine
kernel `sin (l (x - y)) ^ 2 / (π ^ 2 (x - y) ^ 2)` over the band `I_n` in the first and the gap
`J_m` in the second variable. -/
noncomputable def bandGapSineIntegral (α l : ℝ) (n m : ℤ) : ℝ≥0∞ :=
  ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α m, ENNReal.ofReal (sineKernel l (x - y) ^ 2)

/-- The squared modulus of the kernel `t_l` of `T_l`, the integrand of equation (5.5): the
product of the squared sine kernel, the Gaussian `exp (-(x - y) ^ 2 / 2)` and
`f_l ((x + y) / 2) ^ 2`. -/
theorem eNorm_momentumKernel_one_sq (l x y : ℝ) :
    ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 =
      ENNReal.ofReal (sineKernel l (x - y) ^ 2 * Real.exp (-(x - y) ^ 2 / 2) *
        smoothedIndicator l ((x + y) / 2) ^ 2) := by
  have h : Real.exp (-(x - y) ^ 2 / 4) ^ 2 = Real.exp (-(x - y) ^ 2 / 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [momentumKernel_one_apply, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow, mul_pow, h]

end EnhancedAreaLaws
