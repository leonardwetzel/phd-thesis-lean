/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A double integral of the squared sine kernel

This file studies the function `g` of equation (5.10) of the thesis,
`g a = ∫ x in 0..1, ∫ y in -1..0, sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2)`,
the integral of the square of the sine kernel `sin (a * (x - y)) / (π * (x - y))` over the square
`[0, 1] × [-1, 0]`. The main result is the logarithmic lower bound of Lemma A.3.2 of the thesis,
with a corrected constant.

## Main definitions

* `EnhancedAreaLaws.sineKernelIntegral`: the function `g`.

## Main statements

* `EnhancedAreaLaws.intervalIntegrable_sin_sq_div_sq`,
  `EnhancedAreaLaws.intervalIntegrable_integral_sin_sq_div_sq`: the inner integrand and the inner
  integral in the definition of `g` are interval integrable, so that neither of the two integrals
  is a junk value.
* `EnhancedAreaLaws.sineKernelIntegral_nonneg`: `0 ≤ g a`.
* `EnhancedAreaLaws.sineKernelIntegral_eq`: the reduction to one-dimensional integrals,
  `g a = (∫ u in 0..a, sin u ^ 2 / u) / π ^ 2 +
    ∫ t in 1..2, (2 - t) * (sin (a * t) ^ 2 / (π ^ 2 * t ^ 2))`.
* `EnhancedAreaLaws.integral_sin_sq_div_div_le_sineKernelIntegral`:
  `(∫ u in 0..a, sin u ^ 2 / u) / π ^ 2 ≤ g a`.
* `EnhancedAreaLaws.harmonic_div_two_le_integral_sin_sq_div`:
  `harmonic n / 2 ≤ ∫ u in 0..a, sin u ^ 2 / u` whenever `n * π ≤ a`.
* `EnhancedAreaLaws.log_div_le_sineKernelIntegral`: Lemma A.3.2 with the corrected constant,
  `log a / (4 * π ^ 2) ≤ g a` for `8 ≤ a`.
* `EnhancedAreaLaws.sineKernelIntegral_le_one_add_log_div`: `g a ≤ (1 + log a) / π ^ 2` for
  `1 ≤ a`.
* `EnhancedAreaLaws.sineKernelIntegral_lt_log_div_four`: `g a < log a / 4` for `8 ≤ a`.

## The constant in Lemma A.3.2

The thesis states Lemma A.3.2 with the constant `1 / 4`, that is, as `log a / 4 ≤ g a` for all
`8 ≤ a`, see (A.52). This file proves the bound with the constant `1 / (4 * π ^ 2)` instead,
because the printed constant is not correct: the factor `π⁻²` of the integrand, which is still
present in (A.53), is lost on the way to (A.59). The printed inequality fails for every `8 ≤ a`,
see `EnhancedAreaLaws.sineKernelIntegral_lt_log_div_four`. Numerically, `g 8` is about `0.186`,
whereas `log 8 / 4` is about `0.520`.

## Implementation notes

* By the convention `x / 0 = 0`, the integrand of `g` vanishes for `x = y`, whereas its continuous
  extension `a ^ 2 / π ^ 2 * sinc (a * (x - y)) ^ 2` takes the value `a ^ 2 / π ^ 2` there. This
  affects none of the integrals, since for fixed `x` the two functions of `y` differ at most at
  the point `y = x`, see `EnhancedAreaLaws.ae_sinc_sq_eq_sin_sq_div_sq`.
* The proof of the lower bound is elementary and differs from the proof in the thesis, which uses
  the cosine integral. We reduce `g a` to one-dimensional integrals over `t = x - y`, drop the
  contribution of `1 ≤ t`, and bound `∫ u in 0..a, sin u ^ 2 / u` from below by a sum over the
  intervals `[k * π, (k + 1) * π]`. On each of these, `1 / u` is at least `1 / ((k + 1) * π)` and
  the integral of `sin u ^ 2` equals `π / 2`. This gives half of a harmonic number, which is
  bounded from below by a logarithm.
* The thesis defines `g a` for `0 < a` only. The definition below makes sense for all real `a`,
  and the integrability statements, the nonnegativity and the reduction to one-dimensional
  integrals are proved in this generality.
-/

@[expose] public section

open MeasureTheory Set Real

namespace EnhancedAreaLaws

/-- The function `g` of equation (5.10) of the thesis: the integral of the squared sine kernel
`sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2)` over `x ∈ [0, 1]` and `y ∈ [-1, 0]`. -/
noncomputable def sineKernelIntegral (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..0, sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2)

/-! ### The integrand -/

/-- Away from `t = 0`, the squared sine kernel is a multiple of the square of `Real.sinc`. -/
theorem sin_sq_div_sq_eq_sinc_sq (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    sin (a * t) ^ 2 / (π ^ 2 * t ^ 2) = a ^ 2 / π ^ 2 * sinc (a * t) ^ 2 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [sinc_of_ne_zero (mul_ne_zero ha ht)]
    field_simp

/-- For fixed `x`, the integrand of `sineKernelIntegral` agrees with the continuous function
`y ↦ a ^ 2 / π ^ 2 * sinc (a * (x - y)) ^ 2` for all `y ≠ x`, in particular almost everywhere. -/
theorem ae_sinc_sq_eq_sin_sq_div_sq (a x : ℝ) :
    ∀ᵐ y : ℝ, a ^ 2 / π ^ 2 * sinc (a * (x - y)) ^ 2 =
      sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2) := by
  filter_upwards [volume.ae_ne x] with y hy
  exact (sin_sq_div_sq_eq_sinc_sq a (sub_ne_zero.mpr hy.symm)).symm

/-- For every `x`, the inner integrand in the definition of `sineKernelIntegral` is interval
integrable on every interval. -/
theorem intervalIntegrable_sin_sq_div_sq (a x c d : ℝ) :
    IntervalIntegrable (fun y ↦ sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2)) volume c d := by
  have hc : Continuous fun y ↦ a ^ 2 / π ^ 2 * sinc (a * (x - y)) ^ 2 := by fun_prop
  exact (hc.intervalIntegrable c d).congr_ae (ae_restrict_of_ae (ae_sinc_sq_eq_sin_sq_div_sq a x))

/-- In the inner integral in the definition of `sineKernelIntegral`, the integrand can be replaced
by its continuous extension. -/
theorem integral_sin_sq_div_sq_eq_integral_sinc_sq (a x c d : ℝ) :
    ∫ y in c..d, sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2) =
      ∫ y in c..d, a ^ 2 / π ^ 2 * sinc (a * (x - y)) ^ 2 :=
  intervalIntegral.integral_congr_ae
    ((ae_sinc_sq_eq_sin_sq_div_sq a x).mono fun _ hy _ ↦ hy.symm)

/-- The inner integral in the definition of `sineKernelIntegral` is a continuous function of
`x`. -/
theorem continuous_integral_sin_sq_div_sq (a c d : ℝ) :
    Continuous fun x ↦ ∫ y in c..d, sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2) := by
  simp_rw [integral_sin_sq_div_sq_eq_integral_sinc_sq]
  fun_prop

/-- The inner integral in the definition of `sineKernelIntegral` is interval integrable as a
function of `x`, on every interval. -/
theorem intervalIntegrable_integral_sin_sq_div_sq (a c d c' d' : ℝ) :
    IntervalIntegrable
      (fun x ↦ ∫ y in c..d, sin (a * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2)) volume c' d' :=
  (continuous_integral_sin_sq_div_sq a c d).intervalIntegrable c' d'

/-- The function `sineKernelIntegral` is nonnegative. -/
theorem sineKernelIntegral_nonneg (a : ℝ) : 0 ≤ sineKernelIntegral a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    intervalIntegral.integral_nonneg (by simp) fun _ _ ↦ by positivity

/-! ### Reduction to one-dimensional integrals -/

/-- The integral of `(x, y) ↦ h (x - y)` over the square `[0, 1] × [-1, 0]` in terms of
one-dimensional integrals: the difference `t = x - y` ranges over `[0, 2]`, and the points of the
square with `x - y = t` form a segment whose projection to the `x`-axis has length `t` for `t ≤ 1`
and `2 - t` for `1 ≤ t`. -/
theorem integral_integral_comp_sub {h : ℝ → ℝ} (hc : Continuous h) :
    ∫ x in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..0, h (x - y) =
      (∫ t in (0 : ℝ)..1, t * h t) + ∫ t in (1 : ℝ)..2, (2 - t) * h t := by
  have hi (c d : ℝ) : IntervalIntegrable h volume c d := hc.intervalIntegrable c d
  -- Let `H` be a primitive of `h`. The inner integral equals `H (x + 1) - H x`, so the double
  -- integral is the difference of the integrals of `H` over `[1, 2]` and over `[0, 1]`. We
  -- integrate both of them by parts.
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ x, HasDerivAt H (h x) x :=
    ⟨fun x ↦ ∫ t in (0 : ℝ)..x, h t, fun x ↦ (hc.integral_hasStrictDerivAt 0 x).hasDerivAt⟩
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt
  have hHc' : Continuous fun x ↦ H (x + 1) := by fun_prop
  -- Integration by parts on `[0, 1]`, with `x` as a primitive of `1`.
  have h1 : ∫ x in (0 : ℝ)..1, H x = H 1 - ∫ t in (0 : ℝ)..1, t * h t := by
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (v := fun x ↦ x)
      (v' := fun _ ↦ 1) (fun x _ ↦ hH x) (fun x _ ↦ hasDerivAt_id' x) (hi 0 1)
      intervalIntegrable_const
    simpa [mul_comm] using this
  -- Integration by parts on `[1, 2]`, with `x - 2` as a primitive of `1`.
  have h2 : ∫ x in (1 : ℝ)..2, H x = H 1 + ∫ t in (1 : ℝ)..2, (2 - t) * h t := by
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := 2)
      (v := fun x ↦ x - 2) (v' := fun _ ↦ 1) (fun x _ ↦ hH x)
      (fun x _ ↦ (hasDerivAt_id' x).sub_const 2) (hi 1 2) intervalIntegrable_const
    have e : ∫ t in (1 : ℝ)..2, (2 - t) * h t = -∫ t in (1 : ℝ)..2, h t * (t - 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    simp only [mul_one] at this
    rw [this, e]
    ring
  calc ∫ x in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..0, h (x - y)
    _ = ∫ x in (0 : ℝ)..1, (H (x + 1) - H x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [intervalIntegral.integral_comp_sub_left, sub_zero, sub_neg_eq_add]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH t) (hi _ _)
    _ = (∫ x in (1 : ℝ)..2, H x) - ∫ x in (0 : ℝ)..1, H x := by
      rw [intervalIntegral.integral_sub (hHc'.intervalIntegrable _ _)
        (hHc.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right]
      norm_num
    _ = _ := by
      rw [h1, h2]
      ring

/-- The substitution `u = a * t` in the integral of `sin u ^ 2 / u`. -/
theorem integral_sin_mul_sq_div (a : ℝ) :
    ∫ t in (0 : ℝ)..1, sin (a * t) ^ 2 / t = ∫ u in (0 : ℝ)..a, sin u ^ 2 / u := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := fun u ↦ sin u ^ 2 / u) (a := 0)
    (b := 1) a
  rw [mul_zero, mul_one] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [← mul_div_assoc, mul_div_mul_left _ _ ha]

/-- The function `sineKernelIntegral` in terms of one-dimensional integrals. The first summand is
the contribution of `x - y ≤ 1` to the double integral, and the second summand is the contribution
of `1 ≤ x - y`. -/
theorem sineKernelIntegral_eq (a : ℝ) :
    sineKernelIntegral a = (∫ u in (0 : ℝ)..a, sin u ^ 2 / u) / π ^ 2 +
      ∫ t in (1 : ℝ)..2, (2 - t) * (sin (a * t) ^ 2 / (π ^ 2 * t ^ 2)) := by
  have hc : Continuous fun t ↦ a ^ 2 / π ^ 2 * sinc (a * t) ^ 2 := by fun_prop
  simp_rw [sineKernelIntegral, integral_sin_sq_div_sq_eq_integral_sinc_sq]
  rw [integral_integral_comp_sub hc]
  congr 1
  · rw [← integral_sin_mul_sq_div, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    obtain rfl | ht := eq_or_ne t 0
    · simp
    · rw [← sin_sq_div_sq_eq_sinc_sq a ht]
      field_simp
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le one_le_two] at ht
    rw [sin_sq_div_sq_eq_sinc_sq a (by linarith [ht.1])]

/-- A lower bound for `sineKernelIntegral` by a one-dimensional integral, obtained by dropping
the contribution of `1 ≤ x - y` to the double integral. -/
theorem integral_sin_sq_div_div_le_sineKernelIntegral (a : ℝ) :
    (∫ u in (0 : ℝ)..a, sin u ^ 2 / u) / π ^ 2 ≤ sineKernelIntegral a := by
  rw [sineKernelIntegral_eq]
  exact le_add_of_nonneg_right <| intervalIntegral.integral_nonneg one_le_two fun t ht ↦
    mul_nonneg (sub_nonneg.mpr ht.2) (by positivity)

/-! ### Bounds for the integral of `sin u ^ 2 / u` -/

/-- The function `u ↦ sin u ^ 2 / u` in terms of `Real.sinc`. For `u = 0` both sides vanish. -/
theorem sin_sq_div_eq_sin_mul_sinc (u : ℝ) : sin u ^ 2 / u = sin u * sinc u := by
  obtain rfl | hu := eq_or_ne u 0
  · simp
  · rw [sinc_of_ne_zero hu, sq, mul_div_assoc]

/-- The function `u ↦ sin u ^ 2 / u` is continuous, also at `u = 0`, where it takes the value `0`
by the convention `x / 0 = 0`. -/
theorem continuous_sin_sq_div : Continuous fun u : ℝ ↦ sin u ^ 2 / u := by
  simp_rw [sin_sq_div_eq_sin_mul_sinc]
  fun_prop

/-- A lower bound for the integral of `sin u ^ 2 / u` over the interval `[k * π, (k + 1) * π]`:
on this interval `1 / u` is at least `1 / ((k + 1) * π)`, and the integral of `sin u ^ 2` equals
`π / 2`. -/
theorem one_div_le_integral_sin_sq_div (k : ℕ) :
    1 / (2 * (k + 1 : ℝ)) ≤ ∫ u in (k * π)..((k + 1) * π), sin u ^ 2 / u := by
  have hle : (k : ℝ) * π ≤ (k + 1) * π := mul_le_mul_of_nonneg_right (lt_add_one _).le pi_pos.le
  have hs : sin ((k + 1) * π) = 0 := mod_cast sin_nat_mul_pi (k + 1)
  calc 1 / (2 * (k + 1 : ℝ))
    _ = ∫ u in (k * π)..((k + 1) * π), sin u ^ 2 / ((k + 1) * π) := by
      rw [intervalIntegral.integral_div, integral_sin_sq, sin_nat_mul_pi, hs]
      field_simp
      ring
    _ ≤ ∫ u in (k * π)..((k + 1) * π), sin u ^ 2 / u := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hle
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_sin_sq_div.intervalIntegrable _ _) fun u hu ↦ ?_
      have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu.1
      exact div_le_div_of_nonneg_left (sq_nonneg _) hu0 hu.2.le

/-- The integral of `sin u ^ 2 / u` over `[0, a]` is at least half of the `n`-th harmonic number
whenever `n * π ≤ a`. -/
theorem harmonic_div_two_le_integral_sin_sq_div {n : ℕ} {a : ℝ} (h : n * π ≤ a) :
    (harmonic n : ℝ) / 2 ≤ ∫ u in (0 : ℝ)..a, sin u ^ 2 / u := by
  have hc : Continuous fun u : ℝ ↦ sin u ^ 2 / u := continuous_sin_sq_div
  calc (harmonic n : ℝ) / 2
    _ = ∑ k ∈ Finset.range n, 1 / (2 * (k + 1 : ℝ)) := by
      rw [harmonic, Rat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      field_simp
    _ ≤ ∑ k ∈ Finset.range n, ∫ u in (k * π)..((k + 1 : ℕ) * π), sin u ^ 2 / u :=
      Finset.sum_le_sum fun k _ ↦ mod_cast one_div_le_integral_sin_sq_div k
    _ = ∫ u in ((0 : ℕ) * π)..(n * π), sin u ^ 2 / u :=
      intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ k * π)
        fun k _ ↦ hc.intervalIntegrable _ _
    _ ≤ ∫ u in (0 : ℝ)..a, sin u ^ 2 / u := by
      rw [Nat.cast_zero, zero_mul]
      exact intervalIntegral.integral_mono_interval le_rfl (by positivity) h
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          div_nonneg (sq_nonneg _) hu.1.le) (hc.intervalIntegrable _ _)

/-- A logarithmic lower bound for the integral of `sin u ^ 2 / u` over `[0, a]`. -/
theorem log_div_pi_div_two_le_integral_sin_sq_div {a : ℝ} (ha : 0 ≤ a) :
    log (a / π) / 2 ≤ ∫ u in (0 : ℝ)..a, sin u ^ 2 / u := by
  have h0 : 0 ≤ a / π := div_nonneg ha pi_pos.le
  exact (div_le_div_of_nonneg_right (log_le_harmonic_floor _ h0) zero_le_two).trans
    (harmonic_div_two_le_integral_sin_sq_div ((le_div_iff₀ pi_pos).mp (Nat.floor_le h0)))

/-- The lower bound for the integral of `sin u ^ 2 / u` over `[0, a]` behind Lemma A.3.2. -/
theorem log_div_four_le_integral_sin_sq_div {a : ℝ} (ha : 8 ≤ a) :
    log a / 4 ≤ ∫ u in (0 : ℝ)..a, sin u ^ 2 / u := by
  have ha0 : 0 < a := by linarith
  obtain h | h := le_total a 16
  · -- For `a ≤ 16` we use `2 * π ≤ a`, `harmonic 2 = 3 / 2` and `log a ≤ log 16 ≤ 3`.
    have hπa : ((2 : ℕ) : ℝ) * π ≤ a := by
      push_cast
      linarith [pi_le_four]
    have h1 := harmonic_div_two_le_integral_sin_sq_div hπa
    have h2 : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic, Finset.sum_range_succ]
    have h3 : log a ≤ 3 :=
      calc log a
        _ ≤ log (2 ^ 4) := log_le_log ha0 (by linarith)
        _ = 4 * log 2 := by rw [log_pow, Nat.cast_ofNat]
        _ ≤ 3 := by linarith [log_two_lt_d9]
    linarith
  · -- For `16 ≤ a` we use `π ^ 2 ≤ a`, that is, `log π ≤ log a / 2`.
    have h1 := log_div_pi_div_two_le_integral_sin_sq_div ha0.le
    rw [log_div ha0.ne' pi_ne_zero] at h1
    have h2 : 2 * log π ≤ log a :=
      calc 2 * log π
        _ = log (π ^ 2) := by rw [log_pow, Nat.cast_ofNat]
        _ ≤ log a := log_le_log (by positivity) (by nlinarith [pi_le_four, pi_pos])
    linarith

/-- An upper bound for the integral of `sin u ^ 2 / u` over `[0, a]`, obtained from
`sin u ^ 2 ≤ u ^ 2` on `[0, 1]` and from `sin u ^ 2 ≤ 1` on `[1, a]`. -/
theorem integral_sin_sq_div_le_half_add_log {a : ℝ} (ha : 1 ≤ a) :
    ∫ u in (0 : ℝ)..a, sin u ^ 2 / u ≤ 1 / 2 + log a := by
  have hc : Continuous fun u : ℝ ↦ sin u ^ 2 / u := continuous_sin_sq_div
  have h0 : (0 : ℝ) ∉ uIcc 1 a := notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans_le ha)
  have h1 : ∫ u in (0 : ℝ)..1, sin u ^ 2 / u ≤ ∫ u in (0 : ℝ)..1, u := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hc.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _) fun u hu ↦ ?_
    rw [div_le_iff₀ hu.1, ← sq]
    exact sin_sq_le_sq
  have h2 : ∫ u in (1 : ℝ)..a, sin u ^ 2 / u ≤ ∫ u in (1 : ℝ)..a, u⁻¹ := by
    refine intervalIntegral.integral_mono_on ha (hc.intervalIntegrable _ _)
      (intervalIntegrable_inv_iff.mpr (.inr h0)) fun u hu ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (zero_le_one.trans hu.1)) (sin_sq_le_one u)
  rw [integral_id] at h1
  rw [integral_inv h0, div_one] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 a)]
  linarith

/-! ### Bounds for the double integral -/

/-- **Lemma A.3.2** of the thesis with the corrected constant `1 / (4 * π ^ 2)`: the function
`sineKernelIntegral` grows at least logarithmically. The thesis states this bound with the
constant `1 / 4`, which is not correct, see `sineKernelIntegral_lt_log_div_four`. -/
theorem log_div_le_sineKernelIntegral {a : ℝ} (ha : 8 ≤ a) :
    log a / (4 * π ^ 2) ≤ sineKernelIntegral a :=
  calc log a / (4 * π ^ 2)
    _ = log a / 4 / π ^ 2 := by rw [div_div]
    _ ≤ (∫ u in (0 : ℝ)..a, sin u ^ 2 / u) / π ^ 2 := by
      gcongr
      exact log_div_four_le_integral_sin_sq_div ha
    _ ≤ sineKernelIntegral a := integral_sin_sq_div_div_le_sineKernelIntegral a

/-- The function `sineKernelIntegral` grows at most logarithmically. -/
theorem sineKernelIntegral_le_one_add_log_div {a : ℝ} (ha : 1 ≤ a) :
    sineKernelIntegral a ≤ (1 + log a) / π ^ 2 := by
  have hint : IntervalIntegrable
      (fun t ↦ (2 - t) * (sin (a * t) ^ 2 / (π ^ 2 * t ^ 2))) volume 1 2 := by
    have hc : Continuous fun t ↦ (2 - t) * (a ^ 2 / π ^ 2 * sinc (a * t) ^ 2) := by fun_prop
    refine (hc.intervalIntegrable 1 2).congr fun t ht ↦ ?_
    rw [uIoc_of_le one_le_two] at ht
    rw [sin_sq_div_sq_eq_sinc_sq a (by linarith [ht.1])]
  -- The contribution of `1 ≤ x - y` is bounded, since the integrand is at most `1 / π ^ 2` there.
  have h2 : ∫ t in (1 : ℝ)..2, (2 - t) * (sin (a * t) ^ 2 / (π ^ 2 * t ^ 2)) ≤
      ∫ t in (1 : ℝ)..2, (2 - t) / π ^ 2 := by
    refine intervalIntegral.integral_mono_on one_le_two hint
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
    rw [← mul_one_div (2 - t)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    exact div_le_div₀ zero_le_one (sin_sq_le_one _) (by positivity)
      (le_mul_of_one_le_right (sq_nonneg π) (one_le_pow₀ ht.1))
  have h3 : ∫ t in (1 : ℝ)..2, (2 - t) / π ^ 2 = 1 / 2 / π ^ 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun t ↦ t),
      integral_id]
    norm_num
  calc sineKernelIntegral a
    _ = (∫ u in (0 : ℝ)..a, sin u ^ 2 / u) / π ^ 2 +
        ∫ t in (1 : ℝ)..2, (2 - t) * (sin (a * t) ^ 2 / (π ^ 2 * t ^ 2)) :=
      sineKernelIntegral_eq a
    _ ≤ (1 / 2 + log a) / π ^ 2 + 1 / 2 / π ^ 2 :=
      add_le_add (div_le_div_of_nonneg_right (integral_sin_sq_div_le_half_add_log ha)
        (sq_nonneg π)) (h2.trans_eq h3)
    _ = (1 + log a) / π ^ 2 := by ring

/-- The inequality `log a / 4 ≤ sineKernelIntegral a`, which is stated in Lemma A.3.2 of the
thesis, fails for every `8 ≤ a`. See `log_div_le_sineKernelIntegral` for the corrected
statement. -/
theorem sineKernelIntegral_lt_log_div_four {a : ℝ} (ha : 8 ≤ a) :
    sineKernelIntegral a < log a / 4 := by
  have h1 : 1 ≤ log a := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_three]
  have hπ : 9 < π ^ 2 := by nlinarith [pi_gt_three]
  calc sineKernelIntegral a
    _ ≤ (1 + log a) / π ^ 2 := sineKernelIntegral_le_one_add_log_div (by linarith)
    _ < log a / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hπ).le]

end EnhancedAreaLaws
