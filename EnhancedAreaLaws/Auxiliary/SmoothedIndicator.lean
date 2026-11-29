/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Gaussian-smoothed indicator function `f_l`

This file studies the function `f_l` of equation (4.5) of the thesis,
`f_l x = π ^ (-1/2) * ∫ ξ in -l..l, exp (-(ξ - x) ^ 2)`,
the convolution of the indicator function of the interval `[-l, l]` with the normalized Gaussian
`x ↦ π ^ (-1/2) * exp (-x ^ 2)`. It collects the elementary properties of `f_l` which are used in
Chapter 4 and in Appendix A of the thesis (Lemma A.1.1, Lemma A.1.2 and Lemma A.3.1).

## Main definitions

* `EnhancedAreaLaws.smoothedIndicator`: the function `f_l`, as a function of `l` and `x`.

## Main statements

* `EnhancedAreaLaws.smoothedIndicator_nonneg`, `EnhancedAreaLaws.smoothedIndicator_lt_one`:
  we have `0 ≤ f_l x < 1` for `0 ≤ l`.
* `EnhancedAreaLaws.smoothedIndicator_left_strictMono`: `l ↦ f_l x` is strictly increasing.
* `EnhancedAreaLaws.integral_smoothedIndicator`: `∫ x, f_l x = 2 * l`.
* `EnhancedAreaLaws.integral_smoothedIndicator_sq_le`: `∫ x, f_l x ^ 2 ≤ 2 * l` for `0 ≤ l`.
* `EnhancedAreaLaws.hasDerivAt_smoothedIndicator`: the derivative of `f_l` at `x` is
  `π ^ (-1/2) * (exp (-(l + x) ^ 2) - exp (-(l - x) ^ 2))`.
* `EnhancedAreaLaws.contDiff_smoothedIndicator`: `f_l` is smooth, and even real-analytic.
* `EnhancedAreaLaws.exp_neg_sub_sq_le_of_abs_le`, `EnhancedAreaLaws.smoothedIndicator_add_le`:
  Lemma A.3.1 (i) and (ii).
* `EnhancedAreaLaws.abs_smoothedIndicator_sub_indicator_le`: the Gaussian bound
  `|f_l x - 1_{[-l, l]} x| ≤ exp (-(|x| - l) ^ 2)` for `0 ≤ l`.
* `EnhancedAreaLaws.iInter_Icc_neg_sub_sub_of_finite`: Lemma A.1.2.
* `EnhancedAreaLaws.tsum_abs_smoothedIndicator_sub_indicator_le`: estimate (A.9).

## Implementation notes

The definition makes sense for all real `l`, and we have
`smoothedIndicator (-l) x = -smoothedIndicator l x`. Statements are therefore proved without the
assumption `0 ≤ l` whenever they hold without it.

Several proofs go through the Gaussian tail integrals `∫ t in Ioi a, exp (-t ^ 2)`, see
`EnhancedAreaLaws.smoothedIndicator_eq_integral_Ioi_sub` and
`EnhancedAreaLaws.one_sub_smoothedIndicator`.
-/

@[expose] public section

open MeasureTheory Set Real

open scoped Convolution

namespace EnhancedAreaLaws

/-! ### Gaussian integrals over half-lines -/

theorem continuous_exp_neg_sq : Continuous fun t : ℝ ↦ exp (-t ^ 2) := by fun_prop

theorem integrable_exp_neg_sq : Integrable fun t : ℝ ↦ exp (-t ^ 2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

theorem integral_exp_neg_sq : ∫ t : ℝ, exp (-t ^ 2) = √π := by
  simpa using integral_gaussian 1

theorem integral_Ioi_exp_neg_sq_pos (a : ℝ) : 0 < ∫ t in Ioi a, exp (-t ^ 2) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦ (exp_pos _).le)
    integrable_exp_neg_sq.integrableOn]
  have : Function.support (fun t : ℝ ↦ exp (-t ^ 2)) = univ :=
    eq_univ_of_forall fun t ↦ (exp_pos _).ne'
  simp [this]

theorem integral_Ioi_exp_neg_sq_add_integral_Ioi_neg (a : ℝ) :
    (∫ t in Ioi a, exp (-t ^ 2)) + ∫ t in Ioi (-a), exp (-t ^ 2) = √π := by
  have h : ∫ t in Iic a, exp (-t ^ 2) = ∫ t in Ioi (-a), exp (-t ^ 2) := by
    rw [← integral_comp_neg_Iic]
    simp only [neg_sq]
  rw [← h, add_comm, intervalIntegral.integral_Iic_add_Ioi integrable_exp_neg_sq.integrableOn
    integrable_exp_neg_sq.integrableOn, integral_exp_neg_sq]

/-- The Gaussian tail bound `∫ t in Ioi a, exp (-t ^ 2) ≤ √π / 2 * exp (-a ^ 2)` for `0 ≤ a`. -/
theorem integral_Ioi_exp_neg_sq_le {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, exp (-t ^ 2) ≤ √π / 2 * exp (-a ^ 2) := by
  have h₁ : ∫ t in Ioi a, exp (-(t - a) ^ 2) = √π / 2 := by
    have h := (measurePreserving_sub_right volume a).setIntegral_preimage_emb
      (measurableEmbedding_subRight a) (fun s ↦ exp (-s ^ 2)) (Ioi 0)
    simp only [preimage_sub_const_Ioi, zero_add] at h
    rw [h]
    simpa using integral_gaussian_Ioi 1
  calc ∫ t in Ioi a, exp (-t ^ 2)
    _ ≤ ∫ t in Ioi a, exp (-a ^ 2) * exp (-(t - a) ^ 2) := by
      refine setIntegral_mono_on integrable_exp_neg_sq.integrableOn
        ((integrable_exp_neg_sq.comp_sub_right a).const_mul _).integrableOn measurableSet_Ioi
        fun t ht ↦ ?_
      rw [← exp_add, exp_le_exp]
      nlinarith [mul_nonneg ha (sub_nonneg.2 (le_of_lt ht))]
    _ = √π / 2 * exp (-a ^ 2) := by rw [MeasureTheory.integral_const_mul, h₁, mul_comm]

/-- The primitive `u ↦ ∫ t in 0..u, exp (-t ^ 2)` of the Gaussian is real-analytic. -/
theorem analyticAt_integral_exp_neg_sq (u : ℝ) :
    AnalyticAt ℝ (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, exp (-t ^ 2)) u := by
  obtain ⟨g, hg⟩ : Complex.IsExactOn (fun z : ℂ ↦ Complex.exp (-z ^ 2)) univ :=
    Differentiable.isExactOn_univ (by fun_prop)
  have hg' : Differentiable ℂ g := fun z ↦ (hg z (mem_univ z)).differentiableAt
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (g t).re) (exp (-t ^ 2)) t := by
    have h := (hg t (mem_univ _)).real_of_complex
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp] using h
  have h : (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, exp (-t ^ 2)) =
      fun u : ℝ ↦ (g u).re - (g (0 : ℝ)).re := by
    ext u
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (continuous_exp_neg_sq.intervalIntegrable _ _)
  rw [h]
  exact (hg'.analyticAt u).re_ofReal.sub analyticAt_const

/-! ### Definition and basic properties -/

/-- The Gaussian-smoothed indicator function `f_l` of the interval `[-l, l]`, equation (4.5):
`f_l x = π ^ (-1/2) * ∫ ξ in -l..l, exp (-(ξ - x) ^ 2)`. -/
noncomputable def smoothedIndicator (l x : ℝ) : ℝ :=
  (√π)⁻¹ * ∫ ξ in -l..l, Real.exp (-(ξ - x) ^ 2)

/-- `f_l` written as an integral of the Gaussian over the shifted interval `[-l - x, l - x]`. -/
theorem smoothedIndicator_eq_integral_exp_neg_sq (l x : ℝ) :
    smoothedIndicator l x = (√π)⁻¹ * ∫ ξ in (-l - x)..(l - x), exp (-ξ ^ 2) := by
  rw [smoothedIndicator, intervalIntegral.integral_comp_sub_right fun ξ ↦ exp (-ξ ^ 2)]

/-- `f_l` written in terms of the primitive `u ↦ ∫ t in 0..u, exp (-t ^ 2)` of the Gaussian. -/
theorem smoothedIndicator_eq_integral_sub_integral (l x : ℝ) :
    smoothedIndicator l x = (√π)⁻¹ *
      ((∫ t in (0 : ℝ)..(l - x), exp (-t ^ 2)) - ∫ t in (0 : ℝ)..(-l - x), exp (-t ^ 2)) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ exp (-t ^ 2)) volume a b :=
    continuous_exp_neg_sq.intervalIntegrable a b
  rw [smoothedIndicator_eq_integral_exp_neg_sq,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- `f_l` is the convolution of the indicator function of `[-l, l]` with the normalized
Gaussian. -/
theorem smoothedIndicator_eq_integral_indicator {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    smoothedIndicator l x =
      (√π)⁻¹ * ∫ ξ, (Icc (-l) l).indicator 1 ξ * exp (-(x - ξ) ^ 2) := by
  rw [smoothedIndicator, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 2 with ξ
  by_cases h : ξ ∈ Icc (-l) l <;> simp [h, sub_sq_comm x ξ]

@[simp]
theorem smoothedIndicator_zero_left (x : ℝ) : smoothedIndicator 0 x = 0 := by
  simp [smoothedIndicator]

@[simp]
theorem smoothedIndicator_neg_left (l x : ℝ) :
    smoothedIndicator (-l) x = -smoothedIndicator l x := by
  rw [smoothedIndicator, neg_neg, intervalIntegral.integral_symm, mul_neg, smoothedIndicator]

/-- `f_l` is an even function. -/
@[simp]
theorem smoothedIndicator_neg_right (l x : ℝ) :
    smoothedIndicator l (-x) = smoothedIndicator l x := by
  have h := intervalIntegral.integral_comp_neg (a := -l) (b := l) fun ξ ↦ exp (-(ξ - x) ^ 2)
  rw [neg_neg] at h
  rw [smoothedIndicator, smoothedIndicator, ← h]
  congr! 4 with ξ
  ring

@[simp]
theorem smoothedIndicator_abs_right (l x : ℝ) :
    smoothedIndicator l |x| = smoothedIndicator l x := by
  rcases abs_choice x with h | h <;> simp [h]

/-- `f_l x` is strictly increasing in `l`. -/
theorem smoothedIndicator_left_strictMono (x : ℝ) : StrictMono fun l ↦ smoothedIndicator l x := by
  intro l₁ l₂ h
  have hi (a b : ℝ) : IntervalIntegrable (fun ξ : ℝ ↦ exp (-(ξ - x) ^ 2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have h₁ : 0 < ∫ ξ in -l₂..-l₁, exp (-(ξ - x) ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos (hi _ _) (fun _ ↦ exp_pos _) (neg_lt_neg h)
  have h₂ : 0 < ∫ ξ in l₁..l₂, exp (-(ξ - x) ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos (hi _ _) (fun _ ↦ exp_pos _) h
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (hi (-l₂) (-l₁)) (hi (-l₁) l₁)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (hi (-l₂) l₁) (hi l₁ l₂)
  simp only [smoothedIndicator]
  gcongr
  linarith

theorem smoothedIndicator_left_mono (x : ℝ) : Monotone fun l ↦ smoothedIndicator l x :=
  (smoothedIndicator_left_strictMono x).monotone

@[gcongr]
theorem smoothedIndicator_le_smoothedIndicator_left {l₁ l₂ : ℝ} (h : l₁ ≤ l₂) (x : ℝ) :
    smoothedIndicator l₁ x ≤ smoothedIndicator l₂ x :=
  smoothedIndicator_left_mono x h

@[gcongr]
theorem smoothedIndicator_lt_smoothedIndicator_left {l₁ l₂ : ℝ} (h : l₁ < l₂) (x : ℝ) :
    smoothedIndicator l₁ x < smoothedIndicator l₂ x :=
  smoothedIndicator_left_strictMono x h

@[simp]
theorem smoothedIndicator_pos_iff {l x : ℝ} : 0 < smoothedIndicator l x ↔ 0 < l := by
  simpa using (smoothedIndicator_left_strictMono x).lt_iff_lt (a := 0) (b := l)

@[simp]
theorem smoothedIndicator_nonneg_iff {l x : ℝ} : 0 ≤ smoothedIndicator l x ↔ 0 ≤ l := by
  simpa using (smoothedIndicator_left_strictMono x).le_iff_le (a := 0) (b := l)

theorem smoothedIndicator_pos {l : ℝ} (hl : 0 < l) (x : ℝ) : 0 < smoothedIndicator l x :=
  smoothedIndicator_pos_iff.2 hl

theorem smoothedIndicator_nonneg {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : 0 ≤ smoothedIndicator l x :=
  smoothedIndicator_nonneg_iff.2 hl

/-! ### Representation through Gaussian tails -/

/-- `f_l` as a difference of two Gaussian tail integrals. -/
theorem smoothedIndicator_eq_integral_Ioi_sub (l x : ℝ) :
    smoothedIndicator l x =
      (√π)⁻¹ * ((∫ t in Ioi (x - l), exp (-t ^ 2)) - ∫ t in Ioi (x + l), exp (-t ^ 2)) := by
  rw [smoothedIndicator_eq_integral_exp_neg_sq, ← intervalIntegral.integral_Ioi_sub_Ioi'
    integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn,
    show -l - x = -(x + l) by ring, show l - x = -(x - l) by ring]
  linear_combination (√π)⁻¹ * (integral_Ioi_exp_neg_sq_add_integral_Ioi_neg (x + l) -
    integral_Ioi_exp_neg_sq_add_integral_Ioi_neg (x - l))

/-- `1 - f_l` as a sum of two Gaussian tail integrals. -/
theorem one_sub_smoothedIndicator (l x : ℝ) :
    1 - smoothedIndicator l x =
      (√π)⁻¹ * ((∫ t in Ioi (l - x), exp (-t ^ 2)) + ∫ t in Ioi (l + x), exp (-t ^ 2)) := by
  have hπ : (√π)⁻¹ * √π = 1 := inv_mul_cancel₀ (by positivity)
  rw [smoothedIndicator_eq_integral_Ioi_sub, add_comm l x, show l - x = -(x - l) by ring]
  linear_combination -(√π)⁻¹ * integral_Ioi_exp_neg_sq_add_integral_Ioi_neg (x - l) - hπ

theorem smoothedIndicator_lt_one (l x : ℝ) : smoothedIndicator l x < 1 := by
  rw [← sub_pos, one_sub_smoothedIndicator]
  have h₁ := integral_Ioi_exp_neg_sq_pos (l - x)
  have h₂ := integral_Ioi_exp_neg_sq_pos (l + x)
  positivity

theorem smoothedIndicator_le_one (l x : ℝ) : smoothedIndicator l x ≤ 1 :=
  (smoothedIndicator_lt_one l x).le

theorem abs_smoothedIndicator_lt_one (l x : ℝ) : |smoothedIndicator l x| < 1 := by
  have h := smoothedIndicator_lt_one (-l) x
  rw [smoothedIndicator_neg_left] at h
  exact abs_lt.2 ⟨by linarith, smoothedIndicator_lt_one l x⟩

/-! ### The integral of `f_l` -/

/-- `f_l` is the convolution of the indicator function of `[-l, l]` with the normalized
Gaussian, stated in terms of `MeasureTheory.convolution`. -/
theorem smoothedIndicator_eq_convolution {l : ℝ} (hl : 0 ≤ l) :
    smoothedIndicator l = fun x ↦ (√π)⁻¹ *
      ((Icc (-l) l).indicator (1 : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        fun t ↦ exp (-t ^ 2)) x := by
  ext x
  rw [smoothedIndicator_eq_integral_indicator hl, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']

theorem integrable_smoothedIndicator (l : ℝ) : Integrable (smoothedIndicator l) := by
  wlog hl : 0 ≤ l generalizing l
  · convert (this (-l) (by linarith)).neg using 1
    ext x
    simp
  rw [smoothedIndicator_eq_convolution hl]
  exact ((continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
    ).integrable_convolution _ integrable_exp_neg_sq).const_mul _

/-- The integral of `f_l` is the length `2 * l` of the interval `[-l, l]`. -/
theorem integral_smoothedIndicator (l : ℝ) : ∫ x, smoothedIndicator l x = 2 * l := by
  wlog hl : 0 ≤ l generalizing l
  · have h := this (-l) (by linarith)
    simp only [smoothedIndicator_neg_left, integral_neg] at h
    linarith
  rw [smoothedIndicator_eq_convolution hl, MeasureTheory.integral_const_mul,
    integral_convolution _ (continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc)
      integrable_exp_neg_sq, integral_indicator measurableSet_Icc, integral_exp_neg_sq]
  simp only [ContinuousLinearMap.mul_apply', Pi.one_apply, integral_const, MeasurableSet.univ,
    measureReal_restrict_apply, univ_inter, volume_real_Icc, smul_eq_mul, mul_one]
  rw [max_eq_left (by linarith)]
  field_simp
  ring

theorem integrable_smoothedIndicator_sq (l : ℝ) :
    Integrable fun x ↦ smoothedIndicator l x ^ 2 := by
  refine (integrable_smoothedIndicator l).abs.mono'
    ((integrable_smoothedIndicator l).aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_pow, norm_eq_abs]
  nlinarith [abs_nonneg (smoothedIndicator l x), abs_smoothedIndicator_lt_one l x]

/-- The `L²`-norm of `f_l` is controlled by its integral, see below (4.25) in the thesis. -/
theorem integral_smoothedIndicator_sq_le {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, smoothedIndicator l x ^ 2 ≤ 2 * l := by
  rw [← integral_smoothedIndicator l]
  refine integral_mono (integrable_smoothedIndicator_sq l) (integrable_smoothedIndicator l)
    fun x ↦ ?_
  have h₀ := smoothedIndicator_nonneg hl x
  have h₁ := smoothedIndicator_le_one l x
  change smoothedIndicator l x ^ 2 ≤ smoothedIndicator l x
  nlinarith

/-! ### Regularity of `f_l` -/

/-- The derivative of `f_l`. -/
theorem hasDerivAt_smoothedIndicator (l x : ℝ) :
    HasDerivAt (smoothedIndicator l)
      ((√π)⁻¹ * (exp (-(l + x) ^ 2) - exp (-(l - x) ^ 2))) x := by
  have hF (u : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, exp (-t ^ 2)) (exp (-u ^ 2)) u :=
    (continuous_exp_neg_sq.integral_hasStrictDerivAt 0 u).hasDerivAt
  have h₁ : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..(l - x), exp (-t ^ 2))
      (exp (-(l - x) ^ 2) * -1) x :=
    (hF (l - x)).comp x ((hasDerivAt_id' x).const_sub l)
  have h₂ : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..(-l - x), exp (-t ^ 2))
      (exp (-(-l - x) ^ 2) * -1) x :=
    (hF (-l - x)).comp x ((hasDerivAt_id' x).const_sub (-l))
  convert (h₁.sub h₂).const_mul (√π)⁻¹ using 1
  · ext y
    rw [smoothedIndicator_eq_integral_sub_integral, Pi.sub_apply]
  · rw [show (-l - x) ^ 2 = (l + x) ^ 2 by ring]
    ring

@[simp]
theorem deriv_smoothedIndicator (l : ℝ) :
    deriv (smoothedIndicator l) =
      fun x ↦ (√π)⁻¹ * (exp (-(l + x) ^ 2) - exp (-(l - x) ^ 2)) :=
  funext fun x ↦ (hasDerivAt_smoothedIndicator l x).deriv

theorem differentiable_smoothedIndicator (l : ℝ) : Differentiable ℝ (smoothedIndicator l) :=
  fun x ↦ (hasDerivAt_smoothedIndicator l x).differentiableAt

@[fun_prop]
theorem continuous_smoothedIndicator (l : ℝ) : Continuous (smoothedIndicator l) :=
  (differentiable_smoothedIndicator l).continuous

/-- `f_l` is real-analytic. -/
theorem analyticAt_smoothedIndicator (l x : ℝ) : AnalyticAt ℝ (smoothedIndicator l) x := by
  have h₁ : AnalyticAt ℝ (fun x ↦ ∫ t in (0 : ℝ)..(l - x), exp (-t ^ 2)) x :=
    (analyticAt_integral_exp_neg_sq (l - x)).comp (f := fun x ↦ l - x) (by fun_prop)
  have h₂ : AnalyticAt ℝ (fun x ↦ ∫ t in (0 : ℝ)..(-l - x), exp (-t ^ 2)) x :=
    (analyticAt_integral_exp_neg_sq (-l - x)).comp (f := fun x ↦ -l - x) (by fun_prop)
  rw [funext (smoothedIndicator_eq_integral_sub_integral l)]
  exact analyticAt_const.mul (h₁.sub h₂)

/-- `f_l` is smooth. -/
theorem contDiff_smoothedIndicator (l : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smoothedIndicator l) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_smoothedIndicator l x

/-! ### Lemma A.3.1 -/

theorem exp_neg_sub_sq_le (x y : ℝ) :
    exp (-(x - y) ^ 2) ≤ exp (2 * x ^ 2) * exp (-y ^ 2 / 2) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [sq_nonneg (2 * x - y), sq_nonneg x]

/-- **Lemma A.3.1 (i)**: `exp (-(x - y) ^ 2) ≤ exp (2 * r ^ 2) * exp (-y ^ 2 / 2)` for
`|x| ≤ r`. -/
theorem exp_neg_sub_sq_le_of_abs_le {x r : ℝ} (hx : |x| ≤ r) (y : ℝ) :
    exp (-(x - y) ^ 2) ≤ exp (2 * r ^ 2) * exp (-y ^ 2 / 2) := by
  have h : x ^ 2 ≤ r ^ 2 := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
  exact (exp_neg_sub_sq_le x y).trans (by gcongr)

/-- A sharper form of Lemma A.3.1 (ii), with `f_{l / 2}` instead of `f_l` on the right-hand
side. -/
theorem smoothedIndicator_add_le_half {l : ℝ} (hl : 0 ≤ l) (x y : ℝ) :
    smoothedIndicator l (x + y) ≤ 2 * exp (2 * x ^ 2) * smoothedIndicator (l / 2) (y / 2) := by
  have hc₁ : Continuous fun ξ : ℝ ↦ exp (-(ξ - (x + y)) ^ 2) := by fun_prop
  have hc₂ : Continuous fun ξ : ℝ ↦ exp (2 * x ^ 2) * exp (-(ξ / 2 - y / 2) ^ 2) := by fun_prop
  have key : ∫ ξ in -l..l, exp (-(ξ - (x + y)) ^ 2) ≤
      ∫ ξ in -l..l, exp (2 * x ^ 2) * exp (-(ξ / 2 - y / 2) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc₁.intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _) fun ξ _ ↦ ?_
    calc exp (-(ξ - (x + y)) ^ 2)
      _ = exp (-(x - (ξ - y)) ^ 2) := by ring_nf
      _ ≤ exp (2 * x ^ 2) * exp (-(ξ - y) ^ 2 / 2) := exp_neg_sub_sq_le x (ξ - y)
      _ ≤ exp (2 * x ^ 2) * exp (-(ξ / 2 - y / 2) ^ 2) := by
        gcongr
        nlinarith [sq_nonneg (ξ - y)]
  have hsubst : ∫ ξ in -l..l, exp (-(ξ / 2 - y / 2) ^ 2) =
      2 * ∫ η in -(l / 2)..l / 2, exp (-(η - y / 2) ^ 2) := by
    rw [intervalIntegral.integral_comp_div (fun η ↦ exp (-(η - y / 2) ^ 2)) two_ne_zero,
      neg_div, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hsubst] at key
  calc smoothedIndicator l (x + y)
    _ ≤ (√π)⁻¹ * (exp (2 * x ^ 2) * (2 * ∫ η in -(l / 2)..l / 2, exp (-(η - y / 2) ^ 2))) := by
      rw [smoothedIndicator]
      gcongr
    _ = 2 * exp (2 * x ^ 2) * smoothedIndicator (l / 2) (y / 2) := by
      rw [smoothedIndicator]
      ring

/-- **Lemma A.3.1 (ii)**: `f_l (x + y) ≤ 2 * exp (2 * r ^ 2) * f_l (y / 2)` for `|x| ≤ r`. -/
theorem smoothedIndicator_add_le {l x r : ℝ} (hl : 0 ≤ l) (hx : |x| ≤ r) (y : ℝ) :
    smoothedIndicator l (x + y) ≤ 2 * exp (2 * r ^ 2) * smoothedIndicator l (y / 2) := by
  have h : x ^ 2 ≤ r ^ 2 := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
  have h₀ := smoothedIndicator_nonneg (by positivity : 0 ≤ l / 2) (y / 2)
  calc smoothedIndicator l (x + y)
    _ ≤ 2 * exp (2 * x ^ 2) * smoothedIndicator (l / 2) (y / 2) :=
      smoothedIndicator_add_le_half hl x y
    _ ≤ 2 * exp (2 * r ^ 2) * smoothedIndicator l (y / 2) := by
      gcongr
      linarith

/-! ### Comparison of `f_l` with the indicator function of `[-l, l]` -/

theorem smoothedIndicator_le_exp_of_le {l x : ℝ} (h : l ≤ x) :
    smoothedIndicator l x ≤ exp (-(x - l) ^ 2) / 2 := by
  have h₁ := integral_Ioi_exp_neg_sq_le (sub_nonneg.2 h)
  have h₂ := integral_Ioi_exp_neg_sq_pos (x + l)
  calc smoothedIndicator l x
    _ ≤ (√π)⁻¹ * (√π / 2 * exp (-(x - l) ^ 2)) := by
      rw [smoothedIndicator_eq_integral_Ioi_sub]
      gcongr
      linarith
    _ = exp (-(x - l) ^ 2) / 2 := by field_simp

/-- Outside of `[-l, l]`, the function `f_l` is bounded by a Gaussian in the distance to the
interval. -/
theorem smoothedIndicator_le_exp_of_le_abs {l x : ℝ} (h : l ≤ |x|) :
    smoothedIndicator l x ≤ exp (-(|x| - l) ^ 2) / 2 := by
  rw [← smoothedIndicator_abs_right]
  exact smoothedIndicator_le_exp_of_le h

theorem one_sub_smoothedIndicator_le_of_abs_le {l x : ℝ} (h : |x| ≤ l) :
    1 - smoothedIndicator l x ≤ (exp (-(l - x) ^ 2) + exp (-(l + x) ^ 2)) / 2 := by
  have h₁ := integral_Ioi_exp_neg_sq_le (a := l - x) (by linarith [le_abs_self x])
  have h₂ := integral_Ioi_exp_neg_sq_le (a := l + x) (by linarith [neg_abs_le x])
  calc 1 - smoothedIndicator l x
    _ ≤ (√π)⁻¹ * (√π / 2 * exp (-(l - x) ^ 2) + √π / 2 * exp (-(l + x) ^ 2)) := by
      rw [one_sub_smoothedIndicator]
      gcongr
    _ = (exp (-(l - x) ^ 2) + exp (-(l + x) ^ 2)) / 2 := by field_simp

/-- Inside of `[-l, l]`, the function `1 - f_l` is bounded by a Gaussian in the distance to the
boundary of the interval. -/
theorem one_sub_smoothedIndicator_le_exp_of_abs_le {l x : ℝ} (h : |x| ≤ l) :
    1 - smoothedIndicator l x ≤ exp (-(l - |x|) ^ 2) := by
  have h₀ : 0 ≤ l - |x| := sub_nonneg.2 h
  have h₁ : exp (-(l - x) ^ 2) ≤ exp (-(l - |x|) ^ 2) := by
    gcongr
    exact le_abs_self x
  have h₂ : exp (-(l + x) ^ 2) ≤ exp (-(l - |x|) ^ 2) := by
    gcongr
    linarith [neg_abs_le x]
  linarith [one_sub_smoothedIndicator_le_of_abs_le h]

/-- The function `f_l` differs from the indicator function of `[-l, l]` at most by a Gaussian in
the distance to the boundary of the interval. -/
theorem abs_smoothedIndicator_sub_indicator_le {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    |smoothedIndicator l x - (Icc (-l) l).indicator 1 x| ≤ exp (-(|x| - l) ^ 2) := by
  by_cases hx : |x| ≤ l
  · rw [indicator_of_mem (mem_Icc.2 (abs_le.1 hx)), Pi.one_apply, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (smoothedIndicator_le_one l x)), sub_sq_comm]
    exact one_sub_smoothedIndicator_le_exp_of_abs_le hx
  · rw [indicator_of_notMem (fun h ↦ hx (abs_le.2 (mem_Icc.1 h))), sub_zero,
      abs_of_nonneg (smoothedIndicator_nonneg hl x)]
    have h := smoothedIndicator_le_exp_of_le_abs (not_le.1 hx).le
    linarith [exp_pos (-(|x| - l) ^ 2)]

theorem abs_smoothedIndicator_sub_indicator_le_add {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    |smoothedIndicator l x - (Icc (-l) l).indicator 1 x| ≤
      exp (-(x - l) ^ 2) + exp (-(x + l) ^ 2) := by
  refine (abs_smoothedIndicator_sub_indicator_le hl x).trans ?_
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [exp_pos (-(x + l) ^ 2)]
  · rw [show (-x - l) ^ 2 = (x + l) ^ 2 by ring]
    linarith [exp_pos (-(x - l) ^ 2)]

/-! ### Lemma A.1.2 -/

/-- **Lemma A.1.2** for a bounded family `Q`: the intersection of the intervals
`[-l - Q j, l - Q j]` is the interval `[-l - ⨅ j, Q j, l - ⨆ j, Q j]`. -/
theorem iInter_Icc_neg_sub_sub {ι : Sort*} [Nonempty ι] (l : ℝ) {Q : ι → ℝ}
    (hQ : BddBelow (range Q)) (hQ' : BddAbove (range Q)) :
    ⋂ j, Icc (-l - Q j) (l - Q j) = Icc (-l - ⨅ j, Q j) (l - ⨆ j, Q j) := by
  ext x
  simp only [mem_iInter, mem_Icc, forall_and]
  rw [sub_le_comm, le_sub_comm, le_ciInf_iff hQ, ciSup_le_iff hQ']
  simp only [sub_le_comm (c := x), le_sub_comm (a := x)]

/-- **Lemma A.1.2**: for finitely many real numbers `Q j`, the intersection of the intervals
`[-l - Q j, l - Q j]` is the interval `[-l - ⨅ j, Q j, l - ⨆ j, Q j]` between the shifted
minimum and maximum of the `Q j`. -/
theorem iInter_Icc_neg_sub_sub_of_finite {ι : Sort*} [Nonempty ι] [Finite ι] (l : ℝ)
    (Q : ι → ℝ) :
    ⋂ j, Icc (-l - Q j) (l - Q j) = Icc (-l - ⨅ j, Q j) (l - ⨆ j, Q j) :=
  iInter_Icc_neg_sub_sub l (Finite.bddBelow_range Q) (Finite.bddAbove_range Q)

/-! ### Gaussian sums over lattices and estimate (A.9) -/

theorem summable_exp_neg_mul_int_sq_div_two {α : ℝ} (hα : α ≠ 0) :
    Summable fun n : ℤ ↦ exp (-(α * n) ^ 2 / 2) := by
  have h : Summable fun n : ℕ ↦ exp (-(α * n) ^ 2 / 2) := by
    have h₁ := Real.summable_exp_nat_mul_of_ge (c := -(α ^ 2 / 2))
      (by linarith [sq_pos_of_ne_zero hα]) (f := fun n ↦ (n : ℝ) ^ (2 : ℕ))
      fun n ↦ mod_cast Nat.le_self_pow two_ne_zero n
    convert h₁ using 3 with n
    ring
  apply Summable.of_nat_of_neg <;> simpa [neg_sq] using h

/-- Auxiliary lemma for `summable_exp_neg_add_mul_int_sq` and `tsum_exp_neg_add_mul_int_sq_le`:
reduction of the shift `y` modulo `α`. -/
private theorem exists_int_forall_exp_neg_add_mul_sq_le {α : ℝ} (hα : α ≠ 0) (y : ℝ) :
    ∃ m : ℤ, ∀ n : ℤ, exp (-(y + α * n) ^ 2) ≤
      exp (2 * α ^ 2) * exp (-(α * (n + m : ℤ)) ^ 2 / 2) := by
  refine ⟨⌊y / α⌋, fun n ↦ ?_⟩
  have h₁ : |α * Int.fract (y / α)| ≤ |α| := by
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (y / α))]
    exact mul_le_of_le_one_right (abs_nonneg α) (Int.fract_lt_one _).le
  have h₂ : y + α * n = α * Int.fract (y / α) - -(α * (n + ⌊y / α⌋ : ℤ)) := by
    rw [Int.cast_add, sub_neg_eq_add, mul_add, ← add_assoc, add_right_comm, ← mul_add,
      Int.fract_add_floor, mul_div_cancel₀ _ hα]
  have h := exp_neg_sub_sq_le_of_abs_le h₁ (-(α * (n + ⌊y / α⌋ : ℤ)))
  rwa [← h₂, sq_abs, neg_sq] at h

theorem summable_exp_neg_add_mul_int_sq {α : ℝ} (hα : α ≠ 0) (y : ℝ) :
    Summable fun n : ℤ ↦ exp (-(y + α * n) ^ 2) := by
  obtain ⟨m, hm⟩ := exists_int_forall_exp_neg_add_mul_sq_le hα y
  exact Summable.of_nonneg_of_le (fun n ↦ (exp_pos _).le) hm
    (((Equiv.addRight m).summable_iff.2 (summable_exp_neg_mul_int_sq_div_two hα)).mul_left _)

/-- A bound for Gaussian sums over the shifted lattice `y + α ℤ` which is uniform in the
shift `y`. -/
theorem tsum_exp_neg_add_mul_int_sq_le {α : ℝ} (hα : α ≠ 0) (y : ℝ) :
    ∑' n : ℤ, exp (-(y + α * n) ^ 2) ≤
      exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2) := by
  obtain ⟨m, hm⟩ := exists_int_forall_exp_neg_add_mul_sq_le hα y
  have hs := (Equiv.addRight m).summable_iff.2 (summable_exp_neg_mul_int_sq_div_two hα)
  calc ∑' n : ℤ, exp (-(y + α * n) ^ 2)
    _ ≤ ∑' n : ℤ, exp (2 * α ^ 2) * exp (-(α * (n + m : ℤ)) ^ 2 / 2) :=
      (summable_exp_neg_add_mul_int_sq hα y).tsum_le_tsum hm (hs.mul_left _)
    _ = exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2) := by
      rw [tsum_mul_left, ← (Equiv.addRight m).tsum_eq fun n : ℤ ↦ exp (-(α * n) ^ 2 / 2)]
      simp only [Equiv.coe_addRight]

theorem summable_abs_smoothedIndicator_sub_indicator {α l : ℝ} (hα : α ≠ 0) (hl : 0 ≤ l)
    (x : ℝ) :
    Summable fun n : ℤ ↦
      |smoothedIndicator l (x + α * n) - (Icc (-l) l).indicator 1 (x + α * n)| := by
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
    (fun n ↦ abs_smoothedIndicator_sub_indicator_le_add hl _) ?_
  simp only [add_sub_right_comm x, add_right_comm x]
  exact (summable_exp_neg_add_mul_int_sq hα (x - l)).add
    (summable_exp_neg_add_mul_int_sq hα (x + l))

/-- **Estimate (A.9)**: the sum of `|f_l - 1_{[-l, l]}|` over a shifted lattice `x + α ℤ` is
bounded by a constant which depends only on the lattice spacing `α`. -/
theorem tsum_abs_smoothedIndicator_sub_indicator_le {α l : ℝ} (hα : α ≠ 0) (hl : 0 ≤ l)
    (x : ℝ) :
    ∑' n : ℤ, |smoothedIndicator l (x + α * n) - (Icc (-l) l).indicator 1 (x + α * n)| ≤
      2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2) := by
  have h₁ := summable_exp_neg_add_mul_int_sq hα (x - l)
  have h₂ := summable_exp_neg_add_mul_int_sq hα (x + l)
  calc ∑' n : ℤ, |smoothedIndicator l (x + α * n) - (Icc (-l) l).indicator 1 (x + α * n)|
    _ ≤ ∑' n : ℤ, (exp (-(x - l + α * n) ^ 2) + exp (-(x + l + α * n) ^ 2)) := by
      refine (summable_abs_smoothedIndicator_sub_indicator hα hl x).tsum_le_tsum
        (fun n ↦ ?_) (h₁.add h₂)
      rw [← add_sub_right_comm x, ← add_right_comm x]
      exact abs_smoothedIndicator_sub_indicator_le_add hl _
    _ = (∑' n : ℤ, exp (-(x - l + α * n) ^ 2)) + ∑' n : ℤ, exp (-(x + l + α * n) ^ 2) :=
      h₁.tsum_add h₂
    _ ≤ 2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2) := by
      linarith [tsum_exp_neg_add_mul_int_sq_le hα (x - l),
        tsum_exp_neg_add_mul_int_sq_le hα (x + l)]

/-- **Estimate (A.9)**, existential form: there is a constant depending only on `α` which bounds
the sum of `|f_l - 1_{[-l, l]}|` over the shifted lattice `x + α ℤ`, uniformly in `l` and `x`. -/
theorem exists_forall_tsum_abs_smoothedIndicator_sub_indicator_le {α : ℝ} (hα : α ≠ 0) :
    ∃ C : ℝ, ∀ l x : ℝ, 0 ≤ l →
      ∑' n : ℤ, |smoothedIndicator l (x + α * n) - (Icc (-l) l).indicator 1 (x + α * n)| ≤ C :=
  ⟨_, fun _ x hl ↦ tsum_abs_smoothedIndicator_sub_indicator_le hα hl x⟩

end EnhancedAreaLaws
