/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Preliminaries.SobolevNorms
public import EnhancedAreaLaws.Literature.BirmanSolomyak

/-!
# Bounds of fractional Sobolev norms by Sobolev norms of integer order (thesis, Remark 2.2.2)

This file proves Remark 2.2.2 (ii) of the thesis in the case which is used in the first inequality
of (4.104): for `s ≥ 0` the Sobolev norm `‖u‖_{H^s(I)}` on an interval `I` is bounded by a constant
times the Sobolev norm `‖u‖_{H^(⌊s⌋ + 1)(I)}` of integer order, and the constant does not depend
on the interval `I`.

The main step is the embedding of `H¹(I)` into `H^σ(I)` for `σ ∈ (0, 1)`: for a continuously
differentiable function `u`,
`[u]²_{H^σ(I)} ≤ 4 / σ * ‖u‖²_{L²(I)} + 1 / (1 - σ) * ‖u'‖²_{L²(I)}`.

## Main statements

* `EnhancedAreaLaws.slobodeckijSeminorm_sq_le`: the bound of the Sobolev-Slobodeckij seminorm of
  order `σ ∈ (0, 1)` by the `H¹` norm which is stated above.
* `EnhancedAreaLaws.sobolevNorm_sq_le_of_natFloor_ne`: for non-integer `s ≥ 0` with `m = ⌊s⌋` and
  `σ = s - m`, `‖u‖²_{H^s(I)} ≤ (1 + 4 / σ + 1 / (1 - σ)) ‖u‖²_{H^(m + 1)(I)}`.
* `EnhancedAreaLaws.exists_forall_sobolevNorm_le`: `‖u‖_{H^s(I)} ≤ C ‖u‖_{H^(⌊s⌋ + 1)(I)}` for
  `s ≥ 0`, with a constant `C` which depends only on `s`.
* `EnhancedAreaLaws.exists_forall_kernelSobolevNorm_le`: the corresponding bound of the kernel
  norm `N_γ` of (2.58).

## Implementation notes

* Proof of the seminorm bound: by the substitution `y = x + r` and Tonelli's theorem,
  `[u]²_{H^σ(I)} = ∫ D(r) / |r| ^ (1 + 2σ) dr`, where `D(r)` is the integral of
  `|u (x + r) - u x|²` over all `x ∈ I` with `x + r ∈ I`. The fundamental theorem of calculus
  and the Cauchy-Schwarz inequality give `D(r) ≤ r² ‖u'‖²_{L²(I)}`, which is used for `|r| ≤ 1`,
  and the triangle inequality gives `D(r) ≤ 4 ‖u‖²_{L²(I)}`, which is used for `|r| > 1`.
* Remark 2.2.2 (ii) of the thesis states the bound (2.55) with a constant `C = C(I)` which depends
  on the interval, whereas the application in (4.104) needs a constant which is uniform in the
  interval. The argument which is given here yields a constant which does not depend on the
  interval at all.
* The hypothesis `0 ≤ s` cannot be dropped: for `s < 0` the definition of `sobolevNorm s` contains
  the seminorm `slobodeckijSeminorm s` of negative order, which is not bounded by the `H¹` norm
  uniformly in the interval (consider `u x = x` on the intervals `[0, L]` with `L → ∞`).
* The functions are assumed to be continuously differentiable (of the respective order) on the
  whole real line, in accordance with the definition of `sobolevNorm` through classical
  derivatives.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace EnhancedAreaLaws

/-! ### Integrals of powers -/

private theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The integral of a function over the real line is the sum of the integrals of the function and
of its reflection over the positive half-line. -/
private theorem lintegral_eq_lintegral_Ioi_add_lintegral_Ioi_neg (f : ℝ → ℝ≥0∞) :
    ∫⁻ r, f r = (∫⁻ r in Ioi 0, f r) + ∫⁻ r in Ioi 0, f (-r) := by
  rw [← lintegral_add_compl f (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi,
    ← setLIntegral_congr Iio_ae_eq_Iic]
  congr 1
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding f (Iio 0)
  simpa using h.symm

private theorem lintegral_Ioc_ofReal_rpow {p : ℝ} (hp : -1 < p) :
    ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (1 / (p + 1)) := by
  have hi : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ Real.rpow_nonneg hr.1.le p),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

private theorem lintegral_Ioi_ofReal_rpow {p : ℝ} (hp : p < -1) :
    ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ p) = ENNReal.ofReal (-1 / (p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp one_pos)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
      Real.rpow_nonneg (zero_le_one.trans (le_of_lt hr)) p),
    integral_Ioi_rpow_of_lt hp one_pos, Real.one_rpow]

/-- If `Φ r ≤ |r| ^ p * c₁` and `Φ r ≤ |r| ^ q * c₂` for all `r ≠ 0`, where `q < -1 < p`, then the
integral of `Φ` over the real line is at most `2 / (p + 1) * c₁ + (-2 / (q + 1)) * c₂`: the first
bound is used for `|r| ≤ 1` and the second one for `|r| > 1`. -/
private theorem lintegral_le_of_forall_le_rpow_mul {Φ : ℝ → ℝ≥0∞} {p q : ℝ} (hp : -1 < p)
    (hq : q < -1) {c₁ c₂ : ℝ≥0∞} (h₁ : ∀ r : ℝ, r ≠ 0 → Φ r ≤ ENNReal.ofReal (|r| ^ p) * c₁)
    (h₂ : ∀ r : ℝ, r ≠ 0 → Φ r ≤ ENNReal.ofReal (|r| ^ q) * c₂) :
    ∫⁻ r, Φ r ≤ ENNReal.ofReal (2 / (p + 1)) * c₁ + ENNReal.ofReal (-2 / (q + 1)) * c₂ := by
  have key : ∀ g : ℝ → ℝ≥0∞, (∀ r : ℝ, 0 < r → g r ≤ ENNReal.ofReal (r ^ p) * c₁) →
      (∀ r : ℝ, 0 < r → g r ≤ ENNReal.ofReal (r ^ q) * c₂) →
      ∫⁻ r in Ioi 0, g r ≤
        ENNReal.ofReal (1 / (p + 1)) * c₁ + ENNReal.ofReal (-1 / (q + 1)) * c₂ := by
    intro g hg₁ hg₂
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine add_le_add ?_ ?_
    · calc ∫⁻ r in Ioc 0 1, g r
          ≤ ∫⁻ r in Ioc 0 1, ENNReal.ofReal (r ^ p) * c₁ :=
            setLIntegral_mono' measurableSet_Ioc fun r hr ↦ hg₁ r hr.1
        _ = ENNReal.ofReal (1 / (p + 1)) * c₁ := by
            rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioc_ofReal_rpow hp]
    · calc ∫⁻ r in Ioi 1, g r
          ≤ ∫⁻ r in Ioi 1, ENNReal.ofReal (r ^ q) * c₂ :=
            setLIntegral_mono' measurableSet_Ioi fun r hr ↦ hg₂ r (zero_lt_one.trans hr)
        _ = ENNReal.ofReal (-1 / (q + 1)) * c₂ := by
            rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioi_ofReal_rpow hq]
  have e₁ := key Φ (fun r hr ↦ by simpa [abs_of_pos hr] using h₁ r hr.ne')
    fun r hr ↦ by simpa [abs_of_pos hr] using h₂ r hr.ne'
  have e₂ := key (fun r ↦ Φ (-r))
    (fun r hr ↦ by simpa [abs_of_pos hr] using h₁ (-r) (neg_ne_zero.2 hr.ne'))
    fun r hr ↦ by simpa [abs_of_pos hr] using h₂ (-r) (neg_ne_zero.2 hr.ne')
  have hp' : 0 ≤ 1 / (p + 1) := by
    have : 0 < p + 1 := by linarith
    positivity
  have hq' : 0 ≤ -1 / (q + 1) := by
    rw [neg_div, ← div_neg]
    have : 0 < -(q + 1) := by linarith
    positivity
  rw [lintegral_eq_lintegral_Ioi_add_lintegral_Ioi_neg,
    show 2 / (p + 1) = 1 / (p + 1) + 1 / (p + 1) by ring,
    show -2 / (q + 1) = -1 / (q + 1) + -1 / (q + 1) by ring,
    ENNReal.ofReal_add hp' hp', ENNReal.ofReal_add hq' hq']
  exact (add_le_add e₁ e₂).trans_eq (by ring)

/-! ### Differences of translates -/

/-- The Cauchy-Schwarz inequality on the unit interval. -/
private theorem sq_lintegral_Ioc_le {f : ℝ → ℂ} (hf : Continuous f) :
    (∫⁻ θ in Ioc (0 : ℝ) 1, ‖f θ‖ₑ) ^ 2 ≤ ∫⁻ θ in Ioc (0 : ℝ) 1, ‖f θ‖ₑ ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le (p := 1) (q := 2) one_pos one_le_two
    (volume.restrict (Ioc (0 : ℝ) 1)) hf.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, ne_eq, one_ne_zero, not_false_eq_true,
    div_self, ENNReal.rpow_two] at h
  calc (∫⁻ θ in Ioc (0 : ℝ) 1, ‖f θ‖ₑ) ^ 2
      ≤ ((∫⁻ θ in Ioc (0 : ℝ) 1, ‖f θ‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ θ in Ioc (0 : ℝ) 1, ‖f θ‖ₑ ^ 2 := rpow_half_sq _

/-- For a continuously differentiable function `u`, the fundamental theorem of calculus and the
Cauchy-Schwarz inequality give `|u (x + r) - u x|² ≤ r² ∫_0^1 |u' (x + θ r)|² dθ`. -/
private theorem eNorm_add_sub_sq_le {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (x r : ℝ) :
    ‖u (x + r) - u x‖ₑ ^ 2 ≤ ‖r‖ₑ ^ 2 * ∫⁻ θ in Ioc (0 : ℝ) 1, ‖deriv u (x + θ * r)‖ₑ ^ 2 := by
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hc : Continuous fun θ : ℝ ↦ deriv u (x + θ * r) := by fun_prop
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℝ) (f := u) (f' := deriv u)
    (z₀ := x) (z₁ := r) (by simpa using hc.continuousOn)
    (fun t _ ↦ ((hu.differentiable one_ne_zero) _).hasDerivAt)
  rw [← h, eNorm_smul, mul_pow, intervalIntegral.integral_of_le zero_le_one]
  gcongr
  simp only [smul_eq_mul]
  exact (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans (sq_lintegral_Ioc_le hc)

private theorem eNorm_sub_sq_le_two_mul_add (z w : ℂ) :
    ‖z - w‖ₑ ^ 2 ≤ 2 * ‖z‖ₑ ^ 2 + 2 * ‖w‖ₑ ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖z‖ₑ ‖w‖ₑ one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two, ENNReal.rpow_two,
    ENNReal.rpow_two, mul_add] at h
  exact (pow_le_pow_left' eNorm_sub_le 2).trans h

/-- The integral of `|u (x + r) - u x|²` over all points `x` of the interval `[a, b]` with
`x + r ∈ [a, b]` is at most `4 ‖u‖²_{L²([a, b])}`. -/
private theorem lintegral_indicator_eNorm_sub_sq_le_four_mul {u : ℝ → ℂ} (hu : Measurable u)
    (a b r : ℝ) :
    ∫⁻ x in Icc a b, (Icc a b).indicator (fun y ↦ ‖u x - u y‖ₑ ^ 2) (x + r) ≤
      4 * ∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2 := by
  set G : ℝ → ℝ≥0∞ := (Icc a b).indicator fun y ↦ ‖u y‖ₑ ^ 2 with hG
  have hGint : ∫⁻ x, G x = ∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2 := lintegral_indicator measurableSet_Icc _
  calc ∫⁻ x in Icc a b, (Icc a b).indicator (fun y ↦ ‖u x - u y‖ₑ ^ 2) (x + r)
      ≤ ∫⁻ x in Icc a b, (2 * ‖u x‖ₑ ^ 2 + 2 * G (x + r)) := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x + r ∈ Icc a b
        · simp only [hG, indicator_of_mem hx]
          exact eNorm_sub_sq_le_two_mul_add _ _
        · simp [indicator_of_notMem hx]
    _ = 2 * (∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2) + 2 * ∫⁻ x in Icc a b, G (x + r) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ 2 * (∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2) + 2 * ∫⁻ x, G (x + r) := by
        gcongr
        exact Measure.restrict_le_self
    _ = 4 * ∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2 := by
        rw [lintegral_add_right_eq_self, hGint, ← add_mul]
        norm_num

/-- The integral of `|u (x + r) - u x|²` over all points `x` of the interval `[a, b]` with
`x + r ∈ [a, b]` is at most `r² ‖u'‖²_{L²([a, b])}`. -/
private theorem lintegral_indicator_eNorm_sub_sq_le_sq_mul {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (a b r : ℝ) :
    ∫⁻ x in Icc a b, (Icc a b).indicator (fun y ↦ ‖u x - u y‖ₑ ^ 2) (x + r) ≤
      ‖r‖ₑ ^ 2 * ∫⁻ x in Icc a b, ‖deriv u x‖ₑ ^ 2 := by
  set G : ℝ → ℝ≥0∞ := (Icc a b).indicator fun y ↦ ‖deriv u y‖ₑ ^ 2 with hG
  have hGm : Measurable G :=
    ((hu.continuous_deriv le_rfl).measurable.eNorm.pow_const 2).indicator measurableSet_Icc
  have hGint : ∫⁻ x, G x = ∫⁻ x in Icc a b, ‖deriv u x‖ₑ ^ 2 :=
    lintegral_indicator measurableSet_Icc _
  calc ∫⁻ x in Icc a b, (Icc a b).indicator (fun y ↦ ‖u x - u y‖ₑ ^ 2) (x + r)
      ≤ ∫⁻ x in Icc a b, ‖r‖ₑ ^ 2 * ∫⁻ θ in Ioc (0 : ℝ) 1, G (x + θ * r) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        by_cases hxr : x + r ∈ Icc a b
        · rw [indicator_of_mem hxr, ← eNorm_neg, neg_sub]
          refine (eNorm_add_sub_sq_le hu x r).trans_eq ?_
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
          have hmem : x + θ * r ∈ Icc a b := by
            constructor
            · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hx.1),
                mul_nonneg hθ.1.le (sub_nonneg.2 hxr.1)]
            · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hx.2),
                mul_nonneg hθ.1.le (sub_nonneg.2 hxr.2)]
          simp only [hG, indicator_of_mem hmem]
        · simp [indicator_of_notMem hxr]
    _ ≤ ∫⁻ x, ‖r‖ₑ ^ 2 * ∫⁻ θ in Ioc (0 : ℝ) 1, G (x + θ * r) := setLIntegral_le_lintegral _ _
    _ = ‖r‖ₑ ^ 2 * ∫⁻ x, ∫⁻ θ in Ioc (0 : ℝ) 1, G (x + θ * r) :=
        lintegral_const_mul' _ _ (by simp)
    _ = ‖r‖ₑ ^ 2 * ∫⁻ θ in Ioc (0 : ℝ) 1, ∫⁻ x, G (x + θ * r) := by
        rw [lintegral_lintegral_swap]
        exact (hGm.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 * r)).aemeasurable
    _ = ‖r‖ₑ ^ 2 * ∫⁻ x in Icc a b, ‖deriv u x‖ₑ ^ 2 := by
        simp only [lintegral_add_right_eq_self, hGint, lintegral_const]
        simp

/-! ### The Sobolev-Slobodeckij seminorm -/

/-- The substitution `y = x + r` and Tonelli's theorem in the double integral which defines the
Sobolev-Slobodeckij seminorm. -/
private theorem slobodeckijSeminorm_sq_eq_lintegral (σ a b : ℝ) {u : ℝ → ℂ} (hu : Measurable u) :
    slobodeckijSeminorm σ (Icc a b) u ^ 2 =
      ∫⁻ r, ∫⁻ x in Icc a b, (Icc a b).indicator
        (fun y ↦ ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)) (x + r) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ (Icc a b).indicator
      (fun y ↦ ‖u p.1 - u y‖ₑ ^ 2 / ‖p.1 - y‖ₑ ^ (1 + 2 * σ)) (p.1 + p.2) := by
    simp only [indicator_apply]
    refine Measurable.ite (measurableSet_Icc.preimage (measurable_fst.add measurable_snd)) ?_
      measurable_const
    fun_prop
  rw [slobodeckijSeminorm, rpow_half_sq]
  calc ∫⁻ x in Icc a b, ∫⁻ y in Icc a b, ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)
      = ∫⁻ x in Icc a b, ∫⁻ r, (Icc a b).indicator
          (fun y ↦ ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)) (x + r) :=
        lintegral_congr fun x ↦ (lintegral_indicator measurableSet_Icc _).symm.trans
          (lintegral_add_left_eq_self _ x).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- The inner integral in `slobodeckijSeminorm_sq_eq_lintegral` is `|r| ^ (-(1 + 2σ))` times the
integral of `|u (x + r) - u x|²` over all `x ∈ [a, b]` with `x + r ∈ [a, b]`. -/
private theorem lintegral_indicator_div_rpow_eq (σ a b : ℝ) (u : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x in Icc a b, (Icc a b).indicator
        (fun y ↦ ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)) (x + r) =
      ENNReal.ofReal (|r| ^ (-(1 + 2 * σ))) *
        ∫⁻ x in Icc a b, (Icc a b).indicator (fun y ↦ ‖u x - u y‖ₑ ^ 2) (x + r) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x + r ∈ Icc a b
  · have hr' : 0 < |r| := abs_pos.2 hr
    rw [indicator_of_mem hx, indicator_of_mem hx, sub_add_cancel_left, eNorm_neg,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hr', Real.rpow_neg hr'.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr' _), ENNReal.div_eq_inv_mul]
  · simp [indicator_of_notMem hx]

/-- The Sobolev-Slobodeckij seminorm of order `σ ∈ (0, 1)` on an interval is bounded by the `H¹`
norm, with constants which do not depend on the interval:
`[u]²_{H^σ(I)} ≤ 4 / σ * ‖u‖²_{L²(I)} + 1 / (1 - σ) * ‖u'‖²_{L²(I)}`. -/
theorem slobodeckijSeminorm_sq_le {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (a b : ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) :
    slobodeckijSeminorm σ (Icc a b) u ^ 2 ≤
      ENNReal.ofReal (4 / σ) * (∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2) +
        ENNReal.ofReal (1 / (1 - σ)) * ∫⁻ x in Icc a b, ‖deriv u x‖ₑ ^ 2 := by
  have hum : Measurable u := hu.continuous.measurable
  have h₁ : ∀ r : ℝ, r ≠ 0 → ∫⁻ x in Icc a b, (Icc a b).indicator
      (fun y ↦ ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)) (x + r) ≤
        ENNReal.ofReal (|r| ^ (1 - 2 * σ)) * ∫⁻ x in Icc a b, ‖deriv u x‖ₑ ^ 2 := by
    intro r hr
    have hr' : 0 < |r| := abs_pos.2 hr
    rw [lintegral_indicator_div_rpow_eq σ a b u hr]
    refine (mul_le_mul_right (lintegral_indicator_eNorm_sub_sq_le_sq_mul hu a b r) _).trans_eq ?_
    rw [← mul_assoc, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow hr'.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr'.le _), ← Real.rpow_two,
      ← Real.rpow_add hr']
    congr 3
    ring
  have h₂ : ∀ r : ℝ, r ≠ 0 → ∫⁻ x in Icc a b, (Icc a b).indicator
      (fun y ↦ ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)) (x + r) ≤
        ENNReal.ofReal (|r| ^ (-(1 + 2 * σ))) * (4 * ∫⁻ x in Icc a b, ‖u x‖ₑ ^ 2) := by
    intro r hr
    rw [lintegral_indicator_div_rpow_eq σ a b u hr]
    exact mul_le_mul_right (lintegral_indicator_eNorm_sub_sq_le_four_mul hum a b r) _
  have e₁ : 2 / (1 - 2 * σ + 1) = 1 / (1 - σ) := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    ring
  have e₂ : -2 / (-(1 + 2 * σ) + 1) = 1 / σ := by
    rw [div_eq_div_iff (ne_of_lt (by linarith)) hσ₀.ne']
    ring
  have e₃ : ENNReal.ofReal (4 / σ) = ENNReal.ofReal (1 / σ) * 4 := by
    rw [show (4 : ℝ) / σ = 1 / σ * 4 by ring, ENNReal.ofReal_mul (by positivity)]
    simp
  rw [slobodeckijSeminorm_sq_eq_lintegral σ a b hum]
  refine (lintegral_le_of_forall_le_rpow_mul (by linarith) (by linarith) h₁ h₂).trans_eq ?_
  rw [e₁, e₂, e₃, add_comm, mul_assoc]

/-! ### Sobolev norms -/

private theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem sobolevNormNat_sq (m : ℕ) (I : Set ℝ) (u : ℝ → ℂ) :
    sobolevNormNat m I u ^ 2 =
      ∑ j ∈ Finset.range (m + 1), ∫⁻ x in I, ‖iteratedDeriv j u x‖ₑ ^ 2 :=
  rpow_half_sq _

private theorem contDiff_one_iteratedDeriv {m : ℕ} {u : ℝ → ℂ} (hu : ContDiff ℝ (m + 1 : ℕ) u) :
    ContDiff ℝ 1 (iteratedDeriv m u) := by
  rw [iteratedDeriv_eq_iterate]
  exact mod_cast ContDiff.iterate_deriv' 1 m (Nat.add_comm 1 m ▸ hu)

/-- For `s ≥ 0` which is not an integer, with `m = ⌊s⌋` and `σ = s - m ∈ (0, 1)`, the fractional
Sobolev norm satisfies `‖u‖²_{H^s(I)} ≤ (1 + 4 / σ + 1 / (1 - σ)) ‖u‖²_{H^(m + 1)(I)}` on every
interval `I = [a, b]`. -/
theorem sobolevNorm_sq_le_of_natFloor_ne {s : ℝ} (hs : 0 ≤ s) (hs' : (⌊s⌋₊ : ℝ) ≠ s) (a b : ℝ)
    {u : ℝ → ℂ} (hu : ContDiff ℝ (⌊s⌋₊ + 1 : ℕ) u) :
    sobolevNorm s (Icc a b) u ^ 2 ≤
      (1 + ENNReal.ofReal (4 / (s - ⌊s⌋₊)) + ENNReal.ofReal (1 / (1 - (s - ⌊s⌋₊)))) *
        sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u ^ 2 := by
  have hσ₀ : 0 < s - ⌊s⌋₊ := sub_pos.2 (lt_of_le_of_ne (Nat.floor_le hs) hs')
  have hσ₁ : s - ⌊s⌋₊ < 1 := by linarith [Nat.lt_floor_add_one s]
  have key := slobodeckijSeminorm_sq_le hσ₀ hσ₁ a b (contDiff_one_iteratedDeriv hu)
  rw [← iteratedDeriv_succ] at key
  have hT : ∀ j ∈ Finset.range (⌊s⌋₊ + 1 + 1), ∫⁻ x in Icc a b, ‖iteratedDeriv j u x‖ₑ ^ 2 ≤
      sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u ^ 2 := by
    intro j hj
    rw [sobolevNormNat_sq]
    exact Finset.single_le_sum (f := fun j ↦ ∫⁻ x in Icc a b, ‖iteratedDeriv j u x‖ₑ ^ 2)
      (fun _ _ ↦ zero_le) hj
  rw [sobolevNorm, ite_eq_right hs', rpow_half_sq]
  calc sobolevNormNat ⌊s⌋₊ (Icc a b) u ^ 2 +
        slobodeckijSeminorm (s - ⌊s⌋₊) (Icc a b) (iteratedDeriv ⌊s⌋₊ u) ^ 2
      ≤ sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u ^ 2 +
        (ENNReal.ofReal (4 / (s - ⌊s⌋₊)) * sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u ^ 2 +
          ENNReal.ofReal (1 / (1 - (s - ⌊s⌋₊))) * sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u ^ 2) :=
        add_le_add (pow_le_pow_left' (sobolevNormNat_mono (Nat.le_succ _) _ _) 2)
          (key.trans (add_le_add (mul_le_mul_right (hT _ (by simp)) _)
            (mul_le_mul_right (hT _ (by simp)) _)))
    _ = _ := by ring

/-- Remark 2.2.2 (ii) in the case which is used in (4.104), with a constant which does not
depend on the interval: for `s ≥ 0` there is a constant `C` such that
`‖u‖_{H^s(I)} ≤ C ‖u‖_{H^(⌊s⌋ + 1)(I)}` for all intervals `I = [a, b]`. -/
theorem exists_forall_sobolevNorm_le {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ≥0, ∀ (a b : ℝ) (u : ℝ → ℂ), ContDiff ℝ (⌊s⌋₊ + 1 : ℕ) u →
      sobolevNorm s (Icc a b) u ≤ C * sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u := by
  by_cases h : (⌊s⌋₊ : ℝ) = s
  · refine ⟨1, fun a b u _ ↦ ?_⟩
    rw [sobolevNorm, ite_eq_left h, ENNReal.coe_one, one_mul]
    exact sobolevNormNat_mono (Nat.le_succ _) _ _
  · have hK : (1 + ENNReal.ofReal (4 / (s - ⌊s⌋₊)) + ENNReal.ofReal (1 / (1 - (s - ⌊s⌋₊)))) ^
        (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
    refine ⟨((1 + ENNReal.ofReal (4 / (s - ⌊s⌋₊)) + ENNReal.ofReal (1 / (1 - (s - ⌊s⌋₊)))) ^
        (1 / 2 : ℝ)).toNNReal, fun a b u hu ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hK]
    calc sobolevNorm s (Icc a b) u
        = (sobolevNorm s (Icc a b) u ^ 2) ^ (1 / 2 : ℝ) := (sq_rpow_half _).symm
      _ ≤ ((1 + ENNReal.ofReal (4 / (s - ⌊s⌋₊)) + ENNReal.ofReal (1 / (1 - (s - ⌊s⌋₊)))) *
            sobolevNormNat (⌊s⌋₊ + 1) (Icc a b) u ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (sobolevNorm_sq_le_of_natFloor_ne hs h a b hu) (by norm_num)
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]

/-- The kernel norm `N_γ` of (2.58) is bounded by the corresponding norm with derivatives of
integer order, see the first inequality of (4.104). The constant does not depend on the
interval. -/
theorem exists_forall_kernelSobolevNorm_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ≥0, ∀ (a b : ℝ) (z : ℝ × ℝ → ℂ),
      (∀ y, ContDiff ℝ (⌊γ⌋₊ + 1 : ℕ) fun x ↦ z (x, y)) →
      kernelSobolevNorm γ (Icc a b) z ≤
        C * (∫⁻ y, ∑ j ∈ Finset.range (⌊γ⌋₊ + 2), ∫⁻ x in Icc a b,
          ‖iteratedDeriv j (fun x ↦ z (x, y)) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_forall_sobolevNorm_le hγ
  refine ⟨C, fun a b z hz ↦ ?_⟩
  have h : ∀ y, sobolevNorm γ (Icc a b) (fun x ↦ z (x, y)) ^ 2 ≤
      (C : ℝ≥0∞) ^ 2 * ∑ j ∈ Finset.range (⌊γ⌋₊ + 2), ∫⁻ x in Icc a b,
        ‖iteratedDeriv j (fun x ↦ z (x, y)) x‖ₑ ^ 2 := by
    intro y
    have h' := pow_le_pow_left' (hC a b _ (hz y)) 2
    rwa [mul_pow, sobolevNormNat_sq] at h'
  calc kernelSobolevNorm γ (Icc a b) z
      ≤ (∫⁻ y, (C : ℝ≥0∞) ^ 2 * ∑ j ∈ Finset.range (⌊γ⌋₊ + 2), ∫⁻ x in Icc a b,
          ‖iteratedDeriv j (fun x ↦ z (x, y)) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_mono h) (by norm_num)
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          sq_rpow_half]

end EnhancedAreaLaws
