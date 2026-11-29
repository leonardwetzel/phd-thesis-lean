/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.KernelDifference
public import EnhancedAreaLaws.FirstMainResult.BandIntervals
public import EnhancedAreaLaws.Preliminaries.LandauLevel
public import EnhancedAreaLaws.SecondMainResult.SineIntegralBounds

/-!
# The kernel estimates in the proof of Lemma 4.3.2 (thesis, estimates (4.104) to (4.121))

Let `g_l` be the function of equation (4.100) (`kernelDifference l`), and let `f_l` be the
Gaussian-smoothed indicator function of the interval `[-l, l]` (`smoothedIndicator l`). In the
proof of Lemma 4.3.2 of the thesis, the function `g_l`, restricted to `x` in a block of the set
`l Γ` and to `y` in the complement of `l Γ`, is the integral kernel (4.99) of an operator whose
singular values are controlled by a kernel norm, and the estimates (4.104) to (4.121) show that
the sum over the blocks of the `q`-th powers of these kernel norms is at most a constant multiple
of `log (1 + l) ^ (q / 2)`.

This file proves these estimates in the following form: for `0 < q ≤ 1` and `l ≥ 1`, the sum
over the blocks of the set `l β Γ` of the `q / 2`-th powers of the integrals of
`∑ j ≤ J, |∂ₓ ^ j g_l (x, y)| ^ 2` over `x` in the block and `y` in the complement of `l β Γ` is
at most `C * log (1 + l) ^ (q / 2)`. Here `β > 0` is arbitrary, and the blocks of `l β Γ` are the
intervals `[2 n l β, (2 n + 1) l β]`, `n : ℤ` (`bandInterval (l * β) n`). The thesis treats
`β = 1`. All statements are estimates for Lebesgue integrals and for series, no operator theory
is needed.

## Main statements

* `EnhancedAreaLaws.exists_forall_tsum_rpow_lintegral_iteratedDeriv_kernelDifference_le`: the
  estimate described above. The constant depends only on `β`, `q` and `J`.
* `EnhancedAreaLaws.exists_forall_lintegral_iteratedDeriv_kernelDifference_le`: the estimate for
  the `n`-th block alone. The integral is at most a constant multiple of
  `(log (1 + (l β) ^ 2) + 1) * (exp (-(2 n β - l) ^ 2 / 8) + exp (-(2 n β + l) ^ 2 / 8))`.
* `EnhancedAreaLaws.lintegral_sum_lintegral_iteratedDeriv_kernelDifference_lt_top`: in
  particular, the integral for the `n`-th block is finite.
* `EnhancedAreaLaws.exists_forall_iteratedDeriv_kernelDifference_sq_le`: estimates (4.104) and
  (4.107) in pointwise form, a consequence of Lemma A.2.2:
  `|∂ₓ ^ j g_l (x, y)| ^ 2 ≤ C * m_l (x, y)` for `j ≤ J`, with the majorant
  `m_l (x, y) = (1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
    ∑ γ ≤ J, |2⁻¹ ^ γ * f_l^(γ) ((x + y) / (2 * l)) - f_l^(γ) (x / l)|`.
* `EnhancedAreaLaws.exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le`,
  `EnhancedAreaLaws.exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le_of_abs_sub_le`,
  `EnhancedAreaLaws.exists_forall_exp_mul_abs_iteratedDeriv_smoothedIndicator_sub_le`: the
  pointwise bounds for the differences `2⁻¹ ^ γ * f_l^(γ) (u) - f_l^(γ) (s)` on which the proof
  rests. These differences are bounded uniformly in `l`, see (4.107), they are small if `u` and
  `s` lie in a bounded interval far from the points `± l`, see (4.111), and after multiplication
  by `exp (-(u - s) ^ 2 / 2)` they are small if `s` is far from the points `± l`, see (4.115)
  to (4.121).

## Implementation notes

* All integrals are lower Lebesgue integrals with values in `ℝ≥0∞`. In this way no integrability
  has to be verified.
* The thesis rescales the variables, `x ↦ l x` and `y ↦ l y`, in the last step of (4.104). Here
  all estimates are carried out in the original variables. The kernel
  `l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l |x - y|) ^ 2` of (4.108) and (4.109) thus appears as
  `(1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2))`, the arguments of the derivatives of
  `f_l` are `(x + y) / (2 * l)` and `x / l`, and the set `M_n` of (4.106) consists of the two
  intervals of length `l β` to the left and to the right of the `n`-th block.
* The sum over `γ ≤ J` is not taken out of the integrals, all pointwise bounds are proved for
  this sum. Inequality (4.105) is only used to separate the contribution (4.108) of the two
  gaps next to a block from the contribution (4.109) of the other gaps.
* In (4.111) and (4.112), the suprema of the derivatives of `f_l` over the balls `B_1(n)` are
  replaced by the Gaussian bound (A.22) on the interval `[(2 n - 2) β, (2 n + 2) β]`. The double
  integral in (4.112) is equation (5.73) with `l = 1`, for two adjacent intervals of length
  `l β`; it is at most `log (1 + (l β) ^ 2)`.
* For the contribution (4.109), estimate (4.113) reads
  `(1 + |x - y|)⁻¹ ^ 2 ≤ 1 / (2 * l * β) ^ 2`. Then the integral over `y` is extended to the
  real line, and the substitution `y = x + 2 * l * t` leads to the inner integral of (4.114) at
  the point `x / l`. This integral is estimated for every `x` separately: the integrand is
  bounded by `exp (-t ^ 2 / 2)` times Gaussians in the distances of `x / l` to the points `± l`.
  For `γ = 0` this uses the three terms of (4.115). For the middle term, inequality (4.116) is
  proved as it is stated in the thesis, and the integrals and sums in (4.117) to (4.119) are
  replaced by a pointwise bound: the indicator functions on the right-hand side of (4.116)
  vanish at `s` unless `|t|` is at least the distance of `s` to the point `-l` or `l`,
  respectively. For `γ ≥ 1`, the convolution identity (A.29) which is used in (4.121) is
  replaced by the inequality `exp (-t ^ 2 / 2) * exp (-(t + a) ^ 2 / 2) ≤ exp (-a ^ 2 / 4)`.
* The estimates (A.4), (A.5) and (A.6) of Lemma A.1.1 are sums over the integers and over the
  unit intervals `[n, n + 1]`. They are not applied here, since the blocks of `β Γ` are the
  intervals `[2 n β, (2 n + 1) β]`. Instead, the contributions of the `n`-th block are bounded by
  multiples of `exp (-(2 n β - l) ^ 2 / 8) + exp (-(2 n β + l) ^ 2 / 8)`, and the sum over `n` of
  the powers of these weights is bounded uniformly in `l` by
  `EnhancedAreaLaws.exists_forall_tsum_rpow_le_of_le_exp_add_exp`, the statement from which
  (A.4), (A.5) and (A.6) are deduced.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace EnhancedAreaLaws

/-! ### Gaussian bounds for the derivatives of `f_l` -/

/-- Estimate (A.22) for the derivatives of `f_l`, with the Gaussians written in the form
`exp (-(c * (x ∓ l) ^ 2))`. -/
private theorem exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l x : ℝ, |iteratedDeriv (m + 1) (smoothedIndicator l) x| ≤
      A * (exp (-(1 / 2 * (x - l) ^ 2)) + exp (-(1 / 2 * (x + l) ^ 2))) := by
  obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_smoothedIndicator_le m
  exact ⟨A, hA₀, fun l x ↦ (hA l x).trans_eq (by ring_nf)⟩

/-- The derivatives of `f_l` on the interval `[c - r, c + r]` are bounded by Gaussians in the
distances of the centre `c` to the points `± l`. This replaces the suprema over the balls
`B_1(n)` in (4.111) and (4.112). -/
private theorem exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le_of_abs_sub_le (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l c r x : ℝ, |x - c| ≤ r →
      |iteratedDeriv (m + 1) (smoothedIndicator l) x| ≤
        A * (exp (r ^ 2) * (exp (-(1 / 4 * (c - l) ^ 2)) + exp (-(1 / 4 * (c + l) ^ 2)))) := by
  obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le m
  refine ⟨A, hA₀, fun l c r x hx ↦ (hA l x).trans ?_⟩
  have h := exp_add_exp_le_of_abs_sub_le (c := 1 / 2) (by norm_num) hx l
  rw [show (2 : ℝ) * (1 / 2) * r ^ 2 = r ^ 2 by ring,
    show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num] at h
  gcongr

/-! ### The differences of the derivatives of `f_l` -/

private theorem abs_two_inv_pow_mul_sub_le (γ : ℕ) (a b : ℝ) :
    |(2 : ℝ)⁻¹ ^ γ * a - b| ≤ |a| + |b| :=
  calc |(2 : ℝ)⁻¹ ^ γ * a - b|
    _ ≤ |(2 : ℝ)⁻¹ ^ γ * a| + |b| := abs_sub _ _
    _ = (2 : ℝ)⁻¹ ^ γ * |a| + |b| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 1 * |a| + |b| := by
      gcongr
      exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = |a| + |b| := by rw [one_mul]

/-- The boundedness of the differences `2⁻¹ ^ γ * f_l^(γ) (u) - f_l^(γ) (s)`, uniformly in `l`,
which is used for **estimate (4.107)**. -/
theorem exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le (γ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l u s : ℝ,
      |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) u -
        iteratedDeriv γ (smoothedIndicator l) s| ≤ M := by
  cases γ with
  | zero =>
    refine ⟨2, zero_le_two, fun l u s ↦ ?_⟩
    have h₁ := (abs_smoothedIndicator_lt_one l u).le
    have h₂ := (abs_smoothedIndicator_lt_one l s).le
    rw [pow_zero, one_mul, iteratedDeriv_zero]
    exact (abs_sub _ _).trans (by linarith)
  | succ m =>
    obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le m
    have hA' : ∀ l x : ℝ, |iteratedDeriv (m + 1) (smoothedIndicator l) x| ≤ 2 * A := by
      intro l x
      have h₁ : exp (-(1 / 2 * (x - l) ^ 2)) ≤ 1 :=
        exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - l)])
      have h₂ : exp (-(1 / 2 * (x + l) ^ 2)) ≤ 1 :=
        exp_le_one_iff.2 (by nlinarith [sq_nonneg (x + l)])
      calc |iteratedDeriv (m + 1) (smoothedIndicator l) x|
        _ ≤ A * (exp (-(1 / 2 * (x - l) ^ 2)) + exp (-(1 / 2 * (x + l) ^ 2))) := hA l x
        _ ≤ A * (1 + 1) := by gcongr
        _ = 2 * A := by ring
    refine ⟨4 * A, by positivity, fun l u s ↦ ?_⟩
    exact (abs_two_inv_pow_mul_sub_le _ _ _).trans (by linarith [hA' l u, hA' l s])

/-- **Estimate (4.111)** and the estimate below it: if `u` and `s` lie in the interval
`[c - r, c + r]`, then the difference `2⁻¹ ^ γ * f_l^(γ) (u) - f_l^(γ) (s)` is bounded by
Gaussians in the distances of `c` to the points `± l`. For `γ = 0` this follows from the mean
value theorem and the bound (A.22) for the derivative of `f_l`, for `γ ≥ 1` directly from the
bound (A.22) for `f_l^(γ)`. -/
theorem exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le_of_abs_sub_le (γ : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l c r u s : ℝ, |u - c| ≤ r → |s - c| ≤ r →
      |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) u -
          iteratedDeriv γ (smoothedIndicator l) s| ≤
        A * (1 + |u - s|) * (exp (r ^ 2) *
          (exp (-(1 / 4 * (c - l) ^ 2)) + exp (-(1 / 4 * (c + l) ^ 2)))) := by
  cases γ with
  | zero =>
    obtain ⟨A, hA₀, hA⟩ :=
      exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le_of_abs_sub_le 0
    refine ⟨A, hA₀, fun l c r u s hu hs ↦ ?_⟩
    rw [pow_zero, one_mul, iteratedDeriv_zero]
    set E := exp (r ^ 2) * (exp (-(1 / 4 * (c - l) ^ 2)) + exp (-(1 / 4 * (c + l) ^ 2)))
    have hE : 0 ≤ E := by positivity
    have hmem : ∀ {x : ℝ}, |x - c| ≤ r → x ∈ Icc (c - r) (c + r) := fun h ↦
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    -- the mean value theorem on the interval `[c - r, c + r]`
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := smoothedIndicator l)
      (s := Icc (c - r) (c + r)) (C := A * E)
      (fun x _ ↦ differentiable_smoothedIndicator l x)
      (fun x hx ↦ by
        rw [norm_eq_abs, ← iteratedDeriv_one]
        exact hA l c r x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      (convex_Icc _ _) (hmem hs) (hmem hu)
    rw [norm_eq_abs, norm_eq_abs] at h
    calc |smoothedIndicator l u - smoothedIndicator l s|
      _ ≤ A * E * |u - s| := h
      _ ≤ A * E * (1 + |u - s|) := by
        gcongr
        linarith
      _ = A * (1 + |u - s|) * E := by ring
  | succ m =>
    obtain ⟨A, hA₀, hA⟩ :=
      exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le_of_abs_sub_le m
    refine ⟨2 * A, by positivity, fun l c r u s hu hs ↦ ?_⟩
    set E := exp (r ^ 2) * (exp (-(1 / 4 * (c - l) ^ 2)) + exp (-(1 / 4 * (c + l) ^ 2)))
    have hE : 0 ≤ E := by positivity
    calc |(2 : ℝ)⁻¹ ^ (m + 1) * iteratedDeriv (m + 1) (smoothedIndicator l) u -
          iteratedDeriv (m + 1) (smoothedIndicator l) s|
      _ ≤ |iteratedDeriv (m + 1) (smoothedIndicator l) u| +
          |iteratedDeriv (m + 1) (smoothedIndicator l) s| := abs_two_inv_pow_mul_sub_le _ _ _
      _ ≤ A * E + A * E := add_le_add (hA l c r u hu) (hA l c r s hs)
      _ ≤ 2 * A * (1 + |u - s|) * E := by
        nlinarith [mul_nonneg (mul_nonneg hA₀ hE) (abs_nonneg (u - s))]

/-- The product of two Gaussians in `u`, centred at `s` and at `m`, is bounded by a Gaussian in
the distance of the centres. -/
private theorem exp_mul_exp_le_exp {u s m e : ℝ} (he : e ≤ -(1 / 2 * (u - m) ^ 2)) :
    exp (-(u - s) ^ 2 / 2) * exp e ≤ exp (-(1 / 4 * (s - m) ^ 2)) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [sq_nonneg (2 * u - s - m)]

/-- **Estimate (4.116)** for `y > 0`: the indicator function of `[-l, l]` takes different values
at `x + y` and at `x` only if `x` lies in one of the intervals `[-l - y, -l]` and
`[l - y, l]`. -/
private theorem abs_indicator_add_sub_indicator_le_of_pos (l x : ℝ) {y : ℝ} (hy : 0 < y) :
    |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x| ≤
      (Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x := by
  have h₁ : 0 ≤ (Icc (-l - y) (-l)).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h₂ : 0 ≤ (Icc (l - y) l).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  by_cases hxy : x + y ∈ Icc (-l) l <;> by_cases hx : x ∈ Icc (-l) l
  · rw [indicator_of_mem hxy, indicator_of_mem hx, Pi.one_apply, Pi.one_apply, sub_self, abs_zero]
    exact add_nonneg h₁ h₂
  · -- `x + y` lies in `[-l, l]` and `x` does not, hence `x < -l`
    have hx' : x ∈ Icc (-l - y) (-l) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact ⟨by linarith [hxy.1], hx.le⟩
      · exfalso
        linarith [hxy.2]
    rw [indicator_of_mem hxy, indicator_of_notMem hx, indicator_of_mem hx', Pi.one_apply,
      Pi.one_apply, sub_zero, abs_one]
    linarith
  · -- `x` lies in `[-l, l]` and `x + y` does not, hence `l < x + y`
    have hx' : x ∈ Icc (l - y) l := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxy
      rcases hxy with hxy | hxy
      · exfalso
        linarith [hx.1]
      · exact ⟨by linarith, hx.2⟩
    rw [indicator_of_notMem hxy, indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply,
      zero_sub, abs_neg, abs_one]
    linarith
  · rw [indicator_of_notMem hxy, indicator_of_notMem hx, sub_self, abs_zero]
    exact add_nonneg h₁ h₂

/-- **Estimate (4.116)** for `y < 0`: the indicator function of `[-l, l]` takes different values
at `x + y` and at `x` only if `x` lies in one of the intervals `[-l, -l - y]` and
`[l, l - y]`. -/
private theorem abs_indicator_add_sub_indicator_le_of_neg (l x : ℝ) {y : ℝ} (hy : y < 0) :
    |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x| ≤
      (Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x := by
  have h₁ : 0 ≤ (Icc (-l) (-l - y)).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h₂ : 0 ≤ (Icc l (l - y)).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  by_cases hxy : x + y ∈ Icc (-l) l <;> by_cases hx : x ∈ Icc (-l) l
  · rw [indicator_of_mem hxy, indicator_of_mem hx, Pi.one_apply, Pi.one_apply, sub_self, abs_zero]
    exact add_nonneg h₁ h₂
  · -- `x + y` lies in `[-l, l]` and `x` does not, hence `l < x`
    have hx' : x ∈ Icc l (l - y) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exfalso
        linarith [hxy.1]
      · exact ⟨hx.le, by linarith [hxy.2]⟩
    rw [indicator_of_mem hxy, indicator_of_notMem hx, indicator_of_mem hx', Pi.one_apply,
      Pi.one_apply, sub_zero, abs_one]
    linarith
  · -- `x` lies in `[-l, l]` and `x + y` does not, hence `x + y < -l`
    have hx' : x ∈ Icc (-l) (-l - y) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxy
      rcases hxy with hxy | hxy
      · exact ⟨hx.1, by linarith⟩
      · exfalso
        linarith [hx.2]
    rw [indicator_of_notMem hxy, indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply,
      zero_sub, abs_neg, abs_one]
    linarith
  · rw [indicator_of_notMem hxy, indicator_of_notMem hx, sub_self, abs_zero]
    exact add_nonneg h₁ h₂

/-- If the points of the interval `[a, b]` have distance at most `|t|` from `m`, then the
Gaussian `exp (-t ^ 2 / 2)` times the indicator function of `[a, b]` is bounded by a Gaussian in
the distance to `m`. This is the pointwise form of the estimates (4.118) and (4.119). -/
private theorem exp_mul_indicator_Icc_le {a b t s m : ℝ} (h : s ∈ Icc a b → |s - m| ≤ |t|) :
    exp (-t ^ 2 / 2) * (Icc a b).indicator (1 : ℝ → ℝ) s ≤ exp (-(1 / 4 * (s - m) ^ 2)) := by
  by_cases hs : s ∈ Icc a b
  · have h₁ := sq_le_sq.2 (h hs)
    rw [indicator_of_mem hs, Pi.one_apply, mul_one, exp_le_exp]
    nlinarith [sq_nonneg (s - m)]
  · rw [indicator_of_notMem hs, mul_zero]
    exact (exp_pos _).le

/-- **Estimates (4.116) to (4.119)** in pointwise form: the difference of the values of the
indicator function of `[-l, l]` at `u` and at `s`, multiplied by the Gaussian
`exp (-(u - s) ^ 2 / 2)`, is bounded by Gaussians in the distances of `s` to the points
`± l`. -/
private theorem exp_mul_abs_indicator_sub_indicator_le (l u s : ℝ) :
    exp (-(u - s) ^ 2 / 2) *
        |(Icc (-l) l).indicator (1 : ℝ → ℝ) u - (Icc (-l) l).indicator 1 s| ≤
      exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2)) := by
  obtain ht | ht | ht := lt_trichotomy (u - s) 0
  · -- the case `u < s` of (4.116)
    have h := abs_indicator_add_sub_indicator_le_of_neg l s ht
    rw [add_sub_cancel] at h
    have h₁ : exp (-(u - s) ^ 2 / 2) * (Icc (-l) (-l - (u - s))).indicator (1 : ℝ → ℝ) s ≤
        exp (-(1 / 4 * (s + l) ^ 2)) := by
      have h' := exp_mul_indicator_Icc_le (a := -l) (b := -l - (u - s)) (t := u - s) (s := s)
        (m := -l) fun hs ↦ by
          rw [abs_of_neg ht, abs_le]
          constructor <;> linarith [hs.1, hs.2]
      rwa [sub_neg_eq_add] at h'
    have h₂ : exp (-(u - s) ^ 2 / 2) * (Icc l (l - (u - s))).indicator (1 : ℝ → ℝ) s ≤
        exp (-(1 / 4 * (s - l) ^ 2)) :=
      exp_mul_indicator_Icc_le fun hs ↦ by
        rw [abs_of_neg ht, abs_le]
        constructor <;> linarith [hs.1, hs.2]
    calc exp (-(u - s) ^ 2 / 2) *
          |(Icc (-l) l).indicator (1 : ℝ → ℝ) u - (Icc (-l) l).indicator 1 s|
      _ ≤ exp (-(u - s) ^ 2 / 2) * ((Icc (-l) (-l - (u - s))).indicator 1 s +
          (Icc l (l - (u - s))).indicator 1 s) := by gcongr
      _ = exp (-(u - s) ^ 2 / 2) * (Icc (-l) (-l - (u - s))).indicator 1 s +
          exp (-(u - s) ^ 2 / 2) * (Icc l (l - (u - s))).indicator 1 s := mul_add _ _ _
      _ ≤ _ := by linarith
  · -- the case `u = s`
    rw [sub_eq_zero.1 ht, sub_self ((Icc (-l) l).indicator (1 : ℝ → ℝ) s), abs_zero, mul_zero]
    positivity
  · -- the case `s < u` of (4.116)
    have h := abs_indicator_add_sub_indicator_le_of_pos l s ht
    rw [add_sub_cancel] at h
    have h₁ : exp (-(u - s) ^ 2 / 2) * (Icc (-l - (u - s)) (-l)).indicator (1 : ℝ → ℝ) s ≤
        exp (-(1 / 4 * (s + l) ^ 2)) := by
      have h' := exp_mul_indicator_Icc_le (a := -l - (u - s)) (b := -l) (t := u - s) (s := s)
        (m := -l) fun hs ↦ by
          rw [abs_of_pos ht, abs_le]
          constructor <;> linarith [hs.1, hs.2]
      rwa [sub_neg_eq_add] at h'
    have h₂ : exp (-(u - s) ^ 2 / 2) * (Icc (l - (u - s)) l).indicator (1 : ℝ → ℝ) s ≤
        exp (-(1 / 4 * (s - l) ^ 2)) :=
      exp_mul_indicator_Icc_le fun hs ↦ by
        rw [abs_of_pos ht, abs_le]
        constructor <;> linarith [hs.1, hs.2]
    calc exp (-(u - s) ^ 2 / 2) *
          |(Icc (-l) l).indicator (1 : ℝ → ℝ) u - (Icc (-l) l).indicator 1 s|
      _ ≤ exp (-(u - s) ^ 2 / 2) * ((Icc (-l - (u - s)) (-l)).indicator 1 s +
          (Icc (l - (u - s)) l).indicator 1 s) := by gcongr
      _ = exp (-(u - s) ^ 2 / 2) * (Icc (-l - (u - s)) (-l)).indicator 1 s +
          exp (-(u - s) ^ 2 / 2) * (Icc (l - (u - s)) l).indicator 1 s := mul_add _ _ _
      _ ≤ _ := by linarith

/-- **Estimates (4.115) to (4.121)** in pointwise form: the difference
`2⁻¹ ^ γ * f_l^(γ) (u) - f_l^(γ) (s)`, multiplied by the Gaussian `exp (-(u - s) ^ 2 / 2)`, is
bounded by Gaussians in the distances of `s` to the points `± l`. For `γ = 0` the function `f_l`
is compared with the indicator function of `[-l, l]` at the points `u` and `s`, see (4.115), for
`γ ≥ 1` the two terms are estimated separately by (A.22), see (4.120). -/
theorem exists_forall_exp_mul_abs_iteratedDeriv_smoothedIndicator_sub_le (γ : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l u s : ℝ, 0 ≤ l →
      exp (-(u - s) ^ 2 / 2) *
          |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) u -
            iteratedDeriv γ (smoothedIndicator l) s| ≤
        A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2))) := by
  cases γ with
  | zero =>
    refine ⟨3, by norm_num, fun l u s hl ↦ ?_⟩
    rw [pow_zero, one_mul, iteratedDeriv_zero]
    have hG₀ : 0 ≤ exp (-(u - s) ^ 2 / 2) := (exp_pos _).le
    have hG₁ : exp (-(u - s) ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (u - s)])
    -- the first term of (4.115)
    have h₁ : exp (-(u - s) ^ 2 / 2) *
        |smoothedIndicator l u - (Icc (-l) l).indicator 1 u| ≤
        exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2)) := by
      have h := abs_smoothedIndicator_sub_indicator_le_add hl u
      have e₁ := exp_mul_exp_le_exp (u := u) (s := s) (m := l) (e := -(u - l) ^ 2)
        (by nlinarith [sq_nonneg (u - l)])
      have e₂ := exp_mul_exp_le_exp (u := u) (s := s) (m := -l) (e := -(u + l) ^ 2)
        (by nlinarith [sq_nonneg (u + l)])
      rw [sub_neg_eq_add] at e₂
      calc exp (-(u - s) ^ 2 / 2) * |smoothedIndicator l u - (Icc (-l) l).indicator 1 u|
        _ ≤ exp (-(u - s) ^ 2 / 2) * (exp (-(u - l) ^ 2) + exp (-(u + l) ^ 2)) := by gcongr
        _ = exp (-(u - s) ^ 2 / 2) * exp (-(u - l) ^ 2) +
            exp (-(u - s) ^ 2 / 2) * exp (-(u + l) ^ 2) := mul_add _ _ _
        _ ≤ _ := add_le_add e₁ e₂
    -- the middle term of (4.115)
    have h₂ := exp_mul_abs_indicator_sub_indicator_le l u s
    -- the last term of (4.115)
    have h₃ : exp (-(u - s) ^ 2 / 2) *
        |(Icc (-l) l).indicator (1 : ℝ → ℝ) s - smoothedIndicator l s| ≤
        exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2)) := by
      have h := abs_smoothedIndicator_sub_indicator_le_add hl s
      rw [abs_sub_comm] at h
      have e₁ : exp (-(s - l) ^ 2) ≤ exp (-(1 / 4 * (s - l) ^ 2)) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg (s - l)])
      have e₂ : exp (-(s + l) ^ 2) ≤ exp (-(1 / 4 * (s + l) ^ 2)) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg (s + l)])
      calc exp (-(u - s) ^ 2 / 2) * |(Icc (-l) l).indicator (1 : ℝ → ℝ) s - smoothedIndicator l s|
        _ ≤ 1 * (exp (-(s - l) ^ 2) + exp (-(s + l) ^ 2)) := by gcongr
        _ ≤ _ := by
          rw [one_mul]
          exact add_le_add e₁ e₂
    have h₄ : |smoothedIndicator l u - smoothedIndicator l s| ≤
        |smoothedIndicator l u - (Icc (-l) l).indicator 1 u| +
          |(Icc (-l) l).indicator (1 : ℝ → ℝ) u - (Icc (-l) l).indicator 1 s| +
          |(Icc (-l) l).indicator (1 : ℝ → ℝ) s - smoothedIndicator l s| :=
      (abs_sub_le _ ((Icc (-l) l).indicator (1 : ℝ → ℝ) s) _).trans
        (add_le_add_left (abs_sub_le _ _ _) _)
    calc exp (-(u - s) ^ 2 / 2) * |smoothedIndicator l u - smoothedIndicator l s|
      _ ≤ exp (-(u - s) ^ 2 / 2) * (|smoothedIndicator l u - (Icc (-l) l).indicator 1 u| +
          |(Icc (-l) l).indicator (1 : ℝ → ℝ) u - (Icc (-l) l).indicator 1 s| +
          |(Icc (-l) l).indicator (1 : ℝ → ℝ) s - smoothedIndicator l s|) := by gcongr
      _ ≤ 3 * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2))) := by linarith
  | succ m =>
    obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_succ_smoothedIndicator_le m
    refine ⟨2 * A, by positivity, fun l u s _ ↦ ?_⟩
    have hG₀ : 0 ≤ exp (-(u - s) ^ 2 / 2) := (exp_pos _).le
    have hG₁ : exp (-(u - s) ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (u - s)])
    -- the first term of (4.120)
    have h₁ : exp (-(u - s) ^ 2 / 2) * |iteratedDeriv (m + 1) (smoothedIndicator l) u| ≤
        A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2))) := by
      have e₁ := exp_mul_exp_le_exp (u := u) (s := s) (m := l) (e := -(1 / 2 * (u - l) ^ 2))
        le_rfl
      have e₂ := exp_mul_exp_le_exp (u := u) (s := s) (m := -l) (e := -(1 / 2 * (u + l) ^ 2))
        (by rw [sub_neg_eq_add])
      rw [sub_neg_eq_add] at e₂
      calc exp (-(u - s) ^ 2 / 2) * |iteratedDeriv (m + 1) (smoothedIndicator l) u|
        _ ≤ exp (-(u - s) ^ 2 / 2) *
            (A * (exp (-(1 / 2 * (u - l) ^ 2)) + exp (-(1 / 2 * (u + l) ^ 2)))) := by
          gcongr
          exact hA l u
        _ = A * (exp (-(u - s) ^ 2 / 2) * exp (-(1 / 2 * (u - l) ^ 2)) +
            exp (-(u - s) ^ 2 / 2) * exp (-(1 / 2 * (u + l) ^ 2))) := by ring
        _ ≤ _ := by gcongr
    -- the second term of (4.120)
    have h₂ : exp (-(u - s) ^ 2 / 2) * |iteratedDeriv (m + 1) (smoothedIndicator l) s| ≤
        A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2))) := by
      have e₁ : exp (-(1 / 2 * (s - l) ^ 2)) ≤ exp (-(1 / 4 * (s - l) ^ 2)) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg (s - l)])
      have e₂ : exp (-(1 / 2 * (s + l) ^ 2)) ≤ exp (-(1 / 4 * (s + l) ^ 2)) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg (s + l)])
      calc exp (-(u - s) ^ 2 / 2) * |iteratedDeriv (m + 1) (smoothedIndicator l) s|
        _ ≤ 1 * (A * (exp (-(1 / 2 * (s - l) ^ 2)) + exp (-(1 / 2 * (s + l) ^ 2)))) := by
          gcongr
          exact hA l s
        _ ≤ _ := by
          rw [one_mul]
          gcongr
    calc exp (-(u - s) ^ 2 / 2) *
          |(2 : ℝ)⁻¹ ^ (m + 1) * iteratedDeriv (m + 1) (smoothedIndicator l) u -
            iteratedDeriv (m + 1) (smoothedIndicator l) s|
      _ ≤ exp (-(u - s) ^ 2 / 2) * (|iteratedDeriv (m + 1) (smoothedIndicator l) u| +
          |iteratedDeriv (m + 1) (smoothedIndicator l) s|) := by
        gcongr
        exact abs_two_inv_pow_mul_sub_le _ _ _
      _ ≤ 2 * A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2))) := by linarith

/-! ### The pointwise estimate for the derivatives of `g_l` -/

/-- The sum over `γ ≤ J` of the differences `2⁻¹ ^ γ * f_l^(γ) (u) - f_l^(γ) (s)` is bounded
uniformly in `l`. -/
private theorem exists_forall_sum_abs_iteratedDeriv_smoothedIndicator_sub_le (J : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l u s : ℝ,
      ∑ γ ∈ Finset.range (J + 1),
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) u -
          iteratedDeriv γ (smoothedIndicator l) s| ≤ M := by
  choose M hM₀ hM using exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le
  exact ⟨∑ γ ∈ Finset.range (J + 1), M γ, Finset.sum_nonneg fun γ _ ↦ hM₀ γ,
    fun l u s ↦ Finset.sum_le_sum fun γ _ ↦ hM γ l u s⟩

/-- **Estimates (4.104) and (4.107)** in pointwise form: for `l ≥ 1` and `j ≤ J`, the square of
the `j`-th derivative of `g_l` with respect to its first argument is bounded by a constant
multiple of `(1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2))` times the sum over `γ ≤ J`
of `|2⁻¹ ^ γ * f_l^(γ) ((x + y) / (2 * l)) - f_l^(γ) (x / l)|`. This follows from Lemma A.2.2
and from the boundedness of the derivatives of `f_l`. The constant depends only on `J`. -/
theorem exists_forall_iteratedDeriv_kernelDifference_sq_le (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l x y : ℝ, 1 ≤ l → ∀ j ≤ J,
      iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2 ≤
        C * ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
          ∑ γ ∈ Finset.range (J + 1),
            |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
              iteratedDeriv γ (smoothedIndicator l) (x / l)|) := by
  choose B hB₀ hB using exists_pos_forall_abs_iteratedDeriv_kernelDifference_le
  obtain ⟨M, hM₀, hM⟩ := exists_forall_sum_abs_iteratedDeriv_smoothedIndicator_sub_le J
  have hS₀ : 0 ≤ ∑ j ∈ Finset.range (J + 1), B j := Finset.sum_nonneg fun i _ ↦ (hB₀ i).le
  refine ⟨(∑ j ∈ Finset.range (J + 1), B j) ^ 2 * M, by positivity, fun l x y hl j hj ↦ ?_⟩
  set S := ∑ j ∈ Finset.range (J + 1), B j
  set Ψ := ∑ γ ∈ Finset.range (J + 1),
    |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
      iteratedDeriv γ (smoothedIndicator l) (x / l)|
  have hΨ₀ : 0 ≤ Ψ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΨM : Ψ ≤ M := hM l _ _
  have hBj : B j ≤ S :=
    Finset.single_le_sum (fun i _ ↦ (hB₀ i).le) (Finset.mem_range_succ_iff.2 hj)
  have hΨj : ∑ γ ∈ Finset.range (j + 1),
      |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
        iteratedDeriv γ (smoothedIndicator l) (x / l)| ≤ Ψ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ abs_nonneg _
  have he : exp (-(x - y) ^ 2 / (8 * l ^ 2)) ^ 2 = exp (-(x - y) ^ 2 / (4 * l ^ 2)) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have h₁ : |iteratedDeriv j (fun x ↦ kernelDifference l x y) x| ≤
      S * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) * Ψ :=
    (hB j l x y hl).trans (by gcongr)
  calc iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2
    _ = |iteratedDeriv j (fun x ↦ kernelDifference l x y) x| ^ 2 := (sq_abs _).symm
    _ ≤ (S * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) * Ψ) ^ 2 := by gcongr
    _ = S ^ 2 * ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) * (Ψ * Ψ)) := by
      rw [← he]
      ring
    _ ≤ S ^ 2 * ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) * (M * Ψ)) := by
      gcongr
    _ = S ^ 2 * M * ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) * Ψ) := by ring

/-! ### Double integrals over a block and the gaps next to it -/

/-- The integral which gives the logarithm in **estimate (4.112)**, see equation (5.73): if a
function `F` is bounded by `M * (1 + |x - y|)⁻¹ ^ 2` for `x` in the interval `[a, b]` and `y` in
the two adjacent intervals `[a - δ, a]` and `[b, b + δ]`, then the integral of `F` over these
`x` and `y` is at most `2 * M * log (1 + (b - a) * δ)`. -/
private theorem lintegral_lintegral_le_log_of_le {a b δ M : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc (a - δ) a ∪ Icc b (b + δ),
      F x y ≤ ENNReal.ofReal (M * (1 + |x - y|)⁻¹ ^ 2)) :
    ∫⁻ y in Icc (a - δ) a ∪ Icc b (b + δ), ∫⁻ x in Icc a b, F x y ≤
      ENNReal.ofReal (2 * M * Real.log (1 + (b - a) * δ)) := by
  have hlog : 0 ≤ Real.log (1 + (b - a) * δ) :=
    Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.2 hab) hδ])
  -- the interval on the left
  have h₁ : ∫⁻ y in Icc (a - δ) a, ∫⁻ x in Icc a b, F x y ≤
      ENNReal.ofReal (M * Real.log (1 + (b - a) * δ)) :=
    calc ∫⁻ y in Icc (a - δ) a, ∫⁻ x in Icc a b, F x y
      _ ≤ ∫⁻ y in Icc (a - δ) a, ∫⁻ x in Icc a b,
            ENNReal.ofReal M * ENNReal.ofReal (1 ^ 2 / (1 + 1 * (x - y)) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun y hy ↦
          setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul hM]
        refine (hF x hx y (Or.inl hy)).trans_eq ?_
        rw [abs_of_nonneg (by linarith [hx.1, hy.2]), one_pow, one_mul, inv_pow, one_div]
      _ = ENNReal.ofReal M * ∫⁻ y in Icc (a - δ) a, ∫⁻ x in Icc a b,
            ENNReal.ofReal (1 ^ 2 / (1 + 1 * (x - y)) ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.log (1 + (b - a) * δ)) := by
        gcongr
        refine (lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq_le (by linarith) le_rfl hab
          zero_le_one).trans_eq ?_
        congr 2
        ring
      _ = ENNReal.ofReal (M * Real.log (1 + (b - a) * δ)) := (ENNReal.ofReal_mul hM).symm
  -- the interval on the right, after an interchange of the order of integration
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal M * ENNReal.ofReal (1 ^ 2 / (1 + 1 * (p.1 - p.2)) ^ 2) := by fun_prop
  have h₂ : ∫⁻ y in Icc b (b + δ), ∫⁻ x in Icc a b, F x y ≤
      ENNReal.ofReal (M * Real.log (1 + (b - a) * δ)) :=
    calc ∫⁻ y in Icc b (b + δ), ∫⁻ x in Icc a b, F x y
      _ ≤ ∫⁻ y in Icc b (b + δ), ∫⁻ x in Icc a b,
            ENNReal.ofReal M * ENNReal.ofReal (1 ^ 2 / (1 + 1 * (y - x)) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun y hy ↦
          setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul hM]
        refine (hF x hx y (Or.inr hy)).trans_eq ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2, hy.1]), one_pow, one_mul, inv_pow,
          one_div]
      _ = ∫⁻ x in Icc a b, ∫⁻ y in Icc b (b + δ),
            ENNReal.ofReal M * ENNReal.ofReal (1 ^ 2 / (1 + 1 * (y - x)) ^ 2) :=
        lintegral_lintegral_swap hm.aemeasurable
      _ = ENNReal.ofReal M * ∫⁻ x in Icc a b, ∫⁻ y in Icc b (b + δ),
            ENNReal.ofReal (1 ^ 2 / (1 + 1 * (y - x)) ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.log (1 + (b - a) * δ)) := by
        gcongr
        refine (lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq_le hab le_rfl (by linarith)
          zero_le_one).trans_eq ?_
        congr 2
        ring
      _ = ENNReal.ofReal (M * Real.log (1 + (b - a) * δ)) := (ENNReal.ofReal_mul hM).symm
  calc ∫⁻ y in Icc (a - δ) a ∪ Icc b (b + δ), ∫⁻ x in Icc a b, F x y
    _ ≤ (∫⁻ y in Icc (a - δ) a, ∫⁻ x in Icc a b, F x y) +
        ∫⁻ y in Icc b (b + δ), ∫⁻ x in Icc a b, F x y := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M * Real.log (1 + (b - a) * δ)) +
        ENNReal.ofReal (M * Real.log (1 + (b - a) * δ)) := add_le_add h₁ h₂
    _ = ENNReal.ofReal (2 * M * Real.log (1 + (b - a) * δ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-! ### Double integrals over a block and the points far from it -/

/-- The affine change of variables `y = a + b * t` in a Lebesgue integral over the real line. -/
private theorem lintegral_eq_ofReal_mul_lintegral_comp_add_mul (f : ℝ → ℝ≥0∞) (a : ℝ) {b : ℝ}
    (hb : 0 < b) : ∫⁻ y, f y = ENNReal.ofReal b * ∫⁻ t, f (a + b * t) := by
  have h := lintegral_comp_mul_left (fun v ↦ f (a + b * v)) (inv_ne_zero hb.ne')
  simp_rw [mul_inv_cancel_left₀ hb.ne'] at h
  rw [lintegral_add_left_eq_self] at h
  rw [h, inv_inv, abs_of_pos hb]

/-- The integral of the Gaussian `exp (-t ^ 2 / 2)`. -/
private theorem lintegral_exp_neg_half_mul_sq :
    ∫⁻ t : ℝ, ENNReal.ofReal (exp (-(1 / 2) * t ^ 2)) = ENNReal.ofReal (√(2 * π)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
    (ae_of_all _ fun t ↦ (exp_pos _).le), integral_gaussian]
  congr 2
  ring

/-- **Estimate (4.113)** and the change of variables which leads to **(4.114)**: let the points of
the sets `B` and `Y` have distance at least `ρ` from each other. Then the factor
`(1 + |x - y|)⁻¹ ^ 2` is at most `1 / ρ ^ 2` for `x ∈ B` and `y ∈ Y`, and after the integral
over `y` has been extended to the real line, the substitution `y = x + 2 * l * t` turns a
function of `x / l` and `(y - x) / (2 * l)` into a function of `x / l` and `t`. -/
private theorem lintegral_lintegral_le_of_le_abs_sub {l ρ : ℝ} (hl : 0 < l) (hρ : 0 < ρ)
    {B Y : Set ℝ} (hB : MeasurableSet B) (hY : MeasurableSet Y)
    (hBY : ∀ x ∈ B, ∀ y ∈ Y, ρ ≤ |x - y|) {Θ : ℝ → ℝ → ℝ≥0∞}
    (hΘ : Measurable (Function.uncurry Θ)) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : ∀ x ∈ B, ∀ y ∈ Y, F x y ≤
      ENNReal.ofReal ((1 + |x - y|)⁻¹ ^ 2) * Θ (x / l) ((y - x) / (2 * l))) :
    ∫⁻ y in Y, ∫⁻ x in B, F x y ≤
      ENNReal.ofReal (2 * l / ρ ^ 2) * ∫⁻ x in B, ∫⁻ t, Θ (x / l) t := by
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (1 / ρ ^ 2) * Θ (p.2 / l) ((p.1 - p.2) / (2 * l)) :=
    measurable_const.mul
      (hΘ.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.2 / l, (p.1 - p.2) / (2 * l))))
  calc ∫⁻ y in Y, ∫⁻ x in B, F x y
    _ ≤ ∫⁻ y in Y, ∫⁻ x in B, ENNReal.ofReal (1 / ρ ^ 2) * Θ (x / l) ((y - x) / (2 * l)) := by
      refine setLIntegral_mono' hY fun y hy ↦ setLIntegral_mono' hB fun x hx ↦ ?_
      refine (hF x hx y hy).trans ?_
      gcongr
      have hxy := hBY x hx y hy
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le (by linarith) 2)
    _ ≤ ∫⁻ y, ∫⁻ x in B, ENNReal.ofReal (1 / ρ ^ 2) * Θ (x / l) ((y - x) / (2 * l)) :=
      setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in B, ∫⁻ y, ENNReal.ofReal (1 / ρ ^ 2) * Θ (x / l) ((y - x) / (2 * l)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ x in B, ENNReal.ofReal (2 * l / ρ ^ 2) * ∫⁻ t, Θ (x / l) t := by
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_eq_ofReal_mul_lintegral_comp_add_mul
          (fun y ↦ Θ (x / l) ((y - x) / (2 * l))) x (by positivity : 0 < 2 * l),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      · ring
      · funext t
        congr 1
        field_simp
        ring
    _ = ENNReal.ofReal (2 * l / ρ ^ 2) * ∫⁻ x in B, ∫⁻ t, Θ (x / l) t :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The contribution of the gaps next to a block -/

/-- The sum over `γ ≤ J` of the estimates (4.111). -/
private theorem exists_forall_sum_abs_iteratedDeriv_smoothedIndicator_sub_le_of_abs_sub_le
    (J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l c r u s : ℝ, |u - c| ≤ r → |s - c| ≤ r →
      ∑ γ ∈ Finset.range (J + 1),
          |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) u -
            iteratedDeriv γ (smoothedIndicator l) s| ≤
        A * (1 + |u - s|) * (exp (r ^ 2) *
          (exp (-(1 / 4 * (c - l) ^ 2)) + exp (-(1 / 4 * (c + l) ^ 2)))) := by
  choose A hA₀ hA using exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le_of_abs_sub_le
  refine ⟨∑ γ ∈ Finset.range (J + 1), A γ, Finset.sum_nonneg fun γ _ ↦ hA₀ γ,
    fun l c r u s hu hs ↦ ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun γ _ ↦ hA γ l c r u s hu hs

/-- **Estimates (4.108) and (4.110) to (4.112)** for one block: the integral of the majorant of
(4.104) over `x` in the block `[2 n l β, (2 n + 1) l β]` and `y` in the two adjacent gaps is
bounded by `log (1 + (l β) ^ 2)` times Gaussians in the distances of `2 n β` to the points
`± l`. -/
private theorem exists_forall_lintegral_near_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n : ℤ), 0 < l →
      ∫⁻ y in Icc (2 * n * (l * β) - l * β) (2 * n * (l * β)) ∪
          Icc ((2 * n + 1) * (l * β)) ((2 * n + 1) * (l * β) + l * β),
        ∫⁻ x in Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
          ENNReal.ofReal ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
            ∑ γ ∈ Finset.range (J + 1),
              |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv γ (smoothedIndicator l) (x / l)|) ≤
        ENNReal.ofReal (C * Real.log (1 + (l * β) ^ 2) *
          (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)))) := by
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_sum_abs_iteratedDeriv_smoothedIndicator_sub_le_of_abs_sub_le J
  refine ⟨2 * (A * (1 + 2 * β) * exp ((2 * β) ^ 2)), by positivity, fun l n hl ↦ ?_⟩
  have hL : 0 < l * β := mul_pos hl hβ
  have hab : 2 * n * (l * β) ≤ (2 * n + 1) * (l * β) := by linarith
  have hV₀ : 0 ≤ exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)) := by
    positivity
  have h := lintegral_lintegral_le_log_of_le hab hL.le
    (M := A * (1 + 2 * β) * exp ((2 * β) ^ 2) *
      (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2))))
    (by positivity)
    (F := fun x y ↦ ENNReal.ofReal ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
      ∑ γ ∈ Finset.range (J + 1),
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
          iteratedDeriv γ (smoothedIndicator l) (x / l)|)) ?_
  · refine h.trans_eq ?_
    congr 1
    rw [show ((2 * n + 1) * (l * β) - 2 * n * (l * β)) * (l * β) = (l * β) ^ 2 by ring]
    ring
  · intro x hx y hy
    refine ENNReal.ofReal_le_ofReal ?_
    -- the points `x / l` and `y / l` lie in `[(2 n - 1) β, (2 n + 2) β]`
    have hs₁ : 2 * n * β ≤ x / l := by
      rw [le_div_iff₀ hl]
      linarith [hx.1]
    have hs₂ : x / l ≤ (2 * n + 1) * β := by
      rw [div_le_iff₀ hl]
      linarith [hx.2]
    have ht₁ : 2 * n * β - β ≤ y / l := by
      rw [le_div_iff₀ hl]
      rcases hy with hy | hy
      · linarith [hy.1]
      · linarith [hy.1]
    have ht₂ : y / l ≤ (2 * n + 1) * β + β := by
      rw [div_le_iff₀ hl]
      rcases hy with hy | hy
      · linarith [hy.2]
      · linarith [hy.2]
    have e : (x + y) / (2 * l) = (x / l + y / l) / 2 := by
      field_simp
    have hu : |(x + y) / (2 * l) - 2 * n * β| ≤ 2 * β := by
      rw [e, abs_le]
      constructor <;> linarith
    have hs : |x / l - 2 * n * β| ≤ 2 * β := by
      rw [abs_le]
      constructor <;> linarith
    have hus : |(x + y) / (2 * l) - x / l| ≤ 2 * β := by
      rw [e, abs_le]
      constructor <;> linarith
    have hG : exp (-(x - y) ^ 2 / (4 * l ^ 2)) ≤ 1 :=
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - y)])
        (by positivity))
    have hV : exp (-(1 / 4 * (2 * n * β - l) ^ 2)) + exp (-(1 / 4 * (2 * n * β + l) ^ 2)) ≤
        exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)) :=
      add_le_add (exp_le_exp.2 (by nlinarith [sq_nonneg (2 * n * β - l)]))
        (exp_le_exp.2 (by nlinarith [sq_nonneg (2 * n * β + l)]))
    calc (1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
          ∑ γ ∈ Finset.range (J + 1),
            |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
              iteratedDeriv γ (smoothedIndicator l) (x / l)|
      _ ≤ (1 + |x - y|)⁻¹ ^ 2 * 1 *
          (A * (1 + |(x + y) / (2 * l) - x / l|) * (exp ((2 * β) ^ 2) *
            (exp (-(1 / 4 * (2 * n * β - l) ^ 2)) + exp (-(1 / 4 * (2 * n * β + l) ^ 2))))) := by
        gcongr
        exact hA l _ _ _ _ hu hs
      _ ≤ (1 + |x - y|)⁻¹ ^ 2 * 1 * (A * (1 + 2 * β) * (exp ((2 * β) ^ 2) *
            (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2))))) := by
        gcongr
      _ = _ := by ring

/-! ### The contribution of the points far from a block -/

/-- The sum over `γ ≤ J` of the estimates (4.115) to (4.121) in pointwise form. -/
private theorem exists_forall_exp_mul_sum_abs_iteratedDeriv_smoothedIndicator_sub_le (J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l u s : ℝ, 0 ≤ l →
      exp (-(u - s) ^ 2 / 2) * ∑ γ ∈ Finset.range (J + 1),
          |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) u -
            iteratedDeriv γ (smoothedIndicator l) s| ≤
        A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2))) := by
  choose A hA₀ hA using exists_forall_exp_mul_abs_iteratedDeriv_smoothedIndicator_sub_le
  refine ⟨∑ γ ∈ Finset.range (J + 1), A γ, Finset.sum_nonneg fun γ _ ↦ hA₀ γ,
    fun l u s hl ↦ ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun γ _ ↦ hA γ l u s hl

/-- **Estimates (4.114) to (4.121)** for the inner integral: the Gaussian average over `t` of the
differences `2⁻¹ ^ γ * f_l^(γ) (s + t) - f_l^(γ) (s)`, `γ ≤ J`, is bounded by Gaussians in the
distances of `s` to the points `± l`. -/
private theorem exists_forall_lintegral_exp_mul_sum_abs_le (J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l s : ℝ, 0 ≤ l →
      ∫⁻ t, ENNReal.ofReal (exp (-t ^ 2) * ∑ γ ∈ Finset.range (J + 1),
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) (s + t) -
          iteratedDeriv γ (smoothedIndicator l) s|) ≤
        ENNReal.ofReal (A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2)))) := by
  obtain ⟨A, hA₀, hA⟩ := exists_forall_exp_mul_sum_abs_iteratedDeriv_smoothedIndicator_sub_le J
  refine ⟨A * √(2 * π), by positivity, fun l s hl ↦ ?_⟩
  have hV₀ : 0 ≤ exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2)) := by positivity
  calc ∫⁻ t, ENNReal.ofReal (exp (-t ^ 2) * ∑ γ ∈ Finset.range (J + 1),
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) (s + t) -
          iteratedDeriv γ (smoothedIndicator l) s|)
    _ ≤ ∫⁻ t, ENNReal.ofReal (A * (exp (-(1 / 4 * (s - l) ^ 2)) +
          exp (-(1 / 4 * (s + l) ^ 2)))) * ENNReal.ofReal (exp (-(1 / 2) * t ^ 2)) := by
      refine lintegral_mono fun t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hA l (s + t) s hl
      rw [add_sub_cancel_left] at h
      have e : exp (-t ^ 2) = exp (-(1 / 2) * t ^ 2) * exp (-t ^ 2 / 2) := by
        rw [← exp_add]
        congr 1
        ring
      rw [e, mul_assoc, mul_comm (A * _)]
      gcongr
    _ = ENNReal.ofReal (A * (exp (-(1 / 4 * (s - l) ^ 2)) + exp (-(1 / 4 * (s + l) ^ 2)))) *
        ENNReal.ofReal (√(2 * π)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_half_mul_sq]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- **Estimates (4.109) and (4.113) to (4.121)** for one block: the integral of the majorant of
(4.104) over `x` in the block `[2 n l β, (2 n + 1) l β]` and over all `y` which have distance at
least `2 l β` from the block is bounded by Gaussians in the distances of `2 n β` to the points
`± l`. -/
private theorem exists_forall_lintegral_far_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n : ℤ), 0 < l →
      ∫⁻ y in Iic (2 * n * (l * β) - 2 * (l * β)) ∪ Ici ((2 * n + 1) * (l * β) + 2 * (l * β)),
        ∫⁻ x in Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
          ENNReal.ofReal ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
            ∑ γ ∈ Finset.range (J + 1),
              |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv γ (smoothedIndicator l) (x / l)|) ≤
        ENNReal.ofReal (C *
          (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)))) := by
  obtain ⟨A, hA₀, hA⟩ := exists_forall_lintegral_exp_mul_sum_abs_le J
  refine ⟨1 / (2 * β) * (A * exp (β ^ 2 / 2)), by positivity, fun l n hl ↦ ?_⟩
  have hL : 0 < l * β := mul_pos hl hβ
  have hφ : ∀ γ, Measurable (iteratedDeriv γ (smoothedIndicator l)) := fun γ ↦
    ((contDiff_smoothedIndicator l (n := γ)).continuous_iteratedDeriv γ le_rfl).measurable
  have hΘ : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-p.2 ^ 2) *
      ∑ γ ∈ Finset.range (J + 1),
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) (p.1 + p.2) -
          iteratedDeriv γ (smoothedIndicator l) p.1|) := by
    refine ENNReal.measurable_ofReal.comp
      (Measurable.mul (by fun_prop) (Finset.measurable_sum _ fun γ _ ↦ ?_))
    have := hφ γ
    fun_prop
  have hBY : ∀ x ∈ Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
      ∀ y ∈ Iic (2 * n * (l * β) - 2 * (l * β)) ∪ Ici ((2 * n + 1) * (l * β) + 2 * (l * β)),
        2 * (l * β) ≤ |x - y| := by
    rintro x hx y (hy | hy)
    · exact le_trans (by linarith [hx.1, mem_Iic.1 hy]) (le_abs_self _)
    · rw [abs_sub_comm]
      exact le_trans (by linarith [hx.2, mem_Ici.1 hy]) (le_abs_self _)
  have hV₀ : 0 ≤ exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)) := by
    positivity
  -- the inner integral of (4.114) for `x` in the block
  have hinner : ∀ x ∈ Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
      ∫⁻ t, ENNReal.ofReal (exp (-t ^ 2) * ∑ γ ∈ Finset.range (J + 1),
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) (x / l + t) -
          iteratedDeriv γ (smoothedIndicator l) (x / l)|) ≤
        ENNReal.ofReal (A * (exp (β ^ 2 / 2) * (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) +
          exp (-(1 / 8 * (2 * n * β + l) ^ 2))))) := by
    intro x hx
    refine (hA l (x / l) hl.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : |x / l - 2 * n * β| ≤ β := by
      rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hl, div_le_iff₀ hl]
      constructor <;> linarith [hx.1, hx.2]
    have h := exp_add_exp_le_of_abs_sub_le (c := 1 / 4) (by norm_num) hs l
    rw [show (2 : ℝ) * (1 / 4) * β ^ 2 = β ^ 2 / 2 by ring,
      show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num] at h
    gcongr
  calc ∫⁻ y in Iic (2 * n * (l * β) - 2 * (l * β)) ∪ Ici ((2 * n + 1) * (l * β) + 2 * (l * β)),
        ∫⁻ x in Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
          ENNReal.ofReal ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
            ∑ γ ∈ Finset.range (J + 1),
              |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv γ (smoothedIndicator l) (x / l)|)
    _ ≤ ENNReal.ofReal (2 * l / (2 * (l * β)) ^ 2) *
        ∫⁻ x in Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)), ∫⁻ t,
          ENNReal.ofReal (exp (-t ^ 2) * ∑ γ ∈ Finset.range (J + 1),
            |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) (x / l + t) -
              iteratedDeriv γ (smoothedIndicator l) (x / l)|) := by
      refine lintegral_lintegral_le_of_le_abs_sub hl (by positivity) measurableSet_Icc
        (measurableSet_Iic.union measurableSet_Ici) hBY
        (Θ := fun s t ↦ ENNReal.ofReal (exp (-t ^ 2) * ∑ γ ∈ Finset.range (J + 1),
          |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) (s + t) -
            iteratedDeriv γ (smoothedIndicator l) s|)) hΘ fun x _ y _ ↦ le_of_eq ?_
      have e₁ : -(x - y) ^ 2 / (4 * l ^ 2) = -((y - x) / (2 * l)) ^ 2 := by
        field_simp
        ring
      have e₂ : (x + y) / (2 * l) = x / l + (y - x) / (2 * l) := by
        field_simp
        ring
      rw [← ENNReal.ofReal_mul (by positivity), e₁, e₂, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * l / (2 * (l * β)) ^ 2) *
        ∫⁻ _ in Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
          ENNReal.ofReal (A * (exp (β ^ 2 / 2) * (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) +
            exp (-(1 / 8 * (2 * n * β + l) ^ 2))))) := by
      gcongr 1
      exact setLIntegral_mono' measurableSet_Icc hinner
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

/-! ### The integral over the complement of `l β Γ` for one block -/

/-- The decomposition (4.106): the complement of `L Γ` is contained in the union of the two gaps
next to the block `[2 n L, (2 n + 1) L]` and of the set of all points which have distance at
least `2 L` from this block. -/
private theorem compl_dilate_bandSet_subset {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (dilate L bandSet)ᶜ ⊆
      (Icc (2 * n * L - L) (2 * n * L) ∪ Icc ((2 * n + 1) * L) ((2 * n + 1) * L + L)) ∪
        (Iic (2 * n * L - 2 * L) ∪ Ici ((2 * n + 1) * L + 2 * L)) := by
  intro y hy
  have h₀ : y ∉ bandInterval L n := fun h ↦ hy (bandInterval_subset_dilate_bandSet hL n h)
  have h₁ : y ∉ bandInterval L (n - 1) := fun h ↦
    hy (bandInterval_subset_dilate_bandSet hL (n - 1) h)
  have h₂ : y ∉ bandInterval L (n + 1) := fun h ↦
    hy (bandInterval_subset_dilate_bandSet hL (n + 1) h)
  simp only [mem_bandInterval, not_and_or, not_le, Int.cast_sub, Int.cast_add, Int.cast_one]
    at h₀ h₁ h₂
  simp only [mem_union, mem_Icc, mem_Iic, mem_Ici]
  rcases h₀ with h₀ | h₀
  · rcases h₁ with h₁ | h₁
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (Or.inl ⟨by linarith, h₀.le⟩)
  · rcases h₂ with h₂ | h₂
    · exact Or.inl (Or.inr ⟨h₀.le, by linarith⟩)
    · exact Or.inr (Or.inr (by linarith))

/-- If each of the functions `a j`, `j ≤ J`, is bounded by `c * G`, then the sum over `j` of the
integrals of the `a j` can be replaced by `(J + 1) * c` times the integral of `G`. -/
private theorem lintegral_sum_lintegral_le_mul {S B : Set ℝ} {J : ℕ} {a : ℕ → ℝ → ℝ → ℝ≥0∞}
    {G : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j ≤ J, ∀ x y, a j x y ≤ ENNReal.ofReal (c * G x y)) :
    ∫⁻ y in S, ∑ j ∈ Finset.range (J + 1), ∫⁻ x in B, a j x y ≤
      ENNReal.ofReal ((J + 1 : ℕ) * c) * ∫⁻ y in S, ∫⁻ x in B, ENNReal.ofReal (G x y) :=
  calc ∫⁻ y in S, ∑ j ∈ Finset.range (J + 1), ∫⁻ x in B, a j x y
    _ ≤ ∫⁻ y in S, ∑ _j ∈ Finset.range (J + 1),
          ENNReal.ofReal c * ∫⁻ x in B, ENNReal.ofReal (G x y) := by
      refine lintegral_mono fun y ↦ Finset.sum_le_sum fun j hj ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul hc]
      exact h j (Finset.mem_range_succ_iff.1 hj) x y
    _ = ∫⁻ y in S, ENNReal.ofReal ((J + 1 : ℕ) * c) *
          ∫⁻ x in B, ENNReal.ofReal (G x y) := by
      refine lintegral_congr fun y ↦ ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Estimates (4.104) to (4.121)** for one block: the integral of the squared derivatives
`|∂ₓ ^ j g_l (x, y)| ^ 2`, `j ≤ J`, over `x` in the block `[2 n l β, (2 n + 1) l β]` of the set
`l β Γ` and `y` in the complement of `l β Γ` is bounded by a constant multiple of
`(log (1 + (l β) ^ 2) + 1) * (exp (-(2 n β - l) ^ 2 / 8) + exp (-(2 n β + l) ^ 2 / 8))`. The
first term is the contribution (4.108) of the two gaps next to the block, the second term is the
contribution (4.109) of the other gaps. The constant depends only on `β` and `J`. -/
theorem exists_forall_lintegral_iteratedDeriv_kernelDifference_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n : ℤ), 1 ≤ l →
      ∫⁻ y in (dilate (l * β) bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
        ∫⁻ x in bandInterval (l * β) n,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2) ≤
        ENNReal.ofReal (C * Real.log (1 + (l * β) ^ 2) *
          (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)))) +
        ENNReal.ofReal (C *
          (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)))) := by
  obtain ⟨C₀, hC₀, hK⟩ := exists_forall_iteratedDeriv_kernelDifference_sq_le J
  obtain ⟨C₁, hC₁, hnear⟩ := exists_forall_lintegral_near_le hβ J
  obtain ⟨C₂, hC₂, hfar⟩ := exists_forall_lintegral_far_le hβ J
  refine ⟨(J + 1 : ℕ) * C₀ * (C₁ + C₂), by positivity, fun l n hl ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  have hL : 0 < l * β := mul_pos hl₀ hβ
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log (1 + (l * β) ^ 2) := ⟨_, rfl⟩
  have hΛ₀ : 0 ≤ Λ := by
    rw [hΛ]
    exact Real.log_nonneg (by nlinarith [sq_nonneg (l * β)])
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V =
      exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)) := ⟨_, rfl⟩
  have hV₀ : 0 ≤ V := by
    rw [hV]
    positivity
  rw [← hΛ, ← hV]
  calc ∫⁻ y in (dilate (l * β) bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
        ∫⁻ x in bandInterval (l * β) n,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)
    _ ≤ ENNReal.ofReal ((J + 1 : ℕ) * C₀) * ∫⁻ y in (dilate (l * β) bandSet)ᶜ,
        ∫⁻ x in bandInterval (l * β) n,
          ENNReal.ofReal ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
            ∑ γ ∈ Finset.range (J + 1),
              |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv γ (smoothedIndicator l) (x / l)|) :=
      lintegral_sum_lintegral_le_mul hC₀ fun j hj x y ↦
        ENNReal.ofReal_le_ofReal (hK l x y hl j hj)
    _ ≤ ENNReal.ofReal ((J + 1 : ℕ) * C₀) *
        (ENNReal.ofReal (C₁ * Λ * V) + ENNReal.ofReal (C₂ * V)) := by
      gcongr
      rw [hΛ, hV]
      exact ((lintegral_mono_set (compl_dilate_bandSet_subset hL n)).trans
        (lintegral_union_le _ _ _)).trans (add_le_add (hnear l n hl₀) (hfar l n hl₀))
    _ ≤ ENNReal.ofReal ((J + 1 : ℕ) * C₀ * (C₁ + C₂) * Λ * V) +
        ENNReal.ofReal ((J + 1 : ℕ) * C₀ * (C₁ + C₂) * V) := by
      rw [mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have h₁ : 0 ≤ (J + 1 : ℕ) * C₀ * C₂ * Λ * V := by positivity
      have h₂ : 0 ≤ (J + 1 : ℕ) * C₀ * C₁ * V := by positivity
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
      · linarith
      · linarith

/-- The integrals of the squared derivatives `|∂ₓ ^ j g_l (x, y)| ^ 2`, `j ≤ J`, over `x` in a
block of the set `l β Γ` and `y` in the complement of `l β Γ` are finite for `l ≥ 1`, see the
remark on the kernel norms below (4.101) in the thesis. -/
theorem lintegral_sum_lintegral_iteratedDeriv_kernelDifference_lt_top {β l : ℝ} (hβ : 0 < β)
    (hl : 1 ≤ l) (J : ℕ) (n : ℤ) :
    ∫⁻ y in (dilate (l * β) bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
      ∫⁻ x in bandInterval (l * β) n,
        ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2) < ∞ := by
  obtain ⟨C, -, hC⟩ := exists_forall_lintegral_iteratedDeriv_kernelDifference_le hβ J
  exact (hC l n hl).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-! ### The sum over the blocks -/

/-- The logarithm of (4.112) for the dilated set: `log (1 + (l β) ^ 2)` is bounded by a constant
multiple of `log (1 + l)` for `l ≥ 1`. -/
private theorem log_one_add_mul_sq_le {l : ℝ} (hl : 1 ≤ l) (β : ℝ) :
    Real.log (1 + (l * β) ^ 2) ≤
      (2 + Real.log (1 + β ^ 2) / Real.log 2) * Real.log (1 + l) := by
  have hl₀ : 0 < l := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h₁ : Real.log 2 ≤ Real.log (1 + l) := Real.log_le_log two_pos (by linarith)
  have h₂ : 0 ≤ Real.log (1 + β ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg β])
  have h₃ : Real.log (1 + (l * β) ^ 2) ≤ Real.log (1 + β ^ 2) + 2 * Real.log (1 + l) := by
    have e : Real.log ((1 + β ^ 2) * (1 + l) ^ 2) =
        Real.log (1 + β ^ 2) + 2 * Real.log (1 + l) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    rw [← e]
    exact Real.log_le_log (by positivity)
      (by nlinarith [mul_nonneg (sq_nonneg β) hl₀.le, sq_nonneg β, sq_nonneg l])
  have h₄ : Real.log (1 + β ^ 2) ≤ Real.log (1 + β ^ 2) / Real.log 2 * Real.log (1 + l) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left h₁ h₂
  linarith

/-- The Gaussian weights of the blocks are summable to every positive power, uniformly in `l`.
This replaces the lattice sums (A.4), (A.5) and (A.6) for the lattice `2 β ℤ`. -/
private theorem exists_forall_tsum_exp_add_exp_rpow_le {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    ∃ C : ℝ, ∀ l : ℝ,
      Summable (fun n : ℤ ↦ (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) +
        exp (-(1 / 8 * (2 * n * β + l) ^ 2))) ^ p) ∧
      ∑' n : ℤ, (exp (-(1 / 8 * (2 * n * β - l) ^ 2)) +
        exp (-(1 / 8 * (2 * n * β + l) ^ 2))) ^ p ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_rpow_le_of_le_exp_add_exp hp
    (by positivity : (0 : ℝ) < β ^ 2 / 2) zero_le_one 0
  refine ⟨C, fun l ↦ hC (l / (2 * β)) (fun n ↦ n) _ (fun n ↦ by simp) (fun n ↦ by positivity)
    fun n ↦ le_of_eq ?_⟩
  have e₁ : β ^ 2 / 2 * ((n : ℝ) - l / (2 * β)) ^ 2 = 1 / 8 * (2 * n * β - l) ^ 2 := by
    field_simp
    ring
  have e₂ : β ^ 2 / 2 * ((n : ℝ) + l / (2 * β)) ^ 2 = 1 / 8 * (2 * n * β + l) ^ 2 := by
    field_simp
    ring
  rw [one_mul, e₁, e₂]

/-- **The kernel estimates (4.104) to (4.121)** in the proof of Lemma 4.3.2: the sum over the
blocks `[2 n l β, (2 n + 1) l β]`, `n : ℤ`, of the set `l β Γ` of the `q / 2`-th powers of the
integrals of the squared derivatives `|∂ₓ ^ j g_l (x, y)| ^ 2`, `j ≤ J`, over `x` in the block
and `y` in the complement of `l β Γ` is at most `C * log (1 + l) ^ (q / 2)`, for all `l ≥ 1`.
The constant depends only on `β`, `q` and `J`. -/
theorem exists_forall_tsum_rpow_lintegral_iteratedDeriv_kernelDifference_le {β q : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) (J : ℕ) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, (∫⁻ y in (dilate (l * β) bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
        ∫⁻ x in bandInterval (l * β) n,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2) ≤
        ENNReal.ofReal (C * Real.log (1 + l) ^ (q / 2)) := by
  obtain ⟨C₁, hC₁, hblock⟩ := exists_forall_lintegral_iteratedDeriv_kernelDifference_le hβ J
  obtain ⟨C₂, hC₂⟩ := exists_forall_tsum_exp_add_exp_rpow_le hβ (half_pos hq)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq₀ : 0 ≤ q / 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 + Real.log (1 + β ^ 2) / Real.log 2 := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c := by
    have : 0 ≤ Real.log (1 + β ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg β])
    rw [hc]
    positivity
  refine ⟨(C₁ ^ (q / 2) * c ^ (q / 2) + C₁ ^ (q / 2) * (Real.log 2)⁻¹ ^ (q / 2)) * C₂,
    fun l hl ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC₂ l
  -- the logarithms
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log (1 + (l * β) ^ 2) := ⟨_, rfl⟩
  have hΛ₀ : 0 ≤ Λ := by
    rw [hΛ]
    exact Real.log_nonneg (by nlinarith [sq_nonneg (l * β)])
  have hlam : Real.log 2 ≤ Real.log (1 + l) := Real.log_le_log two_pos (by linarith)
  have hlam₀ : 0 ≤ Real.log (1 + l) := hlog2.le.trans hlam
  have hΛle : Λ ≤ c * Real.log (1 + l) := by
    rw [hΛ, hc]
    exact log_one_add_mul_sq_le hl β
  -- the Gaussian weights of the blocks
  obtain ⟨V, hV⟩ : ∃ V : ℤ → ℝ, V = fun n : ℤ ↦
      exp (-(1 / 8 * (2 * n * β - l) ^ 2)) + exp (-(1 / 8 * (2 * n * β + l) ^ 2)) := ⟨_, rfl⟩
  have hV₀ : ∀ n, 0 ≤ V n := fun n ↦ by
    rw [hV]
    positivity
  have hsum' : Summable fun n ↦ V n ^ (q / 2) := by
    rw [hV]
    exact hsum
  have hle' : ∑' n, V n ^ (q / 2) ≤ C₂ := by
    rw [hV]
    exact hle
  have hT₀ : 0 ≤ ∑' n, V n ^ (q / 2) := tsum_nonneg fun n ↦ Real.rpow_nonneg (hV₀ n) _
  have hblock' : ∀ n : ℤ, ∫⁻ y in (dilate (l * β) bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
      ∫⁻ x in bandInterval (l * β) n,
        ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2) ≤
      ENNReal.ofReal (C₁ * Λ * V n) + ENNReal.ofReal (C₁ * V n) := fun n ↦ by
    rw [hΛ, hV]
    exact hblock l n hl
  calc ∑' n : ℤ, (∫⁻ y in (dilate (l * β) bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
        ∫⁻ x in bandInterval (l * β) n,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2)
    _ ≤ ∑' n : ℤ, (ENNReal.ofReal (C₁ * Λ * V n) + ENNReal.ofReal (C₁ * V n)) ^ (q / 2) :=
      tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow (hblock' n) hq₀
    -- inequality (4.105)
    _ ≤ ∑' n : ℤ, (ENNReal.ofReal (C₁ * Λ * V n) ^ (q / 2) +
          ENNReal.ofReal (C₁ * V n) ^ (q / 2)) :=
      tsum_le_tsum fun n ↦ ENNReal.rpow_add_le_add_rpow _ _ hq₀ (by linarith [hq1])
    _ = ∑' n : ℤ, ENNReal.ofReal (((C₁ * Λ) ^ (q / 2) + C₁ ^ (q / 2)) * V n ^ (q / 2)) := by
      refine tsum_congr fun n ↦ ?_
      have := hV₀ n
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₀,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₀,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (hV₀ n), Real.mul_rpow hC₁ (hV₀ n), add_mul]
    _ = ENNReal.ofReal (∑' n : ℤ, ((C₁ * Λ) ^ (q / 2) + C₁ ^ (q / 2)) * V n ^ (q / 2)) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hV₀ n) _))
        (hsum'.mul_left _)).symm
    _ ≤ _ := by
      rw [tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : (C₁ * Λ) ^ (q / 2) ≤
          C₁ ^ (q / 2) * c ^ (q / 2) * Real.log (1 + l) ^ (q / 2) := by
        rw [Real.mul_rpow hC₁ hΛ₀, mul_assoc, ← Real.mul_rpow hc₀ hlam₀]
        gcongr
      have h₂ : C₁ ^ (q / 2) ≤
          C₁ ^ (q / 2) * (Real.log 2)⁻¹ ^ (q / 2) * Real.log (1 + l) ^ (q / 2) := by
        rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.2 hlog2.le) hlam₀]
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ?_ hq₀)
        rw [inv_mul_eq_div, one_le_div hlog2]
        exact hlam
      calc ((C₁ * Λ) ^ (q / 2) + C₁ ^ (q / 2)) * ∑' n, V n ^ (q / 2)
        _ ≤ (C₁ ^ (q / 2) * c ^ (q / 2) * Real.log (1 + l) ^ (q / 2) +
            C₁ ^ (q / 2) * (Real.log 2)⁻¹ ^ (q / 2) * Real.log (1 + l) ^ (q / 2)) * C₂ := by
          gcongr
        _ = _ := by ring

end EnhancedAreaLaws
