/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandIntervals
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums

/-!
# Kernel estimates on the connected components of `βΓ` (thesis, Sections 4.2.2 and 4.2.3)

Let `t_l (x, y) = k_l (x - y) * exp (-(x - y) ^ 2 / 4) * f_l ((x + y) / 2)` be the integral
kernel (4.4) of the operator `T_l`, where `k_l` is the sine kernel (`sineKernel l`) and `f_l` is
the Gaussian-smoothed indicator function of the interval `[-l, l]` (`smoothedIndicator l`). This
file compares `t_l` with the sine kernel on the connected components
`I_n = [2nβ, (2n + 1)β]`, `n : ℤ`, of the set `βΓ`. All statements are estimates for double
Lebesgue integrals, no operator theory is needed.

## Main statements

* `EnhancedAreaLaws.smoothedIndicator_add_le_sqrt_two_mul`: the Harnack-type inequality
  `f_l (y + w) ≤ √2 * exp (w ^ 2) * f_{l / √2} (y / √2)`.
* `EnhancedAreaLaws.exists_forall_sum_relevantBlocks_lintegral_sub_le`: the sum over all `n`
  with `|2nβ| ≤ l` of the `L²` norms of the functions
  `(x, y) ↦ (t_l (x, y) - k_l (x - y)) * 1_{I_n} (y)` is at most `C * l`.
* `EnhancedAreaLaws.exists_forall_tsum_not_mem_relevantBlocks_lintegral_le`: the sum over all
  `n` with `|2nβ| > l` of the squares of the `L²` norms of the functions
  `(x, y) ↦ t_l (x, y) * 1_{I_n} (y)` is at most `C * l`.

In both estimates the constant `C` depends only on `β`, and `l ≥ 1` is arbitrary.

## Implementation notes

* The integrals are lower Lebesgue integrals with values in `ℝ≥0∞`. In this way no integrability
  has to be verified.
* By Tonelli's theorem and the translation invariance of the Lebesgue measure, an integral
  `∫⁻ x, ∫⁻ y in I_n, F x y` is bounded by `|I_n| * ∫⁻ q, g q` as soon as `F x y ≤ g (x - y)`
  for all `x` and all `y ∈ I_n`. All double integrals are estimated in this way.
* The integrals over the difference variable `q = x - y` are not computed by splitting the
  domain of integration. Instead, the integrands are bounded pointwise by multiples of
  `(1 + q ^ 2)⁻¹` and of `(1 + (l * q) ^ 2)⁻¹`, whose integrals over the real line are known.
  This gives slightly worse constants than in the thesis, for example
  `∫ q, k_l q ^ 2 ≤ 2 * l / π` instead of the exact value `l / π`.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### A Harnack-type inequality for `f_l` -/

/-- A Harnack-type inequality for the function `f_l`: a shift of the argument by `w` costs the
factor `√2 * exp (w ^ 2)` and a rescaling by `√2`. Unlike in Lemma A.3.1 (ii), the right-hand
side still decays like a Gaussian in the distance of `y` to the interval `[-l, l]`. -/
theorem smoothedIndicator_add_le_sqrt_two_mul {l : ℝ} (hl : 0 ≤ l) (y w : ℝ) :
    smoothedIndicator l (y + w) ≤
      √2 * exp (w ^ 2) * smoothedIndicator (l / √2) (y / √2) := by
  have hc₁ : Continuous fun ξ : ℝ ↦ exp (-(ξ - (y + w)) ^ 2) := by fun_prop
  have hc₂ : Continuous fun ξ : ℝ ↦ exp (w ^ 2) * exp (-(ξ / √2 - y / √2) ^ 2) := by fun_prop
  have key : ∫ ξ in -l..l, exp (-(ξ - (y + w)) ^ 2) ≤
      ∫ ξ in -l..l, exp (w ^ 2) * exp (-(ξ / √2 - y / √2) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc₁.intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _) fun ξ _ ↦ ?_
    have h : (ξ / √2 - y / √2) ^ 2 = (ξ - y) ^ 2 / 2 := by
      rw [← sub_div, div_pow, sq_sqrt zero_le_two]
    rw [← exp_add, exp_le_exp, h]
    nlinarith [sq_nonneg (ξ - y - 2 * w)]
  -- the substitution `ξ = √2 * η`
  have hsubst : ∫ ξ in -l..l, exp (-(ξ / √2 - y / √2) ^ 2) =
      √2 * ∫ η in -(l / √2)..l / √2, exp (-(η - y / √2) ^ 2) := by
    rw [intervalIntegral.integral_comp_div (fun η ↦ exp (-(η - y / √2) ^ 2))
      (by positivity : (√2 : ℝ) ≠ 0), neg_div, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hsubst] at key
  calc smoothedIndicator l (y + w)
    _ ≤ (√π)⁻¹ * (exp (w ^ 2) * (√2 * ∫ η in -(l / √2)..l / √2, exp (-(η - y / √2) ^ 2))) := by
      rw [smoothedIndicator]
      gcongr
    _ = √2 * exp (w ^ 2) * smoothedIndicator (l / √2) (y / √2) := by
      rw [smoothedIndicator]
      ring

/-! ### Gaussian sums over the connected components -/

/-- A Gaussian in the distance of `|2nβ|` to `l` is a Gaussian in the distance of `n` to one of
the points `± l / (2β)`. -/
private theorem exp_neg_mul_abs_sub_sq_le (hβ : 0 < β) (c l : ℝ) (n : ℤ) :
    exp (-(c * (|2 * n * β| - l) ^ 2)) ≤
      exp (-(4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2)) +
        exp (-(4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2)) := by
  have h : |2 * (n : ℝ) * β| = |(n : ℝ)| * (2 * β) := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hβ]
    ring
  rw [h]
  rcases abs_cases (n : ℝ) with ⟨hn, _⟩ | ⟨hn, _⟩ <;> rw [hn]
  · have e : c * (n * (2 * β) - l) ^ 2 = 4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (exp_pos _).le
  · have e : c * (-n * (2 * β) - l) ^ 2 = 4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- The sum over all `n : ℤ` of a Gaussian in the distance of `|2nβ|` to `l` is bounded
uniformly in `l`. -/
private theorem exists_forall_tsum_exp_neg_mul_abs_sub_sq_le (hβ : 0 < β) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ l : ℝ, Summable (fun n : ℤ ↦ exp (-(c * (|2 * n * β| - l) ^ 2))) ∧
      ∑' n : ℤ, exp (-(c * (|2 * n * β| - l) ^ 2)) ≤ C := by
  have hκ : 0 < 4 * c * β ^ 2 := by positivity
  refine ⟨2 * (exp (2 * (4 * c * β ^ 2)) * ∑' n : ℤ, exp (-(4 * c * β ^ 2 / 2 * n ^ 2))),
    fun l ↦ ?_⟩
  have hs₁ := summable_exp_neg_mul_int_sub_sq hκ (l / (2 * β))
  have hs₂ := summable_exp_neg_mul_int_sub_sq hκ (-(l / (2 * β)))
  have hs : Summable fun n : ℤ ↦ exp (-(c * (|2 * n * β| - l) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n ↦ (exp_pos _).le)
      (fun n ↦ exp_neg_mul_abs_sub_sq_le hβ c l n) (hs₁.add hs₂)
  refine ⟨hs, ?_⟩
  calc ∑' n : ℤ, exp (-(c * (|2 * n * β| - l) ^ 2))
    _ ≤ ∑' n : ℤ, (exp (-(4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2)) +
        exp (-(4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2))) :=
      hs.tsum_le_tsum (fun n ↦ exp_neg_mul_abs_sub_sq_le hβ c l n) (hs₁.add hs₂)
    _ = (∑' n : ℤ, exp (-(4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2))) +
        ∑' n : ℤ, exp (-(4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2)) := hs₁.tsum_add hs₂
    _ ≤ _ := by
      linarith [tsum_exp_neg_mul_int_sub_sq_le hκ (l / (2 * β)),
        tsum_exp_neg_mul_int_sub_sq_le hκ (-(l / (2 * β)))]

/-! ### The square of the sine kernel -/

/-- The bound `|k_l (q) * q| ≤ 1 / π`, which also holds for `q = 0`. -/
private theorem sineKernel_mul_self_sq_le (l q : ℝ) : (sineKernel l q * q) ^ 2 ≤ 1 / π ^ 2 := by
  have h : sineKernel l q * q = sin (l * q) / π := by
    rw [sineKernel, ← mul_sinc (l * q)]
    ring
  rw [h, div_pow]
  gcongr
  exact sin_sq_le_one _

private theorem sineKernel_sq_le (hl : 0 ≤ l) (q : ℝ) : sineKernel l q ^ 2 ≤ l ^ 2 / π ^ 2 := by
  rw [← div_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sineKernel_le hl q) 2

/-- The bounds `|k_l (q)| ≤ l / π` and `|k_l (q)| ≤ 1 / (π |q|)`, combined into one bound by an
integrable function. -/
private theorem sineKernel_sq_le_mul_inv (hl : 0 ≤ l) (q : ℝ) :
    sineKernel l q ^ 2 ≤ 2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹ := by
  have h₁ := sineKernel_sq_le hl q
  have h₂ := sineKernel_mul_self_sq_le l q
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc sineKernel l q ^ 2 * (1 + (l * q) ^ 2)
    _ = sineKernel l q ^ 2 + l ^ 2 * (sineKernel l q * q) ^ 2 := by ring
    _ ≤ l ^ 2 / π ^ 2 + l ^ 2 * (1 / π ^ 2) := by gcongr
    _ = 2 * l ^ 2 / π ^ 2 := by ring

private theorem lintegral_inv_one_add_sq :
    ∫⁻ q : ℝ, ENNReal.ofReal ((1 + q ^ 2)⁻¹) = ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
    (ae_of_all _ fun q ↦ by positivity), integral_univ_inv_one_add_sq]

/-- The integral of the square of the sine kernel is of order `l`. -/
private theorem lintegral_sineKernel_sq_le (hl : 0 < l) :
    ∫⁻ q, ENNReal.ofReal (sineKernel l q ^ 2) ≤ ENNReal.ofReal (2 * l / π) := by
  have hi : Integrable fun q : ℝ ↦ 2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hl.ne').const_mul _
  have hint : ∫ q : ℝ, 2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹ = 2 * l / π := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) l,
      integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 hl), smul_eq_mul]
    field_simp
  calc ∫⁻ q, ENNReal.ofReal (sineKernel l q ^ 2)
    _ ≤ ∫⁻ q, ENNReal.ofReal (2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹) :=
      lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (sineKernel_sq_le_mul_inv hl.le q)
    _ = ENNReal.ofReal (2 * l / π) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun q ↦ by positivity), hint]

/-! ### Reduction of the double integrals to integrals over the difference variable -/

/-- If `F x y ≤ g (x - y)` for all `x` and all `y ∈ s`, then the double integral of `F` over
`ℝ × s` is at most `|s|` times the integral of `g`. -/
private theorem lintegral_lintegral_le_volume_mul_lintegral {s : Set ℝ} (hs : MeasurableSet s)
    {F : ℝ → ℝ → ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ x, ∀ y ∈ s, F x y ≤ g (x - y)) :
    ∫⁻ x, ∫⁻ y in s, F x y ≤ volume s * ∫⁻ q, g q := by
  calc ∫⁻ x, ∫⁻ y in s, F x y
    _ ≤ ∫⁻ x, ∫⁻ y in s, g (x - y) :=
      lintegral_mono fun x ↦ setLIntegral_mono' hs fun y hy ↦ h x y hy
    _ = ∫⁻ y in s, ∫⁻ x, g (x - y) :=
      lintegral_lintegral_swap (hg.comp (measurable_fst.sub measurable_snd)).aemeasurable
    _ = ∫⁻ _ in s, ∫⁻ q, g q := by
      simp only [lintegral_sub_right_eq_self]
    _ = volume s * ∫⁻ q, g q := by
      rw [setLIntegral_const, mul_comm]

/-- The form of `lintegral_lintegral_le_volume_mul_lintegral` which is used below: the bound is
a combination of `q ↦ (1 + q ^ 2)⁻¹` and of the square of the sine kernel. -/
private theorem lintegral_lintegral_le_of_le_ofReal {s : Set ℝ} (hs : MeasurableSet s)
    (hl : 0 < l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {F : ℝ → ℝ → ℝ≥0∞}
    (h : ∀ x, ∀ y ∈ s, F x y ≤
      ENNReal.ofReal (a * (1 + (x - y) ^ 2)⁻¹ + b * sineKernel l (x - y) ^ 2)) :
    ∫⁻ x, ∫⁻ y in s, F x y ≤ volume s * ENNReal.ofReal (a * π + b * (2 * l / π)) := by
  have hk : Measurable (sineKernel l) := (continuous_sineKernel l).measurable
  have h₁ : Measurable fun q : ℝ ↦ ENNReal.ofReal ((1 + q ^ 2)⁻¹) := by fun_prop
  have h₂ : Measurable fun q : ℝ ↦ ENNReal.ofReal (sineKernel l q ^ 2) := by fun_prop
  have hg : Measurable fun q : ℝ ↦
      ENNReal.ofReal (a * (1 + q ^ 2)⁻¹ + b * sineKernel l q ^ 2) := by fun_prop
  refine (lintegral_lintegral_le_volume_mul_lintegral hs hg h).trans ?_
  gcongr
  calc ∫⁻ q, ENNReal.ofReal (a * (1 + q ^ 2)⁻¹ + b * sineKernel l q ^ 2)
    _ = ENNReal.ofReal a * (∫⁻ q, ENNReal.ofReal ((1 + q ^ 2)⁻¹)) +
        ENNReal.ofReal b * ∫⁻ q, ENNReal.ofReal (sineKernel l q ^ 2) := by
      rw [← lintegral_const_mul _ h₁, ← lintegral_const_mul _ h₂,
        ← lintegral_add_left (h₁.const_mul _)]
      refine lintegral_congr fun q ↦ ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul hb]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal π + ENNReal.ofReal b * ENNReal.ofReal (2 * l / π) := by
      rw [lintegral_inv_one_add_sq]
      gcongr
      exact lintegral_sineKernel_sq_le hl
    _ = ENNReal.ofReal (a * π + b * (2 * l / π)) := by
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem eNorm_sq_eq_ofReal_norm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-! ### Pointwise bounds for the kernel `t_l` -/

private theorem abs_sub_le_of_mem_bandInterval (hβ : 0 < β) {n : ℤ} {y : ℝ}
    (hy : y ∈ bandInterval β n) : |y - 2 * n * β| ≤ β := by
  rw [mem_bandInterval] at hy
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

/-- The square of the kernel `t_l` is bounded by the square of the sine kernel in the difference
variable times a function of the second variable alone. -/
private theorem norm_momentumKernel_one_sq_le (hl : 0 ≤ l) (x y : ℝ) :
    ‖momentumKernel 1 l (x, y)‖ ^ 2 ≤
      sineKernel l (x - y) ^ 2 * (√2 * smoothedIndicator (l / √2) (y / √2)) := by
  have hQ : (x + y) / 2 = y + (x - y) / 2 := by ring
  have h₀ := smoothedIndicator_nonneg hl ((x + y) / 2)
  have h₁ := smoothedIndicator_le_one l ((x + y) / 2)
  have hW := smoothedIndicator_add_le_sqrt_two_mul hl y ((x - y) / 2)
  rw [← hQ] at hW
  have hW₀ : 0 ≤ smoothedIndicator (l / √2) (y / √2) :=
    smoothedIndicator_nonneg (by positivity) _
  have he : exp (-(x - y) ^ 2 / 4) ^ 2 * exp (((x - y) / 2) ^ 2) ≤ 1 := by
    rw [sq, ← exp_add, ← exp_add, exp_le_one_iff]
    nlinarith [sq_nonneg (x - y)]
  rw [momentumKernel_one_apply, Complex.norm_real, norm_eq_abs, sq_abs]
  calc (sineKernel l (x - y) * exp (-(x - y) ^ 2 / 4) * smoothedIndicator l ((x + y) / 2)) ^ 2
    _ = sineKernel l (x - y) ^ 2 * exp (-(x - y) ^ 2 / 4) ^ 2 *
        smoothedIndicator l ((x + y) / 2) ^ 2 := by ring
    _ ≤ sineKernel l (x - y) ^ 2 * exp (-(x - y) ^ 2 / 4) ^ 2 *
        (√2 * exp (((x - y) / 2) ^ 2) * smoothedIndicator (l / √2) (y / √2)) := by
      gcongr
      nlinarith
    _ = sineKernel l (x - y) ^ 2 * (exp (-(x - y) ^ 2 / 4) ^ 2 * exp (((x - y) / 2) ^ 2)) *
        (√2 * smoothedIndicator (l / √2) (y / √2)) := by ring
    _ ≤ sineKernel l (x - y) ^ 2 * 1 * (√2 * smoothedIndicator (l / √2) (y / √2)) := by gcongr
    _ = sineKernel l (x - y) ^ 2 * (√2 * smoothedIndicator (l / √2) (y / √2)) := by ring

/-- On a connected component `I_n` with `l ≤ |2nβ|`, the function `y ↦ f_{l / √2} (y / √2)` is
bounded by a Gaussian in the distance of `|2nβ|` to `l`. -/
private theorem smoothedIndicator_div_sqrt_two_le (hβ : 0 < β) {n : ℤ}
    (hn : l ≤ |2 * n * β|) {y : ℝ} (hy : y ∈ bandInterval β n) :
    smoothedIndicator (l / √2) (y / √2) ≤
      exp (β ^ 2 / 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) := by
  have hy' := abs_sub_le_of_mem_bandInterval hβ hy
  have habs : |2 * n * β| - β ≤ |y| := by
    have := abs_sub_abs_le_abs_sub (2 * n * β) y
    rw [abs_sub_comm] at this
    linarith
  rw [← exp_add]
  obtain hu | hu := le_or_gt (|2 * n * β| - l) β
  · -- the trivial bound `f ≤ 1` suffices if `|2nβ|` is close to `l`
    calc smoothedIndicator (l / √2) (y / √2)
      _ ≤ 1 := smoothedIndicator_le_one _ _
      _ ≤ exp (β ^ 2 / 2 + -(1 / 4 * (|2 * n * β| - l) ^ 2)) := by
        rw [one_le_exp_iff]
        nlinarith
  · -- otherwise `I_n` lies outside of `[-l, l]`, where `f` has Gaussian decay
    have h2 : (0 : ℝ) < √2 := by positivity
    have hly : l / √2 ≤ |y / √2| := by
      rw [abs_div, abs_of_pos h2]
      gcongr
      linarith
    have h := smoothedIndicator_le_exp_of_le_abs hly
    have h3 : (|y / √2| - l / √2) ^ 2 = (|y| - l) ^ 2 / 2 := by
      rw [abs_div, abs_of_pos h2, ← sub_div, div_pow, sq_sqrt zero_le_two]
    rw [h3] at h
    calc smoothedIndicator (l / √2) (y / √2)
      _ ≤ exp (-((|y| - l) ^ 2 / 2)) / 2 := h
      _ ≤ exp (-((|y| - l) ^ 2 / 2)) := half_le_self (exp_pos _).le
      _ ≤ exp (β ^ 2 / 2 + -(1 / 4 * (|2 * n * β| - l) ^ 2)) := by
        rw [exp_le_exp]
        nlinarith [mul_nonneg (sub_nonneg.2 (by linarith : |2 * n * β| - l - β ≤ |y| - l))
          (by linarith : (0 : ℝ) ≤ |y| - l + (|2 * n * β| - l - β)),
          sq_nonneg (|2 * n * β| - l - 2 * β)]

/-- The inequality behind `norm_momentumKernel_one_sub_sq_le`, for real numbers `k`, `g` and `f`
in place of `k_l (q)`, `exp (-q ^ 2 / 4)` and `f_l ((x + y) / 2)`. -/
private theorem sq_mul_one_sub_mul_sq_le {k g f q ε c : ℝ} (hkq : (k * q) ^ 2 ≤ c)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) (hg₂ : 1 - g ≤ q ^ 2 / 4) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hε : |q| ≤ 1 → 1 - f ≤ ε) :
    k ^ 2 * (1 - g * f) ^ 2 ≤ 2 * c * (1 + q ^ 2)⁻¹ + 2 * ε ^ 2 * k ^ 2 := by
  have hc : 0 ≤ c := (sq_nonneg _).trans hkq
  have hd₀ : 0 ≤ 1 - g * f := by nlinarith
  have hd₁ : 1 - g * f ≤ 1 := by nlinarith [mul_nonneg hg₀ hf₀]
  obtain hq | hq := le_or_gt |q| 1
  · -- for `|q| ≤ 1` we use `1 - g * f = (1 - g) + g * (1 - f) ≤ q ^ 2 / 4 + ε`
    have hε' := hε hq
    have hε₀ : 0 ≤ ε := by linarith
    have hq2 : q ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg q) hq
    have hd₂ : 1 - g * f ≤ q ^ 2 / 4 + ε := by
      nlinarith [mul_nonneg hg₀ (sub_nonneg.2 hf₁),
        mul_nonneg (sub_nonneg.2 hg₁) (sub_nonneg.2 hf₁)]
    have hd₃ : (1 - g * f) ^ 2 ≤ q ^ 4 / 8 + 2 * ε ^ 2 :=
      calc (1 - g * f) ^ 2
        _ ≤ (q ^ 2 / 4 + ε) ^ 2 := pow_le_pow_left₀ hd₀ hd₂ 2
        _ ≤ q ^ 4 / 8 + 2 * ε ^ 2 := by nlinarith [sq_nonneg (q ^ 2 / 4 - ε)]
    have hinv : 1 / 2 ≤ (1 + q ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    calc k ^ 2 * (1 - g * f) ^ 2
      _ ≤ k ^ 2 * (q ^ 4 / 8 + 2 * ε ^ 2) := by gcongr
      _ = (k * q) ^ 2 * q ^ 2 / 8 + 2 * ε ^ 2 * k ^ 2 := by ring
      _ ≤ c * 1 / 8 + 2 * ε ^ 2 * k ^ 2 := by gcongr
      _ ≤ 2 * c * (1 / 2) + 2 * ε ^ 2 * k ^ 2 := by linarith
      _ ≤ 2 * c * (1 + q ^ 2)⁻¹ + 2 * ε ^ 2 * k ^ 2 := by gcongr
  · -- for `|q| > 1` we use `1 - g * f ≤ 1` and the decay of `k`
    have hq2 : 1 ≤ q ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ hq.le
    have h₁ : k ^ 2 * (1 - g * f) ^ 2 ≤ k ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ hd₀ hd₁)
    have h₂ : k ^ 2 ≤ 2 * c * (1 + q ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc k ^ 2 * (1 + q ^ 2)
        _ ≤ k ^ 2 * (2 * q ^ 2) := by
          gcongr
          linarith
        _ = 2 * (k * q) ^ 2 := by ring
        _ ≤ 2 * c := by gcongr
    have h₃ : 0 ≤ 2 * ε ^ 2 * k ^ 2 := by positivity
    linarith

/-- A pointwise bound for the difference of the kernel `t_l` and the sine kernel, in terms of a
bound `ε` for `1 - f_l ((x + y) / 2)` which is only needed close to the diagonal. -/
private theorem norm_momentumKernel_one_sub_sq_le (hl : 0 ≤ l) {ε : ℝ} (x y : ℝ)
    (hε : |x - y| ≤ 1 → 1 - smoothedIndicator l ((x + y) / 2) ≤ ε) :
    ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ ^ 2 ≤
      2 / π ^ 2 * (1 + (x - y) ^ 2)⁻¹ + 2 * ε ^ 2 * sineKernel l (x - y) ^ 2 := by
  have h := sq_mul_one_sub_mul_sq_le (sineKernel_mul_self_sq_le l (x - y))
    (exp_pos (-(x - y) ^ 2 / 4)).le (exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - y)]))
    (by linarith [add_one_le_exp (-(x - y) ^ 2 / 4)])
    (smoothedIndicator_nonneg hl ((x + y) / 2)) (smoothedIndicator_le_one l ((x + y) / 2)) hε
  rw [mul_one_div] at h
  refine le_of_eq_of_le ?_ h
  rw [momentumKernel_one_apply, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, sq_abs]
  ring

/-- For `y` in a connected component `I_n` with `|2nβ| ≤ l` and `|x - y| ≤ 1`, the number
`1 - f_l ((x + y) / 2)` is bounded by a Gaussian in the distance of `|2nβ|` to `l`. -/
private theorem one_sub_smoothedIndicator_le_of_mem_bandInterval (hβ : 0 < β) {n : ℤ}
    (hn : |2 * n * β| ≤ l) {x y : ℝ} (hy : y ∈ bandInterval β n) (hxy : |x - y| ≤ 1) :
    1 - smoothedIndicator l ((x + y) / 2) ≤
      exp ((β + 1 / 2) ^ 2) * exp (-(1 / 2 * (|2 * n * β| - l) ^ 2)) := by
  have hl : 0 ≤ l := (abs_nonneg _).trans hn
  have hy' := abs_sub_le_of_mem_bandInterval hβ hy
  have hQ : |(x + y) / 2| ≤ |2 * n * β| + (β + 1 / 2) := by
    have e : (x + y) / 2 = 2 * n * β + (y - 2 * n * β) + (x - y) / 2 := by ring
    rw [e]
    calc |2 * n * β + (y - 2 * n * β) + (x - y) / 2|
      _ ≤ |2 * n * β + (y - 2 * n * β)| + |(x - y) / 2| := abs_add_le _ _
      _ ≤ |2 * n * β| + |y - 2 * n * β| + |(x - y) / 2| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ |2 * n * β| + (β + 1 / 2) := by
        rw [abs_div, abs_two]
        linarith
  rw [← exp_add]
  obtain hu | hu := le_or_gt (l - |2 * n * β|) (β + 1 / 2)
  · -- the trivial bound `1 - f ≤ 1` suffices if `|2nβ|` is close to `l`
    calc 1 - smoothedIndicator l ((x + y) / 2)
      _ ≤ 1 := by linarith [smoothedIndicator_nonneg hl ((x + y) / 2)]
      _ ≤ exp ((β + 1 / 2) ^ 2 + -(1 / 2 * (|2 * n * β| - l) ^ 2)) := by
        rw [one_le_exp_iff]
        nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hn)]
  · -- otherwise `(x + y) / 2` lies inside of `[-l, l]`, where `1 - f` has Gaussian decay
    have hQl : |(x + y) / 2| ≤ l := by linarith
    refine (one_sub_smoothedIndicator_le_exp_of_abs_le hQl).trans ?_
    rw [exp_le_exp]
    nlinarith [mul_nonneg
      (sub_nonneg.2 (by linarith : l - |2 * n * β| - (β + 1 / 2) ≤ l - |(x + y) / 2|))
      (by linarith : (0 : ℝ) ≤ l - |(x + y) / 2| + (l - |2 * n * β| - (β + 1 / 2))),
      sq_nonneg (l - |2 * n * β| - 2 * (β + 1 / 2))]

/-! ### Estimates for a single connected component -/

/-- If `l ≤ |2nβ|`, then the square of the `L²` norm of `(x, y) ↦ t_l (x, y) * 1_{I_n} (y)` is
bounded by `l` times a Gaussian in the distance of `|2nβ|` to `l`. -/
private theorem lintegral_lintegral_eNorm_momentumKernel_sq_le (hβ : 0 < β) (hl : 0 < l)
    {n : ℤ} (hn : l ≤ |2 * n * β|) :
    ∫⁻ x, ∫⁻ y in bandInterval β n, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (β * (2 * l / π) * (√2 * exp (β ^ 2 / 2)) *
        exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) := by
  have h := lintegral_lintegral_le_of_le_ofReal (measurableSet_bandInterval β n) hl le_rfl
    (by positivity :
      (0 : ℝ) ≤ √2 * (exp (β ^ 2 / 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))))
    (F := fun x y ↦ ‖momentumKernel 1 l (x, y)‖ₑ ^ 2) fun x y hy ↦ by
      rw [eNorm_sq_eq_ofReal_norm_sq, zero_mul, zero_add, mul_comm]
      refine ENNReal.ofReal_le_ofReal ((norm_momentumKernel_one_sq_le hl.le x y).trans ?_)
      gcongr
      exact smoothedIndicator_div_sqrt_two_le hβ hn hy
  refine h.trans_eq ?_
  rw [volume_bandInterval, ← ENNReal.ofReal_mul hβ.le]
  congr 1
  ring

/-- If `|2nβ| ≤ l`, then the square of the `L²` norm of
`(x, y) ↦ (t_l (x, y) - k_l (x - y)) * 1_{I_n} (y)` is bounded by a constant plus `l` times a
Gaussian in the distance of `|2nβ|` to `l`. -/
private theorem lintegral_lintegral_eNorm_momentumKernel_sub_sq_le (hβ : 0 < β) (hl : 0 < l)
    {n : ℤ} (hn : |2 * n * β| ≤ l) :
    ∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (β * (2 / π) + β * (4 * l / π) *
        (exp ((β + 1 / 2) ^ 2) * exp (-(1 / 2 * (|2 * n * β| - l) ^ 2))) ^ 2) := by
  have h := lintegral_lintegral_le_of_le_ofReal (measurableSet_bandInterval β n) hl
    (by positivity : (0 : ℝ) ≤ 2 / π ^ 2)
    (by positivity : (0 : ℝ) ≤
      2 * (exp ((β + 1 / 2) ^ 2) * exp (-(1 / 2 * (|2 * n * β| - l) ^ 2))) ^ 2)
    (F := fun x y ↦ ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2)
    fun x y hy ↦ by
      rw [eNorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_le_ofReal (norm_momentumKernel_one_sub_sq_le hl.le x y fun hxy ↦
        one_sub_smoothedIndicator_le_of_mem_bandInterval hβ hn hy hxy)
  refine h.trans_eq ?_
  rw [volume_bandInterval, ← ENNReal.ofReal_mul hβ.le]
  congr 1
  field_simp
  ring

private theorem sqrt_add_mul_sq_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε) :
    √(a + b * ε ^ 2) ≤ √a + √b * ε := by
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc a + b * ε ^ 2
    _ = √a ^ 2 + (√b * ε) ^ 2 := by rw [mul_pow, sq_sqrt ha, sq_sqrt hb]
    _ ≤ (√a + √b * ε) ^ 2 := by
      nlinarith [mul_nonneg (sqrt_nonneg a) (mul_nonneg (sqrt_nonneg b) hε)]

/-- The estimate `lintegral_lintegral_eNorm_momentumKernel_sub_sq_le` for the `L²` norm itself
instead of its square. -/
private theorem rpow_lintegral_lintegral_eNorm_momentumKernel_sub_sq_le (hβ : 0 < β)
    (hl : 0 < l) {n : ℤ} (hn : |2 * n * β| ≤ l) :
    (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (√(β * (2 / π)) + √(β * (4 * l / π)) *
        (exp ((β + 1 / 2) ^ 2) * exp (-(1 / 2 * (|2 * n * β| - l) ^ 2)))) := by
  refine (ENNReal.rpow_le_rpow (lintegral_lintegral_eNorm_momentumKernel_sub_sq_le hβ hl hn)
    (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal
    (sqrt_add_mul_sq_le (by positivity) (by positivity) (by positivity))

/-! ### The main estimates -/

/-- On the connected components `I_n = [2nβ, (2n + 1)β]` of `βΓ` with `|2nβ| ≤ l`, the kernel
`t_l` of `T_l` is close to the sine kernel: the sum over these `n` of the `L²` norms of the
functions `(x, y) ↦ (t_l (x, y) - k_l (x - y)) * 1_{I_n} (y)` is at most a constant multiple
of `l`, although the number of summands is of order `l` and each of the two kernels alone has an
`L²` norm of order `√l`. The constant depends only on `β`. -/
theorem exists_forall_sum_relevantBlocks_lintegral_sub_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑ n ∈ relevantBlocks β l, (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_exp_neg_mul_abs_sub_sq_le hβ (c := 1 / 2) (by norm_num)
  refine ⟨√(β * (2 / π)) * (1 / β + 1) + √(β * (4 / π)) * (exp ((β + 1 / 2) ^ 2) * C),
    fun l hl ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC l
  have hl₀ : 0 < l := by linarith
  have h₁ := card_relevantBlocks_le hl₀.le hβ
  have h₂ : ∑ n ∈ relevantBlocks β l, exp (-(1 / 2 * (|2 * n * β| - l) ^ 2)) ≤ C :=
    (hsum.sum_le_tsum _ fun n _ ↦ (exp_pos _).le).trans hle
  have h₃ : √(β * (4 * l / π)) ≤ √(β * (4 / π)) * l := by
    rw [show β * (4 * l / π) = β * (4 / π) * l by ring, sqrt_mul (by positivity)]
    gcongr
    exact sqrt_le_iff.2 ⟨hl₀.le, by nlinarith⟩
  calc ∑ n ∈ relevantBlocks β l, (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    _ ≤ ∑ n ∈ relevantBlocks β l, ENNReal.ofReal (√(β * (2 / π)) + √(β * (4 * l / π)) *
          (exp ((β + 1 / 2) ^ 2) * exp (-(1 / 2 * (|2 * n * β| - l) ^ 2)))) :=
      Finset.sum_le_sum fun n hn ↦ rpow_lintegral_lintegral_eNorm_momentumKernel_sub_sq_le hβ hl₀
        ((mem_relevantBlocks hβ).1 hn)
    _ = ENNReal.ofReal (∑ n ∈ relevantBlocks β l, (√(β * (2 / π)) + √(β * (4 * l / π)) *
          (exp ((β + 1 / 2) ^ 2) * exp (-(1 / 2 * (|2 * n * β| - l) ^ 2))))) :=
      (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal ((√(β * (2 / π)) * (1 / β + 1) +
          √(β * (4 / π)) * (exp ((β + 1 / 2) ^ 2) * C)) * l) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.mul_sum]
      calc ((relevantBlocks β l).card : ℝ) * √(β * (2 / π)) + √(β * (4 * l / π)) *
            (exp ((β + 1 / 2) ^ 2) *
              ∑ n ∈ relevantBlocks β l, exp (-(1 / 2 * (|2 * n * β| - l) ^ 2)))
        _ ≤ (l / β + 1) * √(β * (2 / π)) +
            √(β * (4 / π)) * l * (exp ((β + 1 / 2) ^ 2) * C) := by gcongr
        _ ≤ (l / β + l) * √(β * (2 / π)) +
            √(β * (4 / π)) * l * (exp ((β + 1 / 2) ^ 2) * C) := by gcongr
        _ = (√(β * (2 / π)) * (1 / β + 1) +
            √(β * (4 / π)) * (exp ((β + 1 / 2) ^ 2) * C)) * l := by ring

/-- The connected components `I_n = [2nβ, (2n + 1)β]` of `βΓ` with `|2nβ| > l` are negligible:
the sum over these `n` of the squares of the `L²` norms of the functions
`(x, y) ↦ t_l (x, y) * 1_{I_n} (y)` is at most a constant multiple of `l`. The constant depends
only on `β`. -/
theorem exists_forall_tsum_not_mem_relevantBlocks_lintegral_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, (if n ∈ relevantBlocks β l then 0 else
        ∫⁻ x, ∫⁻ y in bandInterval β n, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_exp_neg_mul_abs_sub_sq_le hβ (c := 1 / 4) (by norm_num)
  refine ⟨β * (2 / π) * (√2 * exp (β ^ 2 / 2)) * C, fun l hl ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC l
  have hl₀ : 0 < l := by linarith
  calc ∑' n : ℤ, (if n ∈ relevantBlocks β l then 0 else
        ∫⁻ x, ∫⁻ y in bandInterval β n, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2)
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (β * (2 * l / π) * (√2 * exp (β ^ 2 / 2)) *
          exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) := by
      refine tsum_le_tsum fun n ↦ ?_
      split_ifs with hn
      · exact zero_le
      · rw [mem_relevantBlocks hβ, not_le] at hn
        exact lintegral_lintegral_eNorm_momentumKernel_sq_le hβ hl₀ hn.le
    _ = ENNReal.ofReal (∑' n : ℤ, β * (2 * l / π) * (√2 * exp (β ^ 2 / 2)) *
          exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsum.mul_left _)).symm
    _ ≤ ENNReal.ofReal (β * (2 / π) * (√2 * exp (β ^ 2 / 2)) * C * l) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [tsum_mul_left]
      calc β * (2 * l / π) * (√2 * exp (β ^ 2 / 2)) *
            ∑' n : ℤ, exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))
        _ ≤ β * (2 * l / π) * (√2 * exp (β ^ 2 / 2)) * C := by gcongr
        _ = β * (2 / π) * (√2 * exp (β ^ 2 / 2)) * C * l := by ring

end EnhancedAreaLaws
