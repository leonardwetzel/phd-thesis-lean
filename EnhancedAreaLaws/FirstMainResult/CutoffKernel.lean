/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicator
public import EnhancedAreaLaws.FirstMainResult.Reduction
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The integral kernels of `1_{[-L,L]²} V` and of `T_L` (thesis, equation (4.4))

Let `V : L²(ℝ) → L²(ℝ²)` be the isometry `V g = ∫ ψ_k g (k) dk` onto the lowest Landau level
(`lllIsometry`). In this file we show that the operator `W_L = 1_{[-L,L]²} V` (`boxCutoff`) is the
integral operator with the square-integrable kernel `(x, k) ↦ 1_{[-L,L]²} (x) ψ_k (x)`, and we
evaluate the integral of `conj (ψ_k) * ψ_k'` over the square `[-L, L]²`. Its value is the integral
kernel `t_L (k, k')` of the operator `T_L = W_L† W_L` in equation (4.4) of the thesis.

## Main definitions

* `EnhancedAreaLaws.boxCutoffKernel B L`: the integral kernel `(x, k) ↦ 1_{[-L,L]²} (x) ψ_k (x)`
  of `W_L = 1_{[-L,L]²} V`.
* `EnhancedAreaLaws.momentumKernel B L`: the function
  `t_L (k, k') = L / π * sinc (L (k - k')) * exp (-(k - k') ^ 2 / (4 B)) * f ((k + k') / (2 √B))`,
  where `f = smoothedIndicator (√B * L)` is the function `f_l` of equation (4.5) with `l = √B L`.

## Main statements

* `EnhancedAreaLaws.memLp_boxCutoffKernel`: the kernel of `W_L` is square-integrable.
* `EnhancedAreaLaws.boxCutoff_eq_integralOperator`: `W_L` is the integral operator with kernel
  `boxCutoffKernel B L`.
* `EnhancedAreaLaws.isCompactOperator_boxCutoff`, `EnhancedAreaLaws.eSchattenNorm_two_boxCutoff_sq`:
  the operator `W_L` is compact, and the square of its Hilbert-Schmidt norm is
  `B / (2π) * |[-L, L]²|`.
* `EnhancedAreaLaws.integral_conj_landauWave_mul_landauWave_box`: equation (4.4), for `0 ≤ L` the
  integral of `conj (ψ_k) * ψ_k'` over `[-L, L]²` is `momentumKernel B L (k, k')`. The version
  `EnhancedAreaLaws.integral_conj_boxCutoffKernel_mul` is stated in terms of the kernel of `W_L`,
  and `EnhancedAreaLaws.integral_norm_landauWave_sq_box` is the case `k = k'`.
* `EnhancedAreaLaws.norm_momentumKernel_le`: the bound
  `‖t_L (k, k')‖ ≤ L / π * exp (-(k - k') ^ 2 / (4 B))`.
* `integral_exp_I_mul_mul_eq_sinc`: `∫ y in -L..L, exp (i a y) = 2 L sinc (L a)`.

## Implementation notes

* The thesis states equation (4.4) for `B = 1` and writes `sin (L (k - k')) / (π (k - k'))`, with
  the convention that this is `L / π` for `k = k'`. We write `L / π * sinc (L (k - k'))` instead,
  see `EnhancedAreaLaws.momentumKernel_of_ne` and `EnhancedAreaLaws.momentumKernel_self`. The form
  of the kernel for `B = 1` is `EnhancedAreaLaws.momentumKernel_one`.
* The evaluation of the integral assumes `0 ≤ L`: for `L < 0` the square `[-L, L]²` is empty,
  whereas the function `momentumKernel B L` does not vanish.
* This file does not show that `momentumBoxOperator hB L` is the integral operator with kernel
  `momentumKernel B L`. This needs a formula for the kernel of a composition of two integral
  operators, to which `integral_conj_boxCutoffKernel_mul` can then be applied.
-/

@[expose] public section

open MeasureTheory Set Real
open Complex (I)
open scoped ENNReal Complex

/-! ### Auxiliary result: the integral of a plane wave over an interval -/

/-- The integral of the plane wave `y ↦ exp (i a y)` over the interval `[-L, L]`. This is a
rescaled version of `integral_exp_mul_I_eq_sinc`. -/
theorem integral_exp_I_mul_mul_eq_sinc (L a : ℝ) :
    ∫ y in -L..L, cexp (I * (a * y)) = 2 * L * sinc (L * a) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [two_mul]
  · calc ∫ y in -L..L, cexp (I * (a * y))
      _ = ∫ y in -L..L, cexp ((a * y : ℝ) * I) := by
        simp_rw [Complex.ofReal_mul, mul_comm I]
      _ = a⁻¹ • ∫ t in a * -L..a * L, cexp (t * I) :=
        intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ cexp (t * I)) ha
      _ = 2 * L * sinc (L * a) := by
        rw [mul_neg, integral_exp_mul_I_eq_sinc, mul_comm a L, Complex.real_smul]
        norm_cast
        field_simp

namespace EnhancedAreaLaws

variable {B L : ℝ}

/-! ### The square `[-L, L]²` -/

/-- The area of the square `[-L, L]²`. -/
theorem volume_box (L : ℝ) : volume (box L) = ENNReal.ofReal (2 * L) ^ 2 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
    sq]

theorem volume_box_of_nonneg (hL : 0 ≤ L) : volume (box L) = ENNReal.ofReal ((2 * L) ^ 2) := by
  rw [volume_box, ENNReal.ofReal_pow (by positivity)]

/-! ### The integral kernel of `1_{[-L,L]²} V` -/

/-- The integral kernel `(x, k) ↦ 1_{[-L,L]²}(x) ψ_k(x)` of the operator `1_{[-L,L]²} V`. -/
noncomputable def boxCutoffKernel (B L : ℝ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  (box L).indicator (fun x ↦ landauWave B p.2 x) p.1

theorem boxCutoffKernel_of_mem {x : ℝ × ℝ} (hx : x ∈ box L) (k : ℝ) :
    boxCutoffKernel B L (x, k) = landauWave B k x :=
  indicator_of_mem hx _

theorem boxCutoffKernel_of_notMem {x : ℝ × ℝ} (hx : x ∉ box L) (k : ℝ) :
    boxCutoffKernel B L (x, k) = 0 :=
  indicator_of_notMem hx _

@[fun_prop]
theorem measurable_boxCutoffKernel (B L : ℝ) : Measurable (boxCutoffKernel B L) := by
  have h : boxCutoffKernel B L =
      (Prod.fst ⁻¹' box L).indicator fun p : (ℝ × ℝ) × ℝ ↦ landauWave B p.2 p.1 := by
    ext p
    by_cases hp : p.1 ∈ box L <;> simp [boxCutoffKernel, hp]
  rw [h]
  exact (Measurable.landauWave measurable_snd measurable_fst).indicator
    (measurable_fst (measurableSet_box L))

/-- The square of the `L²` norm of the kernel of `1_{[-L,L]²} V` is `B / (2π)` times the area of
the square `[-L, L]²`. -/
theorem eLpNorm_two_boxCutoffKernel_sq (hB : 0 < B) (L : ℝ) :
    eLpNorm (boxCutoffKernel B L) 2 ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) ^ 2 =
      ENNReal.ofReal (B / (2 * π)) * volume (box L) := by
  -- the square of the `L²` norm of `k ↦ ψ_k (x)` is `B / (2π)` for every `x`
  have h (x : ℝ × ℝ) : eLpNorm (fun k ↦ boxCutoffKernel B L (x, k)) 2 volume ^ 2 =
      (box L).indicator (fun _ ↦ ENNReal.ofReal (B / (2 * π))) x := by
    by_cases hx : x ∈ box L
    · simp_rw [boxCutoffKernel_of_mem hx, indicator_of_mem hx]
      rw [eLpNorm_two_sq_eq_lintegral (memLp_landauWave hB x).aestronglyMeasurable,
        lintegral_eNorm_landauWave_sq hB]
    · simp [boxCutoffKernel_of_notMem hx, indicator_of_notMem hx]
  rw [eLpNorm_two_prod_sq (measurable_boxCutoffKernel B L).aestronglyMeasurable]
  simp_rw [h]
  rw [lintegral_indicator_const (measurableSet_box L)]

/-- The kernel of `1_{[-L,L]²} V` is square-integrable. -/
theorem memLp_boxCutoffKernel (hB : 0 < B) (L : ℝ) :
    MemLp (boxCutoffKernel B L) 2 ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
  have h : eLpNorm (boxCutoffKernel B L) 2 (volume.prod volume) ^ 2 < ∞ := by
    rw [eLpNorm_two_boxCutoffKernel_sq hB, volume_box]
    finiteness
  exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero

/-- The operator `W_L = 1_{[-L,L]²} V` is the integral operator with kernel
`(x, k) ↦ 1_{[-L,L]²} (x) ψ_k (x)`. -/
theorem boxCutoff_eq_integralOperator (hB : 0 < B) (L : ℝ) :
    boxCutoff hB L =
      integralOperator ((memLp_boxCutoffKernel hB L).toLp (boxCutoffKernel B L)) := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_indicatorCLM ℂ (measurableSet_box L) (lllIsometry hB g),
    lllIsometry_ae_eq hB g, integralOperator_toLp_ae_eq (memLp_boxCutoffKernel hB L) g]
    with x h₁ h₂ h₃
  rw [h₃]
  refine h₁.trans ?_
  by_cases hx : x ∈ box L
  · simp_rw [indicator_of_mem hx, h₂, boxCutoffKernel_of_mem hx]
  · simp [boxCutoffKernel_of_notMem hx, indicator_of_notMem hx]

/-- The operator `W_L = 1_{[-L,L]²} V` is compact. -/
theorem isCompactOperator_boxCutoff (hB : 0 < B) (L : ℝ) : IsCompactOperator (boxCutoff hB L) := by
  rw [boxCutoff_eq_integralOperator]
  exact isCompactOperator_integralOperator _

/-- The square of the Hilbert-Schmidt norm of `W_L = 1_{[-L,L]²} V` is `B / (2π)` times the area
of the square `[-L, L]²`. -/
theorem eSchattenNorm_two_boxCutoff_sq (hB : 0 < B) (L : ℝ) :
    (boxCutoff hB L).eSchattenNorm 2 ^ 2 = ENNReal.ofReal (B / (2 * π)) * volume (box L) := by
  rw [boxCutoff_eq_integralOperator, eSchattenNorm_two_integralOperator_toLp,
    eLpNorm_two_boxCutoffKernel_sq hB]

/-! ### The kernel `t_L` -/

/-- The integral kernel of `T_L = V† 1_{[-L,L]²} V`, equation (4.4) of the thesis (there for
`B = 1`). -/
noncomputable def momentumKernel (B L : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((L / π * Real.sinc (L * (p.1 - p.2)) * Real.exp (-(p.1 - p.2) ^ 2 / (4 * B)) *
    smoothedIndicator (√B * L) ((p.1 + p.2) / (2 * √B)) : ℝ) : ℂ)

theorem momentumKernel_apply (B L k k' : ℝ) :
    momentumKernel B L (k, k') = ((L / π * sinc (L * (k - k')) * rexp (-(k - k') ^ 2 / (4 * B)) *
      smoothedIndicator (√B * L) ((k + k') / (2 * √B)) : ℝ) : ℂ) :=
  rfl

/-- For `B = 1`, the kernel `momentumKernel B L` is the kernel `t_L` of equation (4.4). -/
theorem momentumKernel_one (L : ℝ) (p : ℝ × ℝ) :
    momentumKernel 1 L p = ((L / π * sinc (L * (p.1 - p.2)) * rexp (-(p.1 - p.2) ^ 2 / 4) *
      smoothedIndicator L ((p.1 + p.2) / 2) : ℝ) : ℂ) := by
  simp [momentumKernel]

/-- The values of the kernel `t_L` on the diagonal. -/
theorem momentumKernel_self (B L k : ℝ) :
    momentumKernel B L (k, k) = ((L / π * smoothedIndicator (√B * L) (k / √B) : ℝ) : ℂ) := by
  rw [momentumKernel_apply, sub_self, mul_zero, sinc_zero, mul_one, zero_pow two_ne_zero, neg_zero,
    zero_div, exp_zero, mul_one, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- The values of the kernel `t_L` away from the diagonal, in the form of equation (4.4). -/
theorem momentumKernel_of_ne (B L : ℝ) {k k' : ℝ} (h : k ≠ k') :
    momentumKernel B L (k, k') = ((rexp (-(k - k') ^ 2 / (4 * B)) *
      (sin (L * (k - k')) / (π * (k - k'))) *
        smoothedIndicator (√B * L) ((k + k') / (2 * √B)) : ℝ) : ℂ) := by
  have hs : L / π * sinc (L * (k - k')) = sin (L * (k - k')) / (π * (k - k')) := by
    have := sub_ne_zero.2 h
    rw [← mul_sinc (L * (k - k'))]
    field_simp
  rw [momentumKernel_apply, hs, mul_comm (rexp _)]

/-- The kernel `t_L` is symmetric. -/
theorem momentumKernel_comm (B L k k' : ℝ) :
    momentumKernel B L (k', k) = momentumKernel B L (k, k') := by
  have h : sinc (L * (k' - k)) = sinc (L * (k - k')) := by
    rw [← sinc_neg, ← mul_neg, neg_sub]
  rw [momentumKernel_apply, momentumKernel_apply, h, sub_sq_comm k' k, add_comm k' k]

theorem momentumKernel_swap (B L : ℝ) (p : ℝ × ℝ) :
    momentumKernel B L p.swap = momentumKernel B L p :=
  momentumKernel_comm B L p.1 p.2

/-- The kernel `t_L` is real-valued. -/
theorem conj_momentumKernel (B L : ℝ) (p : ℝ × ℝ) :
    starRingEnd ℂ (momentumKernel B L p) = momentumKernel B L p :=
  Complex.conj_ofReal _

@[fun_prop]
theorem continuous_momentumKernel (B L : ℝ) : Continuous (momentumKernel B L) := by
  unfold momentumKernel
  fun_prop

@[fun_prop]
theorem measurable_momentumKernel (B L : ℝ) : Measurable (momentumKernel B L) :=
  (continuous_momentumKernel B L).measurable

/-- A bound for the kernel `t_L` which keeps the factor `f_l`. -/
theorem norm_momentumKernel_le_mul_smoothedIndicator (hL : 0 ≤ L) (p : ℝ × ℝ) :
    ‖momentumKernel B L p‖ ≤ L / π * rexp (-(p.1 - p.2) ^ 2 / (4 * B)) *
      smoothedIndicator (√B * L) ((p.1 + p.2) / (2 * √B)) := by
  have h₀ := smoothedIndicator_nonneg (mul_nonneg (sqrt_nonneg B) hL) ((p.1 + p.2) / (2 * √B))
  rw [momentumKernel, Complex.norm_real, norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hL pi_pos.le), abs_of_pos (exp_pos _), abs_of_nonneg h₀]
  gcongr
  exact mul_le_of_le_one_right (div_nonneg hL pi_pos.le) (abs_sinc_le_one _)

/-- The kernel `t_L` is bounded by a Gaussian in the distance to the diagonal. -/
theorem norm_momentumKernel_le (hL : 0 ≤ L) (p : ℝ × ℝ) :
    ‖momentumKernel B L p‖ ≤ L / π * rexp (-(p.1 - p.2) ^ 2 / (4 * B)) :=
  (norm_momentumKernel_le_mul_smoothedIndicator hL p).trans <|
    mul_le_of_le_one_right (mul_nonneg (div_nonneg hL pi_pos.le) (exp_pos _).le)
      (smoothedIndicator_le_one _ _)

/-! ### The integral of `conj (ψ_k) * ψ_k'` over the square `[-L, L]²` -/

/-- The product `conj (ψ_k (x)) * ψ_k' (x)` is a Gaussian in `x.1` centred at
`(k + k') / (2 * B)` times a plane wave in `x.2`. -/
theorem conj_landauWave_mul_landauWave (hB : 0 < B) (k k' : ℝ) (x : ℝ × ℝ) :
    starRingEnd ℂ (landauWave B k x) * landauWave B k' x =
      ((√(B / π) / (2 * π) * rexp (-(k - k') ^ 2 / (4 * B)) *
        rexp (-B * (x.1 - (k + k') / (2 * B)) ^ 2) : ℝ) : ℂ) * cexp (I * ((k' - k) * x.2)) := by
  -- the square of the normalization constant of `ψ_k` is the value of `‖ψ_0 (0)‖ ^ 2`
  have hc : ((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ)) ^ 2 = √(B / π) / (2 * π) := by
    simpa [norm_landauWave hB.le] using norm_landauWave_sq hB.le 0 (0, 0)
  have h₁ : cexp (-I * (k * x.2)) * cexp (I * (k' * x.2)) = cexp (I * ((k' - k) * x.2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  -- completing the square
  have h₂ : rexp (-(B / 2) * (x.1 - k / B) ^ 2) * rexp (-(B / 2) * (x.1 - k' / B) ^ 2) =
      rexp (-(k - k') ^ 2 / (4 * B)) * rexp (-B * (x.1 - (k + k') / (2 * B)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc starRingEnd ℂ (landauWave B k x) * landauWave B k' x
    _ = (((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 2 *
          ((rexp (-(B / 2) * (x.1 - k / B) ^ 2) : ℂ) * rexp (-(B / 2) * (x.1 - k' / B) ^ 2)) *
        (cexp (-I * (k * x.2)) * cexp (I * (k' * x.2))) := by
      rw [landauWave, landauWave, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [h₁, ← Complex.ofReal_mul, h₂, ← Complex.ofReal_pow, hc, ← Complex.ofReal_mul, mul_assoc]

/-- The integral of a Gaussian over the interval `[-L, L]` in terms of the function `f_l`. -/
theorem integral_exp_neg_mul_sub_sq (hB : 0 < B) (L m : ℝ) :
    ∫ t in -L..L, rexp (-B * (t - m) ^ 2) =
      √π / √B * smoothedIndicator (√B * L) (√B * m) := by
  -- the substitution `ξ = √B * t`
  have h := intervalIntegral.integral_comp_mul_left (a := -L) (b := L)
    (fun ξ ↦ rexp (-(ξ - √B * m) ^ 2)) (sqrt_ne_zero'.2 hB)
  have hint (t : ℝ) : rexp (-B * (t - m) ^ 2) = rexp (-(√B * t - √B * m) ^ 2) := by
    congr 1
    linear_combination (t - m) ^ 2 * sq_sqrt hB.le
  simp_rw [hint, h, smoothedIndicator, mul_neg, smul_eq_mul]
  field_simp

/-- **Equation (4.4)**: the integral of `conj (ψ_k) * ψ_k'` over the square `[-L, L]²` is the
value `t_L (k, k')` of the integral kernel of `T_L = V† 1_{[-L,L]²} V`. -/
theorem integral_conj_landauWave_mul_landauWave_box (hB : 0 < B) (hL : 0 ≤ L) (k k' : ℝ) :
    ∫ x in box L, starRingEnd ℂ (landauWave B k x) * landauWave B k' x =
      momentumKernel B L (k, k') := by
  have hL' : -L ≤ L := by linarith
  have h₁ : sinc (L * (k' - k)) = sinc (L * (k - k')) := by
    rw [← sinc_neg, ← mul_neg, neg_sub]
  have h₂ : √B * ((k + k') / (2 * B)) = (k + k') / (2 * √B) := by
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * (k + k') * sq_sqrt hB.le
  have h₃ : √(B / π) / (2 * π) * (√π / √B) * 2 = 1 / π := by
    rw [sqrt_div hB.le]
    field_simp
  -- the value of the integral, as an identity between real numbers
  have key : √(B / π) / (2 * π) * rexp (-(k - k') ^ 2 / (4 * B)) *
      (√π / √B * smoothedIndicator (√B * L) (√B * ((k + k') / (2 * B)))) *
        (2 * L * sinc (L * (k' - k))) =
      L / π * sinc (L * (k - k')) * rexp (-(k - k') ^ 2 / (4 * B)) *
        smoothedIndicator (√B * L) ((k + k') / (2 * √B)) := by
    rw [h₁, h₂]
    linear_combination (L * sinc (L * (k - k')) * rexp (-(k - k') ^ 2 / (4 * B)) *
      smoothedIndicator (√B * L) ((k + k') / (2 * √B))) * h₃
  -- the integrand is a product of a function of `x.1` and a function of `x.2`
  calc ∫ x in box L, starRingEnd ℂ (landauWave B k x) * landauWave B k' x
    _ = (∫ t in Icc (-L) L, ((√(B / π) / (2 * π) * rexp (-(k - k') ^ 2 / (4 * B)) *
          rexp (-B * (t - (k + k') / (2 * B)) ^ 2) : ℝ) : ℂ)) *
        ∫ y in Icc (-L) L, cexp (I * ((k' - k) * y)) := by
      simp_rw [conj_landauWave_mul_landauWave hB]
      rw [box, Measure.volume_eq_prod]
      exact setIntegral_prod_mul
        (fun t : ℝ ↦ ((√(B / π) / (2 * π) * rexp (-(k - k') ^ 2 / (4 * B)) *
          rexp (-B * (t - (k + k') / (2 * B)) ^ 2) : ℝ) : ℂ))
        (fun y : ℝ ↦ cexp (I * ((k' - k) * y))) _ _
    _ = ((√(B / π) / (2 * π) * rexp (-(k - k') ^ 2 / (4 * B)) *
          (√π / √B * smoothedIndicator (√B * L) (√B * ((k + k') / (2 * B)))) : ℝ) : ℂ) *
        (2 * L * sinc (L * (k' - k))) := by
      rw [integral_complex_ofReal, integral_const_mul, integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL',
        ← intervalIntegral.integral_of_le hL', integral_exp_neg_mul_sub_sq hB,
        ← Complex.ofReal_sub, integral_exp_I_mul_mul_eq_sinc]
    _ = momentumKernel B L (k, k') := by
      rw [momentumKernel_apply]
      exact mod_cast key

/-- **Equation (4.4)** in terms of the kernel `K (x, k) = 1_{[-L,L]²} (x) ψ_k (x)` of
`W_L = 1_{[-L,L]²} V`: the integral of `conj (K (x, k)) * K (x, k')` over `x`, which is the
kernel of `W_L† W_L`, is `t_L (k, k')`. -/
theorem integral_conj_boxCutoffKernel_mul (hB : 0 < B) (hL : 0 ≤ L) (k k' : ℝ) :
    ∫ x, starRingEnd ℂ (boxCutoffKernel B L (x, k)) * boxCutoffKernel B L (x, k') =
      momentumKernel B L (k, k') := by
  rw [← integral_conj_landauWave_mul_landauWave_box hB hL,
    ← integral_indicator (measurableSet_box L)]
  congr 1 with x
  by_cases hx : x ∈ box L
  · rw [boxCutoffKernel_of_mem hx, boxCutoffKernel_of_mem hx, indicator_of_mem hx]
  · rw [boxCutoffKernel_of_notMem hx, boxCutoffKernel_of_notMem hx, indicator_of_notMem hx,
      mul_zero]

/-- The integral of `‖ψ_k‖ ^ 2` over the square `[-L, L]²`. This is the value `t_L (k, k)` of the
kernel of `T_L` on the diagonal, see also equation (4.176) of the thesis. -/
theorem integral_norm_landauWave_sq_box (hB : 0 < B) (hL : 0 ≤ L) (k : ℝ) :
    ∫ x in box L, ‖landauWave B k x‖ ^ 2 = L / π * smoothedIndicator (√B * L) (k / √B) := by
  have h := integral_conj_landauWave_mul_landauWave_box hB hL k k
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal, momentumKernel_self] at h
  exact_mod_cast h

theorem lintegral_eNorm_landauWave_sq_box (hB : 0 < B) (hL : 0 ≤ L) (k : ℝ) :
    ∫⁻ x in box L, ‖landauWave B k x‖ₑ ^ 2 =
      ENNReal.ofReal (L / π * smoothedIndicator (√B * L) (k / √B)) := by
  have hc : Continuous fun x : ℝ × ℝ ↦ ‖landauWave B k x‖ ^ 2 := by fun_prop
  have hi : IntegrableOn (fun x : ℝ × ℝ ↦ ‖landauWave B k x‖ ^ 2) (box L) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← integral_norm_landauWave_sq_box hB hL,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end EnhancedAreaLaws
