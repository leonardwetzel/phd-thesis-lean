/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.GaussSineKernel
public import EnhancedAreaLaws.FirstMainResult.SineKernel
public import EnhancedAreaLaws.FirstMainResult.SineKernelScaling

/-!
# The operator `S_l` on an interval (thesis, Definition 4.2.5 and Remark 4.2.10)

Let `s_l (q) = sin (l q) / (π q) * exp (-q ^ 2 / 4)` be the function of equation (4.47) of the
thesis (`EnhancedAreaLaws.gaussSineKernel`), and let `S_l` be the convolution operator on `L²(ℝ)`
with kernel `s_l`, see Definition 4.2.5. By Remark 4.2.10 (ii) of the thesis, `S_l` acts in
Fourier space as the multiplication by the function `f_l` of equation (4.5)
(`EnhancedAreaLaws.smoothedIndicator`). Since `0 ≤ f_l ≤ 1`, the operator `S_l` is a contraction.

The operator `S_l` itself is not defined in this file. As for the sine-kernel operator `K_l` in
`EnhancedAreaLaws.FirstMainResult.SineKernel`, we only use the operators `S_l 1_I` for a bounded
interval `I = [a, b]`, which are integral operators with square-integrable kernels.

## Main definitions

* `EnhancedAreaLaws.gaussSineCutoffKernel l a b`: the kernel `(x, y) ↦ s_l (x - y) 1_{[a,b]} (y)`.
* `EnhancedAreaLaws.gaussSineCutoff l a b`: the operator `S_l 1_{[a,b]}` on `L²(ℝ)`.

## Main statements

* `EnhancedAreaLaws.memLp_gaussSineKernel`, `EnhancedAreaLaws.integrable_gaussSineKernel`: the
  function `s_l` is square integrable and integrable.
* `EnhancedAreaLaws.indicatorCLM_comp_gaussSineCutoff_eq_integralOperator`: `1_S S_l 1_I` is the
  integral operator with kernel `(x, y) ↦ 1_S (x) s_l (x - y) 1_I (y)`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff`: the Hilbert-Schmidt
  norm of `1_S S_l 1_I` as an integral of the square of `s_l (x - y)` over `S × I`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff_sub_sineCutoff`,
  `EnhancedAreaLaws.eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator_sub_gaussSineCutoff`:
  the Hilbert-Schmidt norms of `1_S (S_l 1_I - K_l 1_I)` and `1_S (T_l 1_I - S_l 1_I)`, where `T_l`
  is the operator with kernel (4.4).
* `EnhancedAreaLaws.fourier_gaussSineKernel`: the Fourier transform of `s_l` is the function
  `ξ ↦ f_l (2 π ξ)`, see Remark 4.2.10 (ii). Conversely, `s_l` is the Fourier transform of this
  function, see `EnhancedAreaLaws.fourier_smoothedIndicator_two_pi_mul` and equation (4.138).
* `EnhancedAreaLaws.norm_gaussSineCutoff_le`: the operator `S_l 1_I` is a contraction.
* `EnhancedAreaLaws.affineUnitary_comp_indicatorCLM_comp_gaussSineCutoff_comp_symm`,
  `EnhancedAreaLaws.affineUnitary_comp_indicatorCLM_comp_sineCutoff_comp_symm`: translation
  covariance of the operators `1_S S_l 1_I` and `1_S K_l 1_I`.

## Implementation notes

* The thesis uses the unitary Fourier transform `ℱ` on `L²(ℝ)`, for which Remark 4.2.10 (ii)
  reads `ℱ s_l = (2π) ^ (-1/2) f_l`. With mathlib's convention
  `𝓕 f ξ = ∫ x, exp (-2π i x ξ) * f x`, the same statement is `𝓕 s_l ξ = f_l (2 π ξ)`.
* The Fourier transform of `s_l` is computed directly, without Fourier inversion: the sine kernel
  is an integral of plane waves over the interval `[-l, l]`, and the Fourier transform of a plane
  wave times a Gaussian is a Gaussian.
* The contraction property is proved with Plancherel's theorem on `L¹ ∩ L²`: for `ψ ∈ L²(ℝ)`, the
  function `u = 1_I ψ` is in `L¹ ∩ L²`, and `S_l 1_I ψ` is the convolution of `u` and `s_l`, whose
  Fourier transform is the product of the Fourier transforms of `u` and `s_l`.
* The function `gaussSineKernel l` is defined for every real `l`. The statements on the Fourier
  transform of `s_l` assume `0 ≤ l`. The contraction property is stated for `0 < l`, as in
  `EnhancedAreaLaws.norm_sineCutoff_le`, although its proof only uses `0 ≤ l`.
-/

@[expose] public section

open MeasureTheory Set Real FourierTransform
open Complex (I)
open scoped ENNReal Complex Convolution

namespace EnhancedAreaLaws

/-! ### The function `s_l` is integrable and square integrable -/

/-- The function `s_l` is square integrable. -/
theorem memLp_gaussSineKernel (l : ℝ) : MemLp (gaussSineKernel l) 2 volume :=
  (memLp_sineKernel l).mono (continuous_gaussSineKernel l).aestronglyMeasurable
    (.of_forall fun q ↦ abs_gaussSineKernel_le_abs_sineKernel l q)

/-- The function `s_l` is integrable. -/
theorem integrable_gaussSineKernel (l : ℝ) : Integrable (gaussSineKernel l) := by
  -- `s_l` is the product of the sine kernel and a Gaussian, which are both square integrable
  have h : MemLp (fun q : ℝ ↦ rexp (-q ^ 2 / 4)) 2 volume := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    convert integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num) using 2 with q
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  exact (memLp_sineKernel l).integrable_mul h

/-! ### The operator `S_l 1_{[a,b]}` -/

/-- The kernel `(x, y) ↦ s_l (x - y) 1_{[a,b]} (y)` of the operator `S_l 1_{[a,b]}`. -/
noncomputable def gaussSineCutoffKernel (l a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Icc a b).indicator (fun _ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ)) p.2

/-- The kernel of `S_l 1_{[a,b]}` at a point `(x, y)` with `y ∈ [a, b]`. -/
theorem gaussSineCutoffKernel_of_mem (l : ℝ) {a b y : ℝ} (hy : y ∈ Icc a b) (x : ℝ) :
    gaussSineCutoffKernel l a b (x, y) = ((gaussSineKernel l (x - y) : ℝ) : ℂ) :=
  indicator_of_mem hy _

/-- The kernel of `S_l 1_{[a,b]}` at a point `(x, y)` with `y ∉ [a, b]`. -/
theorem gaussSineCutoffKernel_of_notMem (l : ℝ) {a b y : ℝ} (hy : y ∉ Icc a b) (x : ℝ) :
    gaussSineCutoffKernel l a b (x, y) = 0 :=
  indicator_of_notMem hy _

/-- The kernel of `S_l 1_{[a,b]}` is square integrable. -/
theorem memLp_gaussSineCutoffKernel (l a b : ℝ) :
    MemLp (gaussSineCutoffKernel l a b) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h₁ : MemLp (fun q : ℝ ↦ ((gaussSineKernel l q : ℝ) : ℂ)) 2 volume :=
    (memLp_gaussSineKernel l).ofReal
  have h₂ : MemLp ((Icc a b).indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (.inr measure_Icc_lt_top.ne)
  -- the change of variables `(x, y) ↦ (x - y, y)` turns the kernel into a product
  convert (h₁.mul_prod h₂).comp_measurePreserving (measurePreserving_sub_prod volume volume)
    using 1
  ext p
  by_cases hp : p.2 ∈ Icc a b <;> simp [gaussSineCutoffKernel, hp]

/-- The Hilbert-Schmidt operator `S_l 1_{[a,b]}` on `L²(ℝ)`. -/
noncomputable def gaussSineCutoff (l a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  integralOperator ((memLp_gaussSineCutoffKernel l a b).toLp (gaussSineCutoffKernel l a b))

/-- The operator `S_l 1_{[a,b]}` is not changed by another multiplication with `1_{[a,b]}` from
the right. -/
theorem gaussSineCutoff_comp_indicatorCLM (l a b : ℝ) :
    gaussSineCutoff l a b ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      gaussSineCutoff l a b := by
  rw [gaussSineCutoff, integralOperator_comp_indicatorCLM, Lp.indicatorCLM_toLp]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ∈ Icc a b <;> simp [gaussSineCutoffKernel, hp]

/-- The kernel of `S_l 1_{[a,b]}`, restricted to `S × ℝ`, is the kernel
`(x, y) ↦ 1_S (x) s_l (x - y) 1_{[a,b]} (y)`. -/
theorem indicator_prod_univ_gaussSineCutoffKernel (l a b : ℝ) (S : Set ℝ) :
    (S ×ˢ univ).indicator (gaussSineCutoffKernel l a b) =
      (S ×ˢ Icc a b).indicator fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ) := by
  ext p
  by_cases h₁ : p.1 ∈ S
  · by_cases h₂ : p.2 ∈ Icc a b
    · rw [indicator_of_mem (mem_prod.2 ⟨h₁, mem_univ _⟩), indicator_of_mem (mem_prod.2 ⟨h₁, h₂⟩),
        gaussSineCutoffKernel, indicator_of_mem h₂]
    · rw [indicator_of_mem (mem_prod.2 ⟨h₁, mem_univ _⟩),
        indicator_of_notMem fun h ↦ h₂ (mem_prod.1 h).2, gaussSineCutoffKernel,
        indicator_of_notMem h₂]
  · rw [indicator_of_notMem fun h ↦ h₁ (mem_prod.1 h).1,
      indicator_of_notMem fun h ↦ h₁ (mem_prod.1 h).1]

/-- The kernel of `1_S S_l 1_{[a,b]}` is square integrable. -/
theorem memLp_indicator_prod_gaussSineKernel (l a b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp ((S ×ˢ Icc a b).indicator fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [← indicator_prod_univ_gaussSineCutoffKernel]
  exact (memLp_gaussSineCutoffKernel l a b).indicator
    (hS.prod MeasurableSet.univ).nullMeasurableSet

/-- The operator `1_S S_l 1_{[a,b]}` is the integral operator with kernel
`(x, y) ↦ 1_S (x) s_l (x - y) 1_{[a,b]} (y)`. -/
theorem indicatorCLM_comp_gaussSineCutoff_eq_integralOperator (l a b : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    Lp.indicatorCLM ℂ 2 volume hS ∘L gaussSineCutoff l a b =
      integralOperator ((memLp_indicator_prod_gaussSineKernel l a b hS).toLp _) := by
  rw [gaussSineCutoff, indicatorCLM_comp_integralOperator, Lp.indicatorCLM_toLp]
  exact integralOperator_toLp_congr _ _
    (.of_eq (indicator_prod_univ_gaussSineCutoffKernel l a b S))

/-- The operator `S_l 1_{[a,b]}` is a Hilbert-Schmidt operator. -/
theorem eSchattenNorm_two_gaussSineCutoff_ne_top (l a b : ℝ) :
    (gaussSineCutoff l a b).eSchattenNorm 2 ≠ ∞ :=
  (eSchattenNorm_two_integralOperator_lt_top _).ne

/-- The square of the Hilbert-Schmidt norm of `1_S S_l 1_{[a,b]}` is the integral of the square
of `s_l (x - y)` over `S × [a, b]`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff (l a b : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L gaussSineCutoff l a b).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in S, ∫⁻ y in Icc a b, ‖((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 := by
  rw [← gaussSineCutoff_comp_indicatorCLM, gaussSineCutoff,
    eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' hS
      measurableSet_Icc]
  refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [gaussSineCutoffKernel_of_mem l hy]

/-! ### Comparison with the operators `K_l 1_{[a,b]}` and `T_l 1_{[a,b]}` -/

/-- The square of the Hilbert-Schmidt norm of `1_S (S_l 1_{[a,b]} - K_l 1_{[a,b]})` is the
integral of the squared difference of the two kernels over `S × [a, b]`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff_sub_sineCutoff (l a b : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L (gaussSineCutoff l a b - sineCutoff l a b)).eSchattenNorm
        2 ^ 2 =
      ∫⁻ x in S, ∫⁻ y in Icc a b,
        ‖((gaussSineKernel l (x - y) : ℝ) : ℂ) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 := by
  have hK := (memLp_gaussSineCutoffKernel l a b).sub (memLp_sineCutoffKernel l a b)
  have h : gaussSineCutoff l a b - sineCutoff l a b =
      integralOperator (hK.toLp _) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) := by
    rw [MemLp.toLp_sub (memLp_gaussSineCutoffKernel l a b) (memLp_sineCutoffKernel l a b),
      integralOperator_sub, ContinuousLinearMap.sub_comp, ← gaussSineCutoff, ← sineCutoff,
      gaussSineCutoff_comp_indicatorCLM, sineCutoff_comp_indicatorCLM]
  rw [h, eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' hS
    measurableSet_Icc hK]
  refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [Pi.sub_apply, gaussSineCutoffKernel_of_mem l hy, sineCutoffKernel_of_mem l hy]

/-- The square of the Hilbert-Schmidt norm of `1_S (T_l 1_{[a,b]} - S_l 1_{[a,b]})`, where `T_l`
is the operator `momentumBoxOperator one_pos l` with kernel (4.4), is the integral of the squared
difference of the two kernels over `S × [a, b]`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator_sub_gaussSineCutoff
    {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L (momentumBoxOperator one_pos l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) -
      gaussSineCutoff l a b)).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in S, ∫⁻ y in Icc a b,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 := by
  have hK := (memLp_momentumKernel one_pos hl).sub (memLp_gaussSineCutoffKernel l a b)
  have h : momentumBoxOperator one_pos l ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) -
        gaussSineCutoff l a b =
      integralOperator (hK.toLp _) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) := by
    rw [MemLp.toLp_sub (memLp_momentumKernel one_pos hl) (memLp_gaussSineCutoffKernel l a b),
      integralOperator_sub, ContinuousLinearMap.sub_comp,
      ← momentumBoxOperator_eq_integralOperator one_pos hl, ← gaussSineCutoff,
      gaussSineCutoff_comp_indicatorCLM]
  rw [h, eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' hS
    measurableSet_Icc hK]
  refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [Pi.sub_apply, gaussSineCutoffKernel_of_mem l hy]

/-! ### The Fourier transform of `s_l`

The sine kernel is an integral of plane waves, `k_l (x) = (2π)⁻¹ * ∫ t in -l..l, exp (i t x)`.
Hence the Fourier integral of `s_l (x) = k_l (x) * exp (-x ^ 2 / 4)` at `ξ` is the integral over
`t ∈ [-l, l]` of the Fourier integrals of the functions
`x ↦ (2π)⁻¹ * exp (i t x) * exp (-x ^ 2 / 4)`. These are the values
`π ^ (-1/2) * exp (-(t - 2 π ξ) ^ 2)` of a Gaussian, and their integral over `t ∈ [-l, l]` is
`f_l (2 π ξ)`. -/

/-- The integrand `exp (-2π i x ξ) * ((2π)⁻¹ * exp (i x t) * exp (-x ^ 2 / 4))` of the Fourier
integral of `s_l`, where the sine kernel is written as an integral of plane waves over
`t ∈ [-l, l]`. -/
private noncomputable def gaussSineFourierIntegrand (ξ x t : ℝ) : ℂ :=
  cexp (↑(-2 * π * x * ξ) * I) *
    ((2 * π : ℂ)⁻¹ * cexp (I * (x * t)) * ((rexp (-x ^ 2 / 4) : ℝ) : ℂ))

/-- The integrand of the Fourier integral of `s_l` as an integral over `t ∈ [-l, l]`. -/
private theorem smul_gaussSineKernel_eq_integral (l ξ x : ℝ) :
    cexp (↑(-2 * π * x * ξ) * I) • ((gaussSineKernel l x : ℝ) : ℂ) =
      ∫ t in -l..l, gaussSineFourierIntegrand ξ x t := by
  simp only [gaussSineFourierIntegrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  rw [integral_exp_I_mul_mul_eq_sinc, gaussSineKernel, sineKernel, smul_eq_mul]
  congr 1
  push_cast
  field_simp

/-- The modulus of the integrand of the Fourier integral of `s_l` is a Gaussian in `x`. -/
private theorem norm_gaussSineFourierIntegrand (ξ x t : ℝ) :
    ‖gaussSineFourierIntegrand ξ x t‖ = (2 * π)⁻¹ * rexp (-x ^ 2 / 4) := by
  have h : (I * ((x : ℂ) * t)).re = 0 := by simp
  rw [gaussSineFourierIntegrand, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp, h, Real.exp_zero, Complex.norm_real, norm_inv, norm_mul, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg (exp_pos _).le]
  ring

/-- The integrand of the Fourier integral of `s_l` is integrable on `ℝ × (-l, l]`. -/
private theorem integrable_gaussSineFourierIntegrand (l ξ : ℝ) :
    Integrable (Function.uncurry (gaussSineFourierIntegrand ξ))
      ((volume : Measure ℝ).prod (volume.restrict (Ioc (-l) l))) := by
  have hg : Integrable fun x : ℝ ↦ rexp (-x ^ 2 / 4) := by
    convert integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num) using 3 with x
    ring
  have hc : Continuous (Function.uncurry (gaussSineFourierIntegrand ξ)) := by
    unfold Function.uncurry gaussSineFourierIntegrand
    fun_prop
  refine ((hg.mul_prod (integrable_const (1 : ℝ))).const_mul (2 * π)⁻¹).mono'
    hc.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Function.uncurry, norm_gaussSineFourierIntegrand, mul_one]

/-- The Fourier integral of the Gaussian `x ↦ exp (-x ^ 2 / 4)`. -/
private theorem integral_cexp_mul_cexp_neg_sq_div_four (t : ℂ) :
    ∫ x : ℝ, cexp (I * t * x) * cexp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2) =
      2 * (√π : ℝ) * cexp (-t ^ 2) := by
  have h₁ : (π : ℂ) / (1 / 4 : ℂ) = ((4 * π : ℝ) : ℂ) := by
    push_cast
    ring
  have h₂ : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h₃ : (4 * π) ^ (1 / 2 : ℝ) = 2 * √π := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₄ : -t ^ 2 / (4 * (1 / 4 : ℂ)) = -t ^ 2 := by ring
  rw [fourierIntegral_gaussian (by norm_num), h₁, h₂, ← Complex.ofReal_cpow (by positivity), h₃,
    h₄, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The Fourier integral of a plane wave times the Gaussian `x ↦ exp (-x ^ 2 / 4)`. -/
private theorem integral_gaussSineFourierIntegrand (ξ t : ℝ) :
    ∫ x, gaussSineFourierIntegrand ξ x t =
      (((√π)⁻¹ * rexp (-(t - 2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
  have h (x : ℝ) : gaussSineFourierIntegrand ξ x t =
      (2 * π : ℂ)⁻¹ * (cexp (I * (t - 2 * π * ξ) * x) * cexp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2)) := by
    have h₁ : cexp (I * (t - 2 * π * ξ) * x) =
        cexp (↑(-2 * π * x * ξ) * I) * cexp (I * (x * t)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h₂ : cexp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2) = ((rexp (-x ^ 2 / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [gaussSineFourierIntegrand, h₁, h₂]
    ring
  have hexp : cexp (-((t : ℂ) - 2 * π * ξ) ^ 2) = ((rexp (-(t - 2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hπ : ((√π : ℝ) : ℂ) ^ 2 = π := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt pi_pos.le]
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul, integral_cexp_mul_cexp_neg_sq_div_four, hexp]
  push_cast
  rw [← hπ]
  field_simp

/-- The Fourier transform of `s_l` is the function `ξ ↦ f_l (2 π ξ)`, see Remark 4.2.10 (ii) of
the thesis. In terms of the unitary Fourier transform `ℱ` of the thesis, this is the identity
`ℱ s_l = (2π) ^ (-1/2) f_l`. -/
theorem fourier_gaussSineKernel {l : ℝ} (hl : 0 ≤ l) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((gaussSineKernel l x : ℝ) : ℂ)) ξ =
      ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ) := by
  have hl' : -l ≤ l := by linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc ∫ x : ℝ, cexp (↑(-2 * π * x * ξ) * I) • ((gaussSineKernel l x : ℝ) : ℂ)
    _ = ∫ x : ℝ, ∫ t in Ioc (-l) l, gaussSineFourierIntegrand ξ x t := by
      simp_rw [smul_gaussSineKernel_eq_integral, intervalIntegral.integral_of_le hl']
    _ = ∫ t in Ioc (-l) l, ∫ x : ℝ, gaussSineFourierIntegrand ξ x t :=
      integral_integral_swap (integrable_gaussSineFourierIntegrand l ξ)
    _ = ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ) := by
      simp_rw [integral_gaussSineFourierIntegrand]
      rw [integral_complex_ofReal, MeasureTheory.integral_const_mul,
        ← intervalIntegral.integral_of_le hl', smoothedIndicator]

/-- The Fourier transform of `s_l` is bounded by `1`. -/
theorem norm_fourier_gaussSineKernel_le {l : ℝ} (hl : 0 ≤ l) (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ ((gaussSineKernel l x : ℝ) : ℂ)) ξ‖ ≤ 1 := by
  rw [fourier_gaussSineKernel hl, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_smoothedIndicator_lt_one l _).le

/-- The function `s_l` is the Fourier transform of the function `ξ ↦ f_l (2 π ξ)`. In terms of the
unitary Fourier transform `ℱ` of the thesis, this is the identity `s_l = (2π) ^ (-1/2) ℱ f_l` of
equation (4.138). -/
theorem fourier_smoothedIndicator_two_pi_mul {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    𝓕 (fun ξ : ℝ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ)) x =
      ((gaussSineKernel l x : ℝ) : ℂ) := by
  have h : 𝓕 (fun x : ℝ ↦ ((gaussSineKernel l x : ℝ) : ℂ)) =
      fun ξ : ℝ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ) :=
    funext (fourier_gaussSineKernel hl)
  have hi : Integrable (𝓕 fun x : ℝ ↦ ((gaussSineKernel l x : ℝ) : ℂ)) := by
    rw [h]
    exact ((integrable_smoothedIndicator l).comp_mul_left' (by positivity)).ofReal
  have hc : Continuous fun x : ℝ ↦ ((gaussSineKernel l x : ℝ) : ℂ) := by fun_prop
  -- Fourier inversion for `s_l` at the point `-x`, and `s_l (-x) = s_l (x)`
  have key := (integrable_gaussSineKernel l).ofReal.fourierInv_fourier_eq hi
    (hc.continuousAt (x := -x))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, h] at key
  rw [key, gaussSineKernel_neg]

/-! ### The operator `S_l 1_{[a,b]}` is a contraction -/

/-- For `ψ ∈ L²(ℝ)`, the function `S_l 1_{[a,b]} ψ` is almost everywhere equal to the convolution
of `1_{[a,b]} ψ` and `s_l`. -/
theorem gaussSineCutoff_ae_eq_convolution (l a b : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    gaussSineCutoff l a b ψ =ᵐ[volume]
      (Icc a b).indicator ψ ⋆[ContinuousLinearMap.mul ℂ ℂ]
        fun x : ℝ ↦ ((gaussSineKernel l x : ℝ) : ℂ) := by
  filter_upwards [integralOperator_toLp_ae_eq (memLp_gaussSineCutoffKernel l a b) ψ] with x hx
  rw [gaussSineCutoff, hx, convolution_def]
  congr 1 with y
  by_cases hy : y ∈ Icc a b
  · rw [gaussSineCutoffKernel_of_mem l hy, indicator_of_mem hy, ContinuousLinearMap.mul_apply',
      mul_comm]
  · simp [gaussSineCutoffKernel_of_notMem l hy, indicator_of_notMem hy]

/-- The operator `S_l 1_{[a,b]}` is a contraction. -/
theorem norm_gaussSineCutoff_le {l : ℝ} (hl : 0 < l) (a b : ℝ) : ‖gaussSineCutoff l a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  -- the functions `s = s_l` and `u = 1_{[a,b]} ψ` are integrable, and `u` is square integrable
  set s : ℝ → ℂ := fun x ↦ ((gaussSineKernel l x : ℝ) : ℂ)
  set u : ℝ → ℂ := (Icc a b).indicator ψ
  have hs₁ : Integrable s := (integrable_gaussSineKernel l).ofReal
  have hu₂ : MemLp u 2 volume := (Lp.memLp ψ).indicator measurableSet_Icc.nullMeasurableSet
  have hu₁ : Integrable u := (integrable_indicator_iff measurableSet_Icc).2
    (((Lp.memLp ψ).restrict (Icc a b)).integrable one_le_two)
  -- the function `S_l 1_{[a,b]} ψ` is the convolution of `u` and `s`, which is in `L¹ ∩ L²`
  have hw := gaussSineCutoff_ae_eq_convolution l a b ψ
  have hw₁ : Integrable (u ⋆[ContinuousLinearMap.mul ℂ ℂ] s) := hu₁.integrable_convolution _ hs₁
  have hw₂ : MemLp (u ⋆[ContinuousLinearMap.mul ℂ ℂ] s) 2 volume := (Lp.memLp _).ae_eq hw
  -- Plancherel's theorem for `u ⋆ s` and for `u`, and the bound `‖𝓕 s‖ ≤ 1`
  have key : eLpNorm (gaussSineCutoff l a b ψ) 2 volume ≤ eLpNorm ψ 2 volume :=
    calc eLpNorm (gaussSineCutoff l a b ψ) 2 volume
      _ = eLpNorm (u ⋆[ContinuousLinearMap.mul ℂ ℂ] s) 2 volume := eLpNorm_congr_ae hw
      _ = eLpNorm (𝓕 (u ⋆[ContinuousLinearMap.mul ℂ ℂ] s)) 2 volume :=
        (hw₂.eLpNorm_fourier hw₁).symm
      _ ≤ eLpNorm (𝓕 u) 2 volume := by
        refine eLpNorm_mono (hw₂.memLp_fourier hw₁).aestronglyMeasurable fun ξ ↦ ?_
        rw [Real.fourier_mul_convolution_eq hu₁ hs₁, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_fourier_gaussSineKernel_le hl.le ξ)
      _ = eLpNorm u 2 volume := hu₂.eLpNorm_fourier hu₁
      _ ≤ eLpNorm ψ 2 volume := eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) key

/-! ### Translation covariance -/

/-- The kernel `(x, y) ↦ 1_S (x) g (x - y) 1_{[a,b]} (y)` is the kernel
`(x, y) ↦ 1_{S + c} (x) g (x - y) 1_{[a+c,b+c]} (y)`, translated by `c` in both variables. -/
private theorem indicator_prod_comp_translation (g : ℝ → ℂ) (a b c : ℝ) (S : Set ℝ)
    (p : ℝ × ℝ) :
    ((1 : ℝ) : ℂ) * (((fun x ↦ x - c) ⁻¹' S) ×ˢ Icc (a + c) (b + c)).indicator
        (fun p : ℝ × ℝ ↦ g (p.1 - p.2)) (c + 1 * p.1, c + 1 * p.2) =
      (S ×ˢ Icc a b).indicator (fun p : ℝ × ℝ ↦ g (p.1 - p.2)) p := by
  have hmem : (c + 1 * p.1, c + 1 * p.2) ∈ ((fun x ↦ x - c) ⁻¹' S) ×ˢ Icc (a + c) (b + c) ↔
      p ∈ S ×ˢ Icc a b := by
    rw [mem_prod, mem_prod, mem_preimage, mem_Icc, mem_Icc, one_mul, one_mul,
      add_sub_cancel_left]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩
  rw [Complex.ofReal_one, one_mul]
  by_cases hp : p ∈ S ×ˢ Icc a b
  · rw [indicator_of_mem (hmem.2 hp), indicator_of_mem hp]
    congr 1
    ring
  · rw [indicator_of_notMem (mt hmem.1 hp), indicator_of_notMem hp]

/-- Translation covariance of the integral operators with kernels
`(x, y) ↦ 1_S (x) g (x - y) 1_{[a,b]} (y)`. -/
private theorem affineUnitary_comp_integralOperator_indicator_prod_comp_symm (g : ℝ → ℂ)
    (a b c : ℝ) (S : Set ℝ)
    (hK : MemLp ((((fun x ↦ x - c) ⁻¹' S) ×ˢ Icc (a + c) (b + c)).indicator
      fun p : ℝ × ℝ ↦ g (p.1 - p.2)) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hK' : MemLp ((S ×ˢ Icc a b).indicator fun p : ℝ × ℝ ↦ g (p.1 - p.2)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
        integralOperator (hK.toLp _) ∘L
        ((affineUnitary c one_pos).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
      integralOperator (hK'.toLp _) := by
  rw [affineUnitary_comp_integralOperator_toLp_comp_symm c one_pos hK
    (memLp_const_mul_comp_affine c one_pos hK)]
  exact integralOperator_toLp_congr _ _
    (.of_forall (indicator_prod_comp_translation g a b c S))

/-- Translation covariance of the operators `1_S S_l 1_{[a,b]}`: conjugation with the translation
`(U g) x = g (c + x)` maps `1_{S + c} S_l 1_{[a+c,b+c]}` to `1_S S_l 1_{[a,b]}`. Here `S + c` is
the preimage of `S` under `x ↦ x - c`. -/
theorem affineUnitary_comp_indicatorCLM_comp_gaussSineCutoff_comp_symm (l a b c : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
        (Lp.indicatorCLM ℂ 2 volume (hS.preimage (measurable_sub_const c)) ∘L
          gaussSineCutoff l (a + c) (b + c)) ∘L
        ((affineUnitary c one_pos).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
      Lp.indicatorCLM ℂ 2 volume hS ∘L gaussSineCutoff l a b := by
  rw [indicatorCLM_comp_gaussSineCutoff_eq_integralOperator,
    indicatorCLM_comp_gaussSineCutoff_eq_integralOperator]
  exact affineUnitary_comp_integralOperator_indicator_prod_comp_symm
    (fun q ↦ ((gaussSineKernel l q : ℝ) : ℂ)) a b c S _ _

/-- Translation covariance of the operators `1_S K_l 1_{[a,b]}`: conjugation with the translation
`(U g) x = g (c + x)` maps `1_{S + c} K_l 1_{[a+c,b+c]}` to `1_S K_l 1_{[a,b]}`. Here `S + c` is
the preimage of `S` under `x ↦ x - c`. -/
theorem affineUnitary_comp_indicatorCLM_comp_sineCutoff_comp_symm (l a b c : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
        (Lp.indicatorCLM ℂ 2 volume (hS.preimage (measurable_sub_const c)) ∘L
          sineCutoff l (a + c) (b + c)) ∘L
        ((affineUnitary c one_pos).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
      Lp.indicatorCLM ℂ 2 volume hS ∘L sineCutoff l a b := by
  rw [indicatorCLM_comp_sineCutoff_eq_integralOperator,
    indicatorCLM_comp_sineCutoff_eq_integralOperator]
  exact affineUnitary_comp_integralOperator_indicator_prod_comp_symm
    (fun q ↦ ((sineKernel l q : ℝ) : ℂ)) a b c S _ _

end EnhancedAreaLaws
