/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandIntervals
public import EnhancedAreaLaws.FirstMainResult.Kernel
public import EnhancedAreaLaws.Preliminaries.LandauLevel
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp

/-!
# The sine-kernel operator on an interval (thesis, Section 4.2.3)

Let `k_l (q) = sin (l q) / (π q)` be the sine kernel of Definition 4.2.9 of the thesis
(`EnhancedAreaLaws.sineKernel`), and let `K_l` be the convolution operator on `L²(ℝ)` with kernel
`k_l`. By Remark 4.2.10 of the thesis, `K_l` is an orthogonal projection: it acts in Fourier
space as the multiplication by the indicator function of `[-l, l]`. On the level of kernels,
`K_l² = K_l` is the reproducing identity `∫ z, k_l (x - z) * k_l (z - y) = k_l (x - y)`, which we
prove with Parseval's identity.

The operator `K_l` itself is not defined in this file. We only use the operators `K_l 1_I` and
`1_I K_l 1_I` for a bounded interval `I = [a, b]`, which are integral operators with
square-integrable kernels.

## Main definitions

* `EnhancedAreaLaws.sineCutoffKernel l a b`: the kernel `(x, y) ↦ k_l (x - y) 1_{[a,b]} (y)`.
* `EnhancedAreaLaws.sineCutoff l a b`: the operator `K_l 1_{[a,b]}` on `L²(ℝ)`.
* `EnhancedAreaLaws.sineBlock l a b`: the operator `1_{[a,b]} K_l 1_{[a,b]}` on `L²(ℝ)`.

## Main statements

* `EnhancedAreaLaws.memLp_sineKernel`: the sine kernel is square integrable.
* `EnhancedAreaLaws.integral_sineKernel_mul_sineKernel`: the reproducing identity of the sine
  kernel.
* `EnhancedAreaLaws.integral_sineKernel_sq`: `∫ q, k_l (q) ^ 2 = l / π`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_indicatorCLM_comp_sineCutoff`: the Hilbert-Schmidt norm
  of `1_S K_l 1_I` as an integral of the squared sine kernel over `S × I`.
* `EnhancedAreaLaws.indicatorCLM_comp_sineCutoff_eq_integralOperator`,
  `EnhancedAreaLaws.sineBlock_eq_integralOperator`: `1_S K_l 1_I` is the integral operator with
  kernel `(x, y) ↦ 1_S (x) k_l (x - y) 1_I (y)`, in particular for `S = I`.
* `EnhancedAreaLaws.adjoint_sineCutoff_comp_sineCutoff`: `(K_l 1_I)† (K_l 1_I) = 1_I K_l 1_I`.
* `EnhancedAreaLaws.isPositive_sineBlock`, `EnhancedAreaLaws.norm_sineBlock_le`: the operator
  `1_I K_l 1_I` is positive and a contraction.
* `EnhancedAreaLaws.sineBlock_sub_comp_self`: for `C = 1_I K_l 1_I`,
  `C - C² = (1_{Iᶜ} K_l 1_I)† (1_{Iᶜ} K_l 1_I)`.
* `EnhancedAreaLaws.eSchattenNorm_one_sineBlock_ne_top`: the operator `1_I K_l 1_I` is trace class.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_momentumBoxOperator_comp_indicatorCLM_sub_sineCutoff`:
  the Hilbert-Schmidt norm of `T_l 1_I - K_l 1_I`, where `T_l` is the operator with kernel (4.4).

## Implementation notes

* The function `sineKernel l` is square integrable for every real `l`, but the reproducing
  identity and its consequences require `0 < l`: for `l < 0` the function `sineKernel l` is the
  negative of the sine kernel `k_{|l|}`.
* The identities `(K_l 1_I)† (K_l 1_I) = 1_I K_l 1_I` and
  `C - C² = (1_{Iᶜ} K_l 1_I)† (1_{Iᶜ} K_l 1_I)` are what remains of `K_l† = K_l = K_l²` when `K_l`
  only occurs next to the cutoff `1_I`.
-/

@[expose] public section

open MeasureTheory Set Real FourierTransform
open Complex (I)
open scoped ENNReal Complex InnerProductSpace InnerProduct ComplexConjugate

/-! ### Auxiliary results -/

/-- If `p` is a star projection and `star n * n = p * n`, then the element `c = p * n` satisfies
`c - c * c = star (q * n) * (q * n)` with `q = 1 - p`. -/
private theorem IsStarProjection.mul_sub_mul_mul_self {R : Type*} [Ring R] [StarRing R] {p n : R}
    (hp : IsStarProjection p) (hn : star n * n = p * n) :
    p * n - p * n * (p * n) = star ((1 - p) * n) * ((1 - p) * n) := by
  have h₀ : star (p * n) = p * n := by
    rw [← hn, star_mul, star_star]
  have h₁ : star ((1 - p) * n) * ((1 - p) * n) = star n * n - star n * (p * n) := by
    rw [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (1 - p),
      hp.isIdempotentElem.one_sub.eq, sub_mul, one_mul, mul_sub]
  have h₂ : p * n * (p * n) = star n * (p * n) := by
    nth_rewrite 1 [← h₀]
    rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p p, hp.isIdempotentElem.eq]
  rw [h₁, h₂, hn]

namespace EnhancedAreaLaws

/-! ### The sine kernel is square integrable -/

/-- The sine kernel satisfies `q * k_l (q) = sin (l q) / π`, also for `q = 0`. -/
private theorem mul_sineKernel (l q : ℝ) : q * sineKernel l q = sin (l * q) / π := by
  obtain rfl | hq := eq_or_ne q 0
  · simp
  · rw [sineKernel_of_ne l hq]
    field_simp

/-- The bounds `|k_l (q)| ≤ |l| / π` and `|q k_l (q)| ≤ 1 / π`, combined into one bound for the
square of the sine kernel. -/
private theorem sineKernel_sq_le (l q : ℝ) :
    sineKernel l q ^ 2 ≤ (l ^ 2 + 1) / π ^ 2 * (1 + q ^ 2)⁻¹ := by
  have h₁ : sineKernel l q ^ 2 ≤ l ^ 2 / π ^ 2 := by
    rw [sineKernel, mul_pow, div_pow]
    exact mul_le_of_le_one_right (by positivity)
      ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _))
  have h₂ : (q * sineKernel l q) ^ 2 ≤ 1 / π ^ 2 := by
    rw [mul_sineKernel, div_pow]
    gcongr
    exact sin_sq_le_one _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc sineKernel l q ^ 2 * (1 + q ^ 2)
    _ = sineKernel l q ^ 2 + (q * sineKernel l q) ^ 2 := by ring
    _ ≤ l ^ 2 / π ^ 2 + 1 / π ^ 2 := add_le_add h₁ h₂
    _ = (l ^ 2 + 1) / π ^ 2 := by ring

/-- The square of the sine kernel is integrable. -/
theorem integrable_sineKernel_sq (l : ℝ) : Integrable fun q ↦ sineKernel l q ^ 2 := by
  refine (integrable_inv_one_add_sq.const_mul ((l ^ 2 + 1) / π ^ 2)).mono' (by fun_prop)
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sineKernel_sq_le l q

/-- The sine kernel is square integrable. -/
theorem memLp_sineKernel (l : ℝ) : MemLp (sineKernel l) 2 volume :=
  (memLp_two_iff_integrable_sq (continuous_sineKernel l).aestronglyMeasurable).2
    (integrable_sineKernel_sq l)

/-- The integrand of the reproducing identity of the sine kernel is integrable. -/
theorem integrable_sineKernel_mul_sineKernel (l x y : ℝ) :
    Integrable fun z ↦ sineKernel l (x - z) * sineKernel l (z - y) :=
  ((memLp_sineKernel l).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x)).integrable_mul
      ((memLp_sineKernel l).comp_measurePreserving (measurePreserving_sub_right volume y))

/-! ### The reproducing identity

The function `ξ ↦ 2 l sinc (l (a - 2 π ξ))` is the Fourier transform of the plane wave
`u ↦ exp (i a u)`, cut off to the interval `[-l, l]`. Parseval's identity for two such plane
waves is the reproducing identity of the sine kernel. -/

/-- The plane wave `u ↦ exp (i a u)`, cut off to the interval `[-l, l]`. -/
private noncomputable def cutoffWave (l a : ℝ) : ℝ → ℂ :=
  (Icc (-l) l).indicator fun u ↦ cexp (I * (a * u))

private theorem memLp_cutoffWave (l a : ℝ) (p : ℝ≥0∞) : MemLp (cutoffWave l a) p volume := by
  refine (memLp_indicator_const (s := Icc (-l) l) p measurableSet_Icc.nullMeasurableSet (1 : ℂ)
    (.inr measure_Icc_lt_top.ne)).mono ?_ (.of_forall fun u ↦ ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Icc
  · have h : (I * ((a : ℂ) * u)).re = 0 := by simp
    by_cases hu : u ∈ Icc (-l) l
    · simp [cutoffWave, hu, Complex.norm_exp, h]
    · simp [cutoffWave, hu]

private theorem integrable_cutoffWave (l a : ℝ) : Integrable (cutoffWave l a) :=
  memLp_one_iff_integrable.1 (memLp_cutoffWave l a 1)

/-- The integral of a plane wave over the interval `[-l, l]`. -/
private theorem integral_indicator_cexp {l : ℝ} (hl : 0 ≤ l) (c : ℝ) :
    ∫ u, (Icc (-l) l).indicator (fun u : ℝ ↦ cexp (I * (c * u))) u =
      ((2 * l * sinc (l * c) : ℝ) : ℂ) := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_exp_I_mul_mul_eq_sinc,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The Fourier transform of a plane wave on `[-l, l]`. -/
private theorem fourier_cutoffWave {l : ℝ} (hl : 0 ≤ l) (a ξ : ℝ) :
    𝓕 (cutoffWave l a) ξ = ((2 * l * sinc (l * (a - 2 * π * ξ)) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator_cexp hl]
  congr 1 with u
  by_cases hu : u ∈ Icc (-l) l
  · rw [cutoffWave, indicator_of_mem hu, indicator_of_mem hu, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [cutoffWave, indicator_of_notMem hu, indicator_of_notMem hu, smul_zero]

/-- The pointwise inner product of two plane waves on `[-l, l]` is a plane wave on `[-l, l]`. -/
private theorem inner_cutoffWave (l x y u : ℝ) :
    ⟪cutoffWave l x u, cutoffWave l y u⟫_ℂ =
      (Icc (-l) l).indicator (fun u : ℝ ↦ cexp (I * ((y - x : ℝ) * u))) u := by
  rw [RCLike.inner_apply']
  by_cases hu : u ∈ Icc (-l) l
  · rw [cutoffWave, cutoffWave, indicator_of_mem hu, indicator_of_mem hu, indicator_of_mem hu,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · rw [cutoffWave, cutoffWave, indicator_of_notMem hu, indicator_of_notMem hu,
      indicator_of_notMem hu, mul_zero]

/-- Parseval's identity for the Fourier transforms of two plane waves on `[-l, l]`. -/
private theorem integral_sinc_mul_sinc_aux {l : ℝ} (hl : 0 ≤ l) (x y : ℝ) :
    ∫ ξ : ℝ, 2 * l * sinc (l * (x - 2 * π * ξ)) * (2 * l * sinc (l * (y - 2 * π * ξ))) =
      2 * l * sinc (l * (y - x)) := by
  have key : ∫ ξ : ℝ, ((2 * l * sinc (l * (x - 2 * π * ξ)) *
      (2 * l * sinc (l * (y - 2 * π * ξ))) : ℝ) : ℂ) = ((2 * l * sinc (l * (y - x)) : ℝ) : ℂ) :=
    calc ∫ ξ : ℝ, ((2 * l * sinc (l * (x - 2 * π * ξ)) *
          (2 * l * sinc (l * (y - 2 * π * ξ))) : ℝ) : ℂ)
      _ = ∫ ξ, ⟪𝓕 (cutoffWave l x) ξ, 𝓕 (cutoffWave l y) ξ⟫_ℂ := by
        simp_rw [fourier_cutoffWave hl, RCLike.inner_apply', Complex.conj_ofReal,
          ← Complex.ofReal_mul]
      _ = ∫ u, ⟪cutoffWave l x u, cutoffWave l y u⟫_ℂ :=
        (memLp_cutoffWave l x 2).integral_inner_fourier (integrable_cutoffWave l x)
          (memLp_cutoffWave l y 2) (integrable_cutoffWave l y)
      _ = ((2 * l * sinc (l * (y - x)) : ℝ) : ℂ) := by
        simp_rw [inner_cutoffWave]
        exact integral_indicator_cexp hl (y - x)
  rw [integral_complex_ofReal] at key
  exact_mod_cast key

/-- The reproducing identity of the sine kernel, i.e. `K_l² = K_l`. -/
theorem integral_sineKernel_mul_sineKernel {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    ∫ z, sineKernel l (x - z) * sineKernel l (z - y) = sineKernel l (x - y) := by
  -- the substitution `z = 2 π ξ` in Parseval's identity
  have h := integral_sinc_mul_sinc_aux hl.le x y
  rw [Measure.integral_comp_mul_left
    (fun z ↦ 2 * l * sinc (l * (x - z)) * (2 * l * sinc (l * (y - z)))) (2 * π),
    abs_of_pos (by positivity), smul_eq_mul] at h
  have h' (z : ℝ) : sineKernel l (x - z) * sineKernel l (z - y) =
      (4 * π ^ 2)⁻¹ * (2 * l * sinc (l * (x - z)) * (2 * l * sinc (l * (y - z)))) := by
    rw [← sineKernel_neg l (z - y), neg_sub, sineKernel, sineKernel]
    field_simp
    ring
  have hπ : (4 * π ^ 2)⁻¹ = (2 * π)⁻¹ * (2 * π)⁻¹ := by
    field_simp
    ring
  simp_rw [h', integral_const_mul]
  rw [← sineKernel_neg l (x - y), neg_sub, sineKernel, hπ, mul_assoc, h]
  field_simp

/-- The integral of the square of the sine kernel. -/
theorem integral_sineKernel_sq {l : ℝ} (hl : 0 < l) : ∫ q, sineKernel l q ^ 2 = l / π := by
  have h := integral_sineKernel_mul_sineKernel hl 0 0
  simp only [zero_sub, sub_zero, sineKernel_neg, sineKernel_zero_right] at h
  simpa only [sq] using h

/-! ### The operator `K_l 1_{[a,b]}` -/

/-- The kernel `(x, y) ↦ k_l (x - y) 1_{[a,b]} (y)` of the operator `K_l 1_{[a,b]}`. -/
noncomputable def sineCutoffKernel (l a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Icc a b).indicator (fun _ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ)) p.2

/-- The kernel of `K_l 1_{[a,b]}` at a point `(x, y)` with `y ∈ [a, b]`. -/
theorem sineCutoffKernel_of_mem (l : ℝ) {a b y : ℝ} (hy : y ∈ Icc a b) (x : ℝ) :
    sineCutoffKernel l a b (x, y) = ((sineKernel l (x - y) : ℝ) : ℂ) :=
  indicator_of_mem hy _

/-- The kernel of `K_l 1_{[a,b]}` at a point `(x, y)` with `y ∉ [a, b]`. -/
theorem sineCutoffKernel_of_notMem (l : ℝ) {a b y : ℝ} (hy : y ∉ Icc a b) (x : ℝ) :
    sineCutoffKernel l a b (x, y) = 0 :=
  indicator_of_notMem hy _

/-- The kernel of `K_l 1_{[a,b]}` is square integrable. -/
theorem memLp_sineCutoffKernel (l a b : ℝ) :
    MemLp (sineCutoffKernel l a b) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h₁ : MemLp (fun q : ℝ ↦ ((sineKernel l q : ℝ) : ℂ)) 2 volume := (memLp_sineKernel l).ofReal
  have h₂ : MemLp ((Icc a b).indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (.inr measure_Icc_lt_top.ne)
  -- the change of variables `(x, y) ↦ (x - y, y)` turns the kernel into a product
  convert (h₁.mul_prod h₂).comp_measurePreserving (measurePreserving_sub_prod volume volume)
    using 1
  ext p
  by_cases hp : p.2 ∈ Icc a b <;> simp [sineCutoffKernel, hp]

/-- The Hilbert-Schmidt operator `K_l 1_{[a,b]}` on `L²(ℝ)`. -/
noncomputable def sineCutoff (l a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  integralOperator ((memLp_sineCutoffKernel l a b).toLp (sineCutoffKernel l a b))

/-- The operator `K_l 1_{[a,b]}` is not changed by another multiplication with `1_{[a,b]}` from
the right. -/
theorem sineCutoff_comp_indicatorCLM (l a b : ℝ) :
    sineCutoff l a b ∘L Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      sineCutoff l a b := by
  rw [sineCutoff, integralOperator_comp_indicatorCLM, Lp.indicatorCLM_toLp]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ∈ Icc a b <;> simp [sineCutoffKernel, hp]

/-- The kernel of `K_l 1_{[a,b]}`, restricted to `S × ℝ`, is the kernel
`(x, y) ↦ 1_S (x) k_l (x - y) 1_{[a,b]} (y)`. -/
theorem indicator_prod_univ_sineCutoffKernel (l a b : ℝ) (S : Set ℝ) :
    (S ×ˢ univ).indicator (sineCutoffKernel l a b) =
      (S ×ˢ Icc a b).indicator fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ) := by
  ext p
  by_cases h₁ : p.1 ∈ S
  · by_cases h₂ : p.2 ∈ Icc a b
    · rw [indicator_of_mem (mem_prod.2 ⟨h₁, mem_univ _⟩), indicator_of_mem (mem_prod.2 ⟨h₁, h₂⟩),
        sineCutoffKernel, indicator_of_mem h₂]
    · rw [indicator_of_mem (mem_prod.2 ⟨h₁, mem_univ _⟩),
        indicator_of_notMem fun h ↦ h₂ (mem_prod.1 h).2, sineCutoffKernel, indicator_of_notMem h₂]
  · rw [indicator_of_notMem fun h ↦ h₁ (mem_prod.1 h).1,
      indicator_of_notMem fun h ↦ h₁ (mem_prod.1 h).1]

/-- The kernel of `1_S K_l 1_{[a,b]}` is square integrable. -/
theorem memLp_indicator_prod_sineKernel (l a b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp ((S ×ˢ Icc a b).indicator fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [← indicator_prod_univ_sineCutoffKernel]
  exact (memLp_sineCutoffKernel l a b).indicator (hS.prod MeasurableSet.univ).nullMeasurableSet

/-- The operator `1_S K_l 1_{[a,b]}` is the integral operator with kernel
`(x, y) ↦ 1_S (x) k_l (x - y) 1_{[a,b]} (y)`. -/
theorem indicatorCLM_comp_sineCutoff_eq_integralOperator (l a b : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    Lp.indicatorCLM ℂ 2 volume hS ∘L sineCutoff l a b =
      integralOperator ((memLp_indicator_prod_sineKernel l a b hS).toLp _) := by
  rw [sineCutoff, indicatorCLM_comp_integralOperator, Lp.indicatorCLM_toLp]
  exact integralOperator_toLp_congr _ _ (.of_eq (indicator_prod_univ_sineCutoffKernel l a b S))

/-- The operator `K_l 1_{[a,b]}` is a Hilbert-Schmidt operator. -/
theorem eSchattenNorm_two_sineCutoff_ne_top (l a b : ℝ) :
    (sineCutoff l a b).eSchattenNorm 2 ≠ ∞ :=
  (eSchattenNorm_two_integralOperator_lt_top _).ne

/-- The square of the Hilbert-Schmidt norm of `1_S K_l 1_{[a,b]}` is the integral of the squared
sine kernel over `S × [a, b]`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_sineCutoff (l a b : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L sineCutoff l a b).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in S, ∫⁻ y in Icc a b, ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 := by
  rw [← sineCutoff_comp_indicatorCLM, sineCutoff,
    eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' hS
      measurableSet_Icc]
  refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [sineCutoffKernel_of_mem l hy]

/-! ### The operator `1_{[a,b]} K_l 1_{[a,b]}` -/

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` on `L²(ℝ)`. -/
noncomputable def sineBlock (l a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L sineCutoff l a b

/-- The kernel of `1_{[a,b]} K_l 1_{[a,b]}` is square integrable. -/
theorem memLp_indicator_sineKernel (l a b : ℝ) :
    MemLp ((Icc a b ×ˢ Icc a b).indicator fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  memLp_indicator_prod_sineKernel l a b measurableSet_Icc

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is the integral operator with kernel
`(x, y) ↦ 1_{[a,b]} (x) k_l (x - y) 1_{[a,b]} (y)`. -/
theorem sineBlock_eq_integralOperator (l a b : ℝ) :
    sineBlock l a b = integralOperator ((memLp_indicator_sineKernel l a b).toLp _) :=
  indicatorCLM_comp_sineCutoff_eq_integralOperator l a b measurableSet_Icc

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is not changed by another multiplication with
`1_{[a,b]}` from the left. -/
theorem indicatorCLM_comp_sineBlock (l a b : ℝ) :
    Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L sineBlock l a b =
      sineBlock l a b := by
  have h := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ
    (measurableSet_Icc : MeasurableSet (Icc a b))).eq
  rw [ContinuousLinearMap.mul_def] at h
  rw [sineBlock, ← ContinuousLinearMap.comp_assoc, h]

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is not changed by another multiplication with
`1_{[a,b]}` from the right. -/
theorem sineBlock_comp_indicatorCLM (l a b : ℝ) :
    sineBlock l a b ∘L Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      sineBlock l a b := by
  rw [sineBlock, ContinuousLinearMap.comp_assoc, sineCutoff_comp_indicatorCLM]

/-! ### Consequences of the reproducing identity -/

/-- The kernel of `(K_l 1_{[a,b]})† (K_l 1_{[a,b]})`, evaluated with the reproducing identity of
the sine kernel. -/
theorem integral_conj_sineCutoffKernel_mul {l : ℝ} (hl : 0 < l) (a b y₁ y₂ : ℝ) :
    ∫ x, conj (sineCutoffKernel l a b (x, y₁)) * sineCutoffKernel l a b (x, y₂) =
      (Icc a b ×ˢ Icc a b).indicator
        (fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ)) (y₁, y₂) := by
  by_cases h₁ : y₁ ∈ Icc a b
  · by_cases h₂ : y₂ ∈ Icc a b
    · rw [indicator_of_mem (mk_mem_prod h₁ h₂)]
      simp_rw [sineCutoffKernel_of_mem l h₁, sineCutoffKernel_of_mem l h₂, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      rw [integral_complex_ofReal, ← integral_sineKernel_mul_sineKernel hl y₁ y₂]
      congr 2 with x
      rw [← sineKernel_neg l (x - y₁), neg_sub]
    · rw [indicator_of_notMem fun h ↦ h₂ (mem_prod.1 h).2]
      simp [sineCutoffKernel_of_notMem l h₂]
  · rw [indicator_of_notMem fun h ↦ h₁ (mem_prod.1 h).1]
    simp [sineCutoffKernel_of_notMem l h₁]

/-- The identity `(K_l 1_I)† (K_l 1_I) = 1_I K_l 1_I` for `I = [a, b]`, a consequence of the
reproducing identity of the sine kernel. -/
theorem adjoint_sineCutoff_comp_sineCutoff {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    (sineCutoff l a b)† ∘L sineCutoff l a b = sineBlock l a b := by
  rw [sineBlock_eq_integralOperator, sineCutoff, adjoint_integralOperator_comp_integralOperator]
  congr 1
  ext1
  refine (Lp.coeFn_compKernel_adjointKernel_toLp (memLp_sineCutoffKernel l a b)
    (memLp_sineCutoffKernel l a b)).trans ?_
  refine .trans (.of_forall fun p ↦ ?_) (memLp_indicator_sineKernel l a b).coeFn_toLp.symm
  exact integral_conj_sineCutoffKernel_mul hl a b p.1 p.2

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is positive. -/
theorem isPositive_sineBlock {l : ℝ} (hl : 0 < l) (a b : ℝ) : (sineBlock l a b).IsPositive := by
  rw [← adjoint_sineCutoff_comp_sineCutoff hl]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is self-adjoint. -/
theorem isSelfAdjoint_sineBlock {l : ℝ} (hl : 0 < l) (a b : ℝ) : IsSelfAdjoint (sineBlock l a b) :=
  (isPositive_sineBlock hl a b).isSelfAdjoint

/-- The identity `C - C² = (1_{Iᶜ} K_l 1_I)† (1_{Iᶜ} K_l 1_I)` for `C = 1_I K_l 1_I` and
`I = [a, b]`. -/
theorem sineBlock_sub_comp_self {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    sineBlock l a b - sineBlock l a b ∘L sineBlock l a b =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
          sineCutoff l a b)† ∘L
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
          sineCutoff l a b) := by
  have hP := Lp.isStarProjection_indicatorCLM (E := ℂ) (μ := (volume : Measure ℝ)) ℂ
    (measurableSet_Icc : MeasurableSet (Icc a b))
  have h := hP.mul_sub_mul_mul_self (n := sineCutoff l a b)
    (adjoint_sineCutoff_comp_sineCutoff hl a b)
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [Lp.indicatorCLM_compl ℂ measurableSet_Icc]
  exact h

/-- The operator `K_l 1_{[a,b]}` is a contraction. -/
theorem norm_sineCutoff_le {l : ℝ} (hl : 0 < l) (a b : ℝ) : ‖sineCutoff l a b‖ ≤ 1 := by
  -- `‖N‖ ^ 2 = ‖N† N‖ = ‖1_I N‖ ≤ ‖N‖` for `N = K_l 1_I`
  have h : ‖sineCutoff l a b‖ * ‖sineCutoff l a b‖ ≤ 1 * ‖sineCutoff l a b‖ := by
    rw [← (sineCutoff l a b).norm_adjoint_comp_self, adjoint_sineCutoff_comp_sineCutoff hl,
      sineBlock]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2)
        (μ := (volume : Measure ℝ)) ℂ measurableSet_Icc) (norm_nonneg _))
  by_contra! hlt
  exact (mul_lt_mul_of_pos_right hlt (zero_lt_one.trans hlt)).not_ge h

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is a contraction. -/
theorem norm_sineBlock_le {l : ℝ} (hl : 0 < l) (a b : ℝ) : ‖sineBlock l a b‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ
      measurableSet_Icc) (norm_sineCutoff_le hl a b) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))

/-- The trace norm of `1_{[a,b]} K_l 1_{[a,b]}` is the square of the Hilbert-Schmidt norm of
`K_l 1_{[a,b]}`. -/
theorem eSchattenNorm_one_sineBlock {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    (sineBlock l a b).eSchattenNorm 1 = (sineCutoff l a b).eSchattenNorm 2 ^ 2 := by
  rw [← adjoint_sineCutoff_comp_sineCutoff hl,
    ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` is trace class. -/
theorem eSchattenNorm_one_sineBlock_ne_top {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    (sineBlock l a b).eSchattenNorm 1 ≠ ∞ := by
  rw [eSchattenNorm_one_sineBlock hl]
  exact ENNReal.pow_ne_top (eSchattenNorm_two_sineCutoff_ne_top l a b)

/-! ### Comparison with the operator `T_l` -/

/-- The square of the Hilbert-Schmidt norm of `T_l 1_{[a,b]} - K_l 1_{[a,b]}`, where `T_l` is the
operator `momentumBoxOperator one_pos l` with kernel (4.4), is the integral of the squared
difference of the two kernels over `ℝ × [a, b]`. -/
theorem eSchattenNorm_two_sq_momentumBoxOperator_comp_indicatorCLM_sub_sineCutoff {l : ℝ}
    (hl : 0 ≤ l) (a b : ℝ) :
    (momentumBoxOperator one_pos l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) -
      sineCutoff l a b).eSchattenNorm 2 ^ 2 =
      ∫⁻ x, ∫⁻ y in Icc a b,
        ‖momentumKernel 1 l (x, y) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 := by
  have hK := (memLp_momentumKernel one_pos hl).sub (memLp_sineCutoffKernel l a b)
  have h : momentumBoxOperator one_pos l ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) -
        sineCutoff l a b =
      Lp.indicatorCLM ℂ 2 volume MeasurableSet.univ ∘L integralOperator (hK.toLp _) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) := by
    rw [Lp.indicatorCLM_univ, ContinuousLinearMap.id_comp,
      MemLp.toLp_sub (memLp_momentumKernel one_pos hl) (memLp_sineCutoffKernel l a b),
      integralOperator_sub, ContinuousLinearMap.sub_comp,
      ← momentumBoxOperator_eq_integralOperator one_pos hl, ← sineCutoff,
      sineCutoff_comp_indicatorCLM]
  rw [h, eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' .univ
    measurableSet_Icc hK, Measure.restrict_univ]
  refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [Pi.sub_apply, sineCutoffKernel_of_mem l hy]

end EnhancedAreaLaws
