/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.PlancherelL1L2

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The lowest Landau level in Landau gauge (thesis, Section 2.1.4)

Let `B > 0` be the strength of a constant magnetic field. By equation (2.23) of the thesis, the
lowest Landau level of the Landau Hamiltonian in Landau gauge is the closed subspace of `L²(ℝ²)`
which consists of the functions `∫ ψ_k g (k) dk` with `g ∈ L²(ℝ)`, where

`ψ_k (x) = (2π) ^ (-1/2) * (B/π) ^ (1/4) * exp (i k x₂) * exp (-(B/2) (x₁ - k/B) ^ 2)`

are the functions of equation (2.22). In this file we construct the map `g ↦ ∫ ψ_k g (k) dk` as a
linear isometry from `L²(ℝ)` to `L²(ℝ²)`, we compute its adjoint, and we compute the integral
`∫ ψ_k (x) conj (ψ_k (y)) dk` of equation (2.24).

## Main definitions

* `EnhancedAreaLaws.landauWave B k`: the function `ψ_k : ℝ × ℝ → ℂ`.
* `EnhancedAreaLaws.lllIsometry hB`: the linear isometry `V : L²(ℝ) → L²(ℝ²)` given by
  `V g = ∫ ψ_k g (k) dk`. Its range is the lowest Landau level, and its adjoint is the operator `U`
  of Lemma 2.1.3 of the thesis (up to the complex conjugation discussed below).

## Main statements

* `EnhancedAreaLaws.integral_norm_landauWave_sq`: `∫ ‖ψ_k (x)‖ ^ 2 dk = B / (2π)` for all `x`.
* `EnhancedAreaLaws.integral_norm_landauWave_sq_fst`: `∫ ‖ψ_k (t, y)‖ ^ 2 dt = 1 / (2π)`.
* `EnhancedAreaLaws.lllIsometry_ae_eq`: for every `g ∈ L²(ℝ)`, the function `V g` is almost
  everywhere equal to `x ↦ ∫ ψ_k (x) g (k) dk`. The integral converges absolutely for every `x` by
  `EnhancedAreaLaws.integrable_landauWave_mul`. The special case of a Schwartz function `g` is
  `EnhancedAreaLaws.lllIsometry_toLp_ae_eq`.
* `EnhancedAreaLaws.adjoint_lllIsometry_comp_self`: `V† ∘ V = id`, which is the identity
  `U U* = id` of Lemma 2.1.3.
* `EnhancedAreaLaws.adjoint_lllIsometry_ae_eq`: for `φ ∈ L¹(ℝ²) ∩ L²(ℝ²)`, the function `V† φ`
  is almost everywhere equal to `k ↦ ∫ conj (ψ_k (x)) φ (x) dx`.
* `EnhancedAreaLaws.integral_landauWave_mul_conj`: equation (2.24), the integral
  `∫ ψ_k (x) conj (ψ_k (y)) dk` is equal to
  `B / (2π) * exp (-(B/4) |x - y|²) * exp (-i (B/2) (y₂ - x₂) (x₁ + y₁))`.

## Implementation notes

* We define `lllIsometry` by the integral formula on all of `L²(ℝ)`, so that no extension by
  continuity is needed. For fixed `x₁`, the function `x₂ ↦ ∫ ψ_k (x₁, x₂) g (k) dk` is a rescaled
  Fourier integral of `k ↦ ψ_k (x₁, 0) g (k)`, see
  `EnhancedAreaLaws.integral_landauWave_mul_eq_fourier`, and the latter function is in `L¹ ∩ L²`.
  Plancherel's theorem on `L¹ ∩ L²` and Tonelli's theorem then give `‖V g‖ = ‖g‖`.
* Plancherel's theorem on `L¹ ∩ L²` is proved in
  `EnhancedAreaLaws/ForMathlib/Analysis/Fourier/PlancherelL1L2.lean`.
* The thesis defines `U` by `(U φ) (k) = ∫ ψ_k (x) φ (x) dx` in (2.28), it states
  `(U* g) (x) = ∫ conj (ψ_k (x)) g (k) dk` in (2.29), and it states (2.24) for the integral
  `∫ conj (ψ_k (x)) ψ_k (y) dk`. With the functions `ψ_k` of (2.22), however, the space (2.23) is
  the range of `g ↦ ∫ ψ_k g (k) dk`, without complex conjugate, and the right-hand side of (2.24)
  is the value of `∫ ψ_k (x) conj (ψ_k (y)) dk`. The integral `∫ conj (ψ_k (x)) ψ_k (y) dk` is the
  complex conjugate of this value, see `EnhancedAreaLaws.integral_conj_landauWave_mul`. We follow
  (2.22) and (2.23): we put `V g = ∫ ψ_k g (k) dk`, so that `V†` is given by
  `∫ conj (ψ_k (x)) φ (x) dx`. Compared with (2.28) and (2.29), the roles of `ψ_k` and
  `conj ψ_k` are thus exchanged.
* The definition of `landauWave B k x` makes sense for all real `B`, but the statements about
  integrals over `k` or `x` assume `0 < B`.
-/

@[expose] public section

open MeasureTheory Real FourierTransform
open Complex (I)
open scoped ENNReal SchwartzMap ContDiff Complex InnerProduct

namespace EnhancedAreaLaws

variable {B : ℝ}

/-! ### The functions `ψ_k` -/

/-- The functions `ψ_k` of equation (2.22): plane waves in `x.2` times a Gaussian in `x.1` centred
at `k / B`. -/
noncomputable def landauWave (B k : ℝ) (x : ℝ × ℝ) : ℂ :=
  ((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) : ℝ) *
    cexp (I * (k * x.2)) * rexp (-(B / 2) * (x.1 - k / B) ^ 2)

/-- The function `(k, x) ↦ ψ_k (x)` is continuous. -/
@[fun_prop]
theorem continuous_landauWave : Continuous fun p : ℝ × ℝ × ℝ ↦ landauWave B p.1 p.2 := by
  unfold landauWave
  fun_prop

@[fun_prop]
theorem _root_.Continuous.landauWave {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ landauWave B (f a) (g a) :=
  continuous_landauWave.comp (hf.prodMk hg)

@[fun_prop]
theorem _root_.Measurable.landauWave {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    {g : X → ℝ × ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ landauWave B (f a) (g a) :=
  continuous_landauWave.measurable.comp (hf.prodMk hg)

/-- The dependence of `ψ_k` on the second coordinate is given by the plane wave
`exp (i k x₂)`. -/
theorem landauWave_eq_cexp_mul (B k t y : ℝ) :
    landauWave B k (t, y) = cexp (I * (k * y)) * landauWave B k (t, 0) := by
  simp only [landauWave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

private lemma landauConst_sq (hB : 0 ≤ B) :
    ((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ)) ^ 2 = √(B / π) / (2 * π) := by
  have h1 : ((2 * π) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * π)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_neg_one]
    norm_num
  have h2 : ((B / π) ^ (1 / 4 : ℝ)) ^ 2 = √(B / π) := by
    rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, h1, h2]
  ring

private lemma sqrt_div_mul_sqrt_div (hB : 0 < B) : √(B / π) * √(π / B) = 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  have : B / π * (π / B) = 1 := by field_simp
  rw [this, Real.sqrt_one]

/-- The modulus of `ψ_k (x)` is a Gaussian in `x.1` centred at `k / B`. -/
theorem norm_landauWave (hB : 0 ≤ B) (k : ℝ) (x : ℝ × ℝ) :
    ‖landauWave B k x‖ =
      (2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) * rexp (-(B / 2) * (x.1 - k / B) ^ 2) := by
  have h : 0 ≤ (2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) := by positivity
  have h' : (I * ((k : ℂ) * x.2)).re = 0 := by simp
  rw [landauWave, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp, h',
    Real.exp_zero, mul_one, Real.norm_of_nonneg h, Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem norm_landauWave_sq (hB : 0 ≤ B) (k : ℝ) (x : ℝ × ℝ) :
    ‖landauWave B k x‖ ^ 2 = √(B / π) / (2 * π) * rexp (-B * (x.1 - k / B) ^ 2) := by
  rw [norm_landauWave hB, mul_pow, landauConst_sq hB, ← Real.exp_natCast_mul]
  ring_nf

theorem norm_landauWave_le (hB : 0 ≤ B) (k : ℝ) (x : ℝ × ℝ) :
    ‖landauWave B k x‖ ≤ (2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) := by
  rw [norm_landauWave hB]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  nlinarith [sq_nonneg (x.1 - k / B)]

/-! ### Gaussian integrals -/

theorem integrable_norm_landauWave_sq_fst (hB : 0 < B) (k y : ℝ) :
    Integrable fun t ↦ ‖landauWave B k (t, y)‖ ^ 2 := by
  simp_rw [norm_landauWave_sq hB.le]
  exact ((integrable_exp_neg_mul_sq hB).comp_sub_right (k / B)).const_mul _

/-- For fixed `k` and `x.2`, the integral of `‖ψ_k (x)‖ ^ 2` over `x.1` is `1 / (2π)`. -/
theorem integral_norm_landauWave_sq_fst (hB : 0 < B) (k y : ℝ) :
    ∫ t, ‖landauWave B k (t, y)‖ ^ 2 = 1 / (2 * π) := by
  simp_rw [norm_landauWave_sq hB.le, integral_const_mul]
  rw [integral_sub_right_eq_self (fun t ↦ rexp (-B * t ^ 2)) (k / B), integral_gaussian,
    div_mul_eq_mul_div, sqrt_div_mul_sqrt_div hB]

theorem lintegral_eNorm_landauWave_sq_fst (hB : 0 < B) (k y : ℝ) :
    ∫⁻ t, ‖landauWave B k (t, y)‖ₑ ^ 2 = ENNReal.ofReal (1 / (2 * π)) := by
  rw [← integral_norm_landauWave_sq_fst hB k y, ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_landauWave_sq_fst hB k y) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem integrable_norm_landauWave_sq (hB : 0 < B) (x : ℝ × ℝ) :
    Integrable fun k ↦ ‖landauWave B k x‖ ^ 2 := by
  simp_rw [norm_landauWave_sq hB.le]
  exact (((integrable_exp_neg_mul_sq hB).comp_sub_left x.1).comp_div hB.ne').const_mul _

/-- For every `x`, the integral of `‖ψ_k (x)‖ ^ 2` over `k` is `B / (2π)`. -/
theorem integral_norm_landauWave_sq (hB : 0 < B) (x : ℝ × ℝ) :
    ∫ k, ‖landauWave B k x‖ ^ 2 = B / (2 * π) := by
  simp_rw [norm_landauWave_sq hB.le, integral_const_mul]
  rw [Measure.integral_comp_div (fun u ↦ rexp (-B * (x.1 - u) ^ 2)) B,
    integral_sub_left_eq_self (fun t ↦ rexp (-B * t ^ 2)) _ x.1, integral_gaussian,
    abs_of_pos hB, smul_eq_mul, div_mul_eq_mul_div, mul_left_comm, sqrt_div_mul_sqrt_div hB,
    mul_one]

theorem lintegral_eNorm_landauWave_sq (hB : 0 < B) (x : ℝ × ℝ) :
    ∫⁻ k, ‖landauWave B k x‖ₑ ^ 2 = ENNReal.ofReal (B / (2 * π)) := by
  rw [← integral_norm_landauWave_sq hB x, ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_landauWave_sq hB x) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For every `x`, the function `k ↦ ψ_k (x)` is in `L²(ℝ)`. -/
theorem memLp_landauWave (hB : 0 < B) (x : ℝ × ℝ) : MemLp (fun k ↦ landauWave B k x) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  exact integrable_norm_landauWave_sq hB x

/-! ### The integral operator `g ↦ ∫ ψ_k g (k) dk` -/

/-- For `g ∈ L²(ℝ)` and every `x`, the integral `∫ ψ_k (x) g (k) dk` converges absolutely. -/
theorem integrable_landauWave_mul (hB : 0 < B) {g : ℝ → ℂ} (hg : MemLp g 2) (x : ℝ × ℝ) :
    Integrable fun k ↦ landauWave B k x * g k :=
  (memLp_landauWave hB x).integrable_mul hg

theorem stronglyMeasurable_integral_landauWave_mul {g : ℝ → ℂ} (hg : AEStronglyMeasurable g) :
    StronglyMeasurable fun x : ℝ × ℝ ↦ ∫ k, landauWave B k x * g k := by
  have h : StronglyMeasurable fun p : (ℝ × ℝ) × ℝ ↦ landauWave B p.2 p.1 * hg.mk g p.2 :=
    (Continuous.stronglyMeasurable (by fun_prop)).mul
      (hg.stronglyMeasurable_mk.comp_measurable measurable_snd)
  convert h.integral_prod_right' (ν := (volume : Measure ℝ)) using 2 with x
  refine integral_congr_ae ?_
  filter_upwards [hg.ae_eq_mk] with k hk
  rw [hk]

/-- For fixed `x.1 = t`, the function `y ↦ ∫ ψ_k (t, y) g (k) dk` is a rescaled Fourier integral
of the function `k ↦ ψ_k (t, 0) g (k)`. -/
theorem integral_landauWave_mul_eq_fourier (B t y : ℝ) (g : ℝ → ℂ) :
    ∫ k, landauWave B k (t, y) * g k =
      𝓕 (fun k ↦ landauWave B k (t, 0) * g k) (-y / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1 with k
  rw [landauWave_eq_cexp_mul, smul_eq_mul, mul_assoc]
  congr 2
  push_cast
  field_simp

/-- The map `g ↦ ∫ ψ_k g (k) dk` preserves the `L²` norm, in terms of Lebesgue integrals. -/
theorem lintegral_eNorm_integral_landauWave_mul_sq (hB : 0 < B) {g : ℝ → ℂ} (hg : MemLp g 2) :
    ∫⁻ x : ℝ × ℝ, ‖∫ k, landauWave B k x * g k‖ₑ ^ 2 = ∫⁻ k, ‖g k‖ₑ ^ 2 := by
  -- Plancherel's theorem in the variable `x.2`, for fixed `x.1 = t`
  have hslice (t : ℝ) : ∫⁻ y, ‖∫ k, landauWave B k (t, y) * g k‖ₑ ^ 2 =
      ENNReal.ofReal (2 * π) * ∫⁻ k, ‖landauWave B k (t, 0)‖ₑ ^ 2 * ‖g k‖ₑ ^ 2 := by
    have h2 : MemLp (fun k ↦ landauWave B k (t, 0) * g k) 2 :=
      hg.of_le_mul ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
        (ae_of_all _ fun k ↦ by
          rw [norm_mul]
          gcongr
          exact norm_landauWave_le hB.le k _)
    have h1 : Integrable (fun k ↦ landauWave B k (t, 0) * g k) :=
      integrable_landauWave_mul hB hg _
    have ha : -(2 * π)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by positivity))
    have ha' : |(-(2 * π)⁻¹)⁻¹| = 2 * π := by
      rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
    calc ∫⁻ y, ‖∫ k, landauWave B k (t, y) * g k‖ₑ ^ 2
        = ∫⁻ y, ‖𝓕 (fun k ↦ landauWave B k (t, 0) * g k) (-(2 * π)⁻¹ * y)‖ₑ ^ 2 := by
          simp_rw [integral_landauWave_mul_eq_fourier, neg_div, div_eq_inv_mul, neg_mul]
      _ = ENNReal.ofReal (2 * π) *
          ∫⁻ ξ, ‖𝓕 (fun k ↦ landauWave B k (t, 0) * g k) ξ‖ₑ ^ 2 := by
          rw [lintegral_comp_mul_left
            (fun ξ ↦ ‖𝓕 (fun k ↦ landauWave B k (t, 0) * g k) ξ‖ₑ ^ 2) ha, ha']
      _ = _ := by
          rw [h2.lintegral_eNorm_fourier_sq h1]
          simp_rw [eNorm_mul, mul_pow]
  -- Tonelli's theorem and the Gaussian integral in the variable `x.1`
  rw [Measure.volume_eq_prod, lintegral_prod _ ((stronglyMeasurable_integral_landauWave_mul
    hg.aestronglyMeasurable).eNorm.pow_const 2).aemeasurable]
  simp_rw [hslice]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
  · have (k : ℝ) : ∫⁻ t, ‖landauWave B k (t, 0)‖ₑ ^ 2 * ‖g k‖ₑ ^ 2 =
        ENNReal.ofReal (1 / (2 * π)) * ‖g k‖ₑ ^ 2 := by
      rw [lintegral_mul_const' _ _ (by simp), lintegral_eNorm_landauWave_sq_fst hB]
    simp_rw [this]
    have h2π : 2 * π * (1 / (2 * π)) = 1 := by field_simp
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), h2π, ENNReal.ofReal_one, one_mul]
  · have h : Measurable fun p : ℝ × ℝ ↦ ‖landauWave B p.2 (p.1, 0)‖ₑ ^ 2 := by fun_prop
    exact h.aemeasurable.mul ((hg.aestronglyMeasurable.comp_snd).eNorm.pow_const 2)

/-- The map `g ↦ ∫ ψ_k g (k) dk` preserves the `L²` norm. -/
theorem eLpNorm_integral_landauWave_mul (hB : 0 < B) {g : ℝ → ℂ} (hg : MemLp g 2) :
    eLpNorm (fun x : ℝ × ℝ ↦ ∫ k, landauWave B k x * g k) 2 volume = eLpNorm g 2 volume := by
  have h := lintegral_eNorm_integral_landauWave_mul_sq hB hg
  rw [← eLpNorm_two_sq_eq_lintegral (stronglyMeasurable_integral_landauWave_mul
    hg.aestronglyMeasurable).aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable] at h
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h

/-- The map `g ↦ ∫ ψ_k g (k) dk` sends `L²(ℝ)` to `L²(ℝ²)`. -/
theorem memLp_integral_landauWave_mul (hB : 0 < B) {g : ℝ → ℂ} (hg : MemLp g 2) :
    MemLp (fun x : ℝ × ℝ ↦ ∫ k, landauWave B k x * g k) 2 :=
  (eLpNorm_integral_landauWave_mul hB hg).trans_lt hg

/-! ### The isometry onto the lowest Landau level -/

/-- The isometry `V : L²(ℝ) → L²(ℝ²)`, `V g = ∫ ψ_k g(k) dk`, onto the lowest Landau level in
Landau gauge (the adjoint of the operator `U` of Lemma 2.1.3 of the thesis, up to the complex
conjugation discussed in the implementation notes of this file). -/
noncomputable def lllIsometry {B : ℝ} (hB : 0 < B) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun g := (memLp_integral_landauWave_mul hB (Lp.memLp g)).toLp _
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [← integral_add (integrable_landauWave_mul hB (Lp.memLp g₁) x)
      (integrable_landauWave_mul hB (Lp.memLp g₂) x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with k hk
    rw [hk, Pi.add_apply, mul_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with k hk
    rw [hk, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_integral_landauWave_mul hB (Lp.memLp g)]

/-- For every `g ∈ L²(ℝ)`, the function `lllIsometry hB g` is almost everywhere equal to
`x ↦ ∫ ψ_k (x) g (k) dk`. -/
theorem lllIsometry_ae_eq (hB : 0 < B) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    lllIsometry hB g =ᵐ[volume] fun x ↦ ∫ k, landauWave B k x * g k :=
  (memLp_integral_landauWave_mul hB (Lp.memLp g)).coeFn_toLp

/-- A version of `lllIsometry_ae_eq` for the class in `L²(ℝ)` of a function `g`. -/
theorem lllIsometry_memLp_toLp_ae_eq (hB : 0 < B) {g : ℝ → ℂ} (hg : MemLp g 2) :
    lllIsometry hB (hg.toLp g) =ᵐ[volume] fun x ↦ ∫ k, landauWave B k x * g k := by
  filter_upwards [lllIsometry_ae_eq hB (hg.toLp g)] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with k hk
  rw [hk]

/-- For every Schwartz function `g`, the function `lllIsometry hB g` is almost everywhere equal
to `x ↦ ∫ ψ_k (x) g (k) dk`. -/
theorem lllIsometry_toLp_ae_eq (hB : 0 < B) (g : 𝓢(ℝ, ℂ)) :
    lllIsometry hB (g.toLp 2) =ᵐ[volume] fun x ↦ ∫ k, landauWave B k x * g k :=
  lllIsometry_memLp_toLp_ae_eq hB (g.memLp 2 volume)

/-! ### The adjoint -/

/-- The identity `U U* = id` of Lemma 2.1.3 of the thesis, where `U` is the adjoint of
`lllIsometry hB`. -/
theorem adjoint_lllIsometry_comp_self (hB : 0 < B) :
    ((lllIsometry hB).toContinuousLinearMap†) ∘L (lllIsometry hB).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (lllIsometry hB).norm_map

theorem stronglyMeasurable_integral_conj_landauWave_mul {φ : ℝ × ℝ → ℂ}
    (hφ : AEStronglyMeasurable φ) :
    StronglyMeasurable fun k : ℝ ↦ ∫ x, starRingEnd ℂ (landauWave B k x) * φ x := by
  have h : StronglyMeasurable
      fun p : ℝ × (ℝ × ℝ) ↦ starRingEnd ℂ (landauWave B p.1 p.2) * hφ.mk φ p.2 :=
    (Continuous.stronglyMeasurable (by fun_prop)).mul
      (hφ.stronglyMeasurable_mk.comp_measurable measurable_snd)
  convert h.integral_prod_right' (ν := (volume : Measure (ℝ × ℝ))) using 2 with k
  refine integral_congr_ae ?_
  filter_upwards [hφ.ae_eq_mk] with x hx
  rw [hx]

theorem norm_integral_conj_landauWave_mul_le (hB : 0 ≤ B) {φ : ℝ × ℝ → ℂ} (hφ : Integrable φ)
    (k : ℝ) :
    ‖∫ x, starRingEnd ℂ (landauWave B k x) * φ x‖ ≤
      (2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) * ∫ x, ‖φ x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, RCLike.norm_conj]
  gcongr
  exact norm_landauWave_le hB k x

/-- The adjoint of `lllIsometry hB` on integrable functions: for `φ ∈ L¹(ℝ²) ∩ L²(ℝ²)`, it is
almost everywhere equal to `k ↦ ∫ conj (ψ_k (x)) φ (x) dx`. -/
theorem adjoint_lllIsometry_ae_eq (hB : 0 < B) (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hφ : Integrable φ) :
    ((lllIsometry hB).toContinuousLinearMap†) φ =ᵐ[volume]
      fun k ↦ ∫ x, starRingEnd ℂ (landauWave B k x) * φ x := by
  have hF_loc : LocallyIntegrable
      (fun k ↦ ∫ x, starRingEnd ℂ (landauWave B k x) * φ x) volume :=
    (memLp_top_of_bound (stronglyMeasurable_integral_conj_landauWave_mul
      (Lp.aestronglyMeasurable φ)).aestronglyMeasurable _
      (ae_of_all _ (norm_integral_conj_landauWave_mul_le hB.le hφ))).locallyIntegrable le_top
  -- it suffices to compare the integrals against smooth compactly supported functions `u`
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two) hF_loc
    fun u hu huc ↦ ?_
  have hu2 : MemLp (fun k ↦ (u k : ℂ)) 2 :=
    (Complex.continuous_ofReal.comp hu.continuous).memLp_of_hasCompactSupport
      (huc.comp_left Complex.ofReal_zero)
  have hu1 : Integrable (fun k ↦ (u k : ℂ)) :=
    (Complex.continuous_ofReal.comp hu.continuous).integrable_of_hasCompactSupport
      (huc.comp_left Complex.ofReal_zero)
  have hUu : hu2.toLp _ =ᵐ[volume] fun k ↦ (u k : ℂ) := hu2.coeFn_toLp
  calc ∫ k, u k • ((lllIsometry hB).toContinuousLinearMap†) φ k
      = inner ℂ (hu2.toLp _) (((lllIsometry hB).toContinuousLinearMap†) φ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hUu] with k hk
        rw [hk, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    _ = inner ℂ (lllIsometry hB (hu2.toLp _)) φ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ∫ x, starRingEnd ℂ (∫ k, landauWave B k x * u k) * φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [lllIsometry_memLp_toLp_ae_eq hB hu2] with x hx
        rw [RCLike.inner_apply', hx]
    _ = ∫ x, ∫ k, starRingEnd ℂ (landauWave B k x) * φ x * u k := by
        congr 1 with x
        rw [← integral_conj, ← integral_mul_const]
        congr 1 with k
        rw [map_mul, Complex.conj_ofReal]
        ring
    _ = ∫ k, ∫ x, starRingEnd ℂ (landauWave B k x) * φ x * u k := by
        -- Fubini's theorem; the integrand is dominated by a multiple of `‖φ x‖ * ‖u k‖`
        refine integral_integral_swap ?_
        have h1 : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ φ p.1 * (u p.2 : ℂ))
            ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := hφ.mul_prod hu1
        have h2 := h1.bdd_mul (f := fun p : (ℝ × ℝ) × ℝ ↦ starRingEnd ℂ (landauWave B p.2 p.1))
          (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun p ↦ by
            rw [RCLike.norm_conj]
            exact norm_landauWave_le hB.le _ _)
        refine h2.congr (ae_of_all _ fun p ↦ ?_)
        simp [Function.uncurry, mul_assoc]
    _ = ∫ k, u k • ∫ x, starRingEnd ℂ (landauWave B k x) * φ x := by
        congr 1 with k
        rw [integral_mul_const, Complex.real_smul, mul_comm]

/-- A version of `adjoint_lllIsometry_ae_eq` for the class in `L²(ℝ²)` of a function `φ`. -/
theorem adjoint_lllIsometry_memLp_toLp_ae_eq (hB : 0 < B) {φ : ℝ × ℝ → ℂ} (hφ : MemLp φ 2)
    (hφ' : Integrable φ) :
    ((lllIsometry hB).toContinuousLinearMap†) (hφ.toLp φ) =ᵐ[volume]
      fun k ↦ ∫ x, starRingEnd ℂ (landauWave B k x) * φ x := by
  filter_upwards [adjoint_lllIsometry_ae_eq hB (hφ.toLp φ) (hφ'.congr hφ.coeFn_toLp.symm)]
    with k hk
  rw [hk]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx]

/-! ### The integral kernel of the projection onto the lowest Landau level -/

/-- Equation (2.24) of the thesis: a closed formula for `∫ ψ_k (x) conj (ψ_k (y)) dk`, the integral
kernel of the projection onto the lowest Landau level. -/
theorem integral_landauWave_mul_conj (hB : 0 < B) (x y : ℝ × ℝ) :
    ∫ k, landauWave B k x * starRingEnd ℂ (landauWave B k y) =
      B / (2 * π) * rexp (-(B / 4) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) *
        cexp (-I * (B / 2) * (y.2 - x.2) * (x.1 + y.1)) := by
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
  have hb : (-(B : ℂ)⁻¹).re < 0 := by simpa using hB
  have hc : ((√(B / π) / (2 * π) : ℝ) : ℂ) =
      (((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← landauConst_sq hB.le, Complex.ofReal_pow]
  -- the integrand is the exponential of a quadratic polynomial in `k`
  have key (k : ℝ) : landauWave B k x * starRingEnd ℂ (landauWave B k y) =
      (√(B / π) / (2 * π) : ℝ) * cexp (-(B : ℂ)⁻¹ * k ^ 2 +
        ((x.1 + y.1) + I * (x.2 - y.2)) * k + -(B / 2) * (x.1 ^ 2 + y.1 ^ 2)) := by
    rw [hc, landauWave, landauWave, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.ofReal_exp, Complex.ofReal_exp]
    rw [show ∀ a e₁ e₂ e₃ e₄ : ℂ, a * e₁ * e₂ * (a * e₃ * e₄) = a ^ 2 * (e₁ * e₂ * (e₃ * e₄)) from
      fun _ _ _ _ _ ↦ by ring, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  simp_rw [key, integral_const_mul, integral_cexp_quadratic hb]
  have hsqrt : (π : ℂ) / -(-(B : ℂ)⁻¹) = ((π * B : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hconst : √(B / π) / (2 * π) * √(π * B) = B / (2 * π) := by
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
    have : B / π * (π * B) = B ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hB.le]
  rw [hsqrt, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← mul_assoc, ← Complex.ofReal_mul,
    hconst, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 1
  · push_cast
    ring
  · congr 1
    push_cast
    field_simp
    linear_combination (2 * (x.2 : ℂ) ^ 2 + 2 * (y.2 : ℂ) ^ 2 - 4 * (x.2 : ℂ) * y.2) * Complex.I_sq

/-- The integral `∫ conj (ψ_k (x)) ψ_k (y) dk`, which is the complex conjugate of the integral in
`integral_landauWave_mul_conj`. -/
theorem integral_conj_landauWave_mul (hB : 0 < B) (x y : ℝ × ℝ) :
    ∫ k, starRingEnd ℂ (landauWave B k x) * landauWave B k y =
      B / (2 * π) * rexp (-(B / 4) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) *
        cexp (I * (B / 2) * (y.2 - x.2) * (x.1 + y.1)) := by
  simp_rw [mul_comm (starRingEnd ℂ _)]
  rw [integral_landauWave_mul_conj hB y x]
  congr 2
  · ring_nf
  · ring_nf

end EnhancedAreaLaws
