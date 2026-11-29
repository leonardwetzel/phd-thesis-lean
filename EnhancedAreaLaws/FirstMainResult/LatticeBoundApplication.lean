/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums
public import EnhancedAreaLaws.FirstMainResult.LeftConvolution
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.Literature.BirmanSolomyak

/-!
# Replacing `T_l'` by `T_l''` (thesis, Section 4.3, Step (ii) of the proof of Theorem 4.3.1)

Let `T_l'` and `T_l''` be the operators on `L²(ℝ)` with the kernels `f_l (x) * s_l (x - y)` and
`f_l (x) * k_l (x - y)` of equations (4.94) and (4.95) of the thesis
(`EnhancedAreaLaws.leftGaussOperator` and `EnhancedAreaLaws.leftSineOperator`). Here
`f_l = smoothedIndicator l`, `s_l = gaussSineKernel l` and `k_l = sineKernel l`. This file proves
Step (ii) of the proof of Theorem 4.3.1: given the estimate (2.63) of Birman and Solomyak, we have
`‖T_l' - T_l''‖_q ^ q ≤ C l` for `0 < q < 2` and `l ≥ 1`, see (4.145).

The proof follows (4.138)-(4.145). In terms of the unitary Fourier transform `ℱ` of the thesis,
`T_l' - T_l'' = f ℱ g ℱ*` with `f = f_l` and `g = f_l - 1_{[-l,l]}`, equation (4.141). The
Schatten (quasi-)norms of `f ℱ g ℱ*` are those of `(2π) ^ (-1/2) E_{f,g}`, where `E_{f,g}` is the
integral operator with the kernel `f x * exp (-i x k) * g k` of (2.62). The estimate (2.63) bounds
the Schatten quasi-norms of `E_{f,g}` by the lattice quasi-norms of `f` and `g`, and these are
estimated in (4.143) and (4.144) with Lemma A.1.1.

## Main statements

* `EnhancedAreaLaws.exists_forall_latticeNorm_smoothedIndicator_rpow_le`: estimate (4.143),
  `‖f_l‖_{2,q} ^ q ≤ C l` for `l ≥ 1`.
* `EnhancedAreaLaws.exists_forall_latticeNorm_smoothedIndicator_sub_indicator_rpow_le`:
  estimate (4.144), `‖f_l - 1_{[-l,l]}‖_{2,q} ^ q ≤ C`.
* `EnhancedAreaLaws.fourier_indicator_Icc_two_pi_mul`: the sine kernel `k_l` is the Fourier
  transform of `ξ ↦ 1_{[-l,l]} (2 π ξ)`, equation (4.140).
* `EnhancedAreaLaws.fourier_smoothedIndicator_sub_indicator_two_pi_mul`: the function `s_l - k_l`
  is the Fourier transform of `ξ ↦ (f_l - 1_{[-l,l]}) (2 π ξ)`.
* `EnhancedAreaLaws.leftConvolutionOperator_comp_adjoint_of_fourier_eq`: if `X` is the operator
  with kernel `f x * w (x - y)`, where `w (q) = (2π)⁻¹ ∫ g (k) exp (-i k q) dk`, then
  `X X† = (2π)⁻¹ • E_{f,g} E_{f,g}†`.
* `EnhancedAreaLaws.eSchattenNorm_leftConvolutionOperator_of_fourier_eq`: consequently
  `‖X‖_p = (2π) ^ (-1/2) ‖E_{f,g}‖_p` for all Schatten (quasi-)norms. This is the identity behind
  Lemma 2.2.4.
* `EnhancedAreaLaws.eSchattenNorm_leftGaussOperator_sub_leftSineOperator`: equation (4.141) on
  the level of Schatten norms, `‖T_l' - T_l''‖_p = (2π) ^ (-1/2) ‖E_{f,g}‖_p` with `f = f_l` and
  `g = f_l - 1_{[-l,l]}`.
* `BirmanSolomyakLatticeBound.exists_forall_eSchattenNorm_leftGaussOperator_sub_le` (in the
  namespace `EnhancedAreaLaws`): Step (ii), `‖T_l' - T_l''‖_q ^ q ≤ C l`.

## Implementation notes

* The proof of Lemma 2.2.4 in the thesis uses the identity `f ℱ g ℱ* = E_{f,g} ℱ*`. For the
  unitary Fourier transform `ℱ` the correct identity is `f ℱ g ℱ* = (2π) ^ (-1/2) E_{f,g} ℱ*`.
  The additional factor only changes the constants.
* The Fourier transform is not used as a unitary operator on `L²(ℝ)`. For `X = f ℱ g ℱ*` and
  `E = E_{f,g}` we show `X X† = (2π)⁻¹ • E E†` instead. Both sides are integral operators, and
  their kernels `f x * conj (f x') * ∫ y, w (x - y) * conj (w (x' - y))` and
  `f x * conj (f x') * ∫ k, ‖g k‖ ^ 2 * exp (-i (x - x') k)` agree up to the factor `(2π)⁻¹` by
  Parseval's identity on `L¹ ∩ L²`. Since the singular values of `X X†` are the squares of the
  singular values of `X`, this gives `‖X‖_p = (2π) ^ (-1/2) ‖E‖_p` for every exponent `p`.
* With mathlib's convention `𝓕 F q = ∫ ξ, exp (-2π i ξ q) * F ξ`, the function
  `q ↦ (2π)⁻¹ ∫ g (k) exp (-i k q) dk` is the Fourier transform of `ξ ↦ g (2 π ξ)`.
* Estimate (4.143) holds for every `q > 0`. Estimate (4.144) is stated for `0 < q ≤ 2`: its
  proof passes from the intervals `[n - 1/2, n + 1/2]` of the lattice quasi-norm to the intervals
  `[n, n + 1]` of estimate (A.5) and uses that `t ↦ t ^ (q / 2)` is subadditive.
-/

public section

open MeasureTheory Set Real FourierTransform
open Complex (I)
open scoped ENNReal Complex InnerProductSpace InnerProduct ComplexConjugate

namespace EnhancedAreaLaws

/-! ### Lattice quasi-norms of `f_l` and of `f_l - 1_{[-l,l]}` -/

/-- The `q`-th power of the lattice quasi-norm `‖h‖_{2,q}` of equation (2.60). -/
private theorem latticeNorm_rpow {q : ℝ} (hq : 0 < q) (h : ℝ → ℂ) :
    latticeNorm q h ^ q =
      ∑' n : ℤ, (∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2), ‖h x‖ₑ ^ 2) ^ (q / 2) := by
  rw [latticeNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- **Estimate (4.143)**: `‖f_l‖_{2,q} ^ q ≤ C l` for `l ≥ 1`. The constant depends only
on `q`. -/
theorem exists_forall_latticeNorm_smoothedIndicator_rpow_le {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      latticeNorm q (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ^ q ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_smoothedIndicator_rpow_le_mul (half_pos hq) (1 / 2)
  refine ⟨C, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  -- the supremum of `f_l` over `[n - 1/2, n + 1/2]` is attained at a point `w n`
  have hmax : ∀ n : ℤ, ∃ y ∈ Icc (n - 1 / 2 : ℝ) (n + 1 / 2),
      IsMaxOn (smoothedIndicator l) (Icc (n - 1 / 2 : ℝ) (n + 1 / 2)) y := fun n ↦
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith))
      (continuous_smoothedIndicator l).continuousOn
  choose w hw hwmax using hmax
  obtain ⟨hsum, hle⟩ := hC l w hl fun n ↦
    abs_le.2 ⟨by linarith [(hw n).1], by linarith [(hw n).2]⟩
  -- `|f_l| ^ 2 ≤ f_l ≤ f_l (w n)` on `[n - 1/2, n + 1/2]`
  have key : ∀ n : ℤ,
      (∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2),
        ‖((smoothedIndicator l x : ℝ) : ℂ)‖ₑ ^ 2) ^ (q / 2) ≤
        ENNReal.ofReal (smoothedIndicator l (w n) ^ (q / 2)) := by
    intro n
    rw [← ENNReal.ofReal_rpow_of_nonneg (smoothedIndicator_nonneg hl₀ _) (half_pos hq).le]
    refine ENNReal.rpow_le_rpow ?_ (half_pos hq).le
    calc ∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2), ‖((smoothedIndicator l x : ℝ) : ℂ)‖ₑ ^ 2
      _ ≤ ∫⁻ _ in Icc (n - 1 / 2 : ℝ) (n + 1 / 2),
          ENNReal.ofReal (smoothedIndicator l (w n)) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        have h₀ := smoothedIndicator_nonneg hl₀ x
        have h₁ := smoothedIndicator_le_one l x
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h₀,
          ← ENNReal.ofReal_pow h₀]
        exact ENNReal.ofReal_le_ofReal ((by nlinarith : smoothedIndicator l x ^ 2 ≤
          smoothedIndicator l x).trans (hwmax n hx))
      _ = ENNReal.ofReal (smoothedIndicator l (w n)) := by
        rw [setLIntegral_const, Real.volume_Icc]
        norm_num
  calc latticeNorm q (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ^ q
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (smoothedIndicator l (w n) ^ (q / 2)) := by
      rw [latticeNorm_rpow hq]
      exact tsum_le_tsum key
    _ = ENNReal.ofReal (∑' n : ℤ, smoothedIndicator l (w n) ^ (q / 2)) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ rpow_nonneg (smoothedIndicator_nonneg hl₀ _) _) hsum).symm
    _ ≤ ENNReal.ofReal (C * l) := ENNReal.ofReal_le_ofReal hle

/-- The integral of `|f_l - 1_{[-l,l]}|` over `[n, n + 1]` as a lower Lebesgue integral. -/
private theorem lintegral_Icc_ofReal_abs_smoothedIndicator_sub_indicator (l : ℝ) (n : ℤ) :
    ∫⁻ x in Icc (n : ℝ) (n + 1),
        ENNReal.ofReal |smoothedIndicator l x - (Icc (-l) l).indicator 1 x| =
      ENNReal.ofReal (∫ x in (n : ℝ)..(n + 1),
        |smoothedIndicator l x - (Icc (-l) l).indicator 1 x|) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_abs_smoothedIndicator_sub_indicator l).integrableOn
      (.of_forall fun x ↦ abs_nonneg _)]

/-- **Estimate (4.144)**: `‖f_l - 1_{[-l,l]}‖_{2,q} ^ q ≤ C`. The constant depends only on `q`. -/
theorem exists_forall_latticeNorm_smoothedIndicator_sub_indicator_rpow_le {q : ℝ} (hq : 0 < q)
    (hq2 : q ≤ 2) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l →
      latticeNorm q (fun x ↦ ((smoothedIndicator l x - (Icc (-l) l).indicator 1 x : ℝ) : ℂ)) ^ q ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_tsum_integral_abs_smoothedIndicator_sub_indicator_rpow_le (half_pos hq)
  refine ⟨2 * C, fun l hl ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC l hl
  set d : ℝ → ℝ := fun x ↦ smoothedIndicator l x - (Icc (-l) l).indicator 1 x
  set a : ℤ → ℝ := fun n ↦ ∫ x in (n : ℝ)..(n + 1), |d x|
  have ha₀ : ∀ n, 0 ≤ a n := fun n ↦
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ abs_nonneg _
  -- `|d| ^ 2 ≤ |d|`, and the integral of `|d|` over `[n - 1/2, n + 1/2]` is at most the sum of
  -- the integrals over `[n - 1, n]` and `[n, n + 1]`
  have key : ∀ n : ℤ,
      (∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2), ‖((d x : ℝ) : ℂ)‖ₑ ^ 2) ^ (q / 2) ≤
        ENNReal.ofReal (a (n - 1) ^ (q / 2)) + ENNReal.ofReal (a n ^ (q / 2)) := by
    intro n
    have hsub : Icc (n - 1 / 2 : ℝ) (n + 1 / 2) ⊆
        Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) (n + 1) := by
      intro x hx
      rw [Int.cast_sub, Int.cast_one]
      rcases le_total x n with h | h
      · exact .inl ⟨by linarith [hx.1], by linarith⟩
      · exact .inr ⟨h, by linarith [hx.2]⟩
    rw [← ENNReal.ofReal_rpow_of_nonneg (ha₀ _) (half_pos hq).le,
      ← ENNReal.ofReal_rpow_of_nonneg (ha₀ _) (half_pos hq).le]
    refine le_trans (ENNReal.rpow_le_rpow ?_ (half_pos hq).le)
      (ENNReal.rpow_add_le_add_rpow _ _ (half_pos hq).le (by linarith))
    calc ∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2), ‖((d x : ℝ) : ℂ)‖ₑ ^ 2
      _ ≤ ∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2), ENNReal.ofReal |d x| := by
        refine lintegral_mono fun x ↦ ?_
        have h₁ : |d x| ≤ 1 := (abs_smoothedIndicator_sub_indicator_le hl x).trans
          (exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg (d x)])
      _ ≤ ∫⁻ x in Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) (n + 1),
          ENNReal.ofReal |d x| := lintegral_mono_set hsub
      _ ≤ (∫⁻ x in Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1), ENNReal.ofReal |d x|) +
          ∫⁻ x in Icc (n : ℝ) (n + 1), ENNReal.ofReal |d x| := lintegral_union_le _ _ _
      _ = ENNReal.ofReal (a (n - 1)) + ENNReal.ofReal (a n) := by
        rw [lintegral_Icc_ofReal_abs_smoothedIndicator_sub_indicator,
          lintegral_Icc_ofReal_abs_smoothedIndicator_sub_indicator]
  have hsum' : ∑' n : ℤ, ENNReal.ofReal (a n ^ (q / 2)) =
      ENNReal.ofReal (∑' n : ℤ, a n ^ (q / 2)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ rpow_nonneg (ha₀ n) _) hsum).symm
  have hshift : ∑' n : ℤ, ENNReal.ofReal (a (n - 1) ^ (q / 2)) =
      ∑' n : ℤ, ENNReal.ofReal (a n ^ (q / 2)) :=
    (Equiv.subRight (1 : ℤ)).tsum_eq fun n ↦ ENNReal.ofReal (a n ^ (q / 2))
  calc latticeNorm q (fun x ↦ ((d x : ℝ) : ℂ)) ^ q
    _ ≤ ∑' n : ℤ, (ENNReal.ofReal (a (n - 1) ^ (q / 2)) + ENNReal.ofReal (a n ^ (q / 2))) := by
      rw [latticeNorm_rpow hq]
      exact tsum_le_tsum key
    _ = ENNReal.ofReal (∑' n : ℤ, a n ^ (q / 2)) + ENNReal.ofReal (∑' n : ℤ, a n ^ (q / 2)) := by
      rw [tsum_add, hshift, hsum']
    _ ≤ ENNReal.ofReal (2 * C) := by
      rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      gcongr

/-! ### The Fourier representation of the kernels of `T_l'` and `T_l''` -/

/-- The function `f_l - 1_{[-l,l]}` is square integrable. -/
theorem memLp_smoothedIndicator_sub_indicator (l : ℝ) :
    MemLp (fun x ↦ smoothedIndicator l x - (Icc (-l) l).indicator 1 x) 2 volume :=
  (memLp_smoothedIndicator l).sub (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet
    (1 : ℝ) (.inr measure_Icc_lt_top.ne))

/-- The function `f_l - 1_{[-l,l]}` is integrable. -/
theorem integrable_smoothedIndicator_sub_indicator (l : ℝ) :
    Integrable fun x ↦ smoothedIndicator l x - (Icc (-l) l).indicator 1 x :=
  (integrable_smoothedIndicator l).sub
    (continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc)

/-- The sine kernel `k_l` is the Fourier transform of the function `ξ ↦ 1_{[-l,l]} (2 π ξ)`. In
terms of the unitary Fourier transform `ℱ` of the thesis, this is the identity
`k_l = (2π) ^ (-1/2) ℱ 1_{[-l,l]}` of equation (4.140). -/
theorem fourier_indicator_Icc_two_pi_mul {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (((Icc (-l) l).indicator 1 (2 * π * ξ) : ℝ) : ℂ)) q =
      ((sineKernel l q : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc ∫ ξ : ℝ, cexp (↑(-2 * π * ξ * q) * I) • (((Icc (-l) l).indicator 1 (2 * π * ξ) : ℝ) : ℂ)
    _ = ∫ ξ : ℝ, (fun u : ℝ ↦ (Icc (-l) l).indicator
          (fun u : ℝ ↦ cexp (I * ((-q : ℝ) * u))) u) (2 * π * ξ) := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      by_cases h : 2 * π * ξ ∈ Icc (-l) l
      · simp only [indicator_of_mem h, Pi.one_apply, Complex.ofReal_one, smul_eq_mul, mul_one]
        congr 1
        push_cast
        ring
      · simp only [indicator_of_notMem h, Complex.ofReal_zero, smul_zero]
    -- the substitution `u = 2 π ξ`
    _ = (2 * π)⁻¹ • ∫ u : ℝ, (Icc (-l) l).indicator (fun u : ℝ ↦ cexp (I * ((-q : ℝ) * u))) u := by
      rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ (Icc (-l) l).indicator
        (fun u : ℝ ↦ cexp (I * ((-q : ℝ) * u))) u) (2 * π), abs_of_pos (by positivity)]
    _ = ((sineKernel l q : ℝ) : ℂ) := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), integral_exp_I_mul_mul_eq_sinc,
        sineKernel, mul_neg, Real.sinc_neg, Complex.real_smul]
      push_cast
      field_simp

/-- The function `s_l - k_l` is the Fourier transform of the function
`ξ ↦ (f_l - 1_{[-l,l]}) (2 π ξ)`. In terms of the unitary Fourier transform `ℱ` of the thesis, this
is the identity `s_l - k_l = (2π) ^ (-1/2) ℱ (f_l - 1_{[-l,l]})`, the difference of the equations
(4.138) and (4.140). -/
theorem fourier_smoothedIndicator_sub_indicator_two_pi_mul {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    𝓕 (fun ξ : ℝ ↦ ((smoothedIndicator l (2 * π * ξ) -
        (Icc (-l) l).indicator 1 (2 * π * ξ) : ℝ) : ℂ)) q =
      ((gaussSineKernel l q : ℝ) : ℂ) - ((sineKernel l q : ℝ) : ℂ) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  -- the integrands of the Fourier integrals are integrable
  have hc : Continuous fun ξ : ℝ ↦ cexp (↑(-2 * π * ξ * q) * I) := by fun_prop
  have hint : ∀ {F : ℝ → ℂ}, Integrable F →
      Integrable fun ξ : ℝ ↦ cexp (↑(-2 * π * ξ * q) * I) • F ξ := fun hF ↦
    hF.mono (hc.aestronglyMeasurable.smul hF.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h₁ : Integrable fun ξ : ℝ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ) :=
    ((integrable_smoothedIndicator l).comp_mul_left' h2π).ofReal
  have h₂ : Integrable fun ξ : ℝ ↦ (((Icc (-l) l).indicator 1 (2 * π * ξ) : ℝ) : ℂ) :=
    ((continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc).comp_mul_left'
      h2π).ofReal
  rw [← fourier_smoothedIndicator_two_pi_mul hl, ← fourier_indicator_Icc_two_pi_mul hl,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, ← integral_sub (hint h₁) (hint h₂)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [Complex.ofReal_sub, smul_sub]

/-! ### The Schatten norms of `f ℱ g ℱ*`

Let `f` and `g` be square-integrable functions, let `g` be integrable, and let `w` be the Fourier
transform of `ξ ↦ g (2 π ξ)`, that is `w (q) = (2π)⁻¹ ∫ g (k) exp (-i k q) dk`. The operator
`f ℱ g ℱ*` of Lemma 2.2.4 of the thesis is the integral operator `X` with kernel
`f x * w (x - y)`. We compare it with the integral operator `E = E_{f,g}` with kernel
`f x * exp (-i x k) * g k`. -/

/-- The difference of two operators `u ↦ F * (G ⋆ u)` with the same function `F`. -/
private theorem leftConvolutionOperator_sub {F G₁ G₂ : ℝ → ℂ} (hF : MemLp F 2 volume)
    (hG₁ : MemLp G₁ 2 volume) (hG₂ : MemLp G₂ 2 volume) :
    leftConvolutionOperator hF hG₁ - leftConvolutionOperator hF hG₂ =
      leftConvolutionOperator hF (hG₁.sub hG₂) := by
  rw [leftConvolutionOperator, leftConvolutionOperator, leftConvolutionOperator,
    ← integralOperator_sub, ← MemLp.toLp_sub]
  exact integralOperator_toLp_congr _ _ (.of_forall fun p ↦ by simp [mul_sub])

/-- Let `S` and `T` be the integral operators with square-integrable kernels `K₁` and `K₂`. If the
kernels `∫ y, K₁ (x, y) * conj (K₁ (x', y))` of `S S†` and `∫ y, K₂ (x, y) * conj (K₂ (x', y))` of
`T T†` agree up to a factor `c`, then `S S† = c • T T†`. -/
private theorem integralOperator_toLp_comp_adjoint_eq_smul {K₁ K₂ : ℝ × ℝ → ℂ}
    (hK₁ : MemLp K₁ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hK₂ : MemLp K₂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) (c : ℂ)
    (h : ∀ x x' : ℝ, ∫ y, K₁ (x, y) * conj (K₁ (x', y)) =
      c * ∫ y, K₂ (x, y) * conj (K₂ (x', y))) :
    integralOperator (hK₁.toLp K₁) ∘L (integralOperator (hK₁.toLp K₁))† =
      c • (integralOperator (hK₂.toLp K₂) ∘L (integralOperator (hK₂.toLp K₂))†) := by
  rw [adjoint_integralOperator, adjoint_integralOperator, integralOperator_comp_integralOperator,
    integralOperator_comp_integralOperator, ← integralOperator_smul, Lp.adjointKernel_toLp,
    Lp.adjointKernel_toLp]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compKernel_toLp (J := fun z ↦ conj (K₁ z.swap)) hK₁ hK₁.star.swap,
    Lp.coeFn_compKernel_toLp (J := fun z ↦ conj (K₂ z.swap)) hK₂ hK₂.star.swap,
    Lp.coeFn_smul c (Lp.compKernel (hK₂.toLp K₂) (hK₂.star.swap.toLp fun z ↦ conj (K₂ z.swap)))]
    with p h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, smul_eq_mul]
  exact h p.1 p.2

/-- If `S S† = c • T T†` with `c ≥ 0`, then every Schatten norm of `S` is `√c` times the
corresponding Schatten norm of `T`: the singular values of `S S†` are the squares of the singular
values of `S`. -/
private theorem eSchattenNorm_eq_of_comp_adjoint_eq_smul {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {S : F₁ →L[ℂ] E} {T : F₂ →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (h : S ∘L S† = (c : ℂ) • (T ∘L T†)) (p : ℝ≥0∞) :
    S.eSchattenNorm p = ENNReal.ofReal (c ^ (1 / 2 : ℝ)) * T.eSchattenNorm p := by
  have h2 : (2 : ℝ≥0∞) * (p / 2) = p := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hc' : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]
  -- `‖S S†‖_{p/2} = ‖S‖_p ^ 2` and `‖T T†‖_{p/2} = ‖T‖_p ^ 2`
  have key : S.eSchattenNorm p ^ 2 = ENNReal.ofReal c * T.eSchattenNorm p ^ 2 := by
    rw [← h2, ← S.eSchattenNorm_self_comp_adjoint, h, ContinuousLinearMap.eSchattenNorm_smul,
      T.eSchattenNorm_self_comp_adjoint, hc']
  have hsq (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← hsq (S.eSchattenNorm p), key, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq,
    ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]

/-- **Parseval's identity** for the kernels of `X X†` and `E E†`: if `g` is in `L¹ ∩ L²` and `w`
is the Fourier transform of `ξ ↦ g (2 π ξ)`, then `∫ y, w (x - y) * conj (w (x' - y))` is
`(2π)⁻¹` times `∫ k, exp (-i x k) * g k * conj (exp (-i x' k) * g k)`. -/
private theorem integral_mul_conj_of_fourier_eq {g w : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hg' : Integrable g) (hwg : ∀ q, 𝓕 (fun ξ : ℝ ↦ g (2 * π * ξ)) q = w q) (x x' : ℝ) :
    ∫ y, w (x - y) * conj (w (x' - y)) =
      (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, cexp (-(I * x * k)) * g k * conj (cexp (-(I * x' * k)) * g k) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  -- the function `G ξ = g (2 π ξ)` is in `L¹ ∩ L²`
  set G : ℝ → ℂ := fun ξ ↦ g (2 * π * ξ) with hG
  have hG₁ : Integrable G := hg'.comp_mul_left' h2π
  have hG₂ : MemLp G 2 volume :=
    (memLp_two_iff_integrable_sq_norm hG₁.aestronglyMeasurable).2
      (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).comp_mul_left' h2π)
  -- the functions `H a ξ = exp (-2π i ξ a) * G ξ` are in `L¹ ∩ L²`, and the Fourier transform of
  -- `H a` is `y ↦ w (y + a)`
  set H : ℝ → ℝ → ℂ := fun a ξ ↦ cexp (↑(-2 * π * ξ * a) * I) * G ξ with hH
  have hHnorm : ∀ a ξ, ‖H a ξ‖ = ‖G ξ‖ := fun a ξ ↦ by
    rw [hH, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hHm : ∀ a, AEStronglyMeasurable (H a) volume := fun a ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hG₁.aestronglyMeasurable
  have hH₁ : ∀ a, Integrable (H a) := fun a ↦
    hG₁.mono (hHm a) (.of_forall fun ξ ↦ (hHnorm a ξ).le)
  have hH₂ : ∀ a, MemLp (H a) 2 volume := fun a ↦
    hG₂.mono (hHm a) (.of_forall fun ξ ↦ (hHnorm a ξ).le)
  have hFH : ∀ a y, 𝓕 (H a) y = w (y + a) := fun a y ↦ by
    rw [← hwg, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [hH, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc ∫ y, w (x - y) * conj (w (x' - y))
    _ = ∫ y, (fun y ↦ ⟪𝓕 (H x') y, 𝓕 (H x) y⟫_ℂ) (-y) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [hFH, RCLike.inner_apply']
      rw [mul_comm, neg_add_eq_sub, neg_add_eq_sub]
    _ = ∫ y, ⟪𝓕 (H x') y, 𝓕 (H x) y⟫_ℂ :=
      integral_neg_eq_self (fun y ↦ ⟪𝓕 (H x') y, 𝓕 (H x) y⟫_ℂ) volume
    -- Parseval's identity
    _ = ∫ ξ, ⟪H x' ξ, H x ξ⟫_ℂ := (hH₂ x').integral_inner_fourier (hH₁ x') (hH₂ x) (hH₁ x)
    _ = ∫ ξ : ℝ, (fun k : ℝ ↦ cexp (-(I * x * k)) * g k *
          conj (cexp (-(I * x' * k)) * g k)) (2 * π * ξ) := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      have h (a : ℝ) : cexp (↑(-2 * π * ξ * a) * I) = cexp (-(I * a * ↑(2 * π * ξ))) := by
        congr 1
        push_cast
        ring
      simp only [hH, hG, RCLike.inner_apply', h]
      rw [mul_comm]
    -- the substitution `k = 2 π ξ`
    _ = (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, cexp (-(I * x * k)) * g k * conj (cexp (-(I * x' * k)) * g k) := by
      rw [Measure.integral_comp_mul_left (fun k : ℝ ↦ cexp (-(I * x * k)) * g k *
        conj (cexp (-(I * x' * k)) * g k)) (2 * π), abs_of_pos (by positivity),
        Complex.real_smul]

/-- Let `f` and `g` be square integrable, let `g` be integrable, and let `w` be the Fourier
transform of `ξ ↦ g (2 π ξ)`, that is `w (q) = (2π)⁻¹ ∫ g (k) exp (-i k q) dk`. Let `X` be the
integral operator with kernel `f x * w (x - y)` (the operator `f ℱ g ℱ*` of Lemma 2.2.4 of the
thesis), and let `E = E_{f,g}` be the integral operator with the kernel `f x * exp (-i x k) * g k`
of (2.62). Then `X X† = (2π)⁻¹ • E E†`. -/
theorem leftConvolutionOperator_comp_adjoint_of_fourier_eq {f g w : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hg' : Integrable g)
    (hw : MemLp w 2 volume) (hwg : ∀ q, 𝓕 (fun ξ : ℝ ↦ g (2 * π * ξ)) q = w q) :
    leftConvolutionOperator hf hw ∘L (leftConvolutionOperator hf hw)† =
      (((2 * π)⁻¹ : ℝ) : ℂ) •
        (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)) ∘L
          (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)))†) := by
  refine integralOperator_toLp_comp_adjoint_eq_smul _ _ _ fun x x' ↦ ?_
  have h₁ (y : ℝ) : f x * w (x - y) * conj (f x' * w (x' - y)) =
      f x * conj (f x') * (w (x - y) * conj (w (x' - y))) := by
    rw [map_mul]
    ring
  have h₂ (k : ℝ) : oscillatoryKernel f g (x, k) * conj (oscillatoryKernel f g (x', k)) =
      f x * conj (f x') * (cexp (-(I * x * k)) * g k * conj (cexp (-(I * x' * k)) * g k)) := by
    simp only [oscillatoryKernel, map_mul]
    ring
  simp_rw [h₁, h₂, MeasureTheory.integral_const_mul]
  rw [integral_mul_conj_of_fourier_eq hg hg' hwg]
  ring

/-- The identity behind **Lemma 2.2.4**: let `f` and `g` be square integrable, let `g` be
integrable, and let `w` be the Fourier transform of `ξ ↦ g (2 π ξ)`. Then every Schatten
(quasi-)norm of the integral operator with kernel `f x * w (x - y)` (the operator `f ℱ g ℱ*` of
the thesis) is `(2π) ^ (-1/2)` times the corresponding Schatten (quasi-)norm of `E_{f,g}`, the
integral operator with the kernel `f x * exp (-i x k) * g k` of (2.62). -/
theorem eSchattenNorm_leftConvolutionOperator_of_fourier_eq {f g w : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hg' : Integrable g)
    (hw : MemLp w 2 volume) (hwg : ∀ q, 𝓕 (fun ξ : ℝ ↦ g (2 * π * ξ)) q = w q) (p : ℝ≥0∞) :
    (leftConvolutionOperator hf hw).eSchattenNorm p =
      ENNReal.ofReal ((2 * π) ^ (-(1 / 2 : ℝ))) *
        (integralOperator ((memLp_oscillatoryKernel hf hg).toLp
          (oscillatoryKernel f g))).eSchattenNorm p := by
  rw [eSchattenNorm_eq_of_comp_adjoint_eq_smul (by positivity)
    (leftConvolutionOperator_comp_adjoint_of_fourier_eq hf hg hg' hw hwg) p,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-! ### Step (ii) of the proof of Theorem 4.3.1 -/

/-- **Equation (4.141)** on the level of Schatten norms: all Schatten (quasi-)norms of
`T_l' - T_l''` are `(2π) ^ (-1/2)` times the Schatten (quasi-)norms of the operator `E_{f,g}` of
(2.62) with `f = f_l` and `g = f_l - 1_{[-l,l]}`. -/
theorem eSchattenNorm_leftGaussOperator_sub_leftSineOperator {l : ℝ} (hl : 0 ≤ l) (p : ℝ≥0∞) :
    (leftGaussOperator l - leftSineOperator l).eSchattenNorm p =
      ENNReal.ofReal ((2 * π) ^ (-(1 / 2 : ℝ))) *
        (integralOperator ((memLp_oscillatoryKernel (memLp_smoothedIndicator l).ofReal
          (memLp_smoothedIndicator_sub_indicator l).ofReal).toLp
            (oscillatoryKernel (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ))
              fun k ↦ ((smoothedIndicator l k - (Icc (-l) l).indicator 1 k : ℝ) :
                ℂ)))).eSchattenNorm p := by
  rw [leftGaussOperator, leftSineOperator, leftConvolutionOperator_sub]
  exact eSchattenNorm_leftConvolutionOperator_of_fourier_eq (memLp_smoothedIndicator l).ofReal
    (memLp_smoothedIndicator_sub_indicator l).ofReal
    (integrable_smoothedIndicator_sub_indicator l).ofReal _
    (fourier_smoothedIndicator_sub_indicator_two_pi_mul hl) p

/-- **Step (ii)** of the proof of Theorem 4.3.1, estimate (4.145): given the estimate (2.63) of
Birman and Solomyak, `‖T_l' - T_l''‖_q ^ q ≤ C l` for `l ≥ 1`. The constant depends only
on `q`. -/
theorem BirmanSolomyakLatticeBound.exists_forall_eSchattenNorm_leftGaussOperator_sub_le
    (h : BirmanSolomyakLatticeBound) {q : ℝ} (hq : 0 < q) (hq2 : q < 2) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      (leftGaussOperator l - leftSineOperator l).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C₀, hC₀⟩ := h q hq hq2
  obtain ⟨C₁, hC₁⟩ := exists_forall_latticeNorm_smoothedIndicator_rpow_le hq
  obtain ⟨C₂, hC₂⟩ := exists_forall_latticeNorm_smoothedIndicator_sub_indicator_rpow_le hq hq2.le
  set c : ℝ := (2 * π) ^ (-(1 / 2 : ℝ))
  have hc₀ : 0 ≤ c := by positivity
  refine ⟨c ^ q * (C₀ : ℝ) ^ q * |C₁| * |C₂|, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  rw [eSchattenNorm_leftGaussOperator_sub_leftSineOperator hl₀]
  set f : ℝ → ℂ := fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)
  set g : ℝ → ℂ := fun x ↦ ((smoothedIndicator l x - (Icc (-l) l).indicator 1 x : ℝ) : ℂ)
  -- the estimate (2.63) for `f = f_l` and `g = f_l - 1_{[-l,l]}`, and the estimates (4.143) and
  -- (4.144) for the lattice quasi-norms of `f` and `g`
  have hE := hC₀ f g (memLp_smoothedIndicator l).ofReal
    (memLp_smoothedIndicator_sub_indicator l).ofReal
  have h₁ : latticeNorm q f ^ q ≤ ENNReal.ofReal (|C₁| * l) :=
    (hC₁ l hl).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
  have h₂ : latticeNorm q g ^ q ≤ ENNReal.ofReal |C₂| :=
    (hC₂ l hl₀).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  calc (ENNReal.ofReal c * _) ^ q
    _ ≤ (ENNReal.ofReal c * (C₀ * latticeNorm q f * latticeNorm q g)) ^ q := by gcongr
    _ = ENNReal.ofReal (c ^ q) * (ENNReal.ofReal ((C₀ : ℝ) ^ q) *
          (latticeNorm q f ^ q * latticeNorm q g ^ q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg hc₀ hq.le,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C₀.coe_nonneg hq.le,
        mul_assoc]
    _ ≤ ENNReal.ofReal (c ^ q) * (ENNReal.ofReal ((C₀ : ℝ) ^ q) *
          (ENNReal.ofReal (|C₁| * l) * ENNReal.ofReal |C₂|)) := by gcongr
    _ = ENNReal.ofReal (c ^ q * (C₀ : ℝ) ^ q * |C₁| * |C₂| * l) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end EnhancedAreaLaws
