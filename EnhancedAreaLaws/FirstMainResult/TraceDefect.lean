/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.GaussSineOperator
public import EnhancedAreaLaws.FirstMainResult.KernelBounds
public import EnhancedAreaLaws.FirstMainResult.MomentumCut

/-!
# The trace of `T_l - T_l²` (erratum, Lemma 1 for `p = 1`)

The erratum to the thesis replaces the false identity `T_l² = T_l` by the bound
`‖T_l - T_l²‖_p ^ p ≤ C l` (Lemma 1 of the erratum), which it derives from an estimate of Leschke,
Sobolev and Spitzer. For `p = 1`, which is the case needed in Section 4.2 and in Chapter 5, the
bound can be proved directly from the kernel (4.4) of `T_l`: since `T_l - T_l²` is positive,
`‖T_l - T_l²‖₁ = tr T_l - ‖T_l‖₂ ^ 2`, where `tr T_l = 2 l ^ 2 / π` and
`‖T_l‖₂ ^ 2 = ∫ s_l ^ 2 * ∫ f_l ^ 2` with `∫ s_l ^ 2 ≥ l / π - 2 / π` and
`∫ f_l ^ 2 ≥ 2 l - 2 √π`. This file contains this computation.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_one_momentumBoxOperator`: `tr T_l = 2 l ^ 2 / π`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_momentumBoxOperator`:
  `‖T_l‖₂ ^ 2 = ∫ s_l ^ 2 * ∫ f_l ^ 2`.
* `EnhancedAreaLaws.traceDefectBound`: `‖T_l - T_l²‖₁ ≤ C l` for all `l ≥ 1`, without any
  hypothesis.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct Real

namespace EnhancedAreaLaws

variable {l : ℝ}

/-- The trace norm of `T_l` is `2 l ^ 2 / π`. -/
theorem eSchattenNorm_one_momentumBoxOperator (hl : 0 ≤ l) :
    (momentumBoxOperator one_pos l).eSchattenNorm 1 = ENNReal.ofReal (2 * l ^ 2 / π) := by
  rw [← adjoint_boxCutoff_comp, ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self,
    eSchattenNorm_two_boxCutoff_sq, volume_box_of_nonneg hl,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The trace norm of `T_l²` is the square of the Hilbert-Schmidt norm of `T_l`. -/
theorem eSchattenNorm_one_momentumBoxOperator_comp_self (l : ℝ) :
    (momentumBoxOperator one_pos l ∘L momentumBoxOperator one_pos l).eSchattenNorm 1 =
      (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 := by
  have h := ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self
    (momentumBoxOperator one_pos l)
  rwa [(isSelfAdjoint_momentumBoxOperator one_pos l).adjoint_eq] at h

/-- `‖T_l - T_l²‖₁ + ‖T_l‖₂ ^ 2 = ‖T_l‖₁`. -/
theorem eSchattenNorm_one_momentumDefect_add (l : ℝ) :
    (momentumDefect l).eSchattenNorm 1 + (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 =
      (momentumBoxOperator one_pos l).eSchattenNorm 1 := by
  have h1 : (momentumBoxOperator one_pos l ∘L momentumBoxOperator one_pos l).IsPositive := by
    have h := ContinuousLinearMap.isPositive_adjoint_comp_self (momentumBoxOperator one_pos l)
    rwa [(isSelfAdjoint_momentumBoxOperator one_pos l).adjoint_eq] at h
  have h2 := (isPositive_momentumDefect l).eSchattenNorm_one_add h1
  rw [eSchattenNorm_one_momentumBoxOperator_comp_self] at h2
  rw [← h2, momentumDefect, sub_add_cancel]

/-- The Hilbert-Schmidt norm of `T_l` in terms of the functions `s_l` and `f_l`:
`‖T_l‖₂ ^ 2 = ∫ s_l ^ 2 * ∫ f_l ^ 2`. -/
theorem eSchattenNorm_two_sq_momentumBoxOperator (hl : 0 ≤ l) :
    (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 =
      (∫⁻ q, ENNReal.ofReal (gaussSineKernel l q ^ 2)) *
        ∫⁻ Q, ENNReal.ofReal (smoothedIndicator l Q ^ 2) := by
  have h := eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator one_pos hl
    (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)) MeasurableSet.univ
  rw [Lp.indicatorCLM_univ, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    Measure.restrict_univ] at h
  rw [h, ← lintegral_lintegral_sub_mul_add_div_two]
  · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [momentumKernel_one_eq_gaussSineKernel_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  · exact ((continuous_gaussSineKernel l).pow 2).measurable.ennreal_ofReal
  · exact ((continuous_smoothedIndicator l).pow 2).measurable.ennreal_ofReal

/-- The bound `k_l (q) ^ 2 * (1 - exp (-q ^ 2 / 2)) ≤ 2 / π ^ 2 * (1 + q ^ 2)⁻¹`. -/
private theorem sineKernel_sq_mul_one_sub_exp_le (l q : ℝ) :
    sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) ≤ 2 / π ^ 2 * (1 + q ^ 2)⁻¹ := by
  have hπ : 0 < π ^ 2 := by positivity
  have h1 : (sineKernel l q * q) ^ 2 ≤ 1 / π ^ 2 := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [sineKernel_of_ne l hq, div_mul_eq_mul_div, mul_div_mul_right _ _ hq, div_pow]
      exact div_le_div_of_nonneg_right ((sq_le_one_iff_abs_le_one _).2 (Real.abs_sin_le_one _))
        hπ.le
  have h2 : 1 - Real.exp (-q ^ 2 / 2) ≤ q ^ 2 / 2 := by
    have := Real.add_one_le_exp (-q ^ 2 / 2)
    linarith
  have h3 : 0 ≤ 1 - Real.exp (-q ^ 2 / 2) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q]))
  have h4 : 1 - Real.exp (-q ^ 2 / 2) ≤ 1 := by linarith [Real.exp_pos (-q ^ 2 / 2)]
  have h5 : 0 < 1 + q ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h5]
  -- two cases: `q ^ 2 ≤ 1` and `1 < q ^ 2`
  rcases le_or_gt (q ^ 2) 1 with hq | hq
  · have h6 : sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) ≤ 1 / π ^ 2 / 2 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
          Real.exp_zero, sub_self, mul_zero]
        positivity
      · have hq2 : 0 < q ^ 2 := by positivity
        have e : sineKernel l q ^ 2 = (sineKernel l q * q) ^ 2 / q ^ 2 := by
          rw [mul_pow, mul_div_assoc, div_self hq2.ne', mul_one]
        rw [e]
        calc (sineKernel l q * q) ^ 2 / q ^ 2 * (1 - Real.exp (-q ^ 2 / 2))
          _ ≤ 1 / π ^ 2 / q ^ 2 * (q ^ 2 / 2) := by gcongr
          _ = 1 / π ^ 2 / 2 := by field_simp
    calc sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) * (1 + q ^ 2)
      _ ≤ 1 / π ^ 2 / 2 * (1 + 1) := by gcongr
      _ = 1 / π ^ 2 := by ring
      _ ≤ 2 / π ^ 2 := div_le_div_of_nonneg_right one_le_two hπ.le
  · have hq2 : 0 < q ^ 2 := by positivity
    have e : sineKernel l q ^ 2 = (sineKernel l q * q) ^ 2 / q ^ 2 := by
      rw [mul_pow, mul_div_assoc, div_self hq2.ne', mul_one]
    rw [e]
    calc (sineKernel l q * q) ^ 2 / q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) * (1 + q ^ 2)
      _ ≤ 1 / π ^ 2 / q ^ 2 * 1 * (1 + q ^ 2) := by gcongr
      _ = 1 / π ^ 2 * ((1 + q ^ 2) / q ^ 2) := by ring
      _ ≤ 1 / π ^ 2 * 2 := by
        gcongr
        rw [div_le_iff₀ hq2]
        linarith
      _ = 2 / π ^ 2 := by ring

/-- The integral of `s_l ^ 2` differs from the integral `l / π` of the squared sine kernel by
at most `2 / π`. -/
theorem sub_le_integral_gaussSineKernel_sq (hl : 0 < l) :
    l / π - 2 / π ≤ ∫ q, gaussSineKernel l q ^ 2 := by
  have hc : Continuous fun q : ℝ ↦ sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) := by
    have := continuous_sineKernel l
    fun_prop
  have hnn : ∀ q : ℝ, 0 ≤ sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) := fun q ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q])))
  have hmaj : Integrable fun q : ℝ ↦ 2 / π ^ 2 * (1 + q ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  have hi2 : Integrable fun q : ℝ ↦ sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) :=
    hmaj.mono' hc.aestronglyMeasurable (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (hnn q)]
      exact sineKernel_sq_mul_one_sub_exp_le l q)
  have e : (fun q ↦ gaussSineKernel l q ^ 2) = fun q ↦ sineKernel l q ^ 2 -
      sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) := by
    funext q
    rw [gaussSineKernel_sq]
    ring
  have h1 : ∫ q : ℝ, sineKernel l q ^ 2 * (1 - Real.exp (-q ^ 2 / 2)) ≤ 2 / π := by
    refine (integral_mono hi2 hmaj fun q ↦ sineKernel_sq_mul_one_sub_exp_le l q).trans_eq ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    field_simp
  rw [e, integral_sub (integrable_sineKernel_sq l) hi2, integral_sineKernel_sq hl]
  linarith

private theorem integral_exp_neg_sub_sq (c : ℝ) : ∫ x : ℝ, Real.exp (-(x - c) ^ 2) = √π := by
  rw [← integral_exp_neg_sq]
  exact integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-x ^ 2)) c

/-- The integral of `f_l ^ 2` differs from the integral `2 l` of `f_l` by at most `2 √π`. -/
theorem sub_le_integral_smoothedIndicator_sq (hl : 0 ≤ l) :
    2 * l - 2 * √π ≤ ∫ x, smoothedIndicator l x ^ 2 := by
  have hi1 := integrable_smoothedIndicator l
  have hi2 := integrable_smoothedIndicator_sq l
  have hg : Integrable fun x : ℝ ↦ Real.exp (-(x - l) ^ 2) + Real.exp (-(x + l) ^ 2) := by
    have h1 := integrable_exp_neg_sq.comp_sub_right l
    have h2 := integrable_exp_neg_sq.comp_add_right l
    exact h1.add h2
  have hpt : ∀ x : ℝ, smoothedIndicator l x - smoothedIndicator l x ^ 2 ≤
      Real.exp (-(x - l) ^ 2) + Real.exp (-(x + l) ^ 2) := fun x ↦ by
    have h0 := smoothedIndicator_nonneg hl x
    have h1 := smoothedIndicator_le_one l x
    refine le_trans ?_ (abs_smoothedIndicator_sub_indicator_le_add hl x)
    by_cases hx : x ∈ Icc (-l) l
    · rw [indicator_of_mem hx, Pi.one_apply, abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith
    · rw [indicator_of_notMem hx, sub_zero, abs_of_nonneg h0]
      nlinarith
  have h3 : ∫ x : ℝ, (smoothedIndicator l x - smoothedIndicator l x ^ 2) ≤ 2 * √π := by
    refine (integral_mono (hi1.sub hi2) hg hpt).trans_eq ?_
    have e1 := integral_exp_neg_sub_sq l
    have e2 := integral_exp_neg_sub_sq (-l)
    simp only [sub_neg_eq_add] at e2
    rw [integral_add (integrable_exp_neg_sq.comp_sub_right l)
      (integrable_exp_neg_sq.comp_add_right l), e1, e2]
    ring
  rw [integral_sub hi1 hi2, integral_smoothedIndicator] at h3
  linarith

/-- A lower bound for the Hilbert-Schmidt norm of `T_l`. -/
theorem ofReal_le_eSchattenNorm_two_sq_momentumBoxOperator (hl : 2 ≤ l) :
    ENNReal.ofReal (2 * l ^ 2 / π - (2 / √π + 4 / π) * l) ≤
      (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hπ : 0 < π := Real.pi_pos
  have hsπ : √π ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hsπ0 : 0 < √π := Real.sqrt_pos.2 hπ
  have h1 := sub_le_integral_gaussSineKernel_sq hl0
  have h2 := sub_le_integral_smoothedIndicator_sq hl0.le
  have h1' : 0 ≤ l / π - 2 / π := by
    rw [← sub_div]
    exact div_nonneg (by linarith) hπ.le
  have h2' : 0 ≤ 2 * l - 2 * √π := by linarith
  rw [eSchattenNorm_two_sq_momentumBoxOperator hl0.le,
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq
        (continuous_gaussSineKernel l).aestronglyMeasurable).1 (memLp_gaussSineKernel l))
      (.of_forall fun q ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_smoothedIndicator_sq l)
      (.of_forall fun q ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (h1'.trans h1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (l / π - 2 / π) * (2 * l - 2 * √π) =
      2 * l ^ 2 / π - (2 / √π + 4 / π) * l + 4 * √π / π := by
    have hs : √π * √π = π := Real.mul_self_sqrt hπ.le
    field_simp
    nlinarith
  have h3 : (l / π - 2 / π) * (2 * l - 2 * √π) ≤
      (∫ q, gaussSineKernel l q ^ 2) * ∫ x, smoothedIndicator l x ^ 2 :=
    mul_le_mul h1 h2 h2' (h1'.trans h1)
  have h4 : 0 ≤ 4 * √π / π := by positivity
  linarith

/-- **Lemma 1 of the erratum for `p = 1`**, without any hypothesis: `‖T_l - T_l²‖₁ ≤ C l` for all
`l ≥ 1`. The proof computes `tr (T_l - T_l²) = tr T_l - ‖T_l‖₂ ^ 2` from the kernel (4.4):
`tr T_l = 2 l ^ 2 / π` and `‖T_l‖₂ ^ 2 = ∫ s_l ^ 2 * ∫ f_l ^ 2 ≥ (l / π - 2 / π) (2 l - 2 √π)`. -/
theorem traceDefectBound : TraceDefectBound := by
  have hC : (0 : ℝ) ≤ 2 / √π + 4 / π + 4 / π := by positivity
  refine ⟨Real.toNNReal (2 / √π + 4 / π + 4 / π), fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hsum := eSchattenNorm_one_momentumDefect_add l
  rw [eSchattenNorm_one_momentumBoxOperator hl0] at hsum
  have e : (Real.toNNReal (2 / √π + 4 / π + 4 / π) : ℝ≥0∞) * ENNReal.ofReal l =
      ENNReal.ofReal ((2 / √π + 4 / π + 4 / π) * l) := by
    rw [ENNReal.ofReal_mul hC]
    rfl
  rw [e]
  rcases lt_or_ge l 2 with hl2 | hl2
  · -- for `l < 2` the trace norm of `T_l` itself is small enough
    refine (le_self_add.trans_eq hsum).trans (ENNReal.ofReal_le_ofReal ?_)
    have hπ : 0 < π := Real.pi_pos
    have h1 : 2 * l ^ 2 / π ≤ 4 / π * l := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hπ]
      nlinarith
    have h2 : 0 ≤ (2 / √π + 4 / π) * l := by positivity
    linarith
  · have hI := ofReal_le_eSchattenNorm_two_sq_momentumBoxOperator hl2
    have hfin : (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans_eq hsum)
    have h3 : (momentumDefect l).eSchattenNorm 1 +
        (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 ≤
        ENNReal.ofReal ((2 / √π + 4 / π) * l) +
          (momentumBoxOperator one_pos l).eSchattenNorm 2 ^ 2 := by
      rw [hsum]
      calc ENNReal.ofReal (2 * l ^ 2 / π)
        _ = ENNReal.ofReal ((2 / √π + 4 / π) * l +
            (2 * l ^ 2 / π - (2 / √π + 4 / π) * l)) := by
          congr 1
          ring
        _ ≤ ENNReal.ofReal ((2 / √π + 4 / π) * l) +
            ENNReal.ofReal (2 * l ^ 2 / π - (2 / √π + 4 / π) * l) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add le_rfl hI
    have h4 := (ENNReal.add_le_add_iff_right hfin).1 h3
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ 4 / π * l := by positivity
    linarith

end EnhancedAreaLaws
