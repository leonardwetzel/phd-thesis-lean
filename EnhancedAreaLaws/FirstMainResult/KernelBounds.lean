/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicator
public import EnhancedAreaLaws.FirstMainResult.BandIntervals

/-!
# Double integrals of the squared kernel of `T_l` and of the squared sine kernel

The proof of Theorem 4.2.1 of the thesis needs bounds for the Hilbert-Schmidt norms of blocks of
the operator `T_l` and of the sine-kernel operator `K_l`. The square of such a norm is a double
integral of the squared modulus of the integral kernel. This file contains the estimates for
these double integrals, as statements of real analysis: estimate (4.25) of Section 4.2.1, which
bounds the kernel `t_l` of `T_l` away from the diagonal, and the logarithmic bound for the sine
kernel `k_l` between an interval and its complement, which is behind Lemma 4.2.8.

## Main statements

* `EnhancedAreaLaws.lintegral_lintegral_sub_mul_add_div_two`: the change of variables
  `(x, y) ↦ (x - y, (x + y) / 2)` for a kernel of the form `G (x - y) * F ((x + y) / 2)`.
* `EnhancedAreaLaws.setLIntegral_setLIntegral_comp_sub`: the integral of `g (x - y)` over a
  product set `A ×ˢ B` is the integral of `g q` times the measure of `A ∩ (B + q)`.
* `EnhancedAreaLaws.exists_forall_lintegral_momentumKernel_sq_of_le_abs_sub_le`: estimate
  (4.25), the integral of `‖t_l (x, y)‖ ^ 2` over the region `β ≤ |x - y|` is at most `C * l`.
* `EnhancedAreaLaws.exists_forall_tsum_lintegral_diff_bandInterval_le`: the sum over `n : ℤ` of
  the integrals of `‖t_l (x, y)‖ ^ 2` over `(βΓ \ I_n) ×ˢ I_n` is at most `C * l`, where
  `I_n = bandInterval β n` are the connected components of `βΓ`.
* `EnhancedAreaLaws.lintegral_compl_Icc_sineKernel_sq_le`: for an interval `I` of length `β` and
  `1 ≤ l`, the integral of `k_l (x - y) ^ 2` over `Iᶜ ×ˢ I` is at most
  `2 * (2 + |log β| + log l)`.
* `EnhancedAreaLaws.exists_forall_lintegral_compl_Icc_sineKernel_sq_le`,
  `EnhancedAreaLaws.exists_forall_lintegral_compl_bandInterval_le`: this integral is at most
  `C * log l` for `2 ≤ l`, and the same holds for the kernel `t_l` and the intervals `I_n`.

## Implementation notes

* All integrals are lower Lebesgue integrals with values in `ℝ≥0∞`. In this way no integrability
  has to be checked, and the bounds include the statement that the integrals are finite.
* The logarithmic bound is proved as follows. By `setLIntegral_setLIntegral_comp_sub`, the
  integral of `k_l (x - y) ^ 2` over `Iᶜ ×ˢ I` is the integral of `k_l q ^ 2` times the measure
  of `Iᶜ ∩ (I + q)`, which is at most `min |q| β`. Together with `|k_l q| ≤ l` and
  `|k_l q| ≤ 1 / |q|`, this reduces the claim to the elementary bound
  `∫ r in Ioi 0, min (l ^ 2) (r ^ 2)⁻¹ * min r β ≤ 2 + |log β| + log l`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace EnhancedAreaLaws

/-! ### Changes of variables -/

/-- The change of variables `(x, y) ↦ (x - y, x)` in a double integral: we substitute
`q = x - y` in the inner integral and interchange the order of integration. -/
private theorem lintegral_lintegral_sub_swap {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, ∫⁻ y, H (x - y, x) = ∫⁻ q, ∫⁻ x, H (q, x) :=
  calc ∫⁻ x, ∫⁻ y, H (x - y, x)
    _ = ∫⁻ x, ∫⁻ q, H (q, x) :=
      lintegral_congr fun x ↦ lintegral_sub_left_eq_self (fun q ↦ H (q, x)) x
    _ = ∫⁻ q, ∫⁻ x, H (q, x) :=
      lintegral_lintegral_swap (hH.comp measurable_swap).aemeasurable

/-- The change of variables `(x, y) ↦ (x - y, (x + y) / 2)` for a kernel of product form: the
double integral of `G (x - y) * F ((x + y) / 2)` is the product of the integrals of `G` and
of `F`. -/
theorem lintegral_lintegral_sub_mul_add_div_two {G F : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, G (x - y) * F ((x + y) / 2) = (∫⁻ q, G q) * ∫⁻ Q, F Q := by
  have hH : Measurable fun p : ℝ × ℝ ↦ G p.1 * F (p.2 - p.1 / 2) := by fun_prop
  calc ∫⁻ x, ∫⁻ y, G (x - y) * F ((x + y) / 2)
    _ = ∫⁻ x, ∫⁻ y, G (x - y) * F (x - (x - y) / 2) := by
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      congr 2
      ring
    _ = ∫⁻ q, ∫⁻ x, G q * F (x - q / 2) := lintegral_lintegral_sub_swap hH
    _ = ∫⁻ q, G q * ∫⁻ Q, F Q := by
      -- the inner integral is invariant under the translation by `q / 2`
      refine lintegral_congr fun q ↦ ?_
      rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_right_eq_self F (q / 2)]
    _ = (∫⁻ q, G q) * ∫⁻ Q, F Q := lintegral_mul_const _ hG

/-- The integral of a kernel `g (x - y)`, which depends only on the difference of its arguments,
over a product set `A ×ˢ B`: the value `g q` is weighted with the measure of the set of all
`x ∈ A` with `x - q ∈ B`. -/
theorem setLIntegral_setLIntegral_comp_sub {g : ℝ → ℝ≥0∞} (hg : Measurable g) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, ∫⁻ y in B, g (x - y) = ∫⁻ q, g q * volume (A ∩ (fun x ↦ x - q) ⁻¹' B) := by
  -- in the variables `(q, x) = (x - y, x)`, the product set `A ×ˢ B` is the set
  -- `{p | p.2 ∈ A ∧ p.2 - p.1 ∈ B}`
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 ∈ A ∧ p.2 - p.1 ∈ B} :=
    (measurable_snd hA).inter ((measurable_snd.sub measurable_fst) hB)
  have hH : Measurable ({p : ℝ × ℝ | p.2 ∈ A ∧ p.2 - p.1 ∈ B}.indicator fun p ↦ g p.1) :=
    (hg.comp measurable_fst).indicator hT
  calc ∫⁻ x in A, ∫⁻ y in B, g (x - y)
    _ = ∫⁻ x, ∫⁻ y,
          {p : ℝ × ℝ | p.2 ∈ A ∧ p.2 - p.1 ∈ B}.indicator (fun p ↦ g p.1) (x - y, x) := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, ← lintegral_indicator hB]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ B <;> simp [indicator, hx, hy]
      · rw [indicator_of_notMem hx]
        simp [indicator, hx]
    _ = ∫⁻ q, ∫⁻ x, {p : ℝ × ℝ | p.2 ∈ A ∧ p.2 - p.1 ∈ B}.indicator (fun p ↦ g p.1) (q, x) :=
      lintegral_lintegral_sub_swap hH
    _ = ∫⁻ q, g q * volume (A ∩ (fun x ↦ x - q) ⁻¹' B) := by
      refine lintegral_congr fun q ↦ ?_
      have hAB : MeasurableSet (A ∩ (fun x ↦ x - q) ⁻¹' B) :=
        hA.inter (hB.preimage (by fun_prop))
      rw [← lintegral_indicator_const hAB (g q)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A ∩ (fun x ↦ x - q) ⁻¹' B
      · rw [indicator_of_mem hx, indicator_of_mem (by exact hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (by exact hx)]

/-! ### The kernel of `T_l` away from the diagonal -/

private theorem eNorm_ofReal_sq (r : ℝ) : ‖(r : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg r),
    sq_abs]

/-- A pointwise bound for the kernel of `T_l` at distance at least `β` from the diagonal, by a
product of a function of `x - y` and a function of `(x + y) / 2`. -/
private theorem eNorm_momentumKernel_one_sq_le {β : ℝ} (hβ : 0 < β) (l : ℝ) {x y : ℝ}
    (h : β ≤ |x - y|) :
    ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * (x - y) ^ 2)) *
        ENNReal.ofReal (smoothedIndicator l ((x + y) / 2) ^ 2) := by
  have hq : x - y ≠ 0 := abs_pos.1 (hβ.trans_le h)
  have hk : |sineKernel l (x - y)| ≤ 1 / (π * β) :=
    (abs_sineKernel_le_one_div l hq).trans (by gcongr)
  have hk2 : sineKernel l (x - y) ^ 2 ≤ (1 / (π * β)) ^ 2 := by
    rw [← sq_abs]
    gcongr
  have he : Real.exp (-(x - y) ^ 2 / 4) ^ 2 = Real.exp (-(1 / 2) * (x - y) ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [momentumKernel_one_apply, eNorm_ofReal_sq, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, mul_pow, he]
  gcongr

/-- **Estimate (4.25)**: the integral of the squared modulus of the kernel `t_l` of `T_l` over
the region `β ≤ |x - y|` away from the diagonal is bounded by a constant multiple of `l`. -/
theorem exists_forall_lintegral_momentumKernel_sq_of_le_abs_sub_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l →
      ∫⁻ x, ∫⁻ y, {p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
        (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) ≤ ENNReal.ofReal (C * l) := by
  have hint : Integrable fun q : ℝ ↦ (1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine ⟨(∫ q : ℝ, (1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2)) * 2, fun l hl ↦ ?_⟩
  have hG : Measurable fun q : ℝ ↦
      ENNReal.ofReal ((1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2)) := by
    fun_prop
  have hF : Measurable fun Q : ℝ ↦ ENNReal.ofReal (smoothedIndicator l Q ^ 2) := by
    fun_prop
  -- the integral of the Gaussian factor
  have hGint : ∫⁻ q : ℝ, ENNReal.ofReal ((1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2)) =
      ENNReal.ofReal (∫ q : ℝ, (1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun q ↦ by positivity)).symm
  -- the integral of `f_l ^ 2` is at most `2 * l`
  have hFint : ∫⁻ Q : ℝ, ENNReal.ofReal (smoothedIndicator l Q ^ 2) ≤ ENNReal.ofReal (2 * l) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothedIndicator_sq l)
      (ae_of_all _ fun Q ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_smoothedIndicator_sq_le hl)
  calc ∫⁻ x, ∫⁻ y, {p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
        (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y)
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * (x - y) ^ 2)) *
          ENNReal.ofReal (smoothedIndicator l ((x + y) / 2) ^ 2) := by
      refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
      by_cases h : β ≤ |x - y|
      · rw [indicator_of_mem (by exact h)]
        exact eNorm_momentumKernel_one_sq_le hβ l h
      · rw [indicator_of_notMem (by exact h)]
        exact zero_le
    _ = (∫⁻ q : ℝ, ENNReal.ofReal ((1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2))) *
          ∫⁻ Q : ℝ, ENNReal.ofReal (smoothedIndicator l Q ^ 2) :=
      lintegral_lintegral_sub_mul_add_div_two hG hF
    _ ≤ ENNReal.ofReal (∫ q : ℝ, (1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2)) *
          ENNReal.ofReal (2 * l) := by
      rw [hGint]
      gcongr
    _ = ENNReal.ofReal ((∫ q : ℝ, (1 / (π * β)) ^ 2 * Real.exp (-(1 / 2) * q ^ 2)) * 2 * l) := by
      rw [← ENNReal.ofReal_mul (integral_nonneg fun q ↦ by positivity), mul_assoc]

/-- **Estimate (4.25)** for the off-diagonal blocks: the sum over `n : ℤ` of the integrals of the
squared modulus of the kernel `t_l` of `T_l` over `(βΓ \ I_n) ×ˢ I_n`, where the intervals
`I_n = bandInterval β n` are the connected components of `βΓ`, is bounded by a constant multiple
of `l`. -/
theorem exists_forall_tsum_lintegral_diff_bandInterval_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l →
      ∑' n : ℤ, ∫⁻ x in dilate β bandSet \ bandInterval β n, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_momentumKernel_sq_of_le_abs_sub_le hβ
  refine ⟨C, fun l hl ↦ ?_⟩
  have hS : MeasurableSet {p : ℝ × ℝ | β ≤ |p.1 - p.2|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hm : Measurable ({p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
      fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) :=
    Measurable.indicator (by fun_prop) hS
  calc ∑' n : ℤ, ∫⁻ x in dilate β bandSet \ bandInterval β n, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2
    _ ≤ ∑' n : ℤ, ∫⁻ x, ∫⁻ y in bandInterval β n, {p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
          (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) := by
      -- points of `βΓ \ I_n` have distance at least `β` from `I_n`
      refine tsum_le_tsum fun n ↦ ?_
      refine le_trans (setLIntegral_mono' ((measurableSet_dilate β measurableSet_bandSet).diff
        (measurableSet_bandInterval β n)) fun x hx ↦ ?_) (setLIntegral_le_lintegral _ _)
      refine setLIntegral_mono' (measurableSet_bandInterval β n) fun y hy ↦ ?_
      have h : (x, y) ∈ {p : ℝ × ℝ | β ≤ |p.1 - p.2|} :=
        le_abs_sub_of_mem_diff_bandInterval hβ hx hy
      rw [indicator_of_mem h]
    _ = ∫⁻ x, ∑' n : ℤ, ∫⁻ y in bandInterval β n, {p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
          (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) :=
      (lintegral_tsum fun n ↦ hm.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ x, ∫⁻ y in ⋃ n : ℤ, bandInterval β n, {p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
          (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) := by
      -- the intervals `I_n` are pairwise disjoint
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_iUnion (measurableSet_bandInterval β) (pairwise_disjoint_bandInterval hβ)]
    _ ≤ ∫⁻ x, ∫⁻ y, {p : ℝ × ℝ | β ≤ |p.1 - p.2|}.indicator
          (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) :=
      lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (C * l) := hC l hl

/-! ### The sine kernel between an interval and its complement -/

/-- The part of the translated interval `[a, a + β] + q` outside of `[a, a + β]` has length at
most `min |q| β`. -/
private theorem volume_compl_Icc_inter_preimage_le {β : ℝ} (a q : ℝ) :
    volume ((Icc a (a + β))ᶜ ∩ (fun x ↦ x - q) ⁻¹' Icc a (a + β)) ≤
      ENNReal.ofReal (min |q| β) := by
  rw [preimage_sub_const_Icc]
  rcases le_total |q| β with h | h
  · rw [min_eq_left h]
    rcases le_or_gt 0 q with hq | hq
    · -- for `0 ≤ q` the set is contained in `(a + β, a + β + q]`
      have hsub : (Icc a (a + β))ᶜ ∩ Icc (a + q) (a + β + q) ⊆ Ioc (a + β) (a + β + q) := by
        rintro x ⟨hx₁, hx₂⟩
        exact ⟨not_le.1 fun hx ↦ hx₁ ⟨by linarith [hx₂.1], hx⟩, hx₂.2⟩
      refine (measure_mono hsub).trans_eq ?_
      rw [Real.volume_Ioc, abs_of_nonneg hq]
      congr 1
      ring
    · -- for `q < 0` the set is contained in `[a + q, a)`
      have hsub : (Icc a (a + β))ᶜ ∩ Icc (a + q) (a + β + q) ⊆ Ico (a + q) a := by
        rintro x ⟨hx₁, hx₂⟩
        exact ⟨hx₂.1, not_le.1 fun hx ↦ hx₁ ⟨hx, by linarith [hx₂.2]⟩⟩
      refine (measure_mono hsub).trans_eq ?_
      rw [Real.volume_Ico, abs_of_neg hq]
      congr 1
      ring
  · rw [min_eq_right h]
    refine (measure_mono inter_subset_right).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1
    ring

/-- The integral of an even function `q ↦ F |q|` is twice the integral of `F` over the positive
half-line. This is the analogue of `integral_comp_abs` for the lower Lebesgue integral. -/
private theorem lintegral_comp_abs (F : ℝ → ℝ≥0∞) :
    ∫⁻ q, F |q| = 2 * ∫⁻ r in Ioi 0, F r := by
  have h₁ : ∫⁻ q in Ioi 0, F |q| = ∫⁻ r in Ioi 0, F r :=
    setLIntegral_congr_fun measurableSet_Ioi fun q hq ↦ by simp only [abs_of_pos (mem_Ioi.1 hq)]
  have h₂ : ∫⁻ q in Iic 0, F |q| = ∫⁻ r in Ioi 0, F r := by
    -- the reflection `q ↦ -q` maps the negative half-line onto the positive half-line
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding F (Ioi 0)
    rw [neg_preimage, neg_Ioi, neg_zero] at h
    rw [← h, setLIntegral_congr Iio_ae_eq_Iic.symm]
    exact setLIntegral_congr_fun measurableSet_Iio fun q hq ↦ by
      simp only [abs_of_neg (mem_Iio.1 hq)]
  rw [← lintegral_add_compl _ measurableSet_Iic, compl_Iic, h₁, h₂, two_mul]

/-- The integral of `1 / r` over `(1 / l, β]`. -/
private theorem lintegral_Ioc_ofReal_inv_le {β l : ℝ} (hβ : 0 < β) (hl : 1 ≤ l) :
    ∫⁻ r in Ioc l⁻¹ β, ENNReal.ofReal r⁻¹ ≤ ENNReal.ofReal (|Real.log β| + Real.log l) := by
  have hl0 : 0 < l := by linarith
  rcases le_or_gt l⁻¹ β with h | h
  · have hsub : Icc l⁻¹ β ⊆ ({0}ᶜ : Set ℝ) := fun r hr ↦
      ne_of_gt ((inv_pos.2 hl0).trans_le hr.1)
    have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc l⁻¹ β) :=
      (continuousOn_inv₀.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
        fun r hr ↦ inv_nonneg.2 ((inv_pos.2 hl0).trans hr.1).le),
      ← intervalIntegral.integral_of_le h, integral_inv_of_pos (inv_pos.2 hl0) hβ]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_div hβ.ne' (inv_ne_zero hl0.ne'), Real.log_inv]
    linarith [le_abs_self (Real.log β)]
  · rw [Ioc_eq_empty (not_lt.2 h.le), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le

/-- The integral of `β / r ^ 2` over `(β, ∞)`. -/
private theorem lintegral_Ioi_ofReal_mul_inv_sq {β : ℝ} (hβ : 0 < β) :
    ∫⁻ r in Ioi β, ENNReal.ofReal (β * (r ^ 2)⁻¹) = 1 := by
  have h2 : (-2 : ℝ) < -1 := by norm_num
  have hrpow : ∫⁻ r in Ioi β, ENNReal.ofReal (β * (r ^ 2)⁻¹) =
      ∫⁻ r in Ioi β, ENNReal.ofReal (β * r ^ (-2 : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp only [Real.rpow_neg (hβ.trans (mem_Ioi.1 hr)).le, Real.rpow_two]
  rw [hrpow, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt h2 hβ).const_mul β)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
        mul_nonneg hβ.le (Real.rpow_nonneg (hβ.trans (mem_Ioi.1 hr)).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt h2 hβ]
  have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one, ← ENNReal.ofReal_one]
  congr 1
  field_simp

/-- The one-dimensional integral behind the logarithmic bound: the integrand is at most `l` on
`(0, 1 / l]`, at most `1 / r` on `(1 / l, β]` and at most `β / r ^ 2` on `(β, ∞)`. -/
private theorem lintegral_Ioi_min_mul_min_le {β l : ℝ} (hβ : 0 < β) (hl : 1 ≤ l) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β) ≤
      ENNReal.ofReal (2 + |Real.log β| + Real.log l) := by
  have hl0 : 0 < l := by linarith
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 l⁻¹ ∪ (Ioc l⁻¹ β ∪ Ioi β) := fun r hr ↦ by
    rcases le_or_gt r l⁻¹ with h₁ | h₁
    · exact Or.inl ⟨hr, h₁⟩
    · rcases le_or_gt r β with h₂ | h₂
      · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
      · exact Or.inr (Or.inr h₂)
  have h₁ : ∫⁻ r in Ioc 0 l⁻¹, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β) ≤ 1 := by
    calc ∫⁻ r in Ioc 0 l⁻¹, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β)
      _ ≤ ∫⁻ _ in Ioc 0 l⁻¹, ENNReal.ofReal l := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
        calc min (l ^ 2) (r ^ 2)⁻¹ * min r β
          _ ≤ l ^ 2 * l⁻¹ := mul_le_mul (min_le_left _ _) ((min_le_left _ _).trans hr.2)
            (le_min hr.1.le hβ.le) (sq_nonneg l)
          _ = l := by field_simp
      _ = 1 := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hl0.le,
          mul_inv_cancel₀ hl0.ne', ENNReal.ofReal_one]
  have h₂ : ∫⁻ r in Ioc l⁻¹ β, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β) ≤
      ENNReal.ofReal (|Real.log β| + Real.log l) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioc fun r hr ↦
      ENNReal.ofReal_le_ofReal ?_) (lintegral_Ioc_ofReal_inv_le hβ hl)
    have hr0 : 0 < r := (inv_pos.2 hl0).trans hr.1
    calc min (l ^ 2) (r ^ 2)⁻¹ * min r β
      _ ≤ (r ^ 2)⁻¹ * r := mul_le_mul (min_le_right _ _) (min_le_left _ _)
        (le_min hr0.le hβ.le) (by positivity)
      _ = r⁻¹ := by field_simp
  have h₃ : ∫⁻ r in Ioi β, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β) ≤ 1 := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun r hr ↦
      ENNReal.ofReal_le_ofReal ?_) (lintegral_Ioi_ofReal_mul_inv_sq hβ).le
    have hr0 : 0 < r := hβ.trans hr
    calc min (l ^ 2) (r ^ 2)⁻¹ * min r β
      _ ≤ (r ^ 2)⁻¹ * β := mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min hr0.le hβ.le) (by positivity)
      _ = β * (r ^ 2)⁻¹ := mul_comm _ _
  have hlog : 0 ≤ |Real.log β| + Real.log l := add_nonneg (abs_nonneg _) (Real.log_nonneg hl)
  calc ∫⁻ r in Ioi 0, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β)
    _ ≤ ∫⁻ r in Ioc 0 l⁻¹ ∪ (Ioc l⁻¹ β ∪ Ioi β),
          ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β) := lintegral_mono_set hsub
    _ ≤ 1 + (ENNReal.ofReal (|Real.log β| + Real.log l) + 1) :=
      (lintegral_union_le _ _ _).trans
        (add_le_add h₁ ((lintegral_union_le _ _ _).trans (add_le_add h₂ h₃)))
    _ = ENNReal.ofReal (2 + |Real.log β| + Real.log l) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hlog zero_le_one,
        ← ENNReal.ofReal_add zero_le_one (add_nonneg hlog zero_le_one)]
      congr 1
      ring

/-- A pointwise bound for the squared sine kernel times `min |q| β`, which uses
`|k_l q| ≤ l` and `|k_l q| ≤ 1 / |q|`. -/
private theorem eNorm_sineKernel_sq_mul_le {β l : ℝ} (hβ : 0 < β) (hl : 0 ≤ l) (q : ℝ) :
    ‖((sineKernel l q : ℝ) : ℂ)‖ₑ ^ 2 * ENNReal.ofReal (min |q| β) ≤
      ENNReal.ofReal (min (l ^ 2) (|q| ^ 2)⁻¹ * min |q| β) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [hβ.le]
  have hπ : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have h₁ : sineKernel l q ^ 2 ≤ l ^ 2 := by
    rw [← sq_abs (sineKernel l q)]
    gcongr
    exact (abs_sineKernel_le hl q).trans (div_le_self hl hπ)
  have h₂ : sineKernel l q ^ 2 ≤ (|q| ^ 2)⁻¹ := by
    rw [← sq_abs (sineKernel l q), ← inv_pow]
    gcongr
    refine (abs_sineKernel_le_one_div l hq).trans ?_
    rw [one_div, mul_inv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hπ)
  rw [eNorm_ofReal_sq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  exact le_min h₁ h₂

/-- The integral of the squared sine kernel `k_l (x - y) ^ 2` over `x` in the complement of an
interval `[a, a + β]` and `y` in this interval grows at most logarithmically in `l`, with an
explicit bound which does not depend on `a`. -/
theorem lintegral_compl_Icc_sineKernel_sq_le {β l : ℝ} (hβ : 0 < β) (hl : 1 ≤ l) (a : ℝ) :
    ∫⁻ x in (Icc a (a + β))ᶜ, ∫⁻ y in Icc a (a + β),
        ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (2 + |Real.log β| + Real.log l)) := by
  have hg : Measurable fun q : ℝ ↦ ‖((sineKernel l q : ℝ) : ℂ)‖ₑ ^ 2 := by fun_prop
  calc ∫⁻ x in (Icc a (a + β))ᶜ, ∫⁻ y in Icc a (a + β), ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2
    _ = ∫⁻ q, ‖((sineKernel l q : ℝ) : ℂ)‖ₑ ^ 2 *
          volume ((Icc a (a + β))ᶜ ∩ (fun x ↦ x - q) ⁻¹' Icc a (a + β)) :=
      setLIntegral_setLIntegral_comp_sub hg measurableSet_Icc.compl measurableSet_Icc
    _ ≤ ∫⁻ q, ENNReal.ofReal (min (l ^ 2) (|q| ^ 2)⁻¹ * min |q| β) :=
      lintegral_mono fun q ↦ (mul_le_mul' le_rfl (volume_compl_Icc_inter_preimage_le a q)).trans
        (eNorm_sineKernel_sq_mul_le hβ (by linarith) q)
    _ = 2 * ∫⁻ r in Ioi 0, ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β) :=
      lintegral_comp_abs fun r ↦ ENNReal.ofReal (min (l ^ 2) (r ^ 2)⁻¹ * min r β)
    _ ≤ 2 * ENNReal.ofReal (2 + |Real.log β| + Real.log l) := by
      gcongr
      exact lintegral_Ioi_min_mul_min_le hβ hl
    _ = ENNReal.ofReal (2 * (2 + |Real.log β| + Real.log l)) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- The integral of the squared sine kernel `k_l (x - y) ^ 2` over `x` in the complement of an
interval of length `β` and `y` in this interval is bounded by a constant multiple of `log l`,
uniformly in the position of the interval. -/
theorem exists_forall_lintegral_compl_Icc_sineKernel_sq_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l → ∀ a : ℝ,
      ∫⁻ x in (Icc a (a + β))ᶜ, ∫⁻ y in Icc a (a + β),
        ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (C * Real.log l) := by
  refine ⟨2 * ((2 + |Real.log β|) / Real.log 2 + 1), fun l hl a ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log 2 ≤ Real.log l := Real.log_le_log two_pos hl
  refine (lintegral_compl_Icc_sineKernel_sq_le hβ (by linarith) a).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- the constant term is absorbed into the logarithm, since `log 2 ≤ log l`
  have h : 2 + |Real.log β| ≤ (2 + |Real.log β|) / Real.log 2 * Real.log l := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    gcongr
  linarith

/-- The integrals of the squared modulus of the kernel `t_l` of `T_l` and of the squared sine
kernel `k_l (x - y) ^ 2` over `x` in the complement of the interval `I_n = bandInterval β n` and
`y` in this interval are bounded by a constant multiple of `log l`, uniformly in `n`. -/
theorem exists_forall_lintegral_compl_bandInterval_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l → ∀ n : ℤ,
      (∫⁻ x in (bandInterval β n)ᶜ, ∫⁻ y in bandInterval β n,
          ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 ≤ ENNReal.ofReal (C * Real.log l)) ∧
        ∫⁻ x in (bandInterval β n)ᶜ, ∫⁻ y in bandInterval β n,
          ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (C * Real.log l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_compl_Icc_sineKernel_sq_le hβ
  refine ⟨C, fun l hl n ↦ ?_⟩
  have hI : bandInterval β n = Icc (2 * n * β) (2 * n * β + β) := by
    rw [bandInterval]
    congr 1
    ring
  have h := hC l hl (2 * n * β)
  rw [← hI] at h
  -- the kernel of `T_l` is bounded by the sine kernel
  refine ⟨le_trans (lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_) h, h⟩
  gcongr
  rw [eNorm_le_iff_norm_le, Complex.norm_real, Real.norm_eq_abs]
  exact norm_momentumKernel_one_le_abs_sineKernel (by linarith) x y

end EnhancedAreaLaws
