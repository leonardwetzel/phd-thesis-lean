/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.KernelReplacement

/-!
# The printed estimates (4.104) to (4.122) in the proof of Lemma 4.3.2

Lemma 4.3.2 of the thesis compares the operator `T_l` with the operator `T_l'` with the kernel
(4.94). In the form (4.96') of the erratum it states that for `0 < q ≤ 1` there are constants
`C` and `σ < 1` with `‖1_Γ (T_l - T_l') 1_{Γᶜ}‖_q ^ q ≤ C l ^ σ [log (1 + l)] ^ (q / 2)` for all
`l ≥ 1`. The file `FirstMainResult/KernelReplacement.lean` proves this for all dilated sets `βΓ`,
with the estimates (4.104) to (4.121) of the kernel norms reorganized
(`FirstMainResult/KernelDifferenceBounds.lean`). This file verifies the printed estimates
themselves, for the set `Γ = ⋃_{n ∈ 2ℤ} [n, n + 1]` of the thesis (`β = 1`):

* the second and the last step of (4.104): Lemma A.2.2 and (4.105), and the scaling of the
  variables back to the intervals `[n, n + 1]`;
* the bound (4.107) and the decomposition (4.106) of `Γᶜ` into the two gaps
  `M_n = ]n - 1, n[ ∪ ]n + 1, n + 2[` and the rest, which give the contributions (4.108) and
  (4.109);
* for (4.108): the substitution leading to (4.110), the estimates (4.111) with suprema over the
  balls `B_1(n)`, the double integral which produces the logarithm, and the lattice sum (A.4) in
  (4.112);
* for (4.109): the estimate (4.113) and the substitution leading to (4.114); for `j = 0` the
  inequalities (4.115) to (4.117), the estimates (4.118) and (4.119) with the distinction of
  cases in the sums over `n`, and the estimates (A.5) and (A.6); for `j ≥ 1` the inequality
  (4.120), the estimate (A.22), the convolution identity (A.29), Lemma A.3.1 (i) and the lattice
  sums in (4.121);
* the sum over the intervals in (4.122), and, with (4.103), the bound (4.96') and the
  asymptotic statement (4.96).

## Main statements

* `KernelReplacementPrinted.convolution_exp_neg_mul_sq`: the convolution identity (A.29).
* `KernelReplacementPrinted.exists_forall_tsum_sSup_abs_iteratedDeriv_smoothedIndicator_rpow_le`:
  estimate (A.4) with the suprema over the balls `B_r(n)`, as printed.
* `KernelReplacementPrinted.exists_forall_rpow_lintegral_iteratedDeriv_kernelDifference_le_add`:
  the estimates (4.104) to (4.109).
* `KernelReplacementPrinted.exists_forall_tsum_sum_rpow_lintegral_le_left` and `..._right`:
  the estimates (4.110) to (4.112) for the two gaps of `M_n`.
* `KernelReplacementPrinted.lintegral_compl_bandSet_diff_le`: (4.113) and (4.114).
* `KernelReplacementPrinted.exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_sub_le`: the
  estimates (4.115) to (4.121) of the contribution (4.114).
* `exists_forall_tsum_rpow_lintegral_iteratedDeriv_kernelDifference_le_log` (in the namespace
  `KernelReplacementPrinted`): the estimate (4.122) of the kernel norms.
* `BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_bandSet_le_tsum`: estimate
  (4.103) with the first line of (4.104), given Lemma 2.2.3.
* `BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le`
  and `..._le_rpow`: the bound (4.122), i.e. Lemma 4.3.2 in the form (4.96').
* `BirmanSolomyakSingularValueBound.isLittleO_eSchattenNorm_bandSet_sub_leftGaussOperator`:
  Lemma 4.3.2 in the form (4.96).

## Implementation notes

* The intervals `[n, n + 1]`, `n ∈ 2ℤ`, of `Γ` are the intervals `[2 k, 2 k + 1]`, `k : ℤ`, and
  the scaled intervals `[l n, l (n + 1)]` are `bandInterval l k`. The sums over `n ∈ ℤ` in
  (4.112), (4.114), (4.118), (4.119) and (4.121) are upper bounds for the sums over `n ∈ 2ℤ`.
* The integrals of (4.104) to (4.121) are lower Lebesgue integrals of nonnegative functions, with
  values in `[0, ∞]`, and their `q / 2`-th powers are taken in `[0, ∞]`. Inequality (4.105) is
  `ENNReal.rpow_add_le_add_rpow`. The estimates (A.5) and (A.6) are used in the form of
  `Auxiliary/SmoothedIndicatorSums.lean`, with Bochner integrals; (A.22) is
  `exists_forall_abs_iteratedDeriv_smoothedIndicator_le`, and Lemma A.3.1 (i) is used in the
  form `exp_add_exp_le_of_abs_sub_le`.
* A supremum `sup_{z ∈ B_r(n)} |f_l^(k) (z)|` is written as the supremum `sSup` of the image of
  the ball `Metric.ball n r`.
* The right interval `]n + 1, n + 2[` of `M_n`, which the thesis treats in the same way as the
  left one, needs the suprema over the balls `B_2(n)`, since the points `(x + y) / 2 + n` lie in
  `]n + 1 / 2, n + 3 / 2[`. The case `y < 0` of (4.116) to (4.119), which the thesis treats
  analogously, is carried out with the corresponding distinction of cases.
* The constants which the thesis absorbs in `C` appear explicitly: the factor `2` of the
  substitution `y = x + 2 t` leading to (4.114), and the factor `√(2 π / 3)` of (A.29) in the
  first equality of (4.121).
* The equality case stated after (4.116) holds only with half-open intervals, see
  `KernelReplacementPrinted.abs_indicator_Icc_add_sub_eq_of_pos` and
  `KernelReplacementPrinted.abs_indicator_Icc_add_sub_ne`; it is not used in the proof.
* In (4.103) and (4.122) the exponent is any `γ > 1 / q - 1 / 2`, and the number of derivatives
  is `J = ⌊γ⌋ + 1`, which differs from the `⌈γ⌉` of the thesis only for integer `γ`.
-/

public section

open MeasureTheory Set Real Filter Asymptotics
open scoped ENNReal NNReal Convolution

namespace EnhancedAreaLaws

namespace KernelReplacementPrinted

/-! ### The convolution identity (A.29) -/

/-- The convolution identity **(A.29)** for Gaussians, in the form of an integral:
`∫ e^{-a (x - t)²} e^{-b t²} dt = √(π / (a + b)) e^{-a b x² / (a + b)}` for `a, b > 0`. -/
theorem integral_exp_neg_mul_sub_sq_mul_exp_neg_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) :
    ∫ t, exp (-(a * (x - t) ^ 2)) * exp (-(b * t ^ 2)) =
      √(π / (a + b)) * exp (-(a * b * x ^ 2 / (a + b))) := by
  have hab : 0 < a + b := add_pos ha hb
  have h : ∀ t, exp (-(a * (x - t) ^ 2)) * exp (-(b * t ^ 2)) =
      exp (-(a * b * x ^ 2 / (a + b))) * exp (-(a + b) * (t - a * x / (a + b)) ^ 2) := by
    intro t
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ exp (-(a + b) * t ^ 2)),
    integral_gaussian, mul_comm]

/-- The convolution identity **(A.29)** for Gaussians:
`(e^{-a (·)²} * e^{-b (·)²}) (x) = √(π / (a + b)) e^{-a b x² / (a + b)}` for `a, b > 0`. -/
theorem convolution_exp_neg_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ((fun t ↦ exp (-(a * t ^ 2))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] fun t ↦ exp (-(b * t ^ 2)))
        x =
      √(π / (a + b)) * exp (-(a * b * x ^ 2 / (a + b))) := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simp_rw [mul_comm (exp (-(a * _ ^ 2)))]
  rw [integral_exp_neg_mul_sub_sq_mul_exp_neg_mul_sq hb ha, add_comm b a, mul_comm b a]

/-! ### Estimate (A.4) with suprema over balls -/

/-- The derivatives of `f_l` are bounded, hence their absolute values are bounded above on every
set. -/
theorem bddAbove_image_abs_iteratedDeriv_smoothedIndicator (k : ℕ) (l : ℝ) (s : Set ℝ)
    (g : ℝ → ℝ) : BddAbove ((fun w ↦ |iteratedDeriv k (smoothedIndicator l) (g w)|) '' s) := by
  cases k with
  | zero =>
    refine ⟨1, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    simpa using (abs_smoothedIndicator_lt_one l (g w)).le
  | succ m =>
    obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_smoothedIndicator_le m
    refine ⟨2 * A, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    have h₁ : exp (-(g w - l) ^ 2 / 2) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith [sq_nonneg (g w - l)])
    have h₂ : exp (-(g w + l) ^ 2 / 2) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith [sq_nonneg (g w + l)])
    calc |iteratedDeriv (m + 1) (smoothedIndicator l) (g w)|
      _ ≤ A * (exp (-(g w - l) ^ 2 / 2) + exp (-(g w + l) ^ 2 / 2)) := hA l (g w)
      _ ≤ A * (1 + 1) := by gcongr
      _ = 2 * A := by ring

/-- Every value `|f_l^(k) (g w)|`, `w ∈ s`, is at most the supremum of these values. -/
theorem abs_iteratedDeriv_smoothedIndicator_le_sSup (k : ℕ) (l : ℝ) {s : Set ℝ} (g : ℝ → ℝ)
    {w : ℝ} (hw : w ∈ s) :
    |iteratedDeriv k (smoothedIndicator l) (g w)| ≤
      sSup ((fun w ↦ |iteratedDeriv k (smoothedIndicator l) (g w)|) '' s) :=
  le_csSup (bddAbove_image_abs_iteratedDeriv_smoothedIndicator k l s g) (mem_image_of_mem _ hw)

/-- The supremum of the values `|f_l^(k) (g w)|`, `w ∈ s`, over a nonempty set `s` is
nonnegative. -/
theorem sSup_image_abs_iteratedDeriv_smoothedIndicator_nonneg (k : ℕ) (l : ℝ) {s : Set ℝ}
    (hs : s.Nonempty) (g : ℝ → ℝ) :
    0 ≤ sSup ((fun w ↦ |iteratedDeriv k (smoothedIndicator l) (g w)|) '' s) :=
  (abs_nonneg _).trans (abs_iteratedDeriv_smoothedIndicator_le_sSup k l g hs.some_mem)

/-- **Estimate (A.4)** of Lemma A.1.1 (ii) as printed, with the suprema over the balls `B_r(n)`:
for `k ≥ 1`, `q > 0` and `r > 0` there is a constant `C` such that the series
`∑ n : ℤ, (sup_{w ∈ B_r(n)} |f_l^(k) (w)|) ^ q` converges and is at most `C`, for all `l`. -/
theorem exists_forall_tsum_sSup_abs_iteratedDeriv_smoothedIndicator_rpow_le {k : ℕ}
    (hk : k ≠ 0) {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    ∃ C, ∀ l : ℝ,
      Summable (fun n : ℤ ↦ sSup ((fun w ↦ |iteratedDeriv k (smoothedIndicator l) w|) ''
        Metric.ball (n : ℝ) r) ^ q) ∧
      ∑' n : ℤ, sSup ((fun w ↦ |iteratedDeriv k (smoothedIndicator l) w|) ''
        Metric.ball (n : ℝ) r) ^ q ≤ C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_smoothedIndicator_le m
  obtain ⟨C, hC⟩ := exists_forall_tsum_rpow_le_of_le_exp_add_exp hq
    (by norm_num : (0 : ℝ) < 1 / 4) (mul_nonneg hA₀ (exp_pos (r ^ 2)).le) 0
  refine ⟨C, fun l ↦ hC l (fun n ↦ n) _ (fun n ↦ by simp) (fun n ↦ ?_) fun n ↦ ?_⟩
  · exact sSup_image_abs_iteratedDeriv_smoothedIndicator_nonneg _ l
      (Metric.nonempty_ball.2 hr) id
  · refine csSup_le ((Metric.nonempty_ball.2 hr).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : |w - n| ≤ r := (Metric.mem_ball.1 hw).le
    have h := exp_add_exp_le_of_abs_sub_le (c := 1 / 2) (by norm_num) hw' l
    calc |iteratedDeriv (m + 1) (smoothedIndicator l) w|
      _ ≤ A * (exp (-(w - l) ^ 2 / 2) + exp (-(w + l) ^ 2 / 2)) := hA l w
      _ = A * (exp (-(1 / 2 * (w - l) ^ 2)) + exp (-(1 / 2 * (w + l) ^ 2))) := by ring_nf
      _ ≤ A * (exp (2 * (1 / 2) * r ^ 2) * (exp (-(1 / 2 / 2 * ((n : ℝ) - l) ^ 2)) +
          exp (-(1 / 2 / 2 * ((n : ℝ) + l) ^ 2)))) := by gcongr
      _ = A * exp (r ^ 2) * (exp (-(1 / 4 * ((n : ℝ) - l) ^ 2)) +
          exp (-(1 / 4 * ((n : ℝ) + l) ^ 2))) := by ring_nf

/-! ### Changes of variables in double integrals -/

private theorem lintegral_eq_ofReal_mul_lintegral_comp_mul (f : ℝ → ℝ≥0∞) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x, f x = ENNReal.ofReal l * ∫⁻ x, f (l * x) := by
  rw [lintegral_comp_mul_left f hl.ne', ← mul_assoc, ← ENNReal.ofReal_mul hl.le,
    abs_of_pos (inv_pos.2 hl), mul_inv_cancel₀ hl.ne', ENNReal.ofReal_one, one_mul]

private theorem setLIntegral_eq_ofReal_mul_setLIntegral_comp_mul (f : ℝ → ℝ≥0∞) {S : Set ℝ}
    (hS : MeasurableSet S) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x in S, f x = ENNReal.ofReal l * ∫⁻ x in (fun x ↦ l * x) ⁻¹' S, f (l * x) := by
  rw [← lintegral_indicator hS, lintegral_eq_ofReal_mul_lintegral_comp_mul _ hl,
    ← lintegral_indicator (hS.preimage (measurable_const_mul l))]
  rfl

/-- The scaling `x ↦ l x`, `y ↦ l y` in a double integral. -/
private theorem setLIntegral_setLIntegral_comp_mul (F : ℝ → ℝ → ℝ≥0∞) {S B : Set ℝ}
    (hS : MeasurableSet S) (hB : MeasurableSet B) {l : ℝ} (hl : 0 < l) :
    ∫⁻ y in S, ∫⁻ x in B, F x y =
      ∫⁻ y in (fun y ↦ l * y) ⁻¹' S, ∫⁻ x in (fun x ↦ l * x) ⁻¹' B,
        ENNReal.ofReal (l ^ 2) * F (l * x) (l * y) := by
  have h : ∀ y, ∫⁻ x in B, F x y =
      ENNReal.ofReal l * ∫⁻ x in (fun x ↦ l * x) ⁻¹' B, F (l * x) y := fun y ↦
    setLIntegral_eq_ofReal_mul_setLIntegral_comp_mul (fun x ↦ F x y) hB hl
  simp_rw [h]
  rw [setLIntegral_eq_ofReal_mul_setLIntegral_comp_mul _ hS hl,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    sq]

private theorem setLIntegral_comp_add (f : ℝ → ℝ≥0∞) {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) :
    ∫⁻ x in S, f x = ∫⁻ x in (fun x ↦ x + a) ⁻¹' S, f (x + a) := by
  rw [← lintegral_indicator hS, ← lintegral_add_right_eq_self _ a,
    ← lintegral_indicator (hS.preimage (measurable_add_const a))]
  rfl

/-- The translation `x ↦ x + a`, `y ↦ y + a` in a double integral. -/
private theorem setLIntegral_setLIntegral_comp_add (F : ℝ → ℝ → ℝ≥0∞) {S B : Set ℝ}
    (hS : MeasurableSet S) (hB : MeasurableSet B) (a : ℝ) :
    ∫⁻ y in S, ∫⁻ x in B, F x y =
      ∫⁻ y in (fun y ↦ y + a) ⁻¹' S, ∫⁻ x in (fun x ↦ x + a) ⁻¹' B, F (x + a) (y + a) := by
  have h : ∀ y, ∫⁻ x in B, F x y = ∫⁻ x in (fun x ↦ x + a) ⁻¹' B, F (x + a) y := fun y ↦
    setLIntegral_comp_add (fun x ↦ F x y) hB a
  simp_rw [h]
  exact setLIntegral_comp_add _ hS a

/-- The substitution `y = x + 2 t`. -/
private theorem lintegral_eq_ofReal_two_mul_lintegral (f : ℝ → ℝ≥0∞) (x : ℝ) :
    ∫⁻ y, f y = ENNReal.ofReal 2 * ∫⁻ t, f (x + 2 * t) :=
  (lintegral_add_left_eq_self f x).symm.trans
    (lintegral_eq_ofReal_mul_lintegral_comp_mul (fun y ↦ f (x + y)) two_pos)

/-! ### Measurability -/

private theorem continuous_iteratedDeriv_smoothedIndicator (j : ℕ) (l : ℝ) :
    Continuous (iteratedDeriv j (smoothedIndicator l)) :=
  (contDiff_smoothedIndicator l (n := j)).continuous_iteratedDeriv j le_rfl

private theorem measurable_iteratedDeriv_smoothedIndicator (j : ℕ) (l : ℝ) :
    Measurable (iteratedDeriv j (smoothedIndicator l)) :=
  (continuous_iteratedDeriv_smoothedIndicator j l).measurable

private theorem iteratedDeriv_kernelDifference_sq_le {J : ℕ} {B : ℕ → ℝ} (hB₀ : ∀ i, 0 < B i)
    {l : ℝ} {i : ℕ} (hi : i ≤ J) (x y : ℝ)
    (hB : |iteratedDeriv i (fun x ↦ kernelDifference l x y) x| ≤
      B i * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) *
        ∑ γ ∈ Finset.range (i + 1),
          |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
            iteratedDeriv γ (smoothedIndicator l) (x / l)|) :
    iteratedDeriv i (fun x ↦ kernelDifference l x y) x ^ 2 ≤
      (J + 1 : ℝ) * B i ^ 2 * ∑ γ ∈ Finset.range (J + 1),
        exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
          |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
            iteratedDeriv γ (smoothedIndicator l) (x / l)| ^ 2 := by
  set D : ℕ → ℝ := fun γ ↦
    |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
      iteratedDeriv γ (smoothedIndicator l) (x / l)| with hD
  have hsub : ∑ γ ∈ Finset.range (i + 1), D γ ≤ ∑ γ ∈ Finset.range (J + 1), D γ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ abs_nonneg _
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (J + 1)) (f := D)
  rw [Finset.card_range] at hCS
  have he : exp (-(x - y) ^ 2 / (8 * l ^ 2)) ^ 2 = exp (-(x - y) ^ 2 / (4 * l ^ 2)) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hc : 0 ≤ B i * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) :=
    mul_nonneg (mul_nonneg (hB₀ i).le (inv_nonneg.2 (by positivity))) (exp_pos _).le
  have h₁ : |iteratedDeriv i (fun x ↦ kernelDifference l x y) x| ≤
      B i * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) *
        ∑ γ ∈ Finset.range (J + 1), D γ :=
    hB.trans (mul_le_mul_of_nonneg_left hsub hc)
  calc iteratedDeriv i (fun x ↦ kernelDifference l x y) x ^ 2
    _ = |iteratedDeriv i (fun x ↦ kernelDifference l x y) x| ^ 2 := (sq_abs _).symm
    _ ≤ (B i * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) *
        ∑ γ ∈ Finset.range (J + 1), D γ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    _ = B i ^ 2 * ((1 + |x - y|)⁻¹ ^ 2 * exp (-(x - y) ^ 2 / (8 * l ^ 2)) ^ 2) *
        (∑ γ ∈ Finset.range (J + 1), D γ) ^ 2 := by ring
    _ = B i ^ 2 * (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2) *
        (∑ γ ∈ Finset.range (J + 1), D γ) ^ 2 := by rw [he, inv_pow, ← div_eq_inv_mul]
    _ ≤ B i ^ 2 * (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2) *
        ((J + 1 : ℕ) * ∑ γ ∈ Finset.range (J + 1), D γ ^ 2) := by gcongr
    _ = (J + 1 : ℝ) * B i ^ 2 * ∑ γ ∈ Finset.range (J + 1),
        exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 * D γ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      push_cast
      ring

private theorem measurable_exp_div_mul_abs_sq (l : ℝ) (γ : ℕ) :
    Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (exp (-(p.2 - p.1) ^ 2 / (4 * l ^ 2)) / (1 + |p.2 - p.1|) ^ 2 *
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((p.2 + p.1) / (2 * l)) -
          iteratedDeriv γ (smoothedIndicator l) (p.2 / l)| ^ 2) := by
  have := measurable_iteratedDeriv_smoothedIndicator γ l
  fun_prop

/-! ### The estimate (4.104) -/

/-- The second step of **(4.104)**: by Lemma A.2.2 and inequality (4.105), the `q / 2`-th power
of the integral of `∑ j ≤ J, |∂ₓ ^ j g_l (x, y)| ^ 2` over `x ∈ [2 k l, (2 k + 1) l]` and
`y ∈ (l Γ)ᶜ` is at most a constant times the sum over `j ≤ J` of the `q / 2`-th powers of the
integrals of `exp (-(x - y) ^ 2 / (4 l ^ 2)) / (1 + |x - y|) ^ 2` times
`|2⁻ʲ f_l^(j) ((x + y) / (2 l)) - f_l^(j) (x / l)| ^ 2`. The constant depends only on `J`
and `q`. -/
theorem exists_forall_rpow_lintegral_iteratedDeriv_kernelDifference_le_sum (J : ℕ) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l → ∀ k : ℤ,
      (∫⁻ y in (dilate l bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1), ∫⁻ x in bandInterval l k,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.range (J + 1),
          (∫⁻ y in (dilate l bandSet)ᶜ, ∫⁻ x in bandInterval l k,
            ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
              |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv j (smoothedIndicator l) (x / l)| ^ 2)) ^ (q / 2) := by
  choose B hB₀ hB using exists_pos_forall_abs_iteratedDeriv_kernelDifference_le
  set C₀ : ℝ := ∑ i ∈ Finset.range (J + 1), (J + 1 : ℝ) * B i ^ 2 with hC₀
  have hC₀₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨C₀ ^ (q / 2), by positivity, fun l hl k ↦ ?_⟩
  have hq₂ : 0 < q / 2 := by positivity
  have hmeas_x : ∀ γ y, Measurable fun x ↦
      ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
          iteratedDeriv γ (smoothedIndicator l) (x / l)| ^ 2) := fun γ y ↦ by
    have := measurable_iteratedDeriv_smoothedIndicator γ l
    fun_prop
  have hmeas_y : ∀ γ, Measurable fun y ↦ ∫⁻ x in bandInterval l k,
      ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
          iteratedDeriv γ (smoothedIndicator l) (x / l)| ^ 2) := fun γ ↦
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
      ENNReal.ofReal (exp (-(p.2 - p.1) ^ 2 / (4 * l ^ 2)) / (1 + |p.2 - p.1|) ^ 2 *
        |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((p.2 + p.1) / (2 * l)) -
          iteratedDeriv γ (smoothedIndicator l) (p.2 / l)| ^ 2))
      (measurable_exp_div_mul_abs_sq l γ)
  have hsum : ∫⁻ y in (dilate l bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
      ∫⁻ x in bandInterval l k,
        ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2) ≤
      ENNReal.ofReal C₀ * ∑ γ ∈ Finset.range (J + 1), ∫⁻ y in (dilate l bandSet)ᶜ,
        ∫⁻ x in bandInterval l k,
          ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
              iteratedDeriv γ (smoothedIndicator l) (x / l)| ^ 2) := by
    rw [← lintegral_finsetSum _ fun γ _ ↦ hmeas_y γ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [hC₀, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← lintegral_finsetSum _ fun γ _ ↦ hmeas_x γ y,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ ↦ by positivity,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (iteratedDeriv_kernelDifference_sq_le hB₀
      (Finset.mem_range_succ_iff.1 hj) x y (hB j l x y hl))
  calc (∫⁻ y in (dilate l bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1), ∫⁻ x in bandInterval l k,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2)
    _ ≤ (ENNReal.ofReal C₀ * ∑ γ ∈ Finset.range (J + 1), ∫⁻ y in (dilate l bandSet)ᶜ,
          ∫⁻ x in bandInterval l k,
            ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
              |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv γ (smoothedIndicator l) (x / l)| ^ 2)) ^ (q / 2) :=
      ENNReal.rpow_le_rpow hsum hq₂.le
    _ = ENNReal.ofReal (C₀ ^ (q / 2)) * (∑ γ ∈ Finset.range (J + 1),
          ∫⁻ y in (dilate l bandSet)ᶜ, ∫⁻ x in bandInterval l k,
            ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
              |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
                iteratedDeriv γ (smoothedIndicator l) (x / l)| ^ 2)) ^ (q / 2) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂.le, ENNReal.ofReal_rpow_of_nonneg hC₀₀ hq₂.le]
    _ ≤ _ := by
      gcongr
      exact ENNReal.rpow_sum_le_sum_rpow _ _ hq₂ (by linarith)

/-- The last step of **(4.104)**: the scaling `x ↦ l x`, `y ↦ l y` takes the block
`[2 k l, (2 k + 1) l]` to the interval `[2 k, 2 k + 1]` of `Γ` and the set `(l Γ)ᶜ` to `Γᶜ`. -/
theorem lintegral_lintegral_exp_div_mul_sq_eq {l : ℝ} (hl : 0 < l) (k : ℤ) (j : ℕ) :
    ∫⁻ y in (dilate l bandSet)ᶜ, ∫⁻ x in bandInterval l k,
        ENNReal.ofReal (exp (-(x - y) ^ 2 / (4 * l ^ 2)) / (1 + |x - y|) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / (2 * l)) -
            iteratedDeriv j (smoothedIndicator l) (x / l)| ^ 2) =
      ∫⁻ y in bandSetᶜ, ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
        ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x| ^ 2) := by
  rw [setLIntegral_setLIntegral_comp_mul _ (measurableSet_dilate_bandSet l).compl
    (measurableSet_bandInterval l k) hl]
  have h₁ : (fun y ↦ l * y) ⁻¹' (dilate l bandSet)ᶜ = bandSetᶜ := by
    ext y
    simp [dilate, inv_mul_cancel_left₀ hl.ne']
  have h₂ : (fun x ↦ l * x) ⁻¹' bandInterval l k = Icc (2 * k : ℝ) (2 * k + 1) := by
    ext x
    simp only [mem_preimage, bandInterval, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  rw [h₁, h₂]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e₁ : -(l * x - l * y) ^ 2 / (4 * l ^ 2) = -(x - y) ^ 2 / 4 := by
    field_simp
  have e₂ : |l * x - l * y| = l * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hl]
  have e₃ : (l * x + l * y) / (2 * l) = (x + y) / 2 := by
    field_simp
  have e₄ : l * x / l = x := by
    field_simp
  rw [e₁, e₂, e₃, e₄]
  ring

/-- **Inequality (4.107)**: the differences `2⁻ʲ f_l^(j) (u) - f_l^(j) (s)` are bounded
uniformly in `l`, so that their squares are bounded by a constant multiple of their absolute
values. -/
theorem exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_sq_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l u s : ℝ,
      |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) u -
          iteratedDeriv j (smoothedIndicator l) s| ^ 2 ≤
        C * |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) u -
          iteratedDeriv j (smoothedIndicator l) s| := by
  obtain ⟨M, hM₀, hM⟩ := exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_le j
  exact ⟨M, hM₀, fun l u s ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hM l u s) (abs_nonneg _)⟩

/-- **The decomposition (4.106)**: the two gaps `M_n = ]n - 1, n[ ∪ ]n + 1, n + 2[` next to the
interval `[n, n + 1]` of `Γ`, `n = 2 k`, are contained in `Γᶜ`. Hence `Γᶜ` is the disjoint
union of `M_n` and `Γᶜ \ M_n`. -/
theorem Ioo_union_Ioo_subset_compl_bandSet (k : ℤ) :
    Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2) ⊆ bandSetᶜ := by
  rintro y hy hyΓ
  obtain ⟨n, hn₁, hn₂⟩ := mem_bandSet.1 hyΓ
  rcases hy with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
  · have h₁ : (n : ℝ) < k := by linarith
    have h₂ : n < k := by exact_mod_cast h₁
    have h₃ : n ≤ k - 1 := by omega
    have h₄ : (n : ℝ) ≤ k - 1 := by exact_mod_cast h₃
    linarith
  · have h₁ : (n : ℝ) < k + 1 := by linarith
    have h₂ : n < k + 1 := by exact_mod_cast h₁
    have h₃ : n ≤ k := by omega
    have h₄ : (n : ℝ) ≤ k := by exact_mod_cast h₃
    linarith

/-- **The estimates (4.104) to (4.109)**: for `n = 2 k`, the `q / 2`-th power of the integral of
`∑ j ≤ J, |∂ₓ ^ j g_l (x, y)| ^ 2` over `x ∈ [l n, l (n + 1)]` and `y ∈ (l Γ)ᶜ` is at most a
constant times the sum over `j ≤ J` of the `q / 2`-th powers of the integrals (4.108) over
`y ∈ M_n` and (4.109) over `y ∈ Γᶜ \ M_n` of
`l ^ 2 e ^ {-(x - y) ^ 2 / 4} / (1 + l |x - y|) ^ 2 * |2⁻ʲ f_l^(j) ((x + y) / 2) - f_l^(j) (x)|`,
`x ∈ [n, n + 1]`. This combines (4.104), the bound (4.107), the decomposition (4.106) and
inequality (4.105). The constant depends only on `J` and `q`. -/
theorem exists_forall_rpow_lintegral_iteratedDeriv_kernelDifference_le_add (J : ℕ) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l → ∀ k : ℤ,
      (∫⁻ y in (dilate l bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1), ∫⁻ x in bandInterval l k,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.range (J + 1),
          ((∫⁻ y in Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2),
              ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
                ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
                  |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
                    iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) +
            (∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
              ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
                ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
                  |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
                    iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2)) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ :=
    exists_forall_rpow_lintegral_iteratedDeriv_kernelDifference_le_sum J hq hq1
  choose M hM₀ hM using exists_forall_abs_iteratedDeriv_smoothedIndicator_sub_sq_le
  set M' : ℝ := ∑ j ∈ Finset.range (J + 1), M j with hM'
  have hM'₀ : 0 ≤ M' := Finset.sum_nonneg fun j _ ↦ hM₀ j
  have hq₂ : 0 ≤ q / 2 := by positivity
  refine ⟨C₁ * M' ^ (q / 2), by positivity, fun l hl k ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  refine (hC₁ l hl k).trans ?_
  rw [ENNReal.ofReal_mul hC₁₀, mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  gcongr with j hj
  set G : ℝ → ℝ → ℝ := fun x y ↦ l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
    |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
      iteratedDeriv j (smoothedIndicator l) x| with hG
  have hMj : M j ≤ M' :=
    Finset.single_le_sum (f := M) (fun i _ ↦ hM₀ i) hj
  rw [lintegral_lintegral_exp_div_mul_sq_eq hl₀ k j]
  calc (∫⁻ y in bandSetᶜ, ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
        ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x| ^ 2)) ^ (q / 2)
    _ ≤ (ENNReal.ofReal M' * ∫⁻ y in bandSetᶜ, ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
          ENNReal.ofReal (G x y)) ^ (q / 2) := by
      gcongr
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul hM'₀]
      refine ENNReal.ofReal_le_ofReal ?_
      -- inequality (4.107)
      have h₁ := hM j l ((x + y) / 2) x
      have h₂ : 0 ≤ l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 := by positivity
      calc l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x| ^ 2
        _ ≤ l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            (M' * |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|) := by
          gcongr
          exact h₁.trans (by gcongr)
        _ = M' * G x y := by
          rw [hG]
          ring
    _ = ENNReal.ofReal (M' ^ (q / 2)) * (∫⁻ y in bandSetᶜ, ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
          ENNReal.ofReal (G x y)) ^ (q / 2) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂, ENNReal.ofReal_rpow_of_nonneg hM'₀ hq₂]
    _ ≤ ENNReal.ofReal (M' ^ (q / 2)) *
        ((∫⁻ y in Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2),
            ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ENNReal.ofReal (G x y)) ^ (q / 2) +
          (∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
            ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ENNReal.ofReal (G x y)) ^ (q / 2)) := by
      gcongr
      -- the decomposition (4.106) and inequality (4.105)
      rw [← union_sdiff_cancel (Ioo_union_Ioo_subset_compl_bandSet k)]
      refine (ENNReal.rpow_le_rpow (lintegral_union_le _ _ _) hq₂).trans ?_
      rw [union_sdiff_cancel (Ioo_union_Ioo_subset_compl_bandSet k)]
      exact ENNReal.rpow_add_le_add_rpow _ _ hq₂ (by linarith)

/-! ### The contribution (4.108) of the gaps next to the blocks -/

/-- **The substitution leading to (4.110)** for the left interval `]n - 1, n[` of `M_n`: after
the translation `x ↦ x + n`, `y ↦ y + n` and the estimate `e ^ {-(x - y) ^ 2 / 4} ≤ 1`, the
integral over `y ∈ ]n - 1, n[` and `x ∈ [n, n + 1]` becomes an integral over `y ∈ ]-1, 0[` and
`x ∈ ]0, 1[`. -/
theorem lintegral_Ioo_lintegral_Icc_le_left (l a : ℝ) (j : ℕ) :
    ∫⁻ y in Ioo (a - 1) a, ∫⁻ x in Icc a (a + 1),
        ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x|) ≤
      ∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
            iteratedDeriv j (smoothedIndicator l) (x + a)|) := by
  rw [setLIntegral_setLIntegral_comp_add _ measurableSet_Ioo measurableSet_Icc a]
  have h₁ : (fun y ↦ y + a) ⁻¹' Ioo (a - 1) a = Ioo (-1) 0 := by
    ext y
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have h₂ : (fun x ↦ x + a) ⁻¹' Icc a (a + 1) = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [h₁, h₂]
  refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
  rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  have e₁ : x + a - (y + a) = x - y := by ring
  have e₂ : (x + a + (y + a)) / 2 = (x + y) / 2 + a := by ring
  have hxy : 0 ≤ x - y := by linarith [hx.1, hy.2]
  have hG : exp (-(x - y) ^ 2 / 4) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - y)])
  rw [e₁, e₂, abs_of_nonneg hxy]
  calc l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * (x - y)) ^ 2 *
        |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
          iteratedDeriv j (smoothedIndicator l) (x + a)|
    _ ≤ l ^ 2 * 1 / (1 + l * (x - y)) ^ 2 *
        |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
          iteratedDeriv j (smoothedIndicator l) (x + a)| := by gcongr
    _ = _ := by rw [mul_one]

/-- **The substitution leading to (4.110)** for the right interval `]n + 1, n + 2[` of `M_n`:
after the translation `x ↦ x + n`, `y ↦ y + n` and the estimate `e ^ {-(x - y) ^ 2 / 4} ≤ 1`,
the integral over `y ∈ ]n + 1, n + 2[` and `x ∈ [n, n + 1]` becomes an integral over
`y ∈ ]1, 2[` and `x ∈ ]0, 1[`. -/
theorem lintegral_Ioo_lintegral_Icc_le_right (l a : ℝ) (j : ℕ) :
    ∫⁻ y in Ioo (a + 1) (a + 2), ∫⁻ x in Icc a (a + 1),
        ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x|) ≤
      ∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
            iteratedDeriv j (smoothedIndicator l) (x + a)|) := by
  rw [setLIntegral_setLIntegral_comp_add _ measurableSet_Ioo measurableSet_Icc a]
  have h₁ : (fun y ↦ y + a) ⁻¹' Ioo (a + 1) (a + 2) = Ioo 1 2 := by
    ext y
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have h₂ : (fun x ↦ x + a) ⁻¹' Icc a (a + 1) = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [h₁, h₂]
  refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
  rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  have e₁ : x + a - (y + a) = x - y := by ring
  have e₂ : (x + a + (y + a)) / 2 = (x + y) / 2 + a := by ring
  have hxy : x - y ≤ 0 := by linarith [hx.2, hy.1]
  have hG : exp (-(x - y) ^ 2 / 4) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - y)])
  rw [e₁, e₂, abs_of_nonpos hxy, neg_sub]
  calc l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * (y - x)) ^ 2 *
        |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
          iteratedDeriv j (smoothedIndicator l) (x + a)|
    _ ≤ l ^ 2 * 1 / (1 + l * (y - x)) ^ 2 *
        |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
          iteratedDeriv j (smoothedIndicator l) (x + a)| := by gcongr
    _ = _ := by rw [mul_one]

/-! ### The estimates (4.111) and (4.112) -/

/-- **Inequality (4.120)**, which is also the first inequality of the estimate below (4.111):
`|2⁻ʲ u - v| ≤ |u| + |v|`. -/
theorem abs_two_inv_pow_mul_sub_le_add (j : ℕ) (u v : ℝ) :
    |(2 : ℝ)⁻¹ ^ j * u - v| ≤ |u| + |v| :=
  calc |(2 : ℝ)⁻¹ ^ j * u - v|
    _ ≤ |(2 : ℝ)⁻¹ ^ j * u| + |v| := abs_sub _ _
    _ = (2 : ℝ)⁻¹ ^ j * |u| + |v| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 1 * |u| + |v| := by
      gcongr
      exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = |u| + |v| := by rw [one_mul]

/-- The fundamental theorem of calculus for `f_l`, in the form used in (4.111). -/
private theorem abs_smoothedIndicator_sub_le_integral (l a : ℝ) {s t : ℝ} (hst : s ≤ t) :
    |smoothedIndicator l (s + a) - smoothedIndicator l (t + a)| ≤
      ∫ τ in s..t, |iteratedDeriv 1 (smoothedIndicator l) (τ + a)| := by
  have hcont : Continuous fun τ ↦ iteratedDeriv 1 (smoothedIndicator l) (τ + a) :=
    (continuous_iteratedDeriv_smoothedIndicator 1 l).comp (continuous_id.add continuous_const)
  have hderiv : ∀ τ ∈ uIcc s t, HasDerivAt (fun τ ↦ smoothedIndicator l (τ + a))
      (iteratedDeriv 1 (smoothedIndicator l) (τ + a)) τ := by
    intro τ _
    rw [iteratedDeriv_one]
    exact ((differentiable_smoothedIndicator l (τ + a)).hasDerivAt).comp_add_const τ a
  rw [abs_sub_comm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun τ ↦ iteratedDeriv 1 (smoothedIndicator l) (τ + a)) hst
  simpa only [Real.norm_eq_abs] using h

private theorem integral_abs_iteratedDeriv_le_mul_sSup (l a : ℝ) {s t : ℝ} (hst : s ≤ t)
    {I : Set ℝ} (hI : Icc s t ⊆ I) :
    ∫ τ in s..t, |iteratedDeriv 1 (smoothedIndicator l) (τ + a)| ≤
      (t - s) * sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' I) := by
  have hcont : Continuous fun τ ↦ |iteratedDeriv 1 (smoothedIndicator l) (τ + a)| :=
    ((continuous_iteratedDeriv_smoothedIndicator 1 l).comp (continuous_id.add continuous_const)).abs
  calc ∫ τ in s..t, |iteratedDeriv 1 (smoothedIndicator l) (τ + a)|
    _ ≤ ∫ _ in s..t, sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' I) :=
      intervalIntegral.integral_mono_on hst (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun τ hτ ↦
          abs_iteratedDeriv_smoothedIndicator_le_sSup 1 l (fun z ↦ z + a) (hI hτ)
    _ = (t - s) * sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' I) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **Estimate (4.111)** for `j = 0` and the left interval of `M_n`: for `x ∈ ]0, 1[` and
`y ∈ ]-1, 0[`, by the fundamental theorem of calculus,
`|f_l ((x + y) / 2 + n) - f_l (x + n)| ≤ ∫_{(x + y) / 2} ^ x |f_l' (t + n)| dt
  ≤ [x - (x + y) / 2] sup_{z ∈ ]-1/2, 1[} |f_l' (z + n)| ≤ sup_{z ∈ B_1(n)} |f_l' (z)|`. -/
theorem abs_smoothedIndicator_sub_le_sSup_left (l a : ℝ) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 0) :
    |smoothedIndicator l ((x + y) / 2 + a) - smoothedIndicator l (x + a)| ≤
        ∫ t in (x + y) / 2..x, |iteratedDeriv 1 (smoothedIndicator l) (t + a)| ∧
      ∫ t in (x + y) / 2..x, |iteratedDeriv 1 (smoothedIndicator l) (t + a)| ≤
        (x - (x + y) / 2) *
          sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' Ioo (-1 / 2) 1) ∧
      (x - (x + y) / 2) *
          sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' Ioo (-1 / 2) 1) ≤
        sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) '' Metric.ball a 1) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have hu : (x + y) / 2 ≤ x := by linarith
  refine ⟨abs_smoothedIndicator_sub_le_integral l a hu,
    integral_abs_iteratedDeriv_le_mul_sSup l a hu fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have hne : (Ioo (-1 / 2 : ℝ) 1).Nonempty := nonempty_Ioo.2 (by norm_num)
  have hS₀ := sSup_image_abs_iteratedDeriv_smoothedIndicator_nonneg 1 l hne (fun z ↦ z + a)
  have hsub : sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) ''
      Ioo (-1 / 2) 1) ≤
        sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) '' Metric.ball a 1) := by
    refine csSup_le_csSup (bddAbove_image_abs_iteratedDeriv_smoothedIndicator 1 l _ fun z ↦ z)
      (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + a, ?_, rfl⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  calc (x - (x + y) / 2) *
        sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' Ioo (-1 / 2) 1)
    _ ≤ 1 * sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) ''
          Ioo (-1 / 2) 1) := by
      gcongr
      linarith
    _ ≤ _ := by rwa [one_mul]

/-- **The estimate below (4.111)** (with `f_l^(j)` in place of the misprinted `f^(j)`, see the
erratum), for the left interval of `M_n`: for `x ∈ ]0, 1[` and `y ∈ ]-1, 0[`,
`|2⁻ʲ f_l^(j) ((x + y) / 2 + n) - f_l^(j) (x + n)| ≤ |f_l^(j) ((x + y) / 2 + n)| + |f_l^(j) (x + n)|
  ≤ 2 sup_{z ∈ ]-1, 1[} |f_l^(j) (z + n)| ≤ 2 sup_{z ∈ B_1(n)} |f_l^(j) (z)|`. -/
theorem abs_iteratedDeriv_smoothedIndicator_sub_le_sSup_left (l a : ℝ) (j : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 0) :
    |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
          iteratedDeriv j (smoothedIndicator l) (x + a)| ≤
        |iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a)| +
          |iteratedDeriv j (smoothedIndicator l) (x + a)| ∧
      |iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a)| +
          |iteratedDeriv j (smoothedIndicator l) (x + a)| ≤
        2 * sSup ((fun z ↦ |iteratedDeriv j (smoothedIndicator l) (z + a)|) '' Ioo (-1) 1) ∧
      2 * sSup ((fun z ↦ |iteratedDeriv j (smoothedIndicator l) (z + a)|) '' Ioo (-1) 1) ≤
        2 * sSup ((fun z ↦ |iteratedDeriv j (smoothedIndicator l) z|) '' Metric.ball a 1) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  refine ⟨abs_two_inv_pow_mul_sub_le_add j _ _, ?_, ?_⟩
  · have h₁ := abs_iteratedDeriv_smoothedIndicator_le_sSup j l (s := Ioo (-1 : ℝ) 1)
      (fun z ↦ z + a) (w := (x + y) / 2) ⟨by linarith, by linarith⟩
    have h₂ := abs_iteratedDeriv_smoothedIndicator_le_sSup j l (s := Ioo (-1 : ℝ) 1)
      (fun z ↦ z + a) (w := x) ⟨by linarith, by linarith⟩
    linarith
  · have hne : (Ioo (-1 : ℝ) 1).Nonempty := nonempty_Ioo.2 (by norm_num)
    refine mul_le_mul_of_nonneg_left (csSup_le_csSup
      (bddAbove_image_abs_iteratedDeriv_smoothedIndicator j l _ fun z ↦ z) (hne.image _) ?_)
      zero_le_two
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + a, ?_, rfl⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- **Estimate (4.111)** for `j = 0` and the right interval of `M_n`, which is treated in the
same way: for `x ∈ ]0, 1[` and `y ∈ ]1, 2[` the points between `x + n` and `(x + y) / 2 + n` lie
in `]n, n + 3 / 2[`, so that the supremum is taken over the ball `B_2(n)`. -/
theorem abs_smoothedIndicator_sub_le_sSup_right (l a : ℝ) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (1 : ℝ) 2) :
    |smoothedIndicator l ((x + y) / 2 + a) - smoothedIndicator l (x + a)| ≤
      sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) '' Metric.ball a 2) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have hu : x ≤ (x + y) / 2 := by linarith
  have hne : (Ioo (0 : ℝ) (3 / 2)).Nonempty := nonempty_Ioo.2 (by norm_num)
  have hS₀ := sSup_image_abs_iteratedDeriv_smoothedIndicator_nonneg 1 l hne (fun z ↦ z + a)
  have hsub : sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) ''
      Ioo 0 (3 / 2)) ≤
        sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) '' Metric.ball a 2) := by
    refine csSup_le_csSup (bddAbove_image_abs_iteratedDeriv_smoothedIndicator 1 l _ fun z ↦ z)
      (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + a, ?_, rfl⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [abs_sub_comm]
  calc |smoothedIndicator l (x + a) - smoothedIndicator l ((x + y) / 2 + a)|
    _ ≤ ((x + y) / 2 - x) *
        sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) '' Ioo 0 (3 / 2)) :=
      (abs_smoothedIndicator_sub_le_integral l a hu).trans
        (integral_abs_iteratedDeriv_le_mul_sSup l a hu fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    _ ≤ 1 * sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) (z + a)|) ''
          Ioo 0 (3 / 2)) := by
      gcongr
      linarith
    _ ≤ _ := by rwa [one_mul]

/-- **The estimate below (4.111)** for the right interval of `M_n`: for `x ∈ ]0, 1[` and
`y ∈ ]1, 2[`,
`|2⁻ʲ f_l^(j) ((x + y) / 2 + n) - f_l^(j) (x + n)| ≤ 2 sup_{z ∈ B_2(n)} |f_l^(j) (z)|`. -/
theorem abs_iteratedDeriv_smoothedIndicator_sub_le_sSup_right (l a : ℝ) (j : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (1 : ℝ) 2) :
    |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
        iteratedDeriv j (smoothedIndicator l) (x + a)| ≤
      2 * sSup ((fun z ↦ |iteratedDeriv j (smoothedIndicator l) z|) '' Metric.ball a 2) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have h₁ := abs_iteratedDeriv_smoothedIndicator_le_sSup j l (s := Metric.ball a 2)
    (fun z ↦ z) (w := (x + y) / 2 + a)
    (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
  have h₂ := abs_iteratedDeriv_smoothedIndicator_le_sSup j l (s := Metric.ball a 2)
    (fun z ↦ z) (w := x + a) (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
  have h₃ := abs_two_inv_pow_mul_sub_le_add j
    (iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a))
    (iteratedDeriv j (smoothedIndicator l) (x + a))
  linarith

/-- The double integral in **(4.112)** for the left interval of `M_n`: by equation (5.73),
`∫_{-1}^0 ∫_0^1 l ^ 2 / [1 + l (x - y)] ^ 2 dx dy = log (1 + l ^ 2 / (1 + 2 l)) ≤ log (1 + l)`. -/
theorem lintegral_Ioo_lintegral_Ioo_sq_div_one_add_mul_sq_le_left {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2) ≤ ENNReal.ofReal (Real.log (1 + l)) := by
  have h : ∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2) =
        ∫⁻ y in Icc (-1 : ℝ) 0, ∫⁻ x in Icc (0 : ℝ) 1,
          ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := (-1 : ℝ)) (b := 0))]
    exact lintegral_congr fun y ↦ setLIntegral_congr Ioo_ae_eq_Icc
  rw [h, lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq (by norm_num) le_rfl (by norm_num) hl]
  have e : (1 : ℝ) + l ^ 2 * (0 - -1) * (1 - 0) / ((1 + l * (0 - 0)) * (1 + l * (1 - -1))) =
      1 + l ^ 2 / (1 + 2 * l) := by
    ring
  rw [e]
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
  have h₂ : l ^ 2 / (1 + 2 * l) ≤ l := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The double integral in **(4.112)** for the right interval of `M_n`:
`∫_1^2 ∫_0^1 l ^ 2 / [1 + l (y - x)] ^ 2 dx dy ≤ log (1 + l)`. -/
theorem lintegral_Ioo_lintegral_Ioo_sq_div_one_add_mul_sq_le_right {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) ≤ ENNReal.ofReal (Real.log (1 + l)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (l ^ 2 / (1 + l * (p.1 - p.2)) ^ 2) := by
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h : ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (1 : ℝ) 2,
      ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) =
        ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Icc (1 : ℝ) 2,
          ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    exact lintegral_congr fun x ↦ setLIntegral_congr Ioo_ae_eq_Icc
  rw [h, lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq (by norm_num) le_rfl (by norm_num) hl]
  have e : (1 : ℝ) + l ^ 2 * (1 - 0) * (2 - 1) / ((1 + l * (1 - 1)) * (1 + l * (2 - 0))) =
      1 + l ^ 2 / (1 + 2 * l) := by
    ring
  rw [e]
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
  have h₂ : l ^ 2 / (1 + 2 * l) ≤ l := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Estimate (A.4) in the form in which it is used below: a bound for the sum over all integers
`n` of `(sup_{w ∈ B_r(n)} |f_l^(k) (w)|) ^ q`, as an extended nonnegative real number. -/
private theorem exists_forall_tsum_ofReal_sSup_rpow_le {k : ℕ} (hk : k ≠ 0) {q : ℝ}
    (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, ∑' n : ℤ, ENNReal.ofReal (sSup ((fun w ↦
      |iteratedDeriv k (smoothedIndicator l) w|) '' Metric.ball (n : ℝ) r)) ^ q ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_sSup_abs_iteratedDeriv_smoothedIndicator_rpow_le hk hq hr
  refine ⟨max C 0, le_max_right _ _, fun l ↦ ?_⟩
  obtain ⟨hs, hle⟩ := hC l
  have hS₀ : ∀ n : ℤ, 0 ≤ sSup ((fun w ↦ |iteratedDeriv k (smoothedIndicator l) w|) ''
      Metric.ball (n : ℝ) r) := fun n ↦
    sSup_image_abs_iteratedDeriv_smoothedIndicator_nonneg k l (Metric.nonempty_ball.2 hr)
      fun w ↦ w
  calc ∑' n : ℤ, ENNReal.ofReal (sSup ((fun w ↦
        |iteratedDeriv k (smoothedIndicator l) w|) '' Metric.ball (n : ℝ) r)) ^ q
    _ = ∑' n : ℤ, ENNReal.ofReal (sSup ((fun w ↦
          |iteratedDeriv k (smoothedIndicator l) w|) '' Metric.ball (n : ℝ) r) ^ q) :=
      tsum_congr fun n ↦ ENNReal.ofReal_rpow_of_nonneg (hS₀ n) hq.le
    _ = ENNReal.ofReal (∑' n : ℤ, sSup ((fun w ↦
          |iteratedDeriv k (smoothedIndicator l) w|) '' Metric.ball (n : ℝ) r) ^ q) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ rpow_nonneg (hS₀ n) q) hs).symm
    _ ≤ ENNReal.ofReal (max C 0) := ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))

/-- Estimate (A.4) for the sum over the even integers `n = 2 k`, as an extended nonnegative real
number. -/
private theorem exists_forall_tsum_ofReal_sSup_two_mul_rpow_le {k : ℕ} (hk : k ≠ 0) {q : ℝ}
    (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, ∑' n : ℤ, ENNReal.ofReal (sSup ((fun w ↦
      |iteratedDeriv k (smoothedIndicator l) w|) '' Metric.ball (2 * n : ℝ) r)) ^ q ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC₀, hC⟩ := exists_forall_tsum_ofReal_sSup_rpow_le hk hq hr
  refine ⟨C, hC₀, fun l ↦ le_trans (le_of_eq ?_)
    ((tsum_comp_le_tsum_of_injective (mul_right_injective₀ (two_ne_zero' ℤ)) _).trans (hC l))⟩
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- The estimate **(4.110) ≤ (4.112)** for a single interval `[n, n + 1]` and the left interval
of `M_n`: by (4.111) and the estimate below it, the `j`-th term of (4.110) is at most the
`q / 2`-th power of the double integral of `l ^ 2 / [1 + l (x - y)] ^ 2` times
`(sup_{B_1(n)} |f_l'|) ^ (q / 2)` for `j = 0` and `(2 sup_{B_1(n)} |f_l^(j)|) ^ (q / 2)` for
`1 ≤ j ≤ J`. -/
theorem sum_rpow_lintegral_le_mul_left (l a : ℝ) (J : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∑ j ∈ Finset.range (J + 1), (∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
            iteratedDeriv j (smoothedIndicator l) (x + a)|)) ^ (q / 2) ≤
      (∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2)) ^ (q / 2) *
        (ENNReal.ofReal (sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) ''
            Metric.ball a 1)) ^ (q / 2) +
          ∑ j ∈ Finset.range J, ENNReal.ofReal (2 * sSup ((fun z ↦
            |iteratedDeriv (j + 1) (smoothedIndicator l) z|) '' Metric.ball a 1)) ^ (q / 2)) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  have key : ∀ (D : ℝ → ℝ → ℝ) (S : ℝ),
      (∀ y ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ Ioo (0 : ℝ) 1, |D x y| ≤ S) →
      (∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2 * |D x y|)) ^ (q / 2) ≤
      (∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2)) ^ (q / 2) *
        ENNReal.ofReal S ^ (q / 2) := by
    intro D S hD
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq₂]
    refine ENNReal.rpow_le_rpow ?_ hq₂
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hD y hy x hx) (by positivity))
  rw [Finset.sum_range_succ', add_comm, mul_add, Finset.mul_sum]
  refine add_le_add (key _ _ fun y hy x hx ↦ ?_)
    (Finset.sum_le_sum fun j _ ↦ key _ _ fun y hy x hx ↦ ?_)
  · have h := abs_smoothedIndicator_sub_le_sSup_left l a hx hy
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    exact h.1.trans (h.2.1.trans h.2.2)
  · have h := abs_iteratedDeriv_smoothedIndicator_sub_le_sSup_left l a (j + 1) hx hy
    exact h.1.trans (h.2.1.trans h.2.2)

/-- The estimate **(4.110) ≤ (4.112)** for a single interval `[n, n + 1]` and the right interval
of `M_n`, with the suprema over the balls `B_2(n)`. -/
theorem sum_rpow_lintegral_le_mul_right (l a : ℝ) (J : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∑ j ∈ Finset.range (J + 1), (∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + a) -
            iteratedDeriv j (smoothedIndicator l) (x + a)|)) ^ (q / 2) ≤
      (∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2)) ^ (q / 2) *
        (ENNReal.ofReal (sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) ''
            Metric.ball a 2)) ^ (q / 2) +
          ∑ j ∈ Finset.range J, ENNReal.ofReal (2 * sSup ((fun z ↦
            |iteratedDeriv (j + 1) (smoothedIndicator l) z|) '' Metric.ball a 2)) ^ (q / 2)) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  have key : ∀ (D : ℝ → ℝ → ℝ) (S : ℝ),
      (∀ y ∈ Ioo (1 : ℝ) 2, ∀ x ∈ Ioo (0 : ℝ) 1, |D x y| ≤ S) →
      (∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2 * |D x y|)) ^ (q / 2) ≤
      (∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2)) ^ (q / 2) *
        ENNReal.ofReal S ^ (q / 2) := by
    intro D S hD
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq₂]
    refine ENNReal.rpow_le_rpow ?_ hq₂
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hD y hy x hx) (by positivity))
  rw [Finset.sum_range_succ', add_comm, mul_add, Finset.mul_sum]
  refine add_le_add (key _ _ fun y hy x hx ↦ ?_)
    (Finset.sum_le_sum fun j _ ↦ key _ _ fun y hy x hx ↦ ?_)
  · simp only [pow_zero, one_mul, iteratedDeriv_zero]
    exact abs_smoothedIndicator_sub_le_sSup_right l a hx hy
  · exact abs_iteratedDeriv_smoothedIndicator_sub_le_sSup_right l a (j + 1) hx hy

/-- The common form of the two sums **(4.112)** over the blocks: if the double integral is at
most `log (1 + l)`, then the sum over the blocks `n = 2 k` of the bounds of
`sum_rpow_lintegral_le_mul_left` and `sum_rpow_lintegral_le_mul_right` is at most a constant
times `(log (1 + l)) ^ (q / 2)`, by (A.4). -/
private theorem exists_forall_tsum_mul_le (J : ℕ) {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (I : ℝ≥0∞), I ≤ ENNReal.ofReal (Real.log (1 + l)) → 0 ≤ l →
      ∑' k : ℤ, I ^ (q / 2) *
        (ENNReal.ofReal (sSup ((fun z ↦ |iteratedDeriv 1 (smoothedIndicator l) z|) ''
            Metric.ball (2 * k : ℝ) r)) ^ (q / 2) +
          ∑ j ∈ Finset.range J, ENNReal.ofReal (2 * sSup ((fun z ↦
            |iteratedDeriv (j + 1) (smoothedIndicator l) z|) '' Metric.ball (2 * k : ℝ) r)) ^
              (q / 2)) ≤
        ENNReal.ofReal (C * Real.log (1 + l) ^ (q / 2)) := by
  have hq₂ : 0 < q / 2 := by positivity
  choose C hC₀ hC using fun j : ℕ ↦
    exists_forall_tsum_ofReal_sSup_two_mul_rpow_le (Nat.succ_ne_zero j) hq₂ hr
  refine ⟨C 0 + ∑ j ∈ Finset.range J, 2 ^ (q / 2) * C j,
    add_nonneg (hC₀ 0) (Finset.sum_nonneg fun j _ ↦ by have := hC₀ j; positivity),
    fun l I hI hl ↦ ?_⟩
  have hlog : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
  rw [ENNReal.tsum_mul_left, tsum_add,
    Summable.tsum_finsetSum fun j _ ↦ CompleteLattice.summable]
  calc I ^ (q / 2) * (∑' k : ℤ, ENNReal.ofReal (sSup ((fun z ↦
        |iteratedDeriv 1 (smoothedIndicator l) z|) '' Metric.ball (2 * k : ℝ) r)) ^ (q / 2) +
      ∑ j ∈ Finset.range J, ∑' k : ℤ, ENNReal.ofReal (2 * sSup ((fun z ↦
        |iteratedDeriv (j + 1) (smoothedIndicator l) z|) '' Metric.ball (2 * k : ℝ) r)) ^
          (q / 2))
    _ ≤ ENNReal.ofReal (Real.log (1 + l)) ^ (q / 2) * (ENNReal.ofReal (C 0) +
        ∑ j ∈ Finset.range J, ENNReal.ofReal (2 ^ (q / 2)) * ENNReal.ofReal (C j)) := by
      gcongr with j hj
      · exact hC 0 l
      · calc ∑' k : ℤ, ENNReal.ofReal (2 * sSup ((fun z ↦
              |iteratedDeriv (j + 1) (smoothedIndicator l) z|) '' Metric.ball (2 * k : ℝ) r)) ^
                (q / 2)
          _ = ∑' k : ℤ, ENNReal.ofReal (2 ^ (q / 2)) * ENNReal.ofReal (sSup ((fun z ↦
              |iteratedDeriv (j + 1) (smoothedIndicator l) z|) '' Metric.ball (2 * k : ℝ) r)) ^
                (q / 2) := by
            refine tsum_congr fun k ↦ ?_
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hq₂.le,
              ENNReal.ofReal_rpow_of_nonneg zero_le_two hq₂.le]
          _ ≤ ENNReal.ofReal (2 ^ (q / 2)) * ENNReal.ofReal (C j) := by
            rw [ENNReal.tsum_mul_left]
            gcongr
            exact hC j l
    _ = ENNReal.ofReal ((C 0 + ∑ j ∈ Finset.range J, 2 ^ (q / 2) * C j) *
          Real.log (1 + l) ^ (q / 2)) := by
      have h₁ : ∀ j ∈ Finset.range J, 0 ≤ 2 ^ (q / 2) * C j := fun j _ ↦ by
        have := hC₀ j
        positivity
      rw [ENNReal.ofReal_rpow_of_nonneg hlog hq₂.le, mul_comm,
        ENNReal.ofReal_mul (add_nonneg (hC₀ 0) (Finset.sum_nonneg h₁)),
        ENNReal.ofReal_add (hC₀ 0) (Finset.sum_nonneg h₁), ENNReal.ofReal_sum_of_nonneg h₁]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity)]

/-- **Estimate (4.112)** for the left intervals of the sets `M_n`, `n = 2 k`: the sum over `k` and
over `j ≤ J` of the terms (4.110) is at most `C (log (1 + l)) ^ (q / 2)`. The double integral
is at most `log (1 + l)`, and the sums of the suprema are bounded by (A.4). -/
theorem exists_forall_tsum_sum_rpow_lintegral_le_left (J : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l →
      ∑' k : ℤ, ∑ j ∈ Finset.range (J + 1), (∫⁻ y in Ioo (-1 : ℝ) 0, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (x - y)) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + 2 * k) -
            iteratedDeriv j (smoothedIndicator l) (x + 2 * k)|)) ^ (q / 2) ≤
        ENNReal.ofReal (C * Real.log (1 + l) ^ (q / 2)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_forall_tsum_mul_le J hq one_pos
  exact ⟨C, hC₀, fun l hl ↦ (tsum_le_tsum fun k ↦ sum_rpow_lintegral_le_mul_left l _ J hq.le).trans
    (hC l _ (lintegral_Ioo_lintegral_Ioo_sq_div_one_add_mul_sq_le_left hl) hl)⟩

/-- **Estimate (4.112)** for the right intervals of the sets `M_n`, `n = 2 k`. -/
theorem exists_forall_tsum_sum_rpow_lintegral_le_right (J : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l →
      ∑' k : ℤ, ∑ j ∈ Finset.range (J + 1), (∫⁻ y in Ioo (1 : ℝ) 2, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2 *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2 + 2 * k) -
            iteratedDeriv j (smoothedIndicator l) (x + 2 * k)|)) ^ (q / 2) ≤
        ENNReal.ofReal (C * Real.log (1 + l) ^ (q / 2)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_forall_tsum_mul_le J hq two_pos
  exact ⟨C, hC₀, fun l hl ↦
    (tsum_le_tsum fun k ↦ sum_rpow_lintegral_le_mul_right l _ J hq.le).trans
      (hC l _ (lintegral_Ioo_lintegral_Ioo_sq_div_one_add_mul_sq_le_right hl) hl)⟩

/-! ### The contribution (4.109) of the other gaps -/

/-- The first part of **(4.113)**: a point `x` of the interval `[n, n + 1]`, `n = 2 k`, and a
point `y ∈ Γᶜ \ M_n` have distance at least `2`. -/
theorem two_le_abs_sub_of_mem_compl_bandSet_diff (k : ℤ) {x y : ℝ}
    (hx : x ∈ Icc (2 * k : ℝ) (2 * k + 1))
    (hy : y ∈ bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2))) :
    2 ≤ |x - y| := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hyΓ, hyM⟩ := hy
  have hn : ∀ n : ℤ, ¬(2 * (n : ℝ) ≤ y ∧ y ≤ 2 * n + 1) := fun n h ↦
    hyΓ (mem_bandSet.2 ⟨n, h⟩)
  have h₁ := hn (k - 1)
  have h₂ := hn k
  have h₃ := hn (k + 1)
  push_cast at h₁ h₃
  simp only [not_and_or, not_le] at h₁ h₂ h₃
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hyM
  obtain ⟨hM₁, hM₂⟩ := hyM
  rw [le_abs]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    rcases hM₁ with hM₁ | hM₁ <;> rcases hM₂ with hM₂ | hM₂ <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr (by linarith)

/-- **Estimate (4.113)**: if `|x - y| ≥ 2`, then
`l ^ 2 / (1 + l |x - y|) ^ 2 ≤ 1 / |x - y| ^ 2 ≤ 1`. -/
theorem sq_div_one_add_mul_abs_sq_le {l x y : ℝ} (hl : 0 ≤ l) (h : 2 ≤ |x - y|) :
    l ^ 2 / (1 + l * |x - y|) ^ 2 ≤ 1 / |x - y| ^ 2 ∧ 1 / |x - y| ^ 2 ≤ 1 := by
  have hd : 0 < |x - y| := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_nonneg hl hd.le]
  · rw [div_le_one (by positivity)]
    nlinarith

private theorem measurable_exp_mul_abs_sub (l : ℝ) (j : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-(p.2 - p.1) ^ 2 / 4) *
      |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((p.2 + p.1) / 2) -
        iteratedDeriv j (smoothedIndicator l) p.2|) := by
  have := measurable_iteratedDeriv_smoothedIndicator j l
  fun_prop

/-- **The contribution (4.109) leads to (4.114)**: by (4.113), after the integral over
`y ∈ Γᶜ \ M_n` has been extended to the real line, the substitution `y = x + 2 t` shows that the
integral in (4.109) is at most `2` times the integral
`∫_n^{n+1} ∫_ℝ e ^ {-t ^ 2} |2⁻ʲ f_l^(j) (x + t) - f_l^(j) (x)| dt dx` of (4.114); here
`n = 2 k`. -/
theorem lintegral_compl_bandSet_diff_le (l : ℝ) (hl : 0 ≤ l) (j : ℕ) (k : ℤ) :
    ∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
        ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
          ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|) ≤
      ENNReal.ofReal 2 * ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ∫⁻ y,
        ENNReal.ofReal (exp (-y ^ 2) *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
            iteratedDeriv j (smoothedIndicator l) x|) := by
  have hS : MeasurableSet (bandSetᶜ \
      (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2))) :=
    measurableSet_bandSet.compl.diff (measurableSet_Ioo.union measurableSet_Ioo)
  calc ∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
        ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
          ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|)
    _ ≤ ∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
        ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ENNReal.ofReal (exp (-(x - y) ^ 2 / 4) *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x|) := by
      refine setLIntegral_mono' hS fun y hy ↦ setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (sq_div_one_add_mul_abs_sq_le hl
        (two_le_abs_sub_of_mem_compl_bandSet_diff k hx hy))
      have h' : l ^ 2 / (1 + l * |x - y|) ^ 2 ≤ 1 := h.1.trans h.2
      calc l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|
        _ = l ^ 2 / (1 + l * |x - y|) ^ 2 * (exp (-(x - y) ^ 2 / 4) *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|) := by ring
        _ ≤ 1 * (exp (-(x - y) ^ 2 / 4) *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|) := by gcongr
        _ = _ := one_mul _
    _ ≤ ∫⁻ y, ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ENNReal.ofReal (exp (-(x - y) ^ 2 / 4) *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x|) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ∫⁻ y, ENNReal.ofReal (exp (-(x - y) ^ 2 / 4) *
          |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
            iteratedDeriv j (smoothedIndicator l) x|) :=
      lintegral_lintegral_swap (measurable_exp_mul_abs_sub l j).aemeasurable
    _ = ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1), ENNReal.ofReal 2 * ∫⁻ y,
          ENNReal.ofReal (exp (-y ^ 2) *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
              iteratedDeriv j (smoothedIndicator l) x|) := by
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_eq_ofReal_two_mul_lintegral _ x]
      congr 1
      refine lintegral_congr fun t ↦ ?_
      have e₁ : -(x - (x + 2 * t)) ^ 2 / 4 = -t ^ 2 := by ring
      have e₂ : (x + (x + 2 * t)) / 2 = x + t := by ring
      rw [e₁, e₂]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The case `j = 0` of (4.114): estimates (4.115) to (4.119) -/

/-- **Inequality (4.115)**: the triangle inequality with the indicator function `1_{[-l, l]}`. -/
theorem abs_smoothedIndicator_add_sub_le (l x y : ℝ) :
    |smoothedIndicator l (x + y) - smoothedIndicator l x| ≤
      |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)| +
        |(Icc (-l) l).indicator 1 (x + y) - (Icc (-l) l).indicator 1 x| +
          |(Icc (-l) l).indicator 1 x - smoothedIndicator l x| :=
  (abs_sub_le _ ((Icc (-l) l).indicator (1 : ℝ → ℝ) x) _).trans
    (add_le_add_left (abs_sub_le _ _ _) _)

/-- **Inequality (4.116)** for `y > 0`:
`|1_{[-l, l]} (x + y) - 1_{[-l, l]} (x)| ≤ 1_{[-l - y, -l]} (x) + 1_{[l - y, l]} (x)`. -/
theorem abs_indicator_Icc_add_sub_le_of_pos (l x : ℝ) {y : ℝ} (hy : 0 < y) :
    |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x| ≤
      (Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x := by
  have h₁ : 0 ≤ (Icc (-l - y) (-l)).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h₂ : 0 ≤ (Icc (l - y) l).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  by_cases hxy : x + y ∈ Icc (-l) l <;> by_cases hx : x ∈ Icc (-l) l
  · rw [indicator_of_mem hxy, indicator_of_mem hx, Pi.one_apply, Pi.one_apply, sub_self,
      abs_zero]
    exact add_nonneg h₁ h₂
  · have hx' : x ∈ Icc (-l - y) (-l) := by
      simp only [mem_Icc, not_and_or, not_le] at hx hxy ⊢
      rcases hx with hx | hx
      · exact ⟨by linarith [hxy.1], hx.le⟩
      · linarith [hxy.2]
    rw [indicator_of_mem hxy, indicator_of_notMem hx, indicator_of_mem hx', Pi.one_apply,
      Pi.one_apply, sub_zero, abs_one]
    linarith
  · have hx' : x ∈ Icc (l - y) l := by
      simp only [mem_Icc, not_and_or, not_le] at hxy hx ⊢
      rcases hxy with hxy | hxy
      · linarith [hx.1]
      · exact ⟨by linarith, hx.2⟩
    rw [indicator_of_notMem hxy, indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply,
      zero_sub, abs_neg, abs_one]
    linarith
  · rw [indicator_of_notMem hxy, indicator_of_notMem hx, sub_self, abs_zero]
    exact add_nonneg h₁ h₂

/-- **Inequality (4.116)** for `y < 0`:
`|1_{[-l, l]} (x + y) - 1_{[-l, l]} (x)| ≤ 1_{[-l, -l - y]} (x) + 1_{[l, l - y]} (x)`. -/
theorem abs_indicator_Icc_add_sub_le_of_neg (l x : ℝ) {y : ℝ} (hy : y < 0) :
    |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x| ≤
      (Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x := by
  have h₁ : 0 ≤ (Icc (-l) (-l - y)).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h₂ : 0 ≤ (Icc l (l - y)).indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  by_cases hxy : x + y ∈ Icc (-l) l <;> by_cases hx : x ∈ Icc (-l) l
  · rw [indicator_of_mem hxy, indicator_of_mem hx, Pi.one_apply, Pi.one_apply, sub_self,
      abs_zero]
    exact add_nonneg h₁ h₂
  · have hx' : x ∈ Icc l (l - y) := by
      simp only [mem_Icc, not_and_or, not_le] at hx hxy ⊢
      rcases hx with hx | hx
      · linarith [hxy.1]
      · exact ⟨hx.le, by linarith [hxy.2]⟩
    rw [indicator_of_mem hxy, indicator_of_notMem hx, indicator_of_mem hx', Pi.one_apply,
      Pi.one_apply, sub_zero, abs_one]
    linarith
  · have hx' : x ∈ Icc (-l) (-l - y) := by
      simp only [mem_Icc, not_and_or, not_le] at hxy hx ⊢
      rcases hxy with hxy | hxy
      · exact ⟨hx.1, by linarith⟩
      · linarith [hx.2]
    rw [indicator_of_notMem hxy, indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply,
      zero_sub, abs_neg, abs_one]
    linarith
  · rw [indicator_of_notMem hxy, indicator_of_notMem hx, sub_self, abs_zero]
    exact add_nonneg h₁ h₂

/-- The equality case of (4.116) for `y > 0`, corrected: for `0 < y < 2 l`,
`|1_{[-l, l]} (x + y) - 1_{[-l, l]} (x)| = 1_{[-l - y, -l[} (x) + 1_{]l - y, l]} (x)`. With the
closed intervals of (4.116) the equality fails at the endpoints `x = -l` and `x = l - y`, see
`abs_indicator_Icc_add_sub_ne`. -/
theorem abs_indicator_Icc_add_sub_eq_of_pos {l x y : ℝ} (hy : 0 < y) (hyl : y < 2 * l) :
    |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x| =
      (Ico (-l - y) (-l)).indicator 1 x + (Ioc (l - y) l).indicator 1 x := by
  rcases lt_or_ge x (-l - y) with h₁ | h₁
  · have a₁ : x + y ∉ Icc (-l) l := fun h ↦ by linarith [h.1]
    have a₂ : x ∉ Icc (-l) l := fun h ↦ by linarith [h.1]
    have a₃ : x ∉ Ico (-l - y) (-l) := fun h ↦ by linarith [h.1]
    have a₄ : x ∉ Ioc (l - y) l := fun h ↦ by linarith [h.1]
    rw [indicator_of_notMem a₁, indicator_of_notMem a₂, indicator_of_notMem a₃,
      indicator_of_notMem a₄]
    norm_num
  rcases lt_or_ge x (-l) with h₂ | h₂
  · have a₁ : x + y ∈ Icc (-l) l := ⟨by linarith, by linarith⟩
    have a₂ : x ∉ Icc (-l) l := fun h ↦ by linarith [h.1]
    have a₃ : x ∈ Ico (-l - y) (-l) := ⟨h₁, h₂⟩
    have a₄ : x ∉ Ioc (l - y) l := fun h ↦ by linarith [h.1]
    rw [indicator_of_mem a₁, indicator_of_notMem a₂, indicator_of_mem a₃,
      indicator_of_notMem a₄]
    norm_num
  rcases le_or_gt x (l - y) with h₃ | h₃
  · have a₁ : x + y ∈ Icc (-l) l := ⟨by linarith, by linarith⟩
    have a₂ : x ∈ Icc (-l) l := ⟨h₂, by linarith⟩
    have a₃ : x ∉ Ico (-l - y) (-l) := fun h ↦ by linarith [h.2]
    have a₄ : x ∉ Ioc (l - y) l := fun h ↦ by linarith [h.1]
    rw [indicator_of_mem a₁, indicator_of_mem a₂, indicator_of_notMem a₃,
      indicator_of_notMem a₄]
    norm_num
  rcases le_or_gt x l with h₄ | h₄
  · have a₁ : x + y ∉ Icc (-l) l := fun h ↦ by linarith [h.2]
    have a₂ : x ∈ Icc (-l) l := ⟨h₂, h₄⟩
    have a₃ : x ∉ Ico (-l - y) (-l) := fun h ↦ by linarith [h.2]
    have a₄ : x ∈ Ioc (l - y) l := ⟨h₃, h₄⟩
    rw [indicator_of_notMem a₁, indicator_of_mem a₂, indicator_of_notMem a₃,
      indicator_of_mem a₄]
    norm_num
  · have a₁ : x + y ∉ Icc (-l) l := fun h ↦ by linarith [h.2]
    have a₂ : x ∉ Icc (-l) l := fun h ↦ by linarith [h.2]
    have a₃ : x ∉ Ico (-l - y) (-l) := fun h ↦ by linarith [h.2]
    have a₄ : x ∉ Ioc (l - y) l := fun h ↦ by linarith [h.2]
    rw [indicator_of_notMem a₁, indicator_of_notMem a₂, indicator_of_notMem a₃,
      indicator_of_notMem a₄]
    norm_num

/-- The equality claimed after (4.116) does not hold as printed: for `l = 1`, `y = 1` and
`x = -1` the left-hand side of (4.116) vanishes, whereas the right-hand side is `1`. -/
theorem abs_indicator_Icc_add_sub_ne :
    |(Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (-1 + 1) - (Icc (-1 : ℝ) 1).indicator 1 (-1)| ≠
      (Icc (-1 - 1 : ℝ) (-1)).indicator 1 (-1) + (Icc (1 - 1 : ℝ) 1).indicator 1 (-1) := by
  norm_num [indicator_apply]

private theorem measurable_indicator_Icc_apply {α : Type*} [MeasurableSpace α] {f g h : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun p ↦ (Icc (f p) (g p)).indicator (1 : ℝ → ℝ) (h p) := by
  have e : (fun p ↦ (Icc (f p) (g p)).indicator (1 : ℝ → ℝ) (h p)) =
      {p | f p ≤ h p ∧ h p ≤ g p}.indicator 1 := by
    ext p
    simp only [indicator_apply, mem_Icc, mem_ofPred_eq, Pi.one_apply]
  rw [e]
  exact measurable_one.indicator ((measurableSet_le hf hh).inter (measurableSet_le hh hg))

private theorem lintegral_ofReal_exp_neg_sq : ∫⁻ y : ℝ, ENNReal.ofReal (exp (-y ^ 2)) =
    ENNReal.ofReal √π := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_sq
    (ae_of_all _ fun y ↦ (exp_pos _).le), integral_exp_neg_sq]

private theorem lintegral_ofReal_exp_neg_sq_div_two : ∫⁻ y : ℝ, ENNReal.ofReal (exp (-y ^ 2 / 2)) =
    ENNReal.ofReal √(2 * π) := by
  have h : ∀ y : ℝ, -y ^ 2 / 2 = -(1 / 2) * y ^ 2 := fun y ↦ by ring
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
    (ae_of_all _ fun y ↦ (exp_pos _).le), integral_gaussian]
  congr 2
  ring

/-- The double integral of the Gaussian `e ^ {-y ^ 2 / 2}` over `x ∈ [n, n + 1]` and `y` in any
set is at most `√(2 π)`. -/
private theorem lintegral_Icc_setLIntegral_exp_neg_sq_div_two_le (m : ℝ) (Y : Set ℝ) :
    ∫⁻ _ in Icc m (m + 1), ∫⁻ y in Y, ENNReal.ofReal (exp (-y ^ 2 / 2)) ≤
      ENNReal.ofReal √(2 * π) := by
  calc ∫⁻ _ in Icc m (m + 1), ∫⁻ y in Y, ENNReal.ofReal (exp (-y ^ 2 / 2))
    _ ≤ ∫⁻ _ in Icc m (m + 1), ENNReal.ofReal √(2 * π) :=
      lintegral_mono fun _ ↦ (setLIntegral_le_lintegral _ _).trans_eq
        lintegral_ofReal_exp_neg_sq_div_two
    _ = ENNReal.ofReal √(2 * π) := by
      rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- The trivial bound for the expressions in (4.117): the double integral of `e ^ {-y ^ 2}` times
an indicator function over `x ∈ [n, n + 1]` and `y` in any set is at most `√π`. -/
private theorem lintegral_Icc_setLIntegral_exp_neg_sq_mul_indicator_le (m : ℝ) (Y : Set ℝ)
    (I : ℝ → Set ℝ) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y in Y,
        ENNReal.ofReal (exp (-y ^ 2) * (I y).indicator 1 x) ≤ ENNReal.ofReal √π := by
  calc ∫⁻ x in Icc m (m + 1), ∫⁻ y in Y, ENNReal.ofReal (exp (-y ^ 2) * (I y).indicator 1 x)
    _ ≤ ∫⁻ _ in Icc m (m + 1), ENNReal.ofReal √π := by
      refine lintegral_mono fun x ↦ ?_
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [← lintegral_ofReal_exp_neg_sq]
      refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
      have h : (I y).indicator (1 : ℝ → ℝ) x ≤ 1 := by
        by_cases hx : x ∈ I y
        · rw [indicator_of_mem hx, Pi.one_apply]
        · rw [indicator_of_notMem hx]
          exact zero_le_one
      calc exp (-y ^ 2) * (I y).indicator 1 x ≤ exp (-y ^ 2) * 1 := by gcongr
        _ = exp (-y ^ 2) := mul_one _
    _ = ENNReal.ofReal √π := by
      rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- The vanishing statement after **(4.117)**: if `n > c`, then the double integral of
`e ^ {-y ^ 2} 1_{[c - y, c]} (x)` over `x ∈ [n, n + 1]` and `y > 0` vanishes. For `c = -l` and
`c = l` these are the two expressions on the right-hand side of (4.117). -/
theorem lintegral_exp_neg_sq_mul_indicator_Icc_sub_eq_zero {c m : ℝ} (hm : c < m) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (exp (-y ^ 2) * (Icc (c - y) c).indicator 1 x) = 0 := by
  calc ∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-y ^ 2) * (Icc (c - y) c).indicator 1 x)
    _ = ∫⁻ _ in Icc m (m + 1), 0 := setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      have h : ∀ y, (Icc (c - y) c).indicator (1 : ℝ → ℝ) x = 0 := fun y ↦
        indicator_of_notMem (fun h ↦ by linarith [h.2, hx.1]) _
      simp only [h, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    _ = 0 := lintegral_zero

/-- **Estimates (4.118) and (4.119)** for a single term: if `n ≤ c - 1`, then the indicator
function `1_{[c - y, c]} (x)`, `x ∈ [n, n + 1]`, vanishes unless `y ≥ c - n - 1`, and therefore
the double integral of `e ^ {-y ^ 2} 1_{[c - y, c]} (x)` over `x ∈ [n, n + 1]` and `y > 0` is at
most `e ^ {-(c - n - 1) ^ 2 / 2}` times the double integral of `e ^ {-y ^ 2 / 2}`. -/
theorem lintegral_exp_neg_sq_mul_indicator_Icc_sub_le {c m : ℝ} (hm : m ≤ c - 1) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-y ^ 2) * (Icc (c - y) c).indicator 1 x) ≤
      ENNReal.ofReal (exp (-(c - m - 1) ^ 2 / 2)) *
        ∫⁻ _ in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2 / 2)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : x ∈ Icc (c - y) c
  · rw [indicator_of_mem h, Pi.one_apply, mul_one, ← exp_add, exp_le_exp]
    have h₁ : c - m - 1 ≤ y := by linarith [h.1, hx.2]
    have h₂ : 0 ≤ c - m - 1 := by linarith
    nlinarith
  · rw [indicator_of_notMem h, mul_zero]
    positivity

/-- **Estimate (4.118)**: for `n ≤ l - 1`,
`[∫_n^{n+1} ∫_0^∞ e^{-y²} 1_{[l - y, l]}(x) dy dx]^{q/2}
  ≤ e^{-q (l - n - 1)² / 4} [∫_n^{n+1} ∫_0^∞ e^{-y²/2} dy dx]^{q/2}`. -/
theorem rpow_lintegral_exp_neg_sq_mul_indicator_Icc_sub_le (l : ℝ) {m : ℝ} (hm : m ≤ l - 1)
    {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-y ^ 2) * (Icc (l - y) l).indicator 1 x)) ^ (q / 2) ≤
      ENNReal.ofReal (exp (-(q * (l - m - 1) ^ 2 / 4))) *
        (∫⁻ _ in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2 / 2))) ^
          (q / 2) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  refine (ENNReal.rpow_le_rpow (lintegral_exp_neg_sq_mul_indicator_Icc_sub_le hm) hq₂).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂, ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hq₂,
    ← exp_mul]
  congr 3
  ring

/-- **Estimate (4.119)**: for `n ≤ -l - 1`,
`[∫_n^{n+1} ∫_0^∞ e^{-y²} 1_{[-l - y, -l]}(x) dy dx]^{q/2}
  ≤ e^{-q (l + n + 1)² / 4} [∫_n^{n+1} ∫_0^∞ e^{-y²/2} dy dx]^{q/2}`. -/
theorem rpow_lintegral_exp_neg_sq_mul_indicator_Icc_neg_sub_le (l : ℝ) {m : ℝ}
    (hm : m ≤ -l - 1) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-y ^ 2) * (Icc (-l - y) (-l)).indicator 1 x)) ^ (q / 2) ≤
      ENNReal.ofReal (exp (-(q * (l + m + 1) ^ 2 / 4))) *
        (∫⁻ _ in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2 / 2))) ^
          (q / 2) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  refine (ENNReal.rpow_le_rpow (lintegral_exp_neg_sq_mul_indicator_Icc_sub_le hm) hq₂).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂, ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hq₂,
    ← exp_mul]
  congr 3
  ring

/-- The analogue of the vanishing statement after (4.117) for `y < 0`: if `n + 1 < c`, then the
double integral of `e ^ {-y ^ 2} 1_{[c, c - y]} (x)` over `x ∈ [n, n + 1]` and `y < 0` vanishes. -/
theorem lintegral_exp_neg_sq_mul_indicator_Icc_sub_eq_zero_of_neg {c m : ℝ} (hm : m + 1 < c) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ),
      ENNReal.ofReal (exp (-y ^ 2) * (Icc c (c - y)).indicator 1 x) = 0 := by
  calc ∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ),
        ENNReal.ofReal (exp (-y ^ 2) * (Icc c (c - y)).indicator 1 x)
    _ = ∫⁻ _ in Icc m (m + 1), 0 := setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      have h : ∀ y, (Icc c (c - y)).indicator (1 : ℝ → ℝ) x = 0 := fun y ↦
        indicator_of_notMem (fun h ↦ by linarith [h.1, hx.2]) _
      simp only [h, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    _ = 0 := lintegral_zero

/-- The analogue of (4.118) and (4.119) for `y < 0`: if `n ≥ c`, then the indicator function
`1_{[c, c - y]} (x)`, `x ∈ [n, n + 1]`, vanishes unless `-y ≥ n - c`. -/
theorem lintegral_exp_neg_sq_mul_indicator_Icc_sub_le_of_neg {c m : ℝ} (hm : c ≤ m) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ),
        ENNReal.ofReal (exp (-y ^ 2) * (Icc c (c - y)).indicator 1 x) ≤
      ENNReal.ofReal (exp (-(m - c) ^ 2 / 2)) *
        ∫⁻ _ in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2 / 2)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Iio fun y hy ↦ ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : x ∈ Icc c (c - y)
  · rw [indicator_of_mem h, Pi.one_apply, mul_one, ← exp_add, exp_le_exp]
    have h₁ : m - c ≤ -y := by linarith [h.2, hx.1]
    have h₂ : 0 ≤ m - c := by linarith
    nlinarith
  · rw [indicator_of_notMem h, mul_zero]
    positivity

/-- A sum over the integers in which all terms but one are dominated by the terms of a second
sum. -/
private theorem tsum_le_add_tsum_of_ne {u v : ℤ → ℝ≥0∞} {K : ℝ≥0∞} (m₀ : ℤ) (h₀ : u m₀ ≤ K)
    (h : ∀ m, m ≠ m₀ → u m ≤ v m) : ∑' m, u m ≤ K + ∑' m, v m := by
  calc ∑' m, u m
    _ ≤ ∑' m, ((if m = m₀ then K else 0) + v m) := by
      refine tsum_le_tsum fun m ↦ ?_
      by_cases hm : m = m₀
      · rw [ite_eq_left hm, hm]
        exact le_add_right h₀
      · rw [ite_eq_right hm, zero_add]
        exact h m hm
    _ = K + ∑' m, v m := by rw [tsum_add, tsum_ite_eq]

/-- A bound for Gaussian sums over the integers, as extended nonnegative real numbers, which is
uniform in the center. -/
private theorem exists_forall_tsum_ofReal_exp_neg_mul_sub_sq_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ∑' m : ℤ, ENNReal.ofReal (exp (-(κ * (m - a) ^ 2))) ≤
      ENNReal.ofReal C := by
  refine ⟨exp (2 * κ) * ∑' n : ℤ, exp (-(κ / 2 * n ^ 2)),
    mul_nonneg (exp_pos _).le (tsum_nonneg fun n ↦ (exp_pos _).le), fun a ↦ ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (exp_pos _).le)
    (summable_exp_neg_mul_int_sub_sq hκ a)]
  exact ENNReal.ofReal_le_ofReal (tsum_exp_neg_mul_int_sub_sq_le hκ a)

/-- **The sums over `n` in (4.118) and (4.119)**, with the distinction of cases of the thesis:
for every `c`, the sum over `n ∈ ℤ` of the `q / 2`-th powers of the double integrals of
`e ^ {-y ^ 2} 1_{[c - y, c]} (x)` over `x ∈ [n, n + 1]` and `y > 0` is bounded uniformly in `c`.
The terms with `n > c` vanish, the single term with `n ∈ ]c - 1, c]` is bounded trivially, and
the terms with `n ≤ c - 1` are estimated as in (4.118). For `c = l` and `c = -l` these are the
two sums (4.118) and (4.119). -/
theorem exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_indicator_Icc_sub_le {q : ℝ}
    (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (exp (-y ^ 2) * (Icc (c - y) c).indicator 1 x)) ^ (q / 2) ≤
        ENNReal.ofReal C := by
  have hq₂ : 0 < q / 2 := by positivity
  obtain ⟨G, hG₀, hG⟩ :=
    exists_forall_tsum_ofReal_exp_neg_mul_sub_sq_le (κ := q / 4) (by positivity)
  refine ⟨√π ^ (q / 2) + √(2 * π) ^ (q / 2) * G, by positivity, fun c ↦ ?_⟩
  refine (tsum_le_add_tsum_of_ne ⌊c⌋ (K := ENNReal.ofReal √π ^ (q / 2))
    (v := fun m : ℤ ↦ ENNReal.ofReal √(2 * π) ^ (q / 2) *
      ENNReal.ofReal (exp (-(q / 4 * (m - (c - 1)) ^ 2)))) ?_ fun m hm ↦ ?_).trans ?_
  · exact ENNReal.rpow_le_rpow (lintegral_Icc_setLIntegral_exp_neg_sq_mul_indicator_le _ _ _)
      hq₂.le
  · rcases lt_or_ge c m with hcm | hcm
    · rw [lintegral_exp_neg_sq_mul_indicator_Icc_sub_eq_zero hcm, ENNReal.zero_rpow_of_pos hq₂]
      exact zero_le
    · have h₁ : m ≤ ⌊c⌋ := Int.le_floor.2 hcm
      have h₂ : m + 1 ≤ ⌊c⌋ := by omega
      have h₃ : ((m + 1 : ℤ) : ℝ) ≤ c := Int.le_floor.1 h₂
      push_cast at h₃
      have h := lintegral_exp_neg_sq_mul_indicator_Icc_sub_le (c := c) (m := (m : ℝ))
        (by linarith)
      calc (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (exp (-y ^ 2) * (Icc (c - y) c).indicator 1 x)) ^ (q / 2)
        _ ≤ (ENNReal.ofReal (exp (-(c - m - 1) ^ 2 / 2)) * ENNReal.ofReal √(2 * π)) ^ (q / 2) :=
          ENNReal.rpow_le_rpow (h.trans (by
            gcongr
            exact lintegral_Icc_setLIntegral_exp_neg_sq_div_two_le _ _)) hq₂.le
        _ = ENNReal.ofReal √(2 * π) ^ (q / 2) *
            ENNReal.ofReal (exp (-(q / 4 * (m - (c - 1)) ^ 2))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂.le, mul_comm,
            ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hq₂.le, ← exp_mul]
          congr 3
          ring
  · rw [ENNReal.tsum_mul_left]
    calc ENNReal.ofReal √π ^ (q / 2) + ENNReal.ofReal √(2 * π) ^ (q / 2) *
          ∑' m : ℤ, ENNReal.ofReal (exp (-(q / 4 * (m - (c - 1)) ^ 2)))
      _ ≤ ENNReal.ofReal (√π ^ (q / 2)) + ENNReal.ofReal (√(2 * π) ^ (q / 2)) *
          ENNReal.ofReal G := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le]
        gcongr
        exact hG _
      _ = ENNReal.ofReal (√π ^ (q / 2) + √(2 * π) ^ (q / 2) * G) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

/-- The analogue of the sums (4.118) and (4.119) for `y < 0`, which the thesis treats
analogously: for every `c`, the sum over `n ∈ ℤ` of the `q / 2`-th powers of the double integrals
of `e ^ {-y ^ 2} 1_{[c, c - y]} (x)` over `x ∈ [n, n + 1]` and `y < 0` is bounded uniformly
in `c`. -/
theorem exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_indicator_Icc_sub_le_of_neg {q : ℝ}
    (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ),
      ENNReal.ofReal (exp (-y ^ 2) * (Icc c (c - y)).indicator 1 x)) ^ (q / 2) ≤
        ENNReal.ofReal C := by
  have hq₂ : 0 < q / 2 := by positivity
  obtain ⟨G, hG₀, hG⟩ :=
    exists_forall_tsum_ofReal_exp_neg_mul_sub_sq_le (κ := q / 4) (by positivity)
  refine ⟨√π ^ (q / 2) + √(2 * π) ^ (q / 2) * G, by positivity, fun c ↦ ?_⟩
  refine (tsum_le_add_tsum_of_ne (⌈c⌉ - 1) (K := ENNReal.ofReal √π ^ (q / 2))
    (v := fun m : ℤ ↦ ENNReal.ofReal √(2 * π) ^ (q / 2) *
      ENNReal.ofReal (exp (-(q / 4 * (m - c) ^ 2)))) ?_ fun m hm ↦ ?_).trans ?_
  · exact ENNReal.rpow_le_rpow (lintegral_Icc_setLIntegral_exp_neg_sq_mul_indicator_le _ _ _)
      hq₂.le
  · have hc₁ := Int.le_ceil c
    have hc₂ := Int.ceil_lt_add_one c
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have h₁ : m + 1 ≤ ⌈c⌉ - 1 := by omega
      have h₂ : ((m + 1 : ℤ) : ℝ) ≤ ((⌈c⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast h₁
      push_cast at h₂
      rw [lintegral_exp_neg_sq_mul_indicator_Icc_sub_eq_zero_of_neg (by linarith),
        ENNReal.zero_rpow_of_pos hq₂]
      exact zero_le
    · have h₁ : ⌈c⌉ ≤ m := by omega
      have h₂ : ((⌈c⌉ : ℤ) : ℝ) ≤ m := by exact_mod_cast h₁
      have h := lintegral_exp_neg_sq_mul_indicator_Icc_sub_le_of_neg (c := c) (m := (m : ℝ))
        (by linarith)
      calc (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ),
            ENNReal.ofReal (exp (-y ^ 2) * (Icc c (c - y)).indicator 1 x)) ^ (q / 2)
        _ ≤ (ENNReal.ofReal (exp (-(m - c) ^ 2 / 2)) * ENNReal.ofReal √(2 * π)) ^ (q / 2) :=
          ENNReal.rpow_le_rpow (h.trans (by
            gcongr
            exact lintegral_Icc_setLIntegral_exp_neg_sq_div_two_le _ _)) hq₂.le
        _ = ENNReal.ofReal √(2 * π) ^ (q / 2) *
            ENNReal.ofReal (exp (-(q / 4 * (m - c) ^ 2))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂.le, mul_comm,
            ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hq₂.le, ← exp_mul]
          congr 3
          ring
  · rw [ENNReal.tsum_mul_left]
    calc ENNReal.ofReal √π ^ (q / 2) + ENNReal.ofReal √(2 * π) ^ (q / 2) *
          ∑' m : ℤ, ENNReal.ofReal (exp (-(q / 4 * (m - c) ^ 2)))
      _ ≤ ENNReal.ofReal (√π ^ (q / 2)) + ENNReal.ofReal (√(2 * π) ^ (q / 2)) *
          ENNReal.ofReal G := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le]
        gcongr
        exact hG _
      _ = ENNReal.ofReal (√π ^ (q / 2) + √(2 * π) ^ (q / 2) * G) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

private theorem measurable_exp_neg_sq_mul_indicator_Icc {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (exp (-p.2 ^ 2) * (Icc (a p.2) (b p.2)).indicator 1 p.1) :=
  ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ exp (-p.2 ^ 2)).mul
    (measurable_indicator_Icc_apply (ha.comp measurable_snd) (hb.comp measurable_snd)
      measurable_fst))

private theorem measurable_exp_neg_sq_mul_indicator_Icc_right {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (x : ℝ) :
    Measurable fun y : ℝ ↦ ENNReal.ofReal (exp (-y ^ 2) * (Icc (a y) (b y)).indicator 1 x) :=
  ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun y : ℝ ↦ exp (-y ^ 2)).mul
    (measurable_indicator_Icc_apply ha hb measurable_const))

/-- **Inequality (4.117)**: by (4.105), the `q / 2`-th power of the double integral of
`e ^ {-y ^ 2} [1_{[-l - y, -l]} (x) + 1_{[l - y, l]} (x)]` over `x ∈ [n, n + 1]` and `y > 0` is at
most the sum of the `q / 2`-th powers of the double integrals of the two terms. -/
theorem rpow_lintegral_exp_neg_sq_mul_indicator_add_le (l m : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hq1 : q ≤ 2) :
    (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
        ((Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x))) ^ (q / 2) ≤
      (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (exp (-y ^ 2) * (Icc (-l - y) (-l)).indicator 1 x)) ^ (q / 2) +
        (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (exp (-y ^ 2) * (Icc (l - y) l).indicator 1 x)) ^ (q / 2) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_add_le_add_rpow _ _ hq₂ (by linarith))
  congr 1
  rw [← lintegral_add_left (Measurable.lintegral_prod_right'
    (measurable_exp_neg_sq_mul_indicator_Icc (a := fun y ↦ -l - y) (b := fun _ ↦ -l)
      (by fun_prop) (by fun_prop)))]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left (measurable_exp_neg_sq_mul_indicator_Icc_right
    (a := fun y ↦ -l - y) (b := fun _ ↦ -l) (by fun_prop) (by fun_prop) x)]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _))
    (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _)), mul_add]

/-- The analogue of **(4.117)** for `y < 0`. -/
theorem rpow_lintegral_exp_neg_sq_mul_indicator_add_le_of_neg (l m : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hq1 : q ≤ 2) :
    (∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
        ((Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x))) ^ (q / 2) ≤
      (∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ),
          ENNReal.ofReal (exp (-y ^ 2) * (Icc (-l) (-l - y)).indicator 1 x)) ^ (q / 2) +
        (∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ),
          ENNReal.ofReal (exp (-y ^ 2) * (Icc l (l - y)).indicator 1 x)) ^ (q / 2) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_add_le_add_rpow _ _ hq₂ (by linarith))
  congr 1
  rw [← lintegral_add_left (Measurable.lintegral_prod_right'
    (measurable_exp_neg_sq_mul_indicator_Icc (a := fun _ ↦ -l) (b := fun y ↦ -l - y)
      (by fun_prop) (by fun_prop)))]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left (measurable_exp_neg_sq_mul_indicator_Icc_right
    (a := fun _ ↦ -l) (b := fun y ↦ -l - y) (by fun_prop) (by fun_prop) x)]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _))
    (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _)), mul_add]

private theorem measurable_exp_neg_sq_mul_abs_sub_indicator (l : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-p.2 ^ 2) *
      |smoothedIndicator l (p.1 + p.2) - (Icc (-l) l).indicator 1 (p.1 + p.2)|) := by
  have h₁ : Measurable fun t : ℝ ↦ |smoothedIndicator l t - (Icc (-l) l).indicator 1 t| :=
    ((continuous_smoothedIndicator l).measurable.sub
      (measurable_one.indicator measurableSet_Icc)).abs
  exact ENNReal.measurable_ofReal.comp
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ exp (-p.2 ^ 2)).mul
      (h₁.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2)))

private theorem measurable_exp_neg_sq_mul_abs_indicator_sub (l : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-p.2 ^ 2) *
      |(Icc (-l) l).indicator 1 p.1 - smoothedIndicator l p.1|) := by
  have h₁ : Measurable fun t : ℝ ↦ |(Icc (-l) l).indicator 1 t - smoothedIndicator l t| :=
    ((measurable_one.indicator measurableSet_Icc).sub
      (continuous_smoothedIndicator l).measurable).abs
  exact ENNReal.measurable_ofReal.comp
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ exp (-p.2 ^ 2)).mul (h₁.comp measurable_fst))

/-- **Inequalities (4.115) and (4.116)**, integrated: the `q / 2`-th power of the integral of
(4.114) for `j = 0` is at most the sum of the `q / 2`-th powers of the integrals of the first and
the third term of (4.115) and of the integrals of the right-hand sides of (4.116) for `y > 0` and
for `y < 0`. -/
theorem rpow_lintegral_exp_neg_sq_mul_abs_smoothedIndicator_sub_le (l m : ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 2) :
    (∫⁻ x in Icc m (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
        |smoothedIndicator l (x + y) - smoothedIndicator l x|)) ^ (q / 2) ≤
      (∫⁻ x in Icc m (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
          |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|)) ^ (q / 2) +
        (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
          ((Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x))) ^ (q / 2) +
        (∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
          ((Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x))) ^ (q / 2) +
        (∫⁻ x in Icc m (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
          |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|)) ^ (q / 2) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  have hq₂' : q / 2 ≤ 1 := by linarith
  -- the integrands
  set a : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (exp (-y ^ 2) *
    |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) with ha
  set b : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (exp (-y ^ 2) *
    ((Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x)) with hb
  set b' : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (exp (-y ^ 2) *
    ((Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x)) with hb'
  set c : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (exp (-y ^ 2) *
    |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|) with hc
  have hma : Measurable (Function.uncurry a) := measurable_exp_neg_sq_mul_abs_sub_indicator l
  have hmb : Measurable (Function.uncurry b) := by
    have e : Function.uncurry b = fun p : ℝ × ℝ ↦
        ENNReal.ofReal (exp (-p.2 ^ 2) * (Icc (-l - p.2) (-l)).indicator 1 p.1) +
          ENNReal.ofReal (exp (-p.2 ^ 2) * (Icc (l - p.2) l).indicator 1 p.1) := by
      ext p
      simp only [Function.uncurry, hb]
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _))
        (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _))]
    rw [e]
    exact (measurable_exp_neg_sq_mul_indicator_Icc (a := fun y ↦ -l - y) (b := fun _ ↦ -l)
      (by fun_prop) (by fun_prop)).add (measurable_exp_neg_sq_mul_indicator_Icc
        (a := fun y ↦ l - y) (b := fun _ ↦ l) (by fun_prop) (by fun_prop))
  have hmb' : Measurable (Function.uncurry b') := by
    have e : Function.uncurry b' = fun p : ℝ × ℝ ↦
        ENNReal.ofReal (exp (-p.2 ^ 2) * (Icc (-l) (-l - p.2)).indicator 1 p.1) +
          ENNReal.ofReal (exp (-p.2 ^ 2) * (Icc l (l - p.2)).indicator 1 p.1) := by
      ext p
      simp only [Function.uncurry, hb']
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _))
        (mul_nonneg (exp_pos _).le (indicator_nonneg (by simp) _))]
    rw [e]
    exact (measurable_exp_neg_sq_mul_indicator_Icc (a := fun _ ↦ -l) (b := fun y ↦ -l - y)
      (by fun_prop) (by fun_prop)).add (measurable_exp_neg_sq_mul_indicator_Icc
        (a := fun _ ↦ l) (b := fun y ↦ l - y) (by fun_prop) (by fun_prop))
  have hmc : Measurable (Function.uncurry c) := measurable_exp_neg_sq_mul_abs_indicator_sub l
  -- the pointwise estimate (4.115) together with (4.116)
  have hpt : ∀ x y, ENNReal.ofReal (exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - smoothedIndicator l x|) ≤
        a x y + (Ioi (0 : ℝ)).indicator (b x) y + (Iio (0 : ℝ)).indicator (b' x) y + c x y := by
    intro x y
    have h₁ := abs_smoothedIndicator_add_sub_le l x y
    have hE : 0 ≤ exp (-y ^ 2) := (exp_pos _).le
    have hI : ∀ s : Set ℝ, ∀ z : ℝ, 0 ≤ s.indicator (1 : ℝ → ℝ) z := fun s z ↦
      indicator_nonneg (by simp) z
    -- the middle term of (4.115)
    have hmid : ENNReal.ofReal (exp (-y ^ 2) *
        |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x|) ≤
          (Ioi (0 : ℝ)).indicator (b x) y + (Iio (0 : ℝ)).indicator (b' x) y := by
      rcases lt_trichotomy y 0 with hy | hy | hy
      · rw [indicator_of_notMem (by simp [hy.le] : y ∉ Ioi (0 : ℝ)),
          indicator_of_mem (by simpa using hy : y ∈ Iio (0 : ℝ)), zero_add, hb']
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (abs_indicator_Icc_add_sub_le_of_neg l x hy) hE)
      · rw [hy, add_zero, sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
      · rw [indicator_of_mem (by simpa using hy : y ∈ Ioi (0 : ℝ)),
          indicator_of_notMem (by simp [hy.le] : y ∉ Iio (0 : ℝ)), add_zero, hb]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (abs_indicator_Icc_add_sub_le_of_pos l x hy) hE)
    calc ENNReal.ofReal (exp (-y ^ 2) * |smoothedIndicator l (x + y) - smoothedIndicator l x|)
      _ ≤ ENNReal.ofReal (exp (-y ^ 2) *
            |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)| +
          exp (-y ^ 2) *
            |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x| +
          exp (-y ^ 2) * |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left h₁ hE
      _ = a x y + ENNReal.ofReal (exp (-y ^ 2) *
            |(Icc (-l) l).indicator (1 : ℝ → ℝ) (x + y) - (Icc (-l) l).indicator 1 x|) +
          c x y := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ a x y + ((Ioi (0 : ℝ)).indicator (b x) y + (Iio (0 : ℝ)).indicator (b' x) y) +
          c x y := by gcongr
      _ = _ := by ring
  -- integration over `y`
  have hy : ∀ x, ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - smoothedIndicator l x|) ≤
        (∫⁻ y, a x y) + (∫⁻ y in Ioi (0 : ℝ), b x y) + (∫⁻ y in Iio (0 : ℝ), b' x y) +
          ∫⁻ y, c x y := by
    intro x
    have hc' : Measurable (c x) := hmc.of_uncurry_left
    have hb₁ : Measurable ((Ioi (0 : ℝ)).indicator (b x)) :=
      (hmb.of_uncurry_left).indicator measurableSet_Ioi
    have hb₂ : Measurable ((Iio (0 : ℝ)).indicator (b' x)) :=
      (hmb'.of_uncurry_left).indicator measurableSet_Iio
    refine (lintegral_mono (hpt x)).trans (le_of_eq ?_)
    rw [lintegral_add_right _ hc', lintegral_add_right _ hb₂, lintegral_add_right _ hb₁,
      lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Iio]
  -- integration over `x`
  have hx : ∫⁻ x in Icc m (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - smoothedIndicator l x|) ≤
        (∫⁻ x in Icc m (m + 1), ∫⁻ y, a x y) +
          (∫⁻ x in Icc m (m + 1), ∫⁻ y in Ioi (0 : ℝ), b x y) +
          (∫⁻ x in Icc m (m + 1), ∫⁻ y in Iio (0 : ℝ), b' x y) +
          ∫⁻ x in Icc m (m + 1), ∫⁻ y, c x y := by
    have hcx : Measurable fun x ↦ ∫⁻ y, c x y := hmc.lintegral_prod_right'
    have hbx : Measurable fun x ↦ ∫⁻ y in Ioi (0 : ℝ), b x y := hmb.lintegral_prod_right'
    have hbx' : Measurable fun x ↦ ∫⁻ y in Iio (0 : ℝ), b' x y := hmb'.lintegral_prod_right'
    refine (lintegral_mono hy).trans (le_of_eq ?_)
    rw [lintegral_add_right _ hcx, lintegral_add_right _ hbx', lintegral_add_right _ hbx]
  refine (ENNReal.rpow_le_rpow hx hq₂).trans ?_
  refine (ENNReal.rpow_add_le_add_rpow _ _ hq₂ hq₂').trans (add_le_add ?_ le_rfl)
  refine (ENNReal.rpow_add_le_add_rpow _ _ hq₂ hq₂').trans (add_le_add ?_ le_rfl)
  exact ENNReal.rpow_add_le_add_rpow _ _ hq₂ hq₂'

/-- The first term of (4.115) in (4.114) as a Bochner integral, the form in which it occurs
in (A.6). -/
private theorem lintegral_Icc_lintegral_exp_neg_sq_mul_abs_sub_indicator_eq (l m : ℝ) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
        |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) =
      ENNReal.ofReal (∫ x in m..m + 1, ∫ y, exp (-y ^ 2) *
        |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) := by
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) =
        ENNReal.ofReal (∫ y, exp (-y ^ 2) *
          |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) := fun x ↦
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_sq_mul_abs_smoothedIndicator_sub_indicator l x)
      (ae_of_all _ fun y ↦ by positivity)).symm
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (continuous_integral_exp_neg_sq_mul_abs_smoothedIndicator_sub_indicator l).integrableOn_Icc
    (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- The third term of (4.115) in (4.114) as a Bochner integral, the form in which it occurs
in (A.5). -/
private theorem lintegral_Icc_lintegral_exp_neg_sq_mul_abs_indicator_sub_eq (l m : ℝ) :
    ∫⁻ x in Icc m (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
        |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|) =
      ENNReal.ofReal √π * ENNReal.ofReal (∫ x in m..m + 1,
        |smoothedIndicator l x - (Icc (-l) l).indicator 1 x|) := by
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
      |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|) =
        ENNReal.ofReal √π *
          ENNReal.ofReal |smoothedIndicator l x - (Icc (-l) l).indicator 1 x| := by
    intro x
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_exp_neg_sq,
      abs_sub_comm]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_abs_smoothedIndicator_sub_indicator l).integrableOn
    (ae_of_all _ fun x ↦ abs_nonneg _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- **The contribution of `j = 0` to (4.114)**, see (4.115) to (4.119): the sum over `n ∈ ℤ` of
the `q / 2`-th powers of the integrals `∫_n^{n+1} ∫_ℝ e ^ {-y ^ 2} |f_l (x + y) - f_l (x)| dy dx`
is bounded uniformly in `l ≥ 0`. The first and the third term of (4.115) are estimated with
(A.6) and (A.5), the middle term with (4.116) to (4.119). -/
theorem exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_smoothedIndicator_sub_le {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
      ENNReal.ofReal (exp (-y ^ 2) * |smoothedIndicator l (x + y) - smoothedIndicator l x|)) ^
        (q / 2) ≤ ENNReal.ofReal C := by
  have hq₂ : 0 < q / 2 := by positivity
  obtain ⟨C₆, hC₆⟩ :=
    exists_forall_tsum_integral_integral_abs_smoothedIndicator_sub_indicator_rpow_le hq₂
  obtain ⟨C₅, hC₅⟩ := exists_forall_tsum_integral_abs_smoothedIndicator_sub_indicator_rpow_le hq₂
  obtain ⟨C₁, hC₁₀, hC₁⟩ := exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_indicator_Icc_sub_le hq
  obtain ⟨C₂, hC₂₀, hC₂⟩ :=
    exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_indicator_Icc_sub_le_of_neg hq
  refine ⟨max C₆ 0 + (C₁ + C₁ + (C₂ + C₂)) + √π ^ (q / 2) * max C₅ 0, by positivity,
    fun l hl ↦ ?_⟩
  -- the first term of (4.115): estimate (A.6)
  have h₁ : ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|)) ^ (q / 2) ≤
        ENNReal.ofReal (max C₆ 0) := by
    obtain ⟨hs, hle⟩ := hC₆ l hl
    have h₀ : ∀ m : ℤ, 0 ≤ ∫ x in (m : ℝ)..m + 1, ∫ y, exp (-y ^ 2) *
        |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)| := fun m ↦
      intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ integral_nonneg fun y ↦
        by positivity
    simp_rw [lintegral_Icc_lintegral_exp_neg_sq_mul_abs_sub_indicator_eq,
      ENNReal.ofReal_rpow_of_nonneg (h₀ _) hq₂.le]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ rpow_nonneg (h₀ m) _) hs]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))
  -- the third term of (4.115): estimate (A.5)
  have h₃ : ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
      |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|)) ^ (q / 2) ≤
        ENNReal.ofReal (√π ^ (q / 2) * max C₅ 0) := by
    obtain ⟨hs, hle⟩ := hC₅ l hl
    have h₀ : ∀ m : ℤ, 0 ≤ ∫ x in (m : ℝ)..m + 1,
        |smoothedIndicator l x - (Icc (-l) l).indicator 1 x| := fun m ↦
      intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ abs_nonneg _
    simp_rw [lintegral_Icc_lintegral_exp_neg_sq_mul_abs_indicator_sub_eq,
      ENNReal.mul_rpow_of_nonneg _ _ hq₂.le, ENNReal.ofReal_rpow_of_nonneg (h₀ _) hq₂.le]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ rpow_nonneg (h₀ m) _) hs, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (by positivity))
  -- the middle term of (4.115): estimates (4.116) to (4.119)
  have h₂ : ∑' m : ℤ, ((∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (exp (-y ^ 2) *
        ((Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x))) ^ (q / 2) +
      (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
        ((Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x))) ^ (q / 2)) ≤
          ENNReal.ofReal (C₁ + C₁ + (C₂ + C₂)) := by
    calc ∑' m : ℤ, ((∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (exp (-y ^ 2) *
            ((Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x))) ^ (q / 2) +
          (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
            ((Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x))) ^ (q / 2))
      _ ≤ ∑' m : ℤ, (((∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (exp (-y ^ 2) * (Icc (-l - y) (-l)).indicator 1 x)) ^ (q / 2) +
          (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (exp (-y ^ 2) * (Icc (l - y) l).indicator 1 x)) ^ (q / 2)) +
          ((∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ),
            ENNReal.ofReal (exp (-y ^ 2) * (Icc (-l) (-l - y)).indicator 1 x)) ^ (q / 2) +
          (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ),
            ENNReal.ofReal (exp (-y ^ 2) * (Icc l (l - y)).indicator 1 x)) ^ (q / 2))) :=
        tsum_le_tsum fun m ↦ add_le_add
          (rpow_lintegral_exp_neg_sq_mul_indicator_add_le l m hq.le (by linarith))
          (rpow_lintegral_exp_neg_sq_mul_indicator_add_le_of_neg l m hq.le (by linarith))
      _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₁ + (ENNReal.ofReal C₂ + ENNReal.ofReal C₂) := by
        rw [tsum_add, tsum_add, tsum_add]
        refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · exact hC₁ (-l)
        · exact hC₁ l
        · exact hC₂ (-l)
        · exact hC₂ l
      _ = ENNReal.ofReal (C₁ + C₁ + (C₂ + C₂)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hC₁₀ hC₁₀, ENNReal.ofReal_add hC₂₀ hC₂₀]
  calc ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
        ENNReal.ofReal (exp (-y ^ 2) * |smoothedIndicator l (x + y) - smoothedIndicator l x|)) ^
          (q / 2)
    _ ≤ ∑' m : ℤ, ((∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
          |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|)) ^ (q / 2) +
        ((∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
          ((Icc (-l - y) (-l)).indicator 1 x + (Icc (l - y) l).indicator 1 x))) ^ (q / 2) +
        (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (exp (-y ^ 2) *
          ((Icc (-l) (-l - y)).indicator 1 x + (Icc l (l - y)).indicator 1 x))) ^ (q / 2)) +
        (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
          |(Icc (-l) l).indicator 1 x - smoothedIndicator l x|)) ^ (q / 2)) :=
      tsum_le_tsum fun m ↦ (rpow_lintegral_exp_neg_sq_mul_abs_smoothedIndicator_sub_le l m hq.le
        (by linarith)).trans_eq (by ring)
    _ ≤ ENNReal.ofReal (max C₆ 0) + ENNReal.ofReal (C₁ + C₁ + (C₂ + C₂)) +
        ENNReal.ofReal (√π ^ (q / 2) * max C₅ 0) := by
      rw [tsum_add, tsum_add]
      exact add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### The case `j ≥ 1` of (4.114): estimates (4.120) and (4.121) -/

/-- The product of the Gaussians `e ^ {-y ^ 2}` and `e ^ {-(z + y) ^ 2 / 2}` is integrable. -/
private theorem integrable_exp_neg_sq_mul_exp_neg_add_sq_div_two (z : ℝ) :
    Integrable fun y : ℝ ↦ exp (-y ^ 2) * exp (-(z + y) ^ 2 / 2) := by
  refine integrable_exp_neg_sq.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc exp (-y ^ 2) * exp (-(z + y) ^ 2 / 2) ≤ exp (-y ^ 2) * 1 := by
        gcongr
        exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (z + y)])
    _ = exp (-y ^ 2) := mul_one _

/-- The convolution identity (A.29) with `a = 1 / 2` and `b = 1`:
`∫ e ^ {-y ^ 2} e ^ {-(z + y) ^ 2 / 2} dy = √(2 π / 3) e ^ {-z ^ 2 / 3}`. -/
private theorem lintegral_exp_neg_sq_mul_exp_neg_add_sq_div_two (z : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) * exp (-(z + y) ^ 2 / 2)) =
      ENNReal.ofReal (√(2 * π / 3) * exp (-z ^ 2 / 3)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_sq_mul_exp_neg_add_sq_div_two z)
    (ae_of_all _ fun y ↦ by positivity)]
  congr 1
  have h := integral_exp_neg_mul_sub_sq_mul_exp_neg_mul_sq (a := 1 / 2) (b := 1) (by norm_num)
    one_pos (-z)
  have e : ∀ y : ℝ, exp (-y ^ 2) * exp (-(z + y) ^ 2 / 2) =
      exp (-(1 / 2 * (-z - y) ^ 2)) * exp (-(1 * y ^ 2)) := fun y ↦ by
    rw [mul_comm]
    congr 2 <;> ring
  simp_rw [e]
  rw [h]
  congr 2
  · ring_nf
  · ring

/-- **The first equality of (4.121)**, by the convolution identity (A.29):
`∫_ℝ e ^ {-y ^ 2} (e ^ {-(x + y + l) ^ 2 / 2} + e ^ {-(x + y - l) ^ 2 / 2}) dy
  = √(2 π / 3) (e ^ {-(x + l) ^ 2 / 3} + e ^ {-(x - l) ^ 2 / 3})`.
The thesis omits the factor `√(2 π / 3)`, which is absorbed in the constant `C`. -/
theorem lintegral_exp_neg_sq_mul_exp_add_exp (l x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
        (exp (-(x + y + l) ^ 2 / 2) + exp (-(x + y - l) ^ 2 / 2))) =
      ENNReal.ofReal (√(2 * π / 3) * (exp (-(x + l) ^ 2 / 3) + exp (-(x - l) ^ 2 / 3))) := by
  have e : ∀ y, ENNReal.ofReal (exp (-y ^ 2) *
      (exp (-(x + y + l) ^ 2 / 2) + exp (-(x + y - l) ^ 2 / 2))) =
        ENNReal.ofReal (exp (-y ^ 2) * exp (-((x + l) + y) ^ 2 / 2)) +
          ENNReal.ofReal (exp (-y ^ 2) * exp (-((x - l) + y) ^ 2 / 2)) := fun y ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
    congr 4 <;> ring
  simp_rw [e]
  rw [lintegral_add_left (by fun_prop), lintegral_exp_neg_sq_mul_exp_neg_add_sq_div_two,
    lintegral_exp_neg_sq_mul_exp_neg_add_sq_div_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]

/-- **The second inequality of (4.121)**, by Lemma A.3.1 (i):
`[∫_n^{n+1} (e ^ {-(x + l) ^ 2 / 3} + e ^ {-(x - l) ^ 2 / 3}) dx] ^ (q / 2)
  ≤ e ^ {q / 3} (e ^ {-q (n + l) ^ 2 / 12} + e ^ {-q (n - l) ^ 2 / 12})`. -/
theorem rpow_lintegral_exp_add_exp_le (l m : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 2) :
    (∫⁻ x in Icc m (m + 1), ENNReal.ofReal (exp (-(x + l) ^ 2 / 3) +
        exp (-(x - l) ^ 2 / 3))) ^ (q / 2) ≤
      ENNReal.ofReal (exp (q / 3) *
        (exp (-(q * (m + l) ^ 2 / 12)) + exp (-(q * (m - l) ^ 2 / 12)))) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  have hpt : ∀ x ∈ Icc m (m + 1), exp (-(x + l) ^ 2 / 3) + exp (-(x - l) ^ 2 / 3) ≤
      exp (2 / 3) * (exp (-(m + l) ^ 2 / 6) + exp (-(m - l) ^ 2 / 6)) := by
    intro x hx
    have hxm : |x - m| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := exp_add_exp_le_of_abs_sub_le (c := 1 / 3) (by norm_num) hxm l
    have e₁ : -(x + l) ^ 2 / 3 = -(1 / 3 * (x + l) ^ 2) := by ring
    have e₂ : -(x - l) ^ 2 / 3 = -(1 / 3 * (x - l) ^ 2) := by ring
    have e₃ : -(m + l) ^ 2 / 6 = -(1 / 3 / 2 * (m + l) ^ 2) := by ring
    have e₄ : -(m - l) ^ 2 / 6 = -(1 / 3 / 2 * (m - l) ^ 2) := by ring
    have e₅ : (2 : ℝ) / 3 = 2 * (1 / 3) * 1 ^ 2 := by norm_num
    rw [e₁, e₂, e₃, e₄, e₅, add_comm (exp (-(1 / 3 / 2 * (m + l) ^ 2)))]
    linarith
  have hint : ∫⁻ x in Icc m (m + 1), ENNReal.ofReal (exp (-(x + l) ^ 2 / 3) +
      exp (-(x - l) ^ 2 / 3)) ≤
        ENNReal.ofReal (exp (2 / 3) * (exp (-(m + l) ^ 2 / 6) + exp (-(m - l) ^ 2 / 6))) := by
    calc ∫⁻ x in Icc m (m + 1), ENNReal.ofReal (exp (-(x + l) ^ 2 / 3) + exp (-(x - l) ^ 2 / 3))
      _ ≤ ∫⁻ _ in Icc m (m + 1),
          ENNReal.ofReal (exp (2 / 3) * (exp (-(m + l) ^ 2 / 6) + exp (-(m - l) ^ 2 / 6))) :=
        setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one,
          mul_one]
  refine (ENNReal.rpow_le_rpow hint hq₂).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (exp_pos _).le (by positivity), ← exp_mul]
  have e₁ : 2 / 3 * (q / 2) = q / 3 := by ring
  rw [e₁]
  gcongr
  refine (rpow_add_le_add_rpow (exp_pos _).le (exp_pos _).le hq₂ (by linarith)).trans_eq ?_
  rw [← exp_mul, ← exp_mul]
  congr 2 <;> ring

/-- **The last inequality of (4.121)**: the sum over `n ∈ ℤ` of
`e ^ {-q (n + l) ^ 2 / 12} + e ^ {-q (n - l) ^ 2 / 12}` is bounded uniformly in `l`. -/
theorem exists_forall_tsum_exp_add_exp_le {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, ∑' m : ℤ, ENNReal.ofReal (exp (-(q * (m + l) ^ 2 / 12)) +
      exp (-(q * (m - l) ^ 2 / 12))) ≤ ENNReal.ofReal C := by
  obtain ⟨G, hG₀, hG⟩ :=
    exists_forall_tsum_ofReal_exp_neg_mul_sub_sq_le (κ := q / 12) (by positivity)
  refine ⟨G + G, by positivity, fun l ↦ ?_⟩
  have e : ∀ m : ℤ, ENNReal.ofReal (exp (-(q * (m + l) ^ 2 / 12)) +
      exp (-(q * (m - l) ^ 2 / 12))) =
        ENNReal.ofReal (exp (-(q / 12 * (m - -l) ^ 2))) +
          ENNReal.ofReal (exp (-(q / 12 * (m - l) ^ 2))) := fun m ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2 <;> congr 1 <;> ring
  simp_rw [e]
  rw [tsum_add, ENNReal.ofReal_add hG₀ hG₀]
  exact add_le_add (hG _) (hG _)

/-- **Estimates (4.120) and (4.121)**, the contribution of `1 ≤ j ≤ J` to (4.114): the sum over
`n ∈ ℤ` of the `q / 2`-th powers of the integrals
`∫_n^{n+1} ∫_ℝ e ^ {-y ^ 2} |2⁻ʲ f_l^(j) (x + y) - f_l^(j) (x)| dy dx` is bounded uniformly in
`l`. By (4.120), the integrand is at most `e ^ {-y ^ 2} (|f_l^(j) (x + y)| + |f_l^(j) (x)|)`; the
second term is estimated with (A.4), the first one with (A.22), (A.29) and Lemma A.3.1 (i). -/
theorem exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_iteratedDeriv_sub_le {j : ℕ}
    (hj : j ≠ 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
      ENNReal.ofReal (exp (-y ^ 2) *
        |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
          iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) ≤ ENNReal.ofReal C := by
  have hq₂ : 0 < q / 2 := by positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_smoothedIndicator_le k
  obtain ⟨C₄, hC₄₀, hC₄⟩ := exists_forall_tsum_ofReal_sSup_rpow_le hj hq₂ two_pos
  obtain ⟨G, hG₀, hG⟩ := exists_forall_tsum_exp_add_exp_le hq
  set K : ℝ := (A * √(2 * π / 3)) ^ (q / 2) * exp (q / 3) with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨K * G + √π ^ (q / 2) * C₄, by positivity, fun l ↦ ?_⟩
  have hφ := continuous_iteratedDeriv_smoothedIndicator (k + 1) l
  -- the two terms of (4.120)
  have h₁ : ∀ m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
      ENNReal.ofReal (exp (-y ^ 2) * |iteratedDeriv (k + 1) (smoothedIndicator l) (x + y)|)) ^
        (q / 2) ≤ ENNReal.ofReal K * ENNReal.ofReal (exp (-(q * (m + l) ^ 2 / 12)) +
          exp (-(q * (m - l) ^ 2 / 12))) := by
    intro m
    calc (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
          |iteratedDeriv (k + 1) (smoothedIndicator l) (x + y)|)) ^ (q / 2)
      _ ≤ (∫⁻ x in Icc (m : ℝ) (m + 1), ENNReal.ofReal A * ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
            (exp (-(x + y + l) ^ 2 / 2) + exp (-(x + y - l) ^ 2 / 2)))) ^ (q / 2) := by
        -- estimate (A.22)
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) hq₂.le
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_mul hA₀]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hA l (x + y)
        calc exp (-y ^ 2) * |iteratedDeriv (k + 1) (smoothedIndicator l) (x + y)|
          _ ≤ exp (-y ^ 2) * (A * (exp (-(x + y - l) ^ 2 / 2) + exp (-(x + y + l) ^ 2 / 2))) := by
            gcongr
          _ = A * (exp (-y ^ 2) * (exp (-(x + y + l) ^ 2 / 2) + exp (-(x + y - l) ^ 2 / 2))) := by
            ring
      _ = (ENNReal.ofReal (A * √(2 * π / 3)) * ∫⁻ x in Icc (m : ℝ) (m + 1),
            ENNReal.ofReal (exp (-(x + l) ^ 2 / 3) + exp (-(x - l) ^ 2 / 3))) ^ (q / 2) := by
        -- the convolution identity (A.29)
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_exp_neg_sq_mul_exp_add_exp, ← ENNReal.ofReal_mul hA₀,
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((A * √(2 * π / 3)) ^ (q / 2)) * ENNReal.ofReal (exp (q / 3) *
            (exp (-(q * (m + l) ^ 2 / 12)) + exp (-(q * (m - l) ^ 2 / 12)))) := by
        -- Lemma A.3.1 (i)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le]
        gcongr
        exact rpow_lintegral_exp_add_exp_le l m hq.le (by linarith)
      _ = ENNReal.ofReal K * ENNReal.ofReal (exp (-(q * (m + l) ^ 2 / 12)) +
            exp (-(q * (m - l) ^ 2 / 12))) := by
        rw [hK, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
  have h₂ : ∀ m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
      ENNReal.ofReal (exp (-y ^ 2) * |iteratedDeriv (k + 1) (smoothedIndicator l) x|)) ^
        (q / 2) ≤ ENNReal.ofReal (√π ^ (q / 2)) * ENNReal.ofReal (sSup ((fun w ↦
          |iteratedDeriv (k + 1) (smoothedIndicator l) w|) '' Metric.ball (m : ℝ) 2)) ^
            (q / 2) := by
    intro m
    have hS : ∀ x ∈ Icc (m : ℝ) (m + 1), |iteratedDeriv (k + 1) (smoothedIndicator l) x| ≤
        sSup ((fun w ↦ |iteratedDeriv (k + 1) (smoothedIndicator l) w|) ''
          Metric.ball (m : ℝ) 2) := fun x hx ↦
      abs_iteratedDeriv_smoothedIndicator_le_sSup (k + 1) l (fun w ↦ w)
        (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    calc (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
          |iteratedDeriv (k + 1) (smoothedIndicator l) x|)) ^ (q / 2)
      _ = (ENNReal.ofReal √π * ∫⁻ x in Icc (m : ℝ) (m + 1),
            ENNReal.ofReal |iteratedDeriv (k + 1) (smoothedIndicator l) x|) ^ (q / 2) := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_exp_neg_sq]
      _ ≤ (ENNReal.ofReal √π * ENNReal.ofReal (sSup ((fun w ↦
            |iteratedDeriv (k + 1) (smoothedIndicator l) w|) '' Metric.ball (m : ℝ) 2))) ^
              (q / 2) := by
        gcongr
        calc ∫⁻ x in Icc (m : ℝ) (m + 1),
              ENNReal.ofReal |iteratedDeriv (k + 1) (smoothedIndicator l) x|
          _ ≤ ∫⁻ _ in Icc (m : ℝ) (m + 1), ENNReal.ofReal (sSup ((fun w ↦
                |iteratedDeriv (k + 1) (smoothedIndicator l) w|) '' Metric.ball (m : ℝ) 2)) :=
            setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hS x hx)
          _ = _ := by
            rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one,
              mul_one]
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₂.le]
  -- inequality (4.120)
  have h₀ : ∀ m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
      ENNReal.ofReal (exp (-y ^ 2) *
        |(2 : ℝ)⁻¹ ^ (k + 1) * iteratedDeriv (k + 1) (smoothedIndicator l) (x + y) -
          iteratedDeriv (k + 1) (smoothedIndicator l) x|)) ^ (q / 2) ≤
      (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
        ENNReal.ofReal (exp (-y ^ 2) * |iteratedDeriv (k + 1) (smoothedIndicator l) (x + y)|)) ^
          (q / 2) +
      (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
        ENNReal.ofReal (exp (-y ^ 2) * |iteratedDeriv (k + 1) (smoothedIndicator l) x|)) ^
          (q / 2) := by
    intro m
    have hm₁ : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-p.2 ^ 2) *
        |iteratedDeriv (k + 1) (smoothedIndicator l) (p.1 + p.2)|) := by
      have := hφ.measurable
      fun_prop
    have hm₁x : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (exp (-y ^ 2) *
        |iteratedDeriv (k + 1) (smoothedIndicator l) (x + y)|) := hm₁.lintegral_prod_right'
    refine le_trans ?_ (ENNReal.rpow_add_le_add_rpow _ _ hq₂.le (by linarith))
    refine ENNReal.rpow_le_rpow ?_ hq₂.le
    rw [← lintegral_add_left hm₁x]
    refine lintegral_mono fun x ↦ ?_
    have hm₂ : Measurable fun y ↦ ENNReal.ofReal (exp (-y ^ 2) *
        |iteratedDeriv (k + 1) (smoothedIndicator l) (x + y)|) := by
      have := hφ.measurable
      fun_prop
    rw [← lintegral_add_left hm₂]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (abs_two_inv_pow_mul_sub_le_add _ _ _) (exp_pos _).le)
  calc ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
        ENNReal.ofReal (exp (-y ^ 2) *
          |(2 : ℝ)⁻¹ ^ (k + 1) * iteratedDeriv (k + 1) (smoothedIndicator l) (x + y) -
            iteratedDeriv (k + 1) (smoothedIndicator l) x|)) ^ (q / 2)
    _ ≤ ∑' m : ℤ, (ENNReal.ofReal K * ENNReal.ofReal (exp (-(q * (m + l) ^ 2 / 12)) +
          exp (-(q * (m - l) ^ 2 / 12))) + ENNReal.ofReal (√π ^ (q / 2)) *
            ENNReal.ofReal (sSup ((fun w ↦ |iteratedDeriv (k + 1) (smoothedIndicator l) w|) ''
              Metric.ball (m : ℝ) 2)) ^ (q / 2)) :=
      tsum_le_tsum fun m ↦ (h₀ m).trans (add_le_add (h₁ m) (h₂ m))
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal G + ENNReal.ofReal (√π ^ (q / 2)) *
          ENNReal.ofReal C₄ := by
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      gcongr
      · exact hG l
      · exact hC₄ l
    _ = _ := by
      rw [← ENNReal.ofReal_mul hK₀, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **The contribution (4.114)**, all `j`: for every `j`, the sum over `n ∈ ℤ` of the
`q / 2`-th powers of the integrals
`∫_n^{n+1} ∫_ℝ e ^ {-y ^ 2} |2⁻ʲ f_l^(j) (x + y) - f_l^(j) (x)| dy dx` is bounded uniformly in
`l ≥ 0`. -/
theorem exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_sub_le (j : ℕ) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → ∑' m : ℤ, (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
      ENNReal.ofReal (exp (-y ^ 2) *
        |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
          iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) ≤ ENNReal.ofReal C := by
  rcases eq_or_ne j 0 with rfl | hj
  · obtain ⟨C, hC₀, hC⟩ :=
      exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_smoothedIndicator_sub_le hq hq1
    refine ⟨C, hC₀, fun l hl ↦ ?_⟩
    simpa only [pow_zero, one_mul, iteratedDeriv_zero] using hC l hl
  · obtain ⟨C, hC₀, hC⟩ :=
      exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_iteratedDeriv_sub_le hj hq hq1
    exact ⟨C, hC₀, fun l _ ↦ hC l⟩

/-! ### The sum over the blocks: estimate (4.122) -/

/-- **Estimate (4.122)** for the kernel norms, following (4.104) to (4.121): for `0 < q ≤ 1` and
`J ∈ ℕ` there is a constant `C` such that for all `l ≥ 1` the sum over the intervals
`[n, n + 1]`, `n = 2 k`, of `Γ` of the `q / 2`-th powers of the integrals of
`∑ j ≤ J, |∂ₓ ^ j g_l (x, y)| ^ 2` over `x ∈ [l n, l (n + 1)]` and `y ∈ (l Γ)ᶜ` is at most
`C [log (1 + l)] ^ (q / 2)`. The contribution (4.108) of the gaps `M_n` gives the logarithm, see
(4.112); the contribution (4.109) of the other gaps is bounded, see (4.114) to (4.121). -/
theorem exists_forall_tsum_rpow_lintegral_iteratedDeriv_kernelDifference_le_log (J : ℕ) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ∑' k : ℤ, (∫⁻ y in (dilate l bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
        ∫⁻ x in bandInterval l k,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2) ≤
        ENNReal.ofReal (C * Real.log (1 + l) ^ (q / 2)) := by
  have hq₂ : 0 ≤ q / 2 := by positivity
  have hq₂' : q / 2 ≤ 1 := by linarith
  obtain ⟨C₀, hC₀₀, hC₀⟩ :=
    exists_forall_rpow_lintegral_iteratedDeriv_kernelDifference_le_add J hq hq1
  obtain ⟨CL, hCL₀, hCL⟩ := exists_forall_tsum_sum_rpow_lintegral_le_left J hq
  obtain ⟨CR, hCR₀, hCR⟩ := exists_forall_tsum_sum_rpow_lintegral_le_right J hq
  choose CF hCF₀ hCF using fun j ↦
    exists_forall_tsum_rpow_lintegral_exp_neg_sq_mul_abs_sub_le j hq hq1
  set CT : ℝ := ∑ j ∈ Finset.range (J + 1), 2 ^ (q / 2) * CF j with hCT
  have hCT₀ : 0 ≤ CT := Finset.sum_nonneg fun j _ ↦ by have := hCF₀ j; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ * (CL + CR + CT / Real.log 2 ^ (q / 2)), by positivity, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := by linarith
  have hlog : Real.log 2 ≤ Real.log (1 + l) := Real.log_le_log two_pos (by linarith)
  have hlog₀ : 0 ≤ Real.log (1 + l) := hlog2.le.trans hlog
  -- the contribution (4.108) of the gaps `M_n`: estimates (4.110) to (4.112)
  have hnear : ∑' k : ℤ, ∑ j ∈ Finset.range (J + 1),
      (∫⁻ y in Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2),
        ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
          ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) ≤
        ENNReal.ofReal (CL * Real.log (1 + l) ^ (q / 2)) +
          ENNReal.ofReal (CR * Real.log (1 + l) ^ (q / 2)) := by
    refine le_trans ?_ (add_le_add (hCL l hl₀) (hCR l hl₀))
    rw [← tsum_add]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine le_trans (ENNReal.rpow_le_rpow ?_ hq₂) (ENNReal.rpow_add_le_add_rpow _ _ hq₂ hq₂')
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (lintegral_Ioo_lintegral_Icc_le_left l (2 * k) j)
      (lintegral_Ioo_lintegral_Icc_le_right l (2 * k) j))
  -- the contribution (4.109) of the other gaps: estimates (4.113) to (4.121)
  have hfar : ∑' k : ℤ, ∑ j ∈ Finset.range (J + 1),
      (∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
        ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
          ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
            |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
              iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) ≤ ENNReal.ofReal CT := by
    rw [Summable.tsum_finsetSum fun j _ ↦ CompleteLattice.summable, hCT,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by have := hCF₀ j; positivity]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc ∑' k : ℤ,
          (∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
            ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
              ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
                |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
                  iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2)
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (2 ^ (q / 2)) *
          (∫⁻ x in Icc (((2 * k : ℤ) : ℝ)) ((2 * k : ℤ) + 1), ∫⁻ y,
            ENNReal.ofReal (exp (-y ^ 2) *
              |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
                iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) := by
        refine tsum_le_tsum fun k ↦ ?_
        refine (ENNReal.rpow_le_rpow (lintegral_compl_bandSet_diff_le l hl₀ j k) hq₂).trans
          (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂, ENNReal.ofReal_rpow_of_nonneg zero_le_two hq₂]
        push_cast
        rfl
      _ ≤ ENNReal.ofReal (2 ^ (q / 2)) * ∑' m : ℤ,
          (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
            ENNReal.ofReal (exp (-y ^ 2) *
              |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
                iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_injective
          (mul_right_injective₀ (two_ne_zero' ℤ))
          (fun m : ℤ ↦ (∫⁻ x in Icc (m : ℝ) (m + 1), ∫⁻ y,
            ENNReal.ofReal (exp (-y ^ 2) *
              |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) (x + y) -
                iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2))) zero_le
      _ ≤ ENNReal.ofReal (2 ^ (q / 2)) * ENNReal.ofReal (CF j) := by
        gcongr
        exact hCF j l hl₀
      _ = ENNReal.ofReal (2 ^ (q / 2) * CF j) := (ENNReal.ofReal_mul (by positivity)).symm
  -- the sum of the two contributions
  have hCT' : CT ≤ CT / Real.log 2 ^ (q / 2) * Real.log (1 + l) ^ (q / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hlog2.le hlog hq₂) hCT₀
  calc ∑' k : ℤ, (∫⁻ y in (dilate l bandSet)ᶜ, ∑ j ∈ Finset.range (J + 1),
        ∫⁻ x in bandInterval l k,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2)
    _ ≤ ∑' k : ℤ, ENNReal.ofReal C₀ * ∑ j ∈ Finset.range (J + 1),
          ((∫⁻ y in Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2),
              ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
                ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
                  |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
                    iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2) +
            (∫⁻ y in bandSetᶜ \ (Ioo (2 * k - 1 : ℝ) (2 * k) ∪ Ioo (2 * k + 1 : ℝ) (2 * k + 2)),
              ∫⁻ x in Icc (2 * k : ℝ) (2 * k + 1),
                ENNReal.ofReal (l ^ 2 * exp (-(x - y) ^ 2 / 4) / (1 + l * |x - y|) ^ 2 *
                  |(2 : ℝ)⁻¹ ^ j * iteratedDeriv j (smoothedIndicator l) ((x + y) / 2) -
                    iteratedDeriv j (smoothedIndicator l) x|)) ^ (q / 2)) :=
      tsum_le_tsum fun k ↦ hC₀ l hl k
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (CL * Real.log (1 + l) ^ (q / 2)) +
          ENNReal.ofReal (CR * Real.log (1 + l) ^ (q / 2)) + ENNReal.ofReal CT) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      simp_rw [Finset.sum_add_distrib]
      rw [tsum_add]
      exact add_le_add hnear hfar
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (CL * Real.log (1 + l) ^ (q / 2)) +
          ENNReal.ofReal (CR * Real.log (1 + l) ^ (q / 2)) +
          ENNReal.ofReal (CT / Real.log 2 ^ (q / 2) * Real.log (1 + l) ^ (q / 2))) := by
      gcongr
    _ = _ := by
      have h₁ : 0 ≤ Real.log (1 + l) ^ (q / 2) := rpow_nonneg hlog₀ _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hC₀₀]
      congr 1
      ring

end KernelReplacementPrinted

/-- For `β = 1`, the dilated set `βΓ` is the set `Γ` itself. -/
private theorem dilate_one_bandSet : dilate 1 bandSet = bandSet := by
  ext x
  simp [dilate]

namespace BirmanSolomyakSingularValueBound

/-- **Estimate (4.103)** together with the first line of (4.104), for the set `Γ` (`β = 1`),
given Lemma 2.2.3: for `0 < q ≤ 1` and `γ > 1 / q - 1 / 2` there is a constant `C` such that,
with `σ = γ q` and `J = ⌊γ⌋ + 1`,
`‖1_Γ (T_l - T_l') 1_{Γᶜ}‖_q ^ q ≤ C l ^ σ ∑ n, A_n ^ (q / 2)` for all `l ≥ 1`. Here `A_n` is the
integral of `∑ j ≤ J, |∂ₓ ^ j g_l (x, y)| ^ 2` over `x` in the block `[2 n l, (2 n + 1) l]` and
`y ∈ (l Γ)ᶜ`, the upper bound for `N_γ(g_{l,2n}) ^ 2` given by Remark 2.2.2 (ii). -/
theorem exists_forall_eSchattenNorm_bandSet_le_tsum (h : BirmanSolomyakSingularValueBound)
    {q γ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hγq₁ : 1 / q - 1 / 2 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet ∘L
          (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
          Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet.compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * l ^ (γ * q)) *
          ∑' n : ℤ, (∫⁻ y in (dilate l bandSet)ᶜ,
            ∑ j ∈ Finset.range (⌊γ⌋₊ + 1 + 1), ∫⁻ x in bandInterval l n,
              ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^
                (q / 2) := by
  have hq_inv : 1 ≤ 1 / q := by
    rw [le_div_iff₀ hq]
    linarith
  have hγ : 1 / 2 < γ := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hγq : 1 < (1 / 2 + γ) * q := by
    have h₁ : 1 / q < 1 / 2 + γ := by linarith
    calc (1 : ℝ) = 1 / q * q := (one_div_mul_cancel hq.ne').symm
      _ < (1 / 2 + γ) * q := mul_lt_mul_of_pos_right h₁ hq
  obtain ⟨C₁, hC₁⟩ := h.exists_forall_eSchattenNorm_indicatorCLM_comp_le hγ hq hγq
  obtain ⟨C₂, hC₂⟩ := exists_forall_kernelSobolevNorm_le hγ0
  refine ⟨((C₁ : ℝ) * C₂) ^ q, by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  -- the integrals of the first line of (4.104)
  set A : ℤ → ℝ≥0∞ := fun n ↦ ∫⁻ y in (dilate l bandSet)ᶜ,
    ∑ j ∈ Finset.range (⌊γ⌋₊ + 1 + 1), ∫⁻ x in bandInterval l n,
      ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2) with hA
  -- the estimates (4.102) and the first line of (4.104) for a single block
  have hblock : ∀ n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
      ((momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl)).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
      ((C₁ : ℝ≥0∞) * ENNReal.ofReal l ^ γ * C₂) ^ q * A n ^ (q / 2) := by
    intro n
    rw [eSchattenNorm_indicatorCLM_comp_sub_leftGaussOperator_comp_indicatorCLM 1 hl0 n]
    have h1 := hC₁ (2 * n * (l * 1)) ((2 * n + 1) * (l * 1)) (by linarith) _
      (memLp_scaledDifferenceKernel 1 hl0) (fun y ↦ contDiff_scaledDifferenceKernel_left 1 l y)
    have h2 := hC₂ (2 * n * (l * 1)) ((2 * n + 1) * (l * 1)) (scaledDifferenceKernel 1 l)
      (fun y ↦ contDiff_scaledDifferenceKernel_left 1 l y)
    have h3 : (∫⁻ y, ∑ j ∈ Finset.range (⌊γ⌋₊ + 2),
        ∫⁻ x in Icc (2 * n * (l * 1)) ((2 * n + 1) * (l * 1)),
          ‖iteratedDeriv j (fun x ↦ scaledDifferenceKernel 1 l (x, y)) x‖ₑ ^ 2) ≤ A n := by
      have hAn : A n = ∫⁻ y, (dilate l bandSet)ᶜ.indicator (fun y ↦
          ∑ j ∈ Finset.range (⌊γ⌋₊ + 1 + 1), ∫⁻ x in bandInterval l n,
            ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) y :=
        (lintegral_indicator (measurableSet_dilate_bandSet l).compl _).symm
      rw [hAn]
      refine lintegral_mono fun y ↦ ?_
      have hk := fun j x ↦ enorm_iteratedDeriv_scaledDifferenceKernel_sq_le 1 l j x y
      simp only [mul_one] at hk ⊢
      by_cases hy : y ∈ (dilate l bandSet)ᶜ
      · rw [indicator_of_mem hy]
        refine Finset.sum_le_sum fun j _ ↦ lintegral_mono fun x ↦ ?_
        exact (hk j x).trans (by rw [indicator_of_mem hy])
      · rw [indicator_of_notMem hy]
        refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
        refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
        exact le_antisymm ((hk j x).trans (by rw [indicator_of_notMem hy])) zero_le
    have h4 : (2 * n + 1) * (l * 1) - 2 * n * (l * 1) = l := by ring
    rw [h4] at h1
    calc (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval (l * 1) n) ∘L
          integralOperator ((memLp_scaledDifferenceKernel 1 hl0).toLp _)).eSchattenNorm
            (ENNReal.ofReal q) ^ q
        ≤ ((C₁ : ℝ≥0∞) * ENNReal.ofReal l ^ γ * kernelSobolevNorm γ
            (Icc (2 * n * (l * 1)) ((2 * n + 1) * (l * 1))) (scaledDifferenceKernel 1 l)) ^ q :=
          ENNReal.rpow_le_rpow h1 hq.le
      _ ≤ ((C₁ : ℝ≥0∞) * ENNReal.ofReal l ^ γ * (C₂ * A n ^ (1 / 2 : ℝ))) ^ q := by
          gcongr
          exact h2.trans (by gcongr)
      _ = ((C₁ : ℝ≥0∞) * ENNReal.ofReal l ^ γ * C₂) ^ q * A n ^ (q / 2) := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]
          congr 2
          ring
  have e0 : ((C₁ : ℝ≥0∞) * ENNReal.ofReal l ^ γ * C₂) ^ q =
      ENNReal.ofReal (((C₁ : ℝ) * C₂) ^ q * l ^ (γ * q)) := by
    have e1 : ((C₁ : ℝ) * C₂) ^ q * l ^ (γ * q) = (C₁ * l ^ γ * C₂) ^ q := by
      rw [Real.rpow_mul hl0.le, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring
    rw [e1, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      ENNReal.ofReal_mul (p := (C₁ : ℝ) * l ^ γ) (by positivity),
      ENNReal.ofReal_mul (p := (C₁ : ℝ)) (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg hl0.le hγ0]
  have e₁ : (Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1) :=
    Lp.indicatorCLM_congr_set ℂ _ _ (.of_eq dilate_one_bandSet.symm)
  have e₂ : (Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet.compl :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl :=
    Lp.indicatorCLM_congr_set ℂ _ _ (.of_eq (by rw [dilate_one_bandSet]))
  rw [e₁, e₂]
  calc (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1) ∘L
        (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q
      ≤ ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
          ((momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
            Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl)).eSchattenNorm
              (ENNReal.ofReal q) ^ q :=
        eSchattenNorm_rpow_indicatorCLM_dilate_bandSet_comp_le one_pos hq (by linarith) _
    _ ≤ ∑' n : ℤ, ((C₁ : ℝ≥0∞) * ENNReal.ofReal l ^ γ * C₂) ^ q * A n ^ (q / 2) :=
        tsum_le_tsum hblock
    _ = ENNReal.ofReal (((C₁ : ℝ) * C₂) ^ q * l ^ (γ * q)) * ∑' n : ℤ, A n ^ (q / 2) := by
        rw [ENNReal.tsum_mul_left, e0]

/-- **The bound (4.122)** for the set `Γ`, given Lemma 2.2.3: for `0 < q ≤ 1` and
`γ > 1 / q - 1 / 2` there is a constant `C` such that
`‖1_Γ (T_l - T_l') 1_{Γᶜ}‖_q ^ q ≤ C l ^ σ [log (1 + l)] ^ (q / 2)` for all `l ≥ 1`, where
`σ = γ q`. It combines (4.103) with the estimates (4.104) to (4.121) of the kernel norms. -/
theorem exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le
    (h : BirmanSolomyakSingularValueBound) {q γ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hγq₁ : 1 / q - 1 / 2 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet ∘L
          (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
          Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet.compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * (l ^ (γ * q) * Real.log (1 + l) ^ (q / 2))) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := h.exists_forall_eSchattenNorm_bandSet_le_tsum hq hq1 hγq₁
  obtain ⟨C₂, hC₂₀, hC₂⟩ :=
    KernelReplacementPrinted.exists_forall_tsum_rpow_lintegral_iteratedDeriv_kernelDifference_le_log
      (⌊γ⌋₊ + 1) hq hq1
  refine ⟨C₁ * C₂, by positivity, fun l hl ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  refine (hC₁ l hl).trans ?_
  calc ENNReal.ofReal (C₁ * l ^ (γ * q)) * ∑' n : ℤ, (∫⁻ y in (dilate l bandSet)ᶜ,
        ∑ j ∈ Finset.range (⌊γ⌋₊ + 1 + 1), ∫⁻ x in bandInterval l n,
          ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) ^ (q / 2)
    _ ≤ ENNReal.ofReal (C₁ * l ^ (γ * q)) *
        ENNReal.ofReal (C₂ * Real.log (1 + l) ^ (q / 2)) := by
      gcongr
      exact hC₂ l hl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- **Lemma 4.3.2 in the form (4.96') of the erratum**, for the set `Γ`, given Lemma 2.2.3: for
every `q ∈ ]0, 1]` there are constants `C ≥ 0` and `σ ∈ ]0, 1[` such that
`‖1_Γ (T_l - T_l') 1_{Γᶜ}‖_q ^ q ≤ C l ^ σ [log (1 + l)] ^ (q / 2)` for all `l ≥ 1`. One can take
`σ = γ q` for every `γ ∈ ]1 / q - 1 / 2, 1 / q[`; here `γ = 1 / q - 1 / 4`, `σ = 1 - q / 4`. -/
theorem exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le_rpow
    (h : BirmanSolomyakSingularValueBound) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ σ < 1 ∧ ∀ l : ℝ, 1 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet ∘L
          (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
          Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet.compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * (l ^ σ * Real.log (1 + l) ^ (q / 2))) := by
  have hγ : 1 / q - 1 / 2 < 1 / q - 1 / 4 := by linarith
  obtain ⟨C, hC₀, hC⟩ := h.exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le hq hq1 hγ
  have hσ : (1 / q - 1 / 4) * q = 1 - q / 4 := by
    field_simp
  refine ⟨C, 1 - q / 4, hC₀, by linarith, by linarith, fun l hl ↦ ?_⟩
  rw [← hσ]
  exact hC l hl

/-- **Lemma 4.3.2**, equation (4.96), for the set `Γ`, given Lemma 2.2.3: for `0 < q ≤ 1`,
`‖1_Γ (T_l - T_l') 1_{Γᶜ}‖_q ^ q = o(l)` as `l → ∞`. This is the last step of (4.122). -/
theorem isLittleO_eSchattenNorm_bandSet_sub_leftGaussOperator
    (h : BirmanSolomyakSingularValueBound) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (fun l : ℝ ↦ ((Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet ∘L
        (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet.compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q).toReal) =o[atTop] fun l : ℝ ↦ l := by
  obtain ⟨C, σ, hC0, hσ₀, hσ₁, hC⟩ :=
    h.exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le_rpow hq hq1
  -- the bound is `o(l)`
  have h1 : (fun l : ℝ ↦ l ^ σ * Real.log (1 + l) ^ (q / 2)) =o[atTop] fun l : ℝ ↦ l := by
    have h2 : (fun l : ℝ ↦ Real.log l ^ (q / 2)) =o[atTop] fun l : ℝ ↦ l ^ (1 - σ) :=
      isLittleO_log_rpow_rpow_atTop _ (by linarith)
    have h3 : (fun l : ℝ ↦ Real.log (1 + l) ^ (q / 2)) =O[atTop]
        fun l : ℝ ↦ Real.log l ^ (q / 2) := by
      refine IsBigO.of_bound (2 ^ (q / 2)) ?_
      filter_upwards [eventually_ge_atTop 2] with l hl
      have hlog0 : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
      have hlog1 : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
      have h5 : Real.log (1 + l) ≤ 2 * Real.log l := by
        have h : 1 + l ≤ l ^ 2 := by nlinarith
        calc Real.log (1 + l) ≤ Real.log (l ^ 2) := Real.log_le_log (by linarith) h
          _ = 2 * Real.log l := by
            rw [Real.log_pow]
            norm_num
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog1 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), ← Real.mul_rpow zero_le_two hlog0]
      exact Real.rpow_le_rpow hlog1 h5 (by positivity)
    have h4 := (isBigO_refl (fun l : ℝ ↦ l ^ σ) atTop).mul_isLittleO (h3.trans_isLittleO h2)
    refine h4.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    rw [← Real.rpow_add hl, add_sub_cancel, Real.rpow_one]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound C ?_) h1
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hnn : 0 ≤ l ^ σ * Real.log (1 + l) ^ (q / 2) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hnn]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 hnn) (hC l hl)

end BirmanSolomyakSingularValueBound

end EnhancedAreaLaws
