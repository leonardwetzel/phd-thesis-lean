/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums
public import EnhancedAreaLaws.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Derivative bounds for the kernel `g_l`

This file proves Lemma A.2.2 of the thesis. It concerns the function `g_l` of equations (4.100)
and (A.42),
```
g_l (x, y) = sinc (x - y) * exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
  (f_l ((x + y) / (2 * l)) - f_l (x / l)),
```
where `sinc t = sin t / t` with `sinc 0 = 1`, and where `f_l = smoothedIndicator l` is the
function of equation (4.5). In the proof of Lemma 4.3.2 of the thesis, `g_l` describes, up to a
scaling transformation and a constant factor, the difference of the integral kernels (4.4)
and (4.94). The lemma bounds the derivatives of `g_l` with respect to its first argument: for
every `s` there is a constant `C` such that for all `l ≥ 1` and all real `x` and `y`,
```
|∂ₓ ^ s g_l (x, y)| ≤ C * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) *
  ∑ γ ∈ range (s + 1), |2⁻¹ ^ γ * f_l^(γ) ((x + y) / (2 * l)) - f_l^(γ) (x / l)|.
```

## Main definitions

* `EnhancedAreaLaws.kernelDifference`: the function `g_l`, as a function of `l`, `x` and `y`.

## Main statements

* `EnhancedAreaLaws.contDiff_kernelDifference`, `EnhancedAreaLaws.continuous_kernelDifference`:
  `g_l` is smooth, in particular continuous, as a function of the pair `(x, y)`.
* `EnhancedAreaLaws.contDiff_kernelDifference_left`: `g_l` is smooth in its first argument.
* `EnhancedAreaLaws.abs_iteratedDeriv_mul_le`: if the derivatives of `f` and `g` at `x` up to
  order `n` are bounded by `a` and `b`, then the `n`-th derivative of `f * g` at `x` is bounded
  by `2 ^ n * a * b`.
* `EnhancedAreaLaws.exists_forall_abs_iteratedDeriv_exp_neg_sub_sq_div_le`: estimate (A.46), the
  bound `|∂ₓ ^ k exp (-(x - y) ^ 2 / (4 * l ^ 2))| ≤ B * exp (-(x - y) ^ 2 / (8 * l ^ 2))` for
  `l ≥ 1`.
* `EnhancedAreaLaws.exists_pos_forall_abs_iteratedDeriv_kernelDifference_le`,
  `EnhancedAreaLaws.exists_forall_abs_iteratedDeriv_kernelDifference_le`: Lemma A.2.2.

## Implementation notes

* The definition of `g_l` makes sense for all real `l`, and the regularity statements are proved
  without any assumption on `l`. The assumption `1 ≤ l` of the thesis is only needed for the
  bounds on the derivatives.
* The thesis asks for a positive constant `C` in Lemma A.2.2. This is the statement of
  `EnhancedAreaLaws.exists_pos_forall_abs_iteratedDeriv_kernelDifference_le`. The version
  `EnhancedAreaLaws.exists_forall_abs_iteratedDeriv_kernelDifference_le` does not mention the
  sign of `C`.
* Instead of the Leibniz rule (A.44) for three factors we use the Leibniz rule for two factors
  twice, in the form of the bound `EnhancedAreaLaws.abs_iteratedDeriv_mul_le`.
* The Hermite polynomials of (A.45) do not appear explicitly. We only use that the derivatives of
  the Gaussian `exp (-u ^ 2)` are polynomial multiples of the Gaussian, see
  `EnhancedAreaLaws.exists_polynomial_iteratedDeriv_exp_neg_sq`.
-/

@[expose] public section

open Real

open scoped Polynomial

namespace EnhancedAreaLaws

/-! ### Iterated derivatives of products and of rescaled functions -/

/-- If the derivatives of `f` and `g` at `x` up to order `n` are bounded by `a` and `b`,
respectively, then the `n`-th derivative of `f * g` at `x` is bounded by `2 ^ n * a * b`. -/
@[to_fun abs_iteratedDeriv_fun_mul_le]
theorem abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} {n : ℕ} {x a b : ℝ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (ha : ∀ i ≤ n, |iteratedDeriv i f x| ≤ a)
    (hb : ∀ i ≤ n, |iteratedDeriv i g x| ≤ b) :
    |iteratedDeriv n (f * g) x| ≤ 2 ^ n * a * b := by
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha 0 n.zero_le)
  rw [iteratedDeriv_mul hf hg]
  calc |∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x|
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (a * b) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
      gcongr
      · exact ha i (Finset.mem_range_succ_iff.1 hi)
      · exact hb (n - i) (n.sub_le i)
    _ = 2 ^ n * a * b := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
        mul_assoc]

/-- The iterated derivatives of the rescaled function `x ↦ f (x / c)`. -/
theorem iteratedDeriv_comp_div_const {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (c : ℝ) :
    iteratedDeriv n (fun x ↦ f (x / c)) = fun x ↦ c⁻¹ ^ n * iteratedDeriv n f (x / c) := by
  simpa only [div_eq_inv_mul] using iteratedDeriv_comp_const_mul hf c⁻¹

/-! ### Derivatives of the Gaussian -/

/-- The derivatives of the Gaussian `exp (-u ^ 2)` are polynomial multiples of the Gaussian. Up to
the sign `(-1) ^ k`, the polynomial for the `k`-th derivative is the Hermite polynomial of
equation (2.17) of the thesis. -/
theorem exists_polynomial_iteratedDeriv_exp_neg_sq (k : ℕ) :
    ∃ P : ℝ[X], ∀ u : ℝ,
      iteratedDeriv k (fun u ↦ exp (-u ^ 2)) u = P.eval u * exp (-u ^ 2) := by
  induction k with
  | zero => exact ⟨1, fun u ↦ by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun u ↦ ?_⟩
    have h := hasDerivAt_eval_mul_exp_neg_sq P 0 u
    simp only [add_zero] at h
    rw [iteratedDeriv_succ, funext hP]
    exact h.deriv

/-- The derivatives of the Gaussian `exp (-u ^ 2)` are bounded by constant multiples of the wider
Gaussian `exp (-u ^ 2 / 2)`. -/
theorem exists_forall_abs_iteratedDeriv_exp_neg_sq_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ u : ℝ,
      |iteratedDeriv k (fun u ↦ exp (-u ^ 2)) u| ≤ B * exp (-u ^ 2 / 2) := by
  obtain ⟨P, hP⟩ := exists_polynomial_iteratedDeriv_exp_neg_sq k
  obtain ⟨B, hB⟩ := exists_forall_abs_eval_mul_exp_neg_sq_le P
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (by simpa using hB 0)
  refine ⟨B, hB₀, fun u ↦ ?_⟩
  rw [hP, abs_mul, abs_of_pos (exp_pos _)]
  exact hB u

/-- **Estimate (A.46)**: for `l ≥ 1`, the derivatives with respect to `x` of the Gaussian factor
`exp (-(x - y) ^ 2 / (4 * l ^ 2))` of `g_l` are bounded by constant multiples of the wider
Gaussian `exp (-(x - y) ^ 2 / (8 * l ^ 2))`. The constant depends only on the order of the
derivative. -/
theorem exists_forall_abs_iteratedDeriv_exp_neg_sub_sq_div_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ l x y : ℝ, 1 ≤ l →
      |iteratedDeriv k (fun x ↦ exp (-(x - y) ^ 2 / (4 * l ^ 2))) x| ≤
        B * exp (-(x - y) ^ 2 / (8 * l ^ 2)) := by
  obtain ⟨B, hB₀, hB⟩ := exists_forall_abs_iteratedDeriv_exp_neg_sq_le k
  refine ⟨B, hB₀, fun l x y hl ↦ ?_⟩
  have hl₀ : 0 ≤ (2 * l)⁻¹ := inv_nonneg.2 (by linarith)
  have hl₁ : (2 * l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h₁ : (fun x ↦ exp (-(x - y) ^ 2 / (4 * l ^ 2))) =
      fun x ↦ exp (-((x - y) / (2 * l)) ^ 2) := by
    ext x
    congr 1
    ring
  have h₂ : -(x - y) ^ 2 / (8 * l ^ 2) = -((x - y) / (2 * l)) ^ 2 / 2 := by ring
  rw [h₁, h₂, iteratedDeriv_comp_sub_const k (fun x ↦ exp (-(x / (2 * l)) ^ 2)) y,
    iteratedDeriv_comp_div_const (f := fun u ↦ exp (-u ^ 2)) (by fun_prop), abs_mul, abs_pow,
    abs_of_nonneg hl₀]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hl₀ hl₁)).trans (hB _)

/-! ### The function `g_l` -/

/-- The function `g_l` of equations (4.100) and (A.42) of the thesis: the product of
`sinc (x - y)`, of the Gaussian `exp (-(x - y) ^ 2 / (4 * l ^ 2))` and of the difference
`f_l ((x + y) / (2 * l)) - f_l (x / l)`, where `f_l` is the Gaussian-smoothed indicator function
of the interval `[-l, l]`. -/
noncomputable def kernelDifference (l x y : ℝ) : ℝ :=
  Real.sinc (x - y) * Real.exp (-(x - y) ^ 2 / (4 * l ^ 2)) *
    (smoothedIndicator l ((x + y) / (2 * l)) - smoothedIndicator l (x / l))

attribute [local fun_prop] contDiff_smoothedIndicator

/-- The function `g_l` is smooth, and even real-analytic, as a function of two variables. -/
@[fun_prop]
theorem contDiff_kernelDifference (l : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ kernelDifference l p.1 p.2 := by
  unfold kernelDifference
  fun_prop

/-- The function `g_l` is smooth in its first argument. -/
theorem contDiff_kernelDifference_left (l y : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x ↦ kernelDifference l x y := by
  fun_prop

/-- The function `g_l` is smooth in its second argument. -/
theorem contDiff_kernelDifference_right (l x : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun y ↦ kernelDifference l x y := by
  fun_prop

/-- The function `g_l` is continuous, as a function of two variables. -/
@[fun_prop]
theorem continuous_kernelDifference (l : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ kernelDifference l p.1 p.2 :=
  (contDiff_kernelDifference l (n := 0)).continuous

/-! ### Lemma A.2.2 -/

/-- The derivatives with respect to `x` of the last factor of `g_l`. -/
theorem iteratedDeriv_smoothedIndicator_sub_smoothedIndicator (γ : ℕ) (l x y : ℝ) :
    iteratedDeriv γ
        (fun x ↦ smoothedIndicator l ((x + y) / (2 * l)) - smoothedIndicator l (x / l)) x =
      l⁻¹ ^ γ * ((2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
        iteratedDeriv γ (smoothedIndicator l) (x / l)) := by
  have hf : ContDiff ℝ γ (smoothedIndicator l) := contDiff_smoothedIndicator l
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_comp_add_const γ (fun x ↦ smoothedIndicator l (x / (2 * l))) y,
    iteratedDeriv_comp_div_const hf, iteratedDeriv_comp_div_const hf, mul_inv, mul_pow]
  ring

/-- For `l ≥ 1`, the factor `l⁻¹ ^ γ` which the chain rule produces in the `γ`-th derivative of
the last factor of `g_l` can be dropped from the bounds, see (A.47) in the thesis. -/
theorem abs_iteratedDeriv_smoothedIndicator_sub_smoothedIndicator_le {l : ℝ} (hl : 1 ≤ l) (γ : ℕ)
    (x y : ℝ) :
    |iteratedDeriv γ
        (fun x ↦ smoothedIndicator l ((x + y) / (2 * l)) - smoothedIndicator l (x / l)) x| ≤
      |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
        iteratedDeriv γ (smoothedIndicator l) (x / l)| := by
  have hl₀ : 0 ≤ l⁻¹ := inv_nonneg.2 (zero_le_one.trans hl)
  rw [iteratedDeriv_smoothedIndicator_sub_smoothedIndicator, abs_mul, abs_pow, abs_of_nonneg hl₀]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hl₀ (inv_le_one_of_one_le₀ hl))

/-- **Lemma A.2.2** with a positive constant, as it is stated in the thesis: for every order `s`
there is a constant `C > 0`, depending only on `s`, such that for all `l ≥ 1` and all `x` and `y`
the `s`-th derivative of `g_l` with respect to its first argument is bounded by
`C * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2))` times the sum over `γ ≤ s` of
`|2⁻¹ ^ γ * f_l^(γ) ((x + y) / (2 * l)) - f_l^(γ) (x / l)|`, where `f_l^(γ)` is the `γ`-th
derivative of `f_l`. -/
theorem exists_pos_forall_abs_iteratedDeriv_kernelDifference_le (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l x y : ℝ, 1 ≤ l →
      |iteratedDeriv s (fun x ↦ kernelDifference l x y) x| ≤
        C * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) *
          ∑ γ ∈ Finset.range (s + 1),
            |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
              iteratedDeriv γ (smoothedIndicator l) (x / l)| := by
  choose B hB₀ hB using exists_forall_abs_iteratedDeriv_exp_neg_sub_sq_div_le
  -- a common constant for the derivatives up to order `s` of the Gaussian factor
  obtain ⟨B', hB', hBB'⟩ : ∃ B' : ℝ, 0 < B' ∧ ∀ k ≤ s, B k ≤ B' := by
    refine ⟨1 + ∑ k ∈ Finset.range (s + 1), B k, ?_, fun k hk ↦ ?_⟩
    · exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ ↦ hB₀ k)
    · exact (Finset.single_le_sum (fun k _ ↦ hB₀ k) (Finset.mem_range_succ_iff.2 hk)).trans
        (le_add_of_nonneg_left zero_le_one)
  refine ⟨2 ^ s * (2 ^ s * (3 * B')), by positivity, fun l x y hl ↦ ?_⟩
  set T : ℕ → ℝ := fun γ ↦
    |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
      iteratedDeriv γ (smoothedIndicator l) (x / l)|
  -- bounds for the derivatives up to order `s` of the three factors of `g_l`
  have h₁ (i : ℕ) : |iteratedDeriv i (fun x ↦ sinc (x - y)) x| ≤ 3 * (1 + |x - y|)⁻¹ := by
    rw [iteratedDeriv_comp_sub_const, ← div_eq_mul_inv]
    exact abs_iteratedDeriv_sinc_le_three_div_one_add_abs i (x - y)
  have h₂ : ∀ i ≤ s, |iteratedDeriv i (fun x ↦ exp (-(x - y) ^ 2 / (4 * l ^ 2))) x| ≤
      B' * exp (-(x - y) ^ 2 / (8 * l ^ 2)) := fun i hi ↦
    (hB i l x y hl).trans (mul_le_mul_of_nonneg_right (hBB' i hi) (exp_pos _).le)
  have h₃ : ∀ i ≤ s, |iteratedDeriv i
      (fun x ↦ smoothedIndicator l ((x + y) / (2 * l)) - smoothedIndicator l (x / l)) x| ≤
      ∑ γ ∈ Finset.range (s + 1), T γ := fun i hi ↦
    (abs_iteratedDeriv_smoothedIndicator_sub_smoothedIndicator_le hl i x y).trans
      (Finset.single_le_sum (f := T) (fun γ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.2 hi))
  -- bounds for the derivatives up to order `s` of the product of the first two factors
  have h₁₂ : ∀ i ≤ s, |iteratedDeriv i
      (fun x ↦ sinc (x - y) * exp (-(x - y) ^ 2 / (4 * l ^ 2))) x| ≤
      2 ^ s * (3 * (1 + |x - y|)⁻¹) * (B' * exp (-(x - y) ^ 2 / (8 * l ^ 2))) := by
    intro i hi
    refine (abs_iteratedDeriv_fun_mul_le (by fun_prop) (by fun_prop) (fun j _ ↦ h₁ j)
      fun j hj ↦ h₂ j (hj.trans hi)).trans ?_
    gcongr
    norm_num
  calc |iteratedDeriv s (fun x ↦ kernelDifference l x y) x|
    _ ≤ 2 ^ s * (2 ^ s * (3 * (1 + |x - y|)⁻¹) * (B' * exp (-(x - y) ^ 2 / (8 * l ^ 2)))) *
        ∑ γ ∈ Finset.range (s + 1), T γ :=
      abs_iteratedDeriv_fun_mul_le (by fun_prop) (by fun_prop) h₁₂ h₃
    _ = _ := by ring

/-- **Lemma A.2.2**: for every order `s` there is a constant `C`, depending only on `s`, such that
for all `l ≥ 1` and all `x` and `y` the `s`-th derivative of `g_l` with respect to its first
argument is bounded by `C * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2))` times the sum over
`γ ≤ s` of `|2⁻¹ ^ γ * f_l^(γ) ((x + y) / (2 * l)) - f_l^(γ) (x / l)|`, where `f_l^(γ)` is the
`γ`-th derivative of `f_l`. See `exists_pos_forall_abs_iteratedDeriv_kernelDifference_le` for a
version which records that `C` can be chosen positive. -/
theorem exists_forall_abs_iteratedDeriv_kernelDifference_le (s : ℕ) :
    ∃ C : ℝ, ∀ l x y : ℝ, 1 ≤ l →
      |iteratedDeriv s (fun x ↦ kernelDifference l x y) x| ≤
        C * (1 + |x - y|)⁻¹ * exp (-(x - y) ^ 2 / (8 * l ^ 2)) *
          ∑ γ ∈ Finset.range (s + 1),
            |(2 : ℝ)⁻¹ ^ γ * iteratedDeriv γ (smoothedIndicator l) ((x + y) / (2 * l)) -
              iteratedDeriv γ (smoothedIndicator l) (x / l)| :=
  let ⟨C, _, hC⟩ := exists_pos_forall_abs_iteratedDeriv_kernelDifference_le s
  ⟨C, hC⟩

end EnhancedAreaLaws
