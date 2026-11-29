/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.SecondMainResult.IndexSets
public import EnhancedAreaLaws.SecondMainResult.SineIntegralBounds

/-!
# The upper bound near the diagonal (thesis, equations (5.50) to (5.65))

The proof of the upper bound in Lemma 5.2.1 of the thesis splits the sum of the integrals
`𝒳_{n,m}(l)` of equation (5.5) over the pairs `(n, m)` of natural numbers, which label a band
`I_n` and a gap `J_m` of the set `Γ_α`, into the contributions of the diagonal pairs, of the
pairs near the diagonal and of the pairs far away from the diagonal, see
`EnhancedAreaLaws.tsum_bandGapIntegral_eq_add`. This file estimates the contribution of the set
`𝒩` of pairs near the diagonal, see equation (5.32) and `EnhancedAreaLaws.nearPairs`: for
`0 ≤ α ≤ 1` and `2 ≤ l` it is at most `C * l ^ (1 / (1 - α)) * log l` if `α < 1 / 2`, and at
most `C * l ^ 2` if `1 / 2 ≤ α`.

## Main statements

* `EnhancedAreaLaws.exists_forall_tsum_nearPairs_bandGapIntegral_le`: the bound for the sum of
  the integrals `𝒳_{n,m}(l)` over the pairs near the diagonal.

## Outline of the proof

Let `c_n = c_{α,n}` be the numbers of equation (A.61), let `ξ_k = k ^ (-α)`, let `d_{n,m}` be
the distance of `I_n` and `J_m`, see (5.67), and let `g_{l,n,m}` be the integral of the squared
sine kernel over `I_n ×ˢ J_m`, see (5.66).

* By Lemma A.3.3, `𝒳_{n,m}(l)` is at most
  `C * exp (-(c_n - c_m) ^ 2) * f_l ((c_n + c_m) / 2) ^ 2 * g_{l,n,m}`. This is estimate (5.50).
* Large indices, (5.51) to (5.53): if `c_n > 4 * l` or `c_m > 4 * l`, then
  `f_l ((c_n + c_m) / 2) ^ 2 ≤ exp (-c_n ^ 2 / 8) * exp (-c_m ^ 2 / 8) / 4`, and `g_{l,n,m} ≤ C`
  by Lemma 5.2.2 (i), since a pair near the diagonal is not diagonal. The sum of these bounds
  over all pairs is a constant.
* Small indices, (5.54) to (5.60): if `c_n ≤ 4 * l` and `c_m ≤ 4 * l`, then Lemma 5.2.2 (ii) and
  `log (1 + u) ≤ u` give `𝒳_{n,m}(l) ≤ C * l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2`.
  For a pair `(n, n + 1 + ν)` near and above the diagonal this is at most
  `C / ((n + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2`, and for a pair `(m + 2 + ν, m)` near and below
  the diagonal the same holds with `m` in place of `n`.
* The sum over `ν`, (5.61): the sum of `1 / ((n + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2` over all
  `ν` is at most `2 / ((n + 1) ^ α / l + 1 / 2)`.
* The sum over `n`, (5.62) to (5.65): for `α < 1 / 2` we use that `2 / ((n + 1) ^ α / l + 1 / 2)`
  is at most `4` and that there are at most `(4 * l) ^ (1 / (1 - α)) + 1` numbers `n` with
  `c_n ≤ 4 * l`. For `1 / 2 ≤ α` we use that it is at most `2 * l * ξ_{n+1}` and that the sum of
  `ξ_{n+1}` over the numbers `n` with `c_n ≤ 4 * l` is of order `l`.

## Implementation notes

* The thesis assumes `0 < α ≤ 1`. The proof also covers `α = 0`. The cases `α < 1` and `α = 1`,
  which the thesis treats one after the other, are not distinguished: the conditions
  `n ≤ (4 * l) ^ (1 / (1 - α))` and `n ≤ exp (4 * l)` on the indices are replaced by
  `c_n ≤ 4 * l`, and the partial sums `a_n` are controlled by `|a_n - κ * c_n| ≤ κ`, see
  `EnhancedAreaLaws.exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le`.
* The right-hand side of (5.50) needs the constants of Lemma A.3.3, which are missing in the
  printed estimate.
* For the large indices the thesis obtains the bound `C * exp (-l ^ 2 / 2)`. A bound by a
  constant is sufficient and is all that is proved here. The Gaussian factor
  `exp (-(c_n - c_m) ^ 2)` is not needed for the convergence of the double series in (5.52),
  which is at most the square of the series over `exp (-c_n ^ 2 / 8)`. The latter converges for
  all `0 ≤ α ≤ 1`, because `κ * c_n + κ ≥ a_n ≥ log (n + 1)`.
* The thesis only treats the pairs above the diagonal, i.e. the case `n < m ≤ n + n ^ α`. The
  case `m + 1 < n ≤ m + m ^ α + 1` of the pairs below the diagonal is announced before (5.55),
  but it is not carried out. It is similar: here `d_{n,m} = 2 * (a_n - a_{m+1}) ≥
  2 * (n - m - 1) * ξ_n` and `ξ_n ≥ 2 ^ (-α) * ξ_{m+1}`.
* In (5.58) the last equality sign is an inequality, since a factor `2` in front of the sum
  over `k` is dropped. In (5.59) the thesis replaces `(n + 1) ^ α / l` by `n ^ α / l`. This is
  not done here, so that the index `n = 0` does not have to be treated separately.
* The sum over `ν` is estimated by a telescoping sum instead of the integral in (5.61). The
  resulting bound `2 / ((n + 1) ^ α / l + 1 / 2)` contains both (5.62) and (5.64), and it
  includes the term with `ν = 0`. In (5.63) and (5.65) this term is printed as
  `1 / (n ^ α / l + 1)` without the square.
* The set of the indices `n` with `c_n ≤ 4 * l` is not determined: a sum over this set is at
  most `B`, if the sums over `n ≤ N` are at most `B` for all `N` in this set.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace EnhancedAreaLaws

/-! ### Estimate (5.50) -/

/-- **Estimate (5.50)**: for `0 ≤ α ≤ 1` there is a constant `C`, which only depends on `α`, such
that `𝒳_{n,m}(l) ≤ C * exp (-(c_{α,n} - c_{α,m}) ^ 2) * f_l ((c_{α,n} + c_{α,m}) / 2) ^ 2 *
g_{l,n,m}` for all `l` and all natural numbers `n` and `m`. This follows from Lemma A.3.3. -/
private theorem exists_forall_bandGapIntegral_le_mul_bandGapSineIntegral {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n m : ℕ), bandGapIntegral α l n m ≤
      ENNReal.ofReal (C * (exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
        smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2)) *
        bandGapSineIntegral α l n m := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_exp_neg_sub_sq_div_two_le hα₀ hα₁
  obtain ⟨C₂, hC₂⟩ := exists_forall_smoothedIndicator_sq_le hα₀ hα₁
  refine ⟨|C₁| * |C₂|, by positivity, fun l n m ↦ ?_⟩
  calc bandGapIntegral α l n m
    _ ≤ ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α m,
          ENNReal.ofReal (|C₁| * |C₂| * (exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
            smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2)) *
            ENNReal.ofReal (sineKernel l (x - y) ^ 2) := by
      -- the pointwise estimates (A.62) and (A.63) for the integrand of (5.5)
      refine setLIntegral_mono' (measurableSet_decayingBand α n) fun x hx ↦
        setLIntegral_mono' (measurableSet_decayingGap α m) fun y hy ↦ ?_
      rw [eNorm_momentumKernel_one_sq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : exp (-(x - y) ^ 2 / 2) ≤ |C₁| * exp (-(bandCoeff α n - bandCoeff α m) ^ 2) :=
        (hC₁ n m x y hx hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (exp_pos _).le)
      have h₂ : smoothedIndicator l ((x + y) / 2) ^ 2 ≤
          |C₂| * smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2 :=
        (hC₂ l n m x y hx hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg _))
      calc sineKernel l (x - y) ^ 2 * exp (-(x - y) ^ 2 / 2) *
            smoothedIndicator l ((x + y) / 2) ^ 2
        _ ≤ sineKernel l (x - y) ^ 2 * (|C₁| * exp (-(bandCoeff α n - bandCoeff α m) ^ 2)) *
              (|C₂| * smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2) := by
          gcongr
        _ = _ := by ring
    _ = _ := by
      rw [bandGapSineIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The Gaussian factor in (5.50) is at most `1`. -/
private theorem exp_neg_sq_le_one (x : ℝ) : exp (-x ^ 2) ≤ 1 :=
  exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg x))

/-! ### The pairs with a large index -/

/-- The effective cutoff by the function `f_l`, see (5.51) and (5.52): if `a` and `b` are
nonnegative and one of them is larger than `4 * l`, then `f_l ((a + b) / 2) ^ 2` is at most
`exp (-a ^ 2 / 8) * exp (-b ^ 2 / 8) / 4`. -/
private theorem smoothedIndicator_sq_le_exp_mul_exp {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : 4 * l < a ∨ 4 * l < b) :
    smoothedIndicator l ((a + b) / 2) ^ 2 ≤ exp (-a ^ 2 / 8) * exp (-b ^ 2 / 8) / 4 := by
  -- the argument `(a + b) / 2` of `f_l` is at least `2 * l`, see (5.51)
  have hs : 2 * l ≤ (a + b) / 2 := by rcases h with h | h <;> linarith
  have h₀ := smoothedIndicator_nonneg hl ((a + b) / 2)
  have h₁ := smoothedIndicator_le_exp_of_le (l := l) (x := (a + b) / 2) (by linarith)
  have h₂ : ((a + b) / 4) ^ 2 ≤ ((a + b) / 2 - l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc smoothedIndicator l ((a + b) / 2) ^ 2
    _ ≤ (exp (-((a + b) / 2 - l) ^ 2) / 2) ^ 2 := by gcongr
    _ = exp (-((a + b) / 2 - l) ^ 2 + -((a + b) / 2 - l) ^ 2) / 4 := by
      rw [exp_add]
      ring
    _ ≤ exp (-a ^ 2 / 8 + -b ^ 2 / 8) / 4 := by
      refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) zero_le_four
      nlinarith [mul_nonneg ha hb, h₂]
    _ = exp (-a ^ 2 / 8) * exp (-b ^ 2 / 8) / 4 := by rw [exp_add]

/-- The pairs with a large index, see (5.51) to (5.53): for `0 ≤ α ≤ 1` there is a constant `C`,
which only depends on `α`, such that
`𝒳_{n,m}(l) ≤ C * exp (-c_{α,n} ^ 2 / 8) * exp (-c_{α,m} ^ 2 / 8)` for all `0 ≤ l` and all
natural numbers `n` and `m` with `m ≠ n`, `m ≠ n - 1`, and `c_{α,n} > 4 * l` or
`c_{α,m} > 4 * l`. -/
private theorem exists_forall_bandGapIntegral_le_exp_mul_exp {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n m : ℕ), 0 ≤ l → m ≠ n → m + 1 ≠ n →
      (4 * l < bandCoeff α n ∨ 4 * l < bandCoeff α m) →
      bandGapIntegral α l n m ≤
        ENNReal.ofReal (C * (exp (-bandCoeff α n ^ 2 / 8) * exp (-bandCoeff α m ^ 2 / 8))) := by
  obtain ⟨C, hC, h⟩ := exists_forall_bandGapIntegral_le_mul_bandGapSineIntegral hα₀ hα₁
  refine ⟨C * (4 ^ α / (4 * π ^ 2)), by positivity, fun l n m hl h₁ h₂ h₃ ↦ ?_⟩
  have h₄ := smoothedIndicator_sq_le_exp_mul_exp hl (bandCoeff_nonneg α n) (bandCoeff_nonneg α m)
    h₃
  have h₅ : exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
      smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2 ≤
        exp (-bandCoeff α n ^ 2 / 8) * exp (-bandCoeff α m ^ 2 / 8) :=
    calc exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
          smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2
      _ ≤ 1 * (exp (-bandCoeff α n ^ 2 / 8) * exp (-bandCoeff α m ^ 2 / 8) / 4) :=
        mul_le_mul (exp_neg_sq_le_one _) h₄ (sq_nonneg _) zero_le_one
      _ ≤ exp (-bandCoeff α n ^ 2 / 8) * exp (-bandCoeff α m ^ 2 / 8) := by
        rw [one_mul]
        exact div_le_self (by positivity) (by norm_num)
  calc bandGapIntegral α l n m
    _ ≤ ENNReal.ofReal (C * (exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
          smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2)) *
          bandGapSineIntegral α l n m := h l n m
    _ ≤ ENNReal.ofReal (C * (exp (-bandCoeff α n ^ 2 / 8) * exp (-bandCoeff α m ^ 2 / 8))) *
          ENNReal.ofReal (4 ^ α / (4 * π ^ 2)) :=
      -- Lemma 5.2.2 (i)
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₅ hC))
        (bandGapSineIntegral_le_of_ne hα₀ l h₁ h₂)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- For `α ≤ 1` the partial sums `a_n(α)` are at least `log (n + 1)`. -/
private theorem log_add_one_le_bandSum {α : ℝ} (hα : α ≤ 1) (n : ℕ) :
    log ((n : ℝ) + 1) ≤ bandSum α n :=
  (log_add_one_le_bandSum_one n).trans (Finset.sum_le_sum fun _ hk ↦
    rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1) (neg_le_neg hα))

/-- The Gaussians `exp (-c_{α,n} ^ 2 / 8)` decay at least like `(n + 1) ^ (-2)`: the numbers
`c_{α,n}` grow at least logarithmically, since `κ * c_{α,n} + κ ≥ a_n(α) ≥ log (n + 1)`. -/
private theorem exists_forall_exp_neg_bandCoeff_sq_div_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ K : ℝ, ∀ n : ℕ, exp (-bandCoeff α n ^ 2 / 8) ≤ K / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨κ, -, h⟩ := exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le hα₀ hα₁
  refine ⟨exp (8 * κ ^ 2 + 2 * κ), fun n ↦ ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h₁ := log_add_one_le_bandSum hα₁ n
  have h₂ := (abs_le.1 (h n)).2
  have h₃ : exp (2 * log ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ 2 := by
    rw [two_mul, exp_add, exp_log hn, sq]
  rw [← h₃, ← exp_sub, exp_le_exp]
  -- `2 * log (n + 1) ≤ 2 * κ * c_{α,n} + 2 * κ ≤ c_{α,n} ^ 2 / 8 + 8 * κ ^ 2 + 2 * κ`
  nlinarith [sq_nonneg (bandCoeff α n - 8 * κ)]

/-- The Gaussians `exp (-c_{α,n} ^ 2 / 8)` are summable, see (5.52) and (5.53). -/
private theorem summable_exp_neg_bandCoeff_sq_div {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Summable fun n : ℕ ↦ exp (-bandCoeff α n ^ 2 / 8) := by
  obtain ⟨K, hK⟩ := exists_forall_exp_neg_bandCoeff_sq_div_le hα₀ hα₁
  have h : Summable fun n : ℕ ↦ K / ((n : ℝ) + 1) ^ 2 :=
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left K).congr
      fun n ↦ by
        push_cast
        ring
  exact Summable.of_nonneg_of_le (fun n ↦ (exp_pos _).le) hK h

/-- The double series in (5.52) is the square of a series. -/
private theorem tsum_prod_ofReal_mul_mul {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (hs : Summable e) :
    ∑' p : ℕ × ℕ, ENNReal.ofReal (C * (e p.1 * e p.2)) =
      ENNReal.ofReal (C * ((∑' n, e n) * ∑' n, e n)) := by
  have h : ∑' n, ENNReal.ofReal (e n) = ENNReal.ofReal (∑' n, e n) :=
    (ENNReal.ofReal_tsum_of_nonneg he hs).symm
  calc ∑' p : ℕ × ℕ, ENNReal.ofReal (C * (e p.1 * e p.2))
    _ = ∑' p : ℕ × ℕ, ENNReal.ofReal C * (ENNReal.ofReal (e p.1) * ENNReal.ofReal (e p.2)) :=
      tsum_congr fun p ↦ by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (he _)]
    _ = ENNReal.ofReal C * ∑' n, ∑' m, ENNReal.ofReal (e n) * ENNReal.ofReal (e m) := by
      rw [ENNReal.tsum_mul_left,
        tsum_prod (f := fun n m ↦ ENNReal.ofReal (e n) * ENNReal.ofReal (e m))]
    _ = ENNReal.ofReal C * (ENNReal.ofReal (∑' n, e n) * ENNReal.ofReal (∑' n, e n)) := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, h]
    _ = _ := by rw [← ENNReal.ofReal_mul (tsum_nonneg he), ← ENNReal.ofReal_mul hC]

/-! ### The pairs with small indices -/

/-- The pairs with small indices, see (5.54) and (5.55): for `0 ≤ α ≤ 1` there is a constant
`C`, which only depends on `α`, such that
`𝒳_{n,m}(l) ≤ C * l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2` for all `0 ≤ l` and all
natural numbers `n` and `m`. -/
private theorem exists_forall_bandGapIntegral_le_sq_mul_div {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n m : ℕ), 0 ≤ l → bandGapIntegral α l n m ≤
      ENNReal.ofReal (C * (l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) /
        (1 + l * bandGapDist α n m) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_forall_bandGapIntegral_le_mul_bandGapSineIntegral hα₀ hα₁
  refine ⟨C * (9 / π ^ 2), by positivity, fun l n m hl ↦ ?_⟩
  -- the Gaussian factor and `f_l` are at most `1`
  have h₁ : exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
      smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2 ≤ 1 :=
    (mul_le_mul (exp_neg_sq_le_one _)
      (pow_le_one₀ (smoothedIndicator_nonneg hl _) (smoothedIndicator_le_one l _)) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  -- `log (1 + u) ≤ u`
  have h₂ := log_le_sub_one_of_pos (x := 1 + l ^ 2 * (((n : ℝ) + 1) ^ (-α) *
    ((m : ℝ) + 1) ^ (-α)) / (1 + l * bandGapDist α n m) ^ 2) (by positivity)
  rw [add_sub_cancel_left] at h₂
  calc bandGapIntegral α l n m
    _ ≤ ENNReal.ofReal (C * (exp (-(bandCoeff α n - bandCoeff α m) ^ 2) *
          smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2)) *
          bandGapSineIntegral α l n m := h l n m
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (9 / π ^ 2 *
          (l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) /
            (1 + l * bandGapDist α n m) ^ 2)) :=
      -- Lemma 5.2.2 (ii)
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC h₁))
        ((bandGapSineIntegral_le_log α hl n m).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂ (by positivity))))
    _ = _ := by rw [← ENNReal.ofReal_mul hC, mul_assoc]

/-- The sum `a_K - a_j` of the `K - j` numbers `ξ_k`, `j < k ≤ K`, is at least
`(K - j) * ξ_K`, see (5.59). -/
private theorem sub_mul_rpow_le_bandSum_sub {α : ℝ} (hα : 0 ≤ α) {j K : ℕ} (h : j ≤ K) :
    ((K : ℝ) - j) * (K : ℝ) ^ (-α) ≤ bandSum α K - bandSum α j := by
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    have h₁ : (K : ℝ) ^ (-α) ≤ ((k + 1 : ℕ) : ℝ) ^ (-α) :=
      rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hk) (neg_nonpos.2 hα)
    rw [bandSum_succ] at ih
    push_cast at ih h₁
    linarith

/-- The numbers `n ^ α` with `0 ≤ α ≤ 1` are at most `n + 1`. This includes `0 ^ 0 = 1`. -/
private theorem natCast_rpow_le_add_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (n : ℕ) :
    (n : ℝ) ^ α ≤ n + 1 :=
  calc (n : ℝ) ^ α
    _ ≤ ((n : ℝ) + 1) ^ α := rpow_le_rpow n.cast_nonneg (by linarith) hα₀
    _ ≤ ((n : ℝ) + 1) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by simp) hα₁
    _ = n + 1 := rpow_one _

/-- If `0 < K ≤ 2 * (k + 1)`, then `ξ_K ≥ 2 ^ (-α) * ξ_{k+1}`, see (5.56) and (5.59). -/
private theorem two_rpow_neg_mul_rpow_neg_le {α : ℝ} (hα : 0 ≤ α) {k K : ℕ} (hK : 0 < K)
    (h : (K : ℝ) ≤ 2 * ((k : ℝ) + 1)) :
    (2 : ℝ) ^ (-α) * ((k : ℝ) + 1) ^ (-α) ≤ (K : ℝ) ^ (-α) := by
  rw [← mul_rpow zero_le_two (by positivity)]
  exact rpow_le_rpow_of_nonpos (by exact_mod_cast hK) h (neg_nonpos.2 hα)

/-- The algebraic step in (5.58): if `x ≤ w ^ 2` and `(1 + s) * w ≤ d`, where `w = W⁻¹`, then
`l ^ 2 * x / (1 + l * d) ^ 2` is at most `1 / (W / l + 1 + s) ^ 2`. This is applied to
`x = ξ_{n+1} * ξ_{m+1}`, to `d = d_{n,m}` and to the larger one of the numbers `ξ_{n+1}` and
`ξ_{m+1}` as `w`. -/
private theorem sq_mul_div_one_add_mul_sq_le {l W s x d : ℝ} (hl : 0 < l) (hW : 0 < W)
    (hs : 0 ≤ s) (hx : x ≤ W⁻¹ ^ 2) (hd : (1 + s) * W⁻¹ ≤ d) :
    l ^ 2 * x / (1 + l * d) ^ 2 ≤ 1 / (W / l + 1 + s) ^ 2 := by
  calc l ^ 2 * x / (1 + l * d) ^ 2
    _ ≤ l ^ 2 * W⁻¹ ^ 2 / (1 + l * ((1 + s) * W⁻¹)) ^ 2 := by gcongr
    _ = 1 / (W / l + 1 + s) ^ 2 := by
      field_simp
      ring

/-- **Estimates (5.56) to (5.59)**: for a pair `(n, m)` near the diagonal with `n < m`, i.e.
with `n < m ≤ n + n ^ α`, the quotient `l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2` is at
most `1 / ((n + 1) ^ α / l + 1 + 2 ^ (-α) * (m - n - 1)) ^ 2`. -/
private theorem sq_mul_rpow_div_le_of_lt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {l : ℝ}
    (hl : 0 < l) {n m : ℕ} (hnm : n < m) (hm : (m : ℝ) ≤ n + (n : ℝ) ^ α) :
    l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) / (1 + l * bandGapDist α n m) ^ 2 ≤
      1 / (((n : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ((m : ℝ) - n - 1)) ^ 2 := by
  have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hw : ((n : ℝ) + 1) ^ (-α) = (((n : ℝ) + 1) ^ α)⁻¹ := rpow_neg (by positivity) α
  have hm₀ : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  -- `ξ_{m+1} ≤ ξ_{n+1}`, see (5.56)
  have h₁ : ((m : ℝ) + 1) ^ (-α) ≤ ((n : ℝ) + 1) ^ (-α) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hα₀)
  -- `ξ_m ≥ 2 ^ (-α) * ξ_{n+1}`, since `m ≤ n + n ^ α ≤ 2 * (n + 1)`
  have h₂ := two_rpow_neg_mul_rpow_neg_le hα₀ (k := n) (Nat.zero_lt_of_lt hnm)
    (by linarith [natCast_rpow_le_add_one hα₀ hα₁ n])
  -- `a_m - a_{n+1} ≥ (m - n - 1) * ξ_m ≥ (m - n - 1) * 2 ^ (-α) * ξ_{n+1}`, see (5.59)
  have h₃ := sub_mul_rpow_le_bandSum_sub hα₀ (j := n + 1) hnm
  rw [bandSum_succ] at h₃
  push_cast at h₃
  have h₄ : ((m : ℝ) - (n + 1)) * ((2 : ℝ) ^ (-α) * ((n : ℝ) + 1) ^ (-α)) ≤
      ((m : ℝ) - (n + 1)) * (m : ℝ) ^ (-α) :=
    mul_le_mul_of_nonneg_left h₂ (by linarith)
  have h₅ : 0 ≤ ((m : ℝ) - (n + 1)) * ((2 : ℝ) ^ (-α) * ((n : ℝ) + 1) ^ (-α)) :=
    mul_nonneg (by linarith) (by positivity)
  refine sq_mul_div_one_add_mul_sq_le hl (by positivity)
    (mul_nonneg (by positivity) (by linarith)) ?_ ?_
  · -- `ξ_{n+1} * ξ_{m+1} ≤ ξ_{n+1} ^ 2`
    rw [← hw, sq]
    gcongr
  · -- `d_{n,m} = 2 * (a_m - a_{n+1}) + ξ_{m+1} + ξ_{n+1}`, see (5.57)
    rw [← hw, bandGapDist_of_le α hnm.le]
    linarith

/-- The analogue of (5.56) to (5.59) below the diagonal: for a pair `(n, m)` near the diagonal
with `m + 1 < n`, i.e. with `m + 1 < n ≤ m + m ^ α + 1`, the quotient
`l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2` is at most
`1 / ((m + 1) ^ α / l + 1 + 2 ^ (-α) * (n - m - 2)) ^ 2`. -/
private theorem sq_mul_rpow_div_le_of_succ_lt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {l : ℝ}
    (hl : 0 < l) {n m : ℕ} (hmn : m + 1 < n) (hn : (n : ℝ) ≤ m + (m : ℝ) ^ α + 1) :
    l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) / (1 + l * bandGapDist α n m) ^ 2 ≤
      1 / (((m : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ((n : ℝ) - m - 2)) ^ 2 := by
  have hmn' : (m : ℝ) + 2 ≤ n := by exact_mod_cast hmn
  have hw : ((m : ℝ) + 1) ^ (-α) = (((m : ℝ) + 1) ^ α)⁻¹ := rpow_neg (by positivity) α
  have hq : 1 / 2 ≤ (2 : ℝ) ^ (-α) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hα₁)
  -- `ξ_{n+1} ≤ ξ_{m+1}`
  have h₁ : ((n : ℝ) + 1) ^ (-α) ≤ ((m : ℝ) + 1) ^ (-α) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hα₀)
  -- `ξ_n ≥ 2 ^ (-α) * ξ_{m+1}`, since `n ≤ m + m ^ α + 1 ≤ 2 * (m + 1)`
  have h₂ := two_rpow_neg_mul_rpow_neg_le hα₀ (k := m) (Nat.zero_lt_of_lt hmn)
    (by linarith [natCast_rpow_le_add_one hα₀ hα₁ m])
  -- `a_n - a_{m+1} ≥ (n - m - 1) * ξ_n ≥ (n - m - 1) * 2 ^ (-α) * ξ_{m+1}`
  have h₃ := sub_mul_rpow_le_bandSum_sub hα₀ hmn.le
  rw [bandSum_succ] at h₃
  push_cast at h₃
  have h₄ : ((n : ℝ) - (m + 1)) * ((2 : ℝ) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) ≤
      ((n : ℝ) - (m + 1)) * (n : ℝ) ^ (-α) :=
    mul_le_mul_of_nonneg_left h₂ (by linarith)
  -- `2 * (n - m - 1) * 2 ^ (-α) ≥ 1 + 2 ^ (-α) * (n - m - 2)`, since `2 ^ (-α) ≥ 1 / 2`
  have h₅ : (1 + 2 ^ (-α) * ((n : ℝ) - m - 2)) * ((m : ℝ) + 1) ^ (-α) ≤
      2 * (((n : ℝ) - (m + 1)) * ((2 : ℝ) ^ (-α) * ((m : ℝ) + 1) ^ (-α))) := by
    have h₆ : 1 / 2 * 2 ≤ (2 : ℝ) ^ (-α) * ((n : ℝ) - m) :=
      mul_le_mul hq (by linarith) zero_le_two (by positivity)
    have h₇ : 1 + 2 ^ (-α) * ((n : ℝ) - m - 2) ≤
        2 * (((n : ℝ) - (m + 1)) * (2 : ℝ) ^ (-α)) := by linarith
    calc (1 + 2 ^ (-α) * ((n : ℝ) - m - 2)) * ((m : ℝ) + 1) ^ (-α)
      _ ≤ 2 * (((n : ℝ) - (m + 1)) * (2 : ℝ) ^ (-α)) * ((m : ℝ) + 1) ^ (-α) := by gcongr
      _ = _ := by ring
  refine sq_mul_div_one_add_mul_sq_le hl (by positivity)
    (mul_nonneg (by positivity) (by linarith)) ?_ ?_
  · -- `ξ_{n+1} * ξ_{m+1} ≤ ξ_{m+1} ^ 2`
    rw [← hw, sq]
    gcongr
  · -- `d_{n,m} = 2 * (a_n - a_{m+1})`
    rw [← hw, bandGapDist_of_lt α (Nat.lt_of_succ_lt hmn)]
    linarith

/-! ### The sum over the distance to the diagonal -/

/-- The sum over `ν` in (5.60), estimated by a telescoping sum instead of the integral in
(5.61): if `0 ≤ t` and `1 / 2 ≤ q`, then the partial sums of the series over
`1 / (t + 1 + q * ν) ^ 2` are at most `2 / (t + 1 / 2)`. -/
private theorem sum_range_one_div_add_mul_sq_le {t q : ℝ} (ht : 0 ≤ t) (hq : 1 / 2 ≤ q)
    (N : ℕ) : ∑ ν ∈ Finset.range N, 1 / (t + 1 + q * ν) ^ 2 ≤ 2 / (t + 1 / 2) := by
  -- with `A = t + 1 / 2 + ν / 2`, the term with index `ν` is at most
  -- `1 / (A * (A + 1 / 2)) = 2 / A - 2 / (A + 1 / 2)`
  have key : ∀ ν : ℕ, 1 / (t + 1 + q * ν) ^ 2 ≤
      2 / (t + 1 / 2 + (ν : ℝ) / 2) - 2 / (t + 1 / 2 + ((ν + 1 : ℕ) : ℝ) / 2) := by
    intro ν
    have hB : t + 1 / 2 + ((ν + 1 : ℕ) : ℝ) / 2 = t + 1 / 2 + (ν : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    have hν : 1 / 2 * (ν : ℝ) ≤ q * ν := mul_le_mul_of_nonneg_right hq ν.cast_nonneg
    have hD : t + 1 / 2 + (ν : ℝ) / 2 + 1 / 2 ≤ t + 1 + q * ν := by linarith
    have h₁ : 2 / (t + 1 / 2 + (ν : ℝ) / 2) - 2 / (t + 1 / 2 + (ν : ℝ) / 2 + 1 / 2) =
        1 / ((t + 1 / 2 + (ν : ℝ) / 2) * (t + 1 / 2 + (ν : ℝ) / 2 + 1 / 2)) := by
      field_simp
      ring
    rw [hB, h₁, sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by linarith) hD (by positivity) (by linarith))
  calc ∑ ν ∈ Finset.range N, 1 / (t + 1 + q * ν) ^ 2
    _ ≤ ∑ ν ∈ Finset.range N,
          (2 / (t + 1 / 2 + (ν : ℝ) / 2) - 2 / (t + 1 / 2 + ((ν + 1 : ℕ) : ℝ) / 2)) :=
      Finset.sum_le_sum fun ν _ ↦ key ν
    _ = 2 / (t + 1 / 2 + ((0 : ℕ) : ℝ) / 2) - 2 / (t + 1 / 2 + (N : ℝ) / 2) :=
      Finset.sum_range_sub' (fun ν : ℕ ↦ 2 / (t + 1 / 2 + (ν : ℝ) / 2)) N
    _ ≤ 2 / (t + 1 / 2) := by
      rw [Nat.cast_zero, zero_div, add_zero]
      exact sub_le_self _ (by positivity)

/-! ### The sum over the bands -/

/-- The sum of `f n` over the natural numbers `n` with a property `P` is at most `B`, if the sum
of `f n` over all `n ≤ N` is at most `B` for every `N` with the property `P`. -/
private theorem tsum_ite_le_of_forall_sum_range_le {P : ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hB : ∀ N, P N → ∑ n ∈ Finset.range (N + 1), f n ≤ B) :
    ∑' n, (if P n then f n else 0) ≤ B := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← Finset.sum_filter]
  rcases (s.filter P).eq_empty_or_nonempty with h₀ | h₀
  · rw [h₀, Finset.sum_empty]
    exact zero_le
  · -- let `N` be the largest element of `s` with the property `P`
    have hN := Finset.max'_mem _ h₀
    exact (Finset.sum_le_sum_of_subset fun n hn ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' _ n hn))).trans
        (hB _ (Finset.mem_filter.1 hN).2)

/-- The partial sums `a_N(α)` as sums over `Finset.range N`. -/
private theorem sum_range_add_one_rpow_neg (α : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-α) = bandSum α N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, bandSum_succ, Nat.cast_add_one]

/-- The order of growth in Theorem 3.2.2 is bounded from below for `2 ≤ l`. -/
private theorem log_two_le_areaLawGrowth (α : ℝ) {l : ℝ} (hl : 2 ≤ l) :
    log 2 ≤ areaLawGrowth α l := by
  rw [areaLawGrowth]
  split_ifs with hα
  · have h₀ : 0 < 1 - α := by linarith
    have h₁ : 1 ≤ l ^ (1 / (1 - α)) := one_le_rpow (by linarith) (by positivity)
    have h₂ : log 2 ≤ log l := log_le_log zero_lt_two hl
    have h₃ : 0 < log 2 := log_pos one_lt_two
    nlinarith
  · nlinarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)]

/-- The sum over the bands in (5.63) and (5.65): for `0 ≤ α ≤ 1` and `2 ≤ l`, the sum of
`1 / ((k + 1) ^ α / l + 1 / 2)` over all `k` with `c_{α,k} ≤ 4 * l` is at most
`C * l ^ (1 / (1 - α)) * log l` if `α < 1 / 2`, and at most `C * l ^ 2` if `1 / 2 ≤ α`. -/
private theorem exists_forall_tsum_ite_bandCoeff_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ∑' k : ℕ, (if bandCoeff α k ≤ 4 * l then
        ENNReal.ofReal (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) else 0) ≤
        ENNReal.ofReal (C * areaLawGrowth α l) := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  rcases lt_or_ge α (1 / 2) with hα | hα
  · -- for `α < 1 / 2` every term is at most `2`, and there are at most
    -- `(4 * l) ^ (1 / (1 - α)) + 1` terms, see (5.62) and (5.63)
    have hα' : 0 < 1 - α := by linarith
    refine ⟨2 * (4 ^ (1 / (1 - α)) + 1) / log 2, by positivity, fun l hl ↦ ?_⟩
    have hl₀ : 0 < l := by linarith
    have hl₁ : 1 ≤ l ^ (1 / (1 - α)) := one_le_rpow (by linarith) (by positivity)
    have hl₂ : log 2 ≤ log l := log_le_log zero_lt_two hl
    refine tsum_ite_le_of_forall_sum_range_le fun N hN ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `c_{α,N} = N ^ (1 - α) ≤ 4 * l` implies `N ≤ (4 * l) ^ (1 / (1 - α))`
    have hN' : (N : ℝ) ≤ 4 ^ (1 / (1 - α)) * l ^ (1 / (1 - α)) := by
      rw [bandCoeff_of_ne_one (by linarith)] at hN
      calc (N : ℝ)
        _ = ((N : ℝ) ^ (1 - α)) ^ (1 / (1 - α)) := by
          rw [one_div, rpow_rpow_inv N.cast_nonneg hα'.ne']
        _ ≤ (4 * l) ^ (1 / (1 - α)) := rpow_le_rpow (by positivity) hN (by positivity)
        _ = 4 ^ (1 / (1 - α)) * l ^ (1 / (1 - α)) := mul_rpow zero_le_four hl₀.le
    calc ∑ k ∈ Finset.range (N + 1), 1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)
      _ ≤ ∑ k ∈ Finset.range (N + 1), (2 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h₁ : 0 ≤ ((k : ℝ) + 1) ^ α / l := by positivity
        rw [div_le_iff₀ (by positivity)]
        linarith
      _ = 2 * ((N : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ 2 * (4 ^ (1 / (1 - α)) + 1) * l ^ (1 / (1 - α)) := by nlinarith
      _ ≤ 2 * (4 ^ (1 / (1 - α)) + 1) * l ^ (1 / (1 - α)) * (log l / log 2) :=
        le_mul_of_one_le_right (by positivity) ((one_le_div hlog).2 hl₂)
      _ = 2 * (4 ^ (1 / (1 - α)) + 1) / log 2 * areaLawGrowth α l := by
        rw [areaLawGrowth, ite_eq_left hα]
        ring
  · -- for `1 / 2 ≤ α` the term with index `k` is at most `l * ξ_{k+1}`, and the sum of the
    -- numbers `ξ_{k+1}` over `k ≤ N` is `a_{N+1} ≤ κ * c_{α,N} + κ + 1`, see (5.64) and (5.65)
    obtain ⟨κ, hκ, h⟩ := exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le hα₀ hα₁
    refine ⟨5 * κ + 1, by positivity, fun l hl ↦ ?_⟩
    have hl₀ : 0 < l := by linarith
    refine tsum_ite_le_of_forall_sum_range_le fun N hN ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := (abs_le.1 (h N)).2
    have h₂ : ((N : ℝ) + 1) ^ (-α) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 hα₀)
    calc ∑ k ∈ Finset.range (N + 1), 1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)
      _ ≤ ∑ k ∈ Finset.range (N + 1), l * ((k : ℝ) + 1) ^ (-α) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc 1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)
          _ ≤ 1 / (((k : ℝ) + 1) ^ α / l) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = l * ((k : ℝ) + 1) ^ (-α) := by
            rw [one_div_div, rpow_neg (by positivity), div_eq_mul_inv]
      _ = l * bandSum α (N + 1) := by rw [← Finset.mul_sum, sum_range_add_one_rpow_neg]
      _ ≤ l * (κ * (4 * l) + κ + 1) := by
        have h₃ : κ * bandCoeff α N ≤ κ * (4 * l) :=
          mul_le_mul_of_nonneg_left hN (by linarith)
        rw [bandSum_succ, Nat.cast_add_one]
        exact mul_le_mul_of_nonneg_left (by linarith) hl₀.le
      _ ≤ (5 * κ + 1) * l ^ 2 := by
        have h₃ : l ≤ l ^ 2 := by nlinarith
        have h₄ : κ * l ≤ κ * l ^ 2 := mul_le_mul_of_nonneg_left h₃ (by linarith)
        linarith
      _ = (5 * κ + 1) * areaLawGrowth α l := by
        rw [areaLawGrowth, ite_eq_right (not_lt.2 hα)]

/-! ### The sum over the pairs near the diagonal -/

/-- A sum over the pairs `(n, m)` of natural numbers to which the diagonal pairs, i.e. the
pairs with `m = n` or `m = n - 1`, do not contribute, is estimated separately for the pairs
`(n, n + 1 + ν)` above the diagonal and for the pairs `(m + 2 + ν, m)` below the diagonal. -/
private theorem tsum_prod_le_tsum_add_two_mul {f a : ℕ × ℕ → ℝ≥0∞} {b : ℕ → ℕ → ℝ≥0∞}
    (h₀ : ∀ n, f (n, n) = 0) (h₁ : ∀ n, f (n + 1, n) = 0)
    (h₂ : ∀ n ν, f (n, n + 1 + ν) ≤ a (n, n + 1 + ν) + b n ν)
    (h₃ : ∀ m ν, f (m + 2 + ν, m) ≤ a (m + 2 + ν, m) + b m ν) :
    ∑' p, f p ≤ ∑' p, a p + 2 * ∑' k, ∑' ν, b k ν := by
  have key : ∀ p : ℕ × ℕ, f p ≤ a p + (∑' ν, if p.2 = p.1 + 1 + ν then b p.1 ν else 0) +
      ∑' ν, if p.1 = p.2 + 2 + ν then b p.2 ν else 0 := by
    rintro ⟨n, m⟩
    rcases lt_trichotomy n m with h | rfl | h
    · -- a pair above the diagonal
      obtain ⟨ν, rfl⟩ : ∃ ν, m = n + 1 + ν := ⟨m - n - 1, by omega⟩
      refine (h₂ n ν).trans (le_add_right (add_le_add le_rfl ?_))
      refine le_trans ?_ (le_tsum _ ν)
      simp
    · rw [h₀]
      exact zero_le
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h'
      · rw [h₁]
        exact zero_le
      · -- a pair below the diagonal
        obtain ⟨ν, rfl⟩ : ∃ ν, n = m + 2 + ν := ⟨n - m - 2, by omega⟩
        refine (h₃ m ν).trans (add_le_add (le_add_right le_rfl) ?_)
        refine le_trans ?_ (le_tsum _ ν)
        simp
  have e₁ : ∑' p : ℕ × ℕ, ∑' ν, (if p.2 = p.1 + 1 + ν then b p.1 ν else 0) =
      ∑' k, ∑' ν, b k ν := by
    rw [tsum_prod (f := fun n m ↦ ∑' ν, if m = n + 1 + ν then b n ν else 0)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_comm]
    exact tsum_congr fun ν ↦ tsum_ite_eq (n + 1 + ν) fun _ ↦ b n ν
  have e₂ : ∑' p : ℕ × ℕ, ∑' ν, (if p.1 = p.2 + 2 + ν then b p.2 ν else 0) =
      ∑' k, ∑' ν, b k ν := by
    rw [tsum_prod (f := fun n m ↦ ∑' ν, if n = m + 2 + ν then b m ν else 0), tsum_comm]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_comm]
    exact tsum_congr fun ν ↦ tsum_ite_eq (m + 2 + ν) fun _ ↦ b m ν
  calc ∑' p, f p
    _ ≤ ∑' p : ℕ × ℕ, (a p + (∑' ν, if p.2 = p.1 + 1 + ν then b p.1 ν else 0) +
          ∑' ν, if p.1 = p.2 + 2 + ν then b p.2 ν else 0) := tsum_le_tsum key
    _ = ∑' p, a p + 2 * ∑' k, ∑' ν, b k ν := by rw [tsum_add, tsum_add, e₁, e₂, add_assoc, two_mul]

/-- The reduction of the sum over the pairs near the diagonal to a sum over the bands, see
(5.50) to (5.61): for `0 ≤ α ≤ 1` there is a constant `C`, which only depends on `α`, such that
the sum of `𝒳_{n,m}(l)` over all pairs `(n, m)` near the diagonal is at most `C` plus `C` times
the sum of `1 / ((k + 1) ^ α / l + 1 / 2)` over all `k` with `c_{α,k} ≤ 4 * l`. -/
private theorem exists_forall_tsum_nearPairs_le_add_mul_tsum {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l →
      ∑' p : ℕ × ℕ, (nearPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p ≤
        ENNReal.ofReal C + ENNReal.ofReal C * ∑' k : ℕ, (if bandCoeff α k ≤ 4 * l then
          ENNReal.ofReal (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) else 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_bandGapIntegral_le_exp_mul_exp hα₀ hα₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_bandGapIntegral_le_sq_mul_div hα₀ hα₁
  have hs := summable_exp_neg_bandCoeff_sq_div hα₀ hα₁
  have he : ∀ n : ℕ, 0 ≤ exp (-bandCoeff α n ^ 2 / 8) := fun n ↦ (exp_pos _).le
  have hq : 1 / 2 ≤ (2 : ℝ) ^ (-α) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hα₁)
  refine ⟨C₁ * ((∑' n : ℕ, exp (-bandCoeff α n ^ 2 / 8)) *
    ∑' n : ℕ, exp (-bandCoeff α n ^ 2 / 8)) + 4 * C₂, by positivity, fun l hl ↦ ?_⟩
  -- a pair `(n, m)` which is not diagonal: if `c_n > 4 * l` or `c_m > 4 * l`, we use the cutoff
  -- by `f_l`, and otherwise a bound `r` for the quotient in (5.55)
  have hpair : ∀ (n m k : ℕ) (r : ℝ), m ≠ n → m + 1 ≠ n →
      (bandCoeff α n ≤ 4 * l → bandCoeff α m ≤ 4 * l → bandCoeff α k ≤ 4 * l ∧
        l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) /
          (1 + l * bandGapDist α n m) ^ 2 ≤ r) →
      bandGapIntegral α l n m ≤
        ENNReal.ofReal (C₁ * (exp (-bandCoeff α n ^ 2 / 8) * exp (-bandCoeff α m ^ 2 / 8))) +
          if bandCoeff α k ≤ 4 * l then ENNReal.ofReal (C₂ * r) else 0 := by
    intro n m k r hnm hnm' h
    by_cases hc : 4 * l < bandCoeff α n ∨ 4 * l < bandCoeff α m
    · exact le_add_right (h₁ l n m hl.le hnm hnm' hc)
    · rw [not_or, not_lt, not_lt] at hc
      obtain ⟨hk, hr⟩ := h hc.1 hc.2
      rw [ite_eq_left hk]
      exact le_add_left ((h₂ l n m hl.le).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hC₂)))
  -- the pairs `(n, n + 1 + ν)` above the diagonal
  have hup : ∀ n ν : ℕ,
      (nearPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) (n, n + 1 + ν) ≤
        ENNReal.ofReal (C₁ * (exp (-bandCoeff α n ^ 2 / 8) *
          exp (-bandCoeff α (n + 1 + ν) ^ 2 / 8))) +
          if bandCoeff α n ≤ 4 * l then ENNReal.ofReal
            (C₂ * (1 / (((n : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2)) else 0 := by
    intro n ν
    by_cases hp : (n, n + 1 + ν) ∈ nearPairs α
    · rw [indicator_of_mem hp]
      refine hpair n (n + 1 + ν) n _ (by omega) (by omega) fun hn _ ↦ ⟨hn, ?_⟩
      have h := sq_mul_rpow_div_le_of_lt hα₀ hα₁ hl (n := n) (m := n + 1 + ν) (by omega)
        (mem_nearPairs.1 hp).1.1
      rwa [show ((n + 1 + ν : ℕ) : ℝ) - n - 1 = ν by push_cast; ring] at h
    · rw [indicator_of_notMem hp]
      exact zero_le
  -- the pairs `(m + 2 + ν, m)` below the diagonal
  have hlow : ∀ m ν : ℕ,
      (nearPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) (m + 2 + ν, m) ≤
        ENNReal.ofReal (C₁ * (exp (-bandCoeff α (m + 2 + ν) ^ 2 / 8) *
          exp (-bandCoeff α m ^ 2 / 8))) +
          if bandCoeff α m ≤ 4 * l then ENNReal.ofReal
            (C₂ * (1 / (((m : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2)) else 0 := by
    intro m ν
    by_cases hp : (m + 2 + ν, m) ∈ nearPairs α
    · rw [indicator_of_mem hp]
      refine hpair (m + 2 + ν) m m _ (by omega) (by omega) fun _ hm ↦ ⟨hm, ?_⟩
      have h := sq_mul_rpow_div_le_of_succ_lt hα₀ hα₁ hl (n := m + 2 + ν) (m := m) (by omega)
        (mem_nearPairs.1 hp).1.2
      rwa [show ((m + 2 + ν : ℕ) : ℝ) - m - 2 = ν by push_cast; ring] at h
    · rw [indicator_of_notMem hp]
      exact zero_le
  -- the sum over the distance `ν` to the diagonal
  have hν : ∀ k : ℕ, ∑' ν : ℕ, (if bandCoeff α k ≤ 4 * l then ENNReal.ofReal
      (C₂ * (1 / (((k : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2)) else 0) ≤
        ENNReal.ofReal (2 * C₂) * if bandCoeff α k ≤ 4 * l then
          ENNReal.ofReal (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) else 0 := by
    intro k
    split_ifs with hk
    · refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun ν _ ↦ by positivity,
        ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := sum_range_one_div_add_mul_sq_le (t := ((k : ℝ) + 1) ^ α / l) (by positivity) hq N
      calc C₂ * ∑ ν ∈ Finset.range N, 1 / (((k : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2
        _ ≤ C₂ * (2 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) := mul_le_mul_of_nonneg_left h hC₂
        _ = 2 * C₂ * (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) := by ring
    · simp
  -- the sum over all pairs
  refine (tsum_prod_le_tsum_add_two_mul
    (f := (nearPairs α).indicator fun p ↦ bandGapIntegral α l p.1 p.2)
    (a := fun p ↦ ENNReal.ofReal (C₁ * (exp (-bandCoeff α p.1 ^ 2 / 8) *
      exp (-bandCoeff α p.2 ^ 2 / 8))))
    (b := fun k ν ↦ if bandCoeff α k ≤ 4 * l then ENNReal.ofReal
      (C₂ * (1 / (((k : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2)) else 0)
    (fun n ↦ indicator_of_notMem (fun h : (n, n) ∈ nearPairs α ↦ h.2 (Or.inl rfl)) _)
    (fun n ↦ indicator_of_notMem (fun h : (n + 1, n) ∈ nearPairs α ↦ h.2 (Or.inr rfl)) _)
    hup hlow).trans ?_
  refine add_le_add ?_ ?_
  · -- the double series in (5.52)
    rw [tsum_prod_ofReal_mul_mul hC₁ he hs]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · calc 2 * ∑' k : ℕ, ∑' ν : ℕ, (if bandCoeff α k ≤ 4 * l then ENNReal.ofReal
          (C₂ * (1 / (((k : ℝ) + 1) ^ α / l + 1 + 2 ^ (-α) * ν) ^ 2)) else 0)
      _ ≤ 2 * ∑' k : ℕ, ENNReal.ofReal (2 * C₂) * if bandCoeff α k ≤ 4 * l then
            ENNReal.ofReal (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) else 0 :=
        mul_le_mul' le_rfl (tsum_le_tsum hν)
      _ = ENNReal.ofReal (4 * C₂) * ∑' k : ℕ, if bandCoeff α k ≤ 4 * l then
            ENNReal.ofReal (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) else 0 := by
        have h : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * C₂) = ENNReal.ofReal (4 * C₂) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          congr 1
          ring
        rw [ENNReal.tsum_mul_left, ← mul_assoc, h]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl

/-- **The contribution of the pairs near the diagonal**, see (5.50) to (5.65): for
`0 ≤ α ≤ 1` there is a constant `C`, which only depends on `α`, such that for all `2 ≤ l` the
sum of the integrals `𝒳_{n,m}(l)` over all pairs `(n, m)` near the diagonal is at most
`C * l ^ (1 / (1 - α)) * log l` if `α < 1 / 2`, and at most `C * l ^ 2` if `1 / 2 ≤ α`. -/
theorem exists_forall_tsum_nearPairs_bandGapIntegral_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ∑' p : ℕ × ℕ, (nearPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p ≤
        ENNReal.ofReal (C * areaLawGrowth α l) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_tsum_nearPairs_le_add_mul_tsum hα₀ hα₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_tsum_ite_bandCoeff_le hα₀ hα₁
  refine ⟨C₁ / log 2 + C₁ * C₂, fun l hl ↦ ?_⟩
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hg : log 2 ≤ areaLawGrowth α l := log_two_le_areaLawGrowth α hl
  have hg₀ : 0 ≤ areaLawGrowth α l := hlog.le.trans hg
  calc ∑' p : ℕ × ℕ, (nearPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p
    _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₁ * ∑' k : ℕ, (if bandCoeff α k ≤ 4 * l then
          ENNReal.ofReal (1 / (((k : ℝ) + 1) ^ α / l + 1 / 2)) else 0) := h₁ l (by linarith)
    _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₁ * ENNReal.ofReal (C₂ * areaLawGrowth α l) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (h₂ l hl))
    _ = ENNReal.ofReal (C₁ + C₁ * (C₂ * areaLawGrowth α l)) := by
      rw [← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_add hC₁ (by positivity)]
    _ ≤ ENNReal.ofReal ((C₁ / log 2 + C₁ * C₂) * areaLawGrowth α l) := by
      refine ENNReal.ofReal_le_ofReal ?_
      -- the constant is absorbed, since the order of growth is bounded from below
      have h₃ : C₁ ≤ C₁ / log 2 * areaLawGrowth α l := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        exact mul_le_mul_of_nonneg_left hg hC₁
      linarith

end EnhancedAreaLaws
