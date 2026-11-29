/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.Auxiliary.SmoothedIndicator
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Lattice sums of the Gaussian-smoothed indicator function

This file proves Lemma A.1.1 of the thesis: estimates for sums over the integers, or over a
lattice `α ℤ`, of expressions built from the function `f_l = smoothedIndicator l` of
equation (4.5). We write `1_l` for the indicator function of the interval `[-l, l]`.

## Main statements

* `EnhancedAreaLaws.abs_tsum_prod_smoothedIndicator_sub_le`,
  `EnhancedAreaLaws.exists_forall_abs_tsum_prod_smoothedIndicator_sub_le`: estimates (A.1) and
  (A.2), `|∑' n : ℤ, ∏ j, f_l (Q j + α * n) - 2 * l / α| ≤ C * (1 + ∑ j, |Q j|)`.
* `EnhancedAreaLaws.exists_forall_tsum_smoothedIndicator_rpow_le_mul`: estimate (A.3),
  `∑' n : ℤ, f_l (w n) ^ q ≤ C * l` whenever `|w n - n| ≤ r` for all `n`.
* `EnhancedAreaLaws.exists_forall_tsum_abs_iteratedDeriv_smoothedIndicator_rpow_le`:
  estimate (A.4), the same for the derivatives of `f_l` with a bound independent of `l`.
* `EnhancedAreaLaws.exists_forall_tsum_integral_abs_smoothedIndicator_sub_indicator_rpow_le`:
  estimate (A.5), `∑' n : ℤ, (∫ x in n..n + 1, |f_l x - 1_l x|) ^ q ≤ C`.
* `exists_forall_tsum_integral_integral_abs_smoothedIndicator_sub_indicator_rpow_le` (in the
  namespace `EnhancedAreaLaws`): estimate (A.6), the same with `|f_l - 1_l|` replaced by its
  Gaussian average `x ↦ ∫ y, exp (-y ^ 2) * |f_l (x + y) - 1_l (x + y)|`.

## Implementation notes

* Every estimate is stated together with the summability of the series, since the sum of a
  non-summable series is zero by convention.
* The suprema over the balls `B_r(n)` in (A.3) and (A.4) are replaced by an arbitrary choice of
  points `w n` with `|w n - n| ≤ r`.
* All estimates with an exponent `q` hold for every `q > 0`, and the assumption `1 ≤ l` of the
  thesis is only needed for the form `C * l` of the bound in (A.3).
* The estimates (A.3) to (A.6) are deduced from two general statements about sequences which
  are bounded by Gaussians centered at `±l`, see
  `EnhancedAreaLaws.exists_forall_tsum_rpow_le_of_le_exp_add_exp` and
  `EnhancedAreaLaws.exists_forall_tsum_integral_rpow_le_of_le_exp_add_exp`.
-/

@[expose] public section

open MeasureTheory Set Real

open scoped Polynomial

namespace EnhancedAreaLaws

/-! ### Auxiliary inequalities -/

theorem add_rpow_le_two_rpow_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  wlog h : a ≤ b generalizing a b
  · rw [add_comm a b, add_comm (a ^ q)]
    exact this hb ha (le_of_not_ge h)
  calc (a + b) ^ q
    _ ≤ (2 * b) ^ q := rpow_le_rpow (by positivity) (by linarith) hq
    _ = 2 ^ q * b ^ q := mul_rpow zero_le_two hb
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
      gcongr
      exact le_add_of_nonneg_left (rpow_nonneg ha q)

/-- A scaled version of Lemma A.3.1 (i). -/
theorem exp_neg_mul_sub_sq_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    exp (-(c * (x - y) ^ 2)) ≤ exp (2 * c * x ^ 2) * exp (-(c / 2 * y ^ 2)) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_nonneg hc (sq_nonneg (2 * x - y)), mul_nonneg hc (sq_nonneg x)]

/-- Moving the argument of a Gaussian centered at `l` by at most `r` costs a constant factor and
half of the decay rate. -/
theorem exp_neg_mul_sub_sq_le_of_abs_sub_le {c x x₀ r : ℝ} (hc : 0 ≤ c) (h : |x - x₀| ≤ r)
    (l : ℝ) :
    exp (-(c * (x - l) ^ 2)) ≤ exp (2 * c * r ^ 2) * exp (-(c / 2 * (x₀ - l) ^ 2)) := by
  have h₂ : (x - x₀) ^ 2 ≤ r ^ 2 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  calc exp (-(c * (x - l) ^ 2))
    _ = exp (-(c * (x - x₀ - (l - x₀)) ^ 2)) := by ring_nf
    _ ≤ exp (2 * c * (x - x₀) ^ 2) * exp (-(c / 2 * (l - x₀) ^ 2)) :=
      exp_neg_mul_sub_sq_le hc _ _
    _ ≤ exp (2 * c * r ^ 2) * exp (-(c / 2 * (x₀ - l) ^ 2)) := by
      rw [sub_sq_comm l x₀]
      gcongr

theorem exp_add_exp_le_of_abs_sub_le {c x x₀ r : ℝ} (hc : 0 ≤ c) (h : |x - x₀| ≤ r) (l : ℝ) :
    exp (-(c * (x - l) ^ 2)) + exp (-(c * (x + l) ^ 2)) ≤
      exp (2 * c * r ^ 2) * (exp (-(c / 2 * (x₀ - l) ^ 2)) + exp (-(c / 2 * (x₀ + l) ^ 2))) := by
  have h₁ := exp_neg_mul_sub_sq_le_of_abs_sub_le hc h l
  have h₂ := exp_neg_mul_sub_sq_le_of_abs_sub_le hc h (-l)
  simp only [sub_neg_eq_add] at h₂
  linarith

/-- The telescoping estimate `|∏ i, a i - ∏ i, b i| ≤ ∑ i, |a i - b i|` for real numbers of
absolute value at most one. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    have ha' : |∏ i ∈ s, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦
        ha i (Finset.mem_cons_of_mem hi)
    have hbj := hb j (Finset.mem_cons_self j s)
    have ih' := ih (fun i hi ↦ ha i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_cons_of_mem hi))
    calc |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i|
      _ = |(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := by ring_nf
      _ ≤ |a j - b j| * |∏ i ∈ s, a i| + |b j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ |a j - b j| * 1 + 1 * ∑ i ∈ s, |a i - b i| := by gcongr
      _ = |a j - b j| + ∑ i ∈ s, |a i - b i| := by ring

/-! ### Gaussian sums over the integers -/

theorem summable_exp_neg_mul_int_sub_sq {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    Summable fun n : ℤ ↦ exp (-(κ * (n - y) ^ 2)) := by
  have h := Real.sq_sqrt hκ.le
  convert summable_exp_neg_add_mul_int_sq (sqrt_ne_zero'.2 hκ) (-(√κ * y)) using 3 with n
  linear_combination (n - y) ^ 2 * h

/-- A bound for Gaussian sums over the shifted integers which is uniform in the shift `y`. -/
theorem tsum_exp_neg_mul_int_sub_sq_le {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    ∑' n : ℤ, exp (-(κ * (n - y) ^ 2)) ≤ exp (2 * κ) * ∑' n : ℤ, exp (-(κ / 2 * n ^ 2)) := by
  have h := Real.sq_sqrt hκ.le
  calc ∑' n : ℤ, exp (-(κ * (n - y) ^ 2))
    _ = ∑' n : ℤ, exp (-(-(√κ * y) + √κ * n) ^ 2) := tsum_congr fun n ↦ by
      congr 2
      linear_combination -(n - y) ^ 2 * h
    _ ≤ exp (2 * √κ ^ 2) * ∑' n : ℤ, exp (-(√κ * n) ^ 2 / 2) :=
      tsum_exp_neg_add_mul_int_sq_le (sqrt_ne_zero'.2 hκ) _
    _ = exp (2 * κ) * ∑' n : ℤ, exp (-(κ / 2 * n ^ 2)) := by
      rw [h]
      congr 1
      refine tsum_congr fun n ↦ ?_
      congr 1
      linear_combination -(n : ℝ) ^ 2 / 2 * h

/-! ### Sums of powers of sequences with Gaussian bounds -/

/-- Let `u` be a sequence of nonnegative numbers indexed by the integers such that `u n` is
bounded by a multiple of the sum of two Gaussians centered at `±l`, evaluated at a point `w n`
at distance at most `r` from `n`. Then the series `∑' n, u n ^ q` converges for every `q > 0`,
with a bound which does not depend on `l`, `w` and `u`. -/
theorem exists_forall_tsum_rpow_le_of_le_exp_add_exp {q c A : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hA : 0 ≤ A) (r : ℝ) :
    ∃ C, ∀ (l : ℝ) (w u : ℤ → ℝ), (∀ n, |w n - n| ≤ r) → (∀ n, 0 ≤ u n) →
      (∀ n, u n ≤ A * (exp (-(c * (w n - l) ^ 2)) + exp (-(c * (w n + l) ^ 2)))) →
      Summable (fun n ↦ u n ^ q) ∧ ∑' n, u n ^ q ≤ C := by
  have hκ : 0 < q * (c / 2) := by positivity
  refine ⟨(A * exp (2 * c * r ^ 2) * 2) ^ q *
    (2 * (exp (2 * (q * (c / 2))) * ∑' n : ℤ, exp (-(q * (c / 2) / 2 * n ^ 2)))),
    fun l w u hw hu₀ hu ↦ ?_⟩
  have key : ∀ n : ℤ, u n ^ q ≤ (A * exp (2 * c * r ^ 2) * 2) ^ q *
      (exp (-(q * (c / 2) * (n - l) ^ 2)) + exp (-(q * (c / 2) * (n - -l) ^ 2))) := by
    intro n
    have h₁ : u n ≤ A * exp (2 * c * r ^ 2) *
        (exp (-(c / 2 * (n - l) ^ 2)) + exp (-(c / 2 * (n + l) ^ 2))) := by
      rw [mul_assoc]
      exact (hu n).trans
        (mul_le_mul_of_nonneg_left (exp_add_exp_le_of_abs_sub_le hc.le (hw n) l) hA)
    have e₁ : exp (-(c / 2 * (n - l) ^ 2)) ^ q = exp (-(q * (c / 2) * (n - l) ^ 2)) := by
      rw [← exp_mul]
      ring_nf
    have e₂ : exp (-(c / 2 * (n + l) ^ 2)) ^ q = exp (-(q * (c / 2) * (n - -l) ^ 2)) := by
      rw [← exp_mul]
      ring_nf
    calc u n ^ q
      _ ≤ (A * exp (2 * c * r ^ 2) *
          (exp (-(c / 2 * (n - l) ^ 2)) + exp (-(c / 2 * (n + l) ^ 2)))) ^ q :=
        rpow_le_rpow (hu₀ n) h₁ hq.le
      _ = (A * exp (2 * c * r ^ 2)) ^ q *
          (exp (-(c / 2 * (n - l) ^ 2)) + exp (-(c / 2 * (n + l) ^ 2))) ^ q :=
        mul_rpow (by positivity) (by positivity)
      _ ≤ (A * exp (2 * c * r ^ 2)) ^ q * (2 ^ q *
          (exp (-(c / 2 * (n - l) ^ 2)) ^ q + exp (-(c / 2 * (n + l) ^ 2)) ^ q)) := by
        gcongr
        exact add_rpow_le_two_rpow_mul_add (exp_pos _).le (exp_pos _).le hq.le
      _ = _ := by
        rw [e₁, e₂, mul_rpow (x := A * exp (2 * c * r ^ 2)) (by positivity) zero_le_two]
        ring
  have hs₁ := summable_exp_neg_mul_int_sub_sq hκ l
  have hs₂ := summable_exp_neg_mul_int_sub_sq hκ (-l)
  have hs := (hs₁.add hs₂).mul_left ((A * exp (2 * c * r ^ 2) * 2) ^ q)
  have hu_sum : Summable fun n ↦ u n ^ q :=
    Summable.of_nonneg_of_le (fun n ↦ rpow_nonneg (hu₀ n) q) key hs
  refine ⟨hu_sum, ?_⟩
  calc ∑' n, u n ^ q
    _ ≤ ∑' n : ℤ, (A * exp (2 * c * r ^ 2) * 2) ^ q *
        (exp (-(q * (c / 2) * (n - l) ^ 2)) + exp (-(q * (c / 2) * (n - -l) ^ 2))) :=
      hu_sum.tsum_le_tsum key hs
    _ = (A * exp (2 * c * r ^ 2) * 2) ^ q * ((∑' n : ℤ, exp (-(q * (c / 2) * (n - l) ^ 2))) +
        ∑' n : ℤ, exp (-(q * (c / 2) * (n - -l) ^ 2))) := by
      rw [tsum_mul_left, hs₁.tsum_add hs₂]
    _ ≤ _ := by
      gcongr
      linarith [tsum_exp_neg_mul_int_sub_sq_le hκ l, tsum_exp_neg_mul_int_sub_sq_le hκ (-l)]

/-- Let `g` be a nonnegative function on the real line which is bounded by a multiple of the sum
of two Gaussians centered at `±l`. Then the series `∑' n : ℤ, (∫ x in n..n + 1, g x) ^ q`
converges for every `q > 0`, with a bound which does not depend on `l` and `g`. -/
theorem exists_forall_tsum_integral_rpow_le_of_le_exp_add_exp {q c A : ℝ} (hq : 0 < q)
    (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C, ∀ (l : ℝ) (g : ℝ → ℝ), (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ A * (exp (-(c * (x - l) ^ 2)) + exp (-(c * (x + l) ^ 2)))) →
      Summable (fun n : ℤ ↦ (∫ x in (n : ℝ)..(n + 1), g x) ^ q) ∧
        ∑' n : ℤ, (∫ x in (n : ℝ)..(n + 1), g x) ^ q ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_rpow_le_of_le_exp_add_exp hq (half_pos hc)
    (mul_nonneg hA (exp_pos (2 * c * 1 ^ 2)).le) 0
  refine ⟨C, fun l g hg₀ hg ↦ ?_⟩
  refine hC l (fun n ↦ n) (fun n ↦ ∫ x in (n : ℝ)..(n + 1), g x) (fun n ↦ by simp)
    (fun n ↦ intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hg₀ x) fun n ↦ ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := n + 1)
    (f := g) (C := A * exp (2 * c * 1 ^ 2) *
      (exp (-(c / 2 * (n - l) ^ 2)) + exp (-(c / 2 * (n + l) ^ 2)))) fun x hx ↦ by
    rw [uIoc_of_le (by linarith), mem_Ioc] at hx
    rw [norm_of_nonneg (hg₀ x), mul_assoc]
    refine (hg x).trans (mul_le_mul_of_nonneg_left
      (exp_add_exp_le_of_abs_sub_le hc.le (abs_le.2 ⟨by linarith, by linarith⟩) l) hA)
  simpa using (le_abs_self _).trans h

/-! ### Counting integers in an interval -/

/-- The number of integers in the interval `[a, b]`, written as a sum over all integers. -/
theorem hasSum_indicator_Icc_intCast (a b : ℝ) :
    HasSum (fun n : ℤ ↦ (Icc a b).indicator (1 : ℝ → ℝ) n) (max ((⌊b⌋ : ℝ) + 1 - ⌈a⌉) 0) := by
  have h₁ : (fun n : ℤ ↦ (Icc a b).indicator (1 : ℝ → ℝ) n) =
      (Finset.Icc ⌈a⌉ ⌊b⌋ : Set ℤ).indicator 1 := by
    ext n
    simp [indicator, Int.ceil_le, Int.le_floor]
  have h₂ : ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, (Finset.Icc ⌈a⌉ ⌊b⌋ : Set ℤ).indicator (1 : ℤ → ℝ) n =
      max ((⌊b⌋ : ℝ) + 1 - ⌈a⌉) 0 := by
    rw [Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (Finset.mem_coe.2 hn) _]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    rw [← Int.cast_natCast, Int.toNat_eq_max]
    push_cast
    rfl
  rw [h₁, ← h₂]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ indicator_of_notMem (by simpa using hn) _

theorem indicator_Icc_mul_intCast {α : ℝ} (hα : 0 < α) (A B : ℝ) (n : ℤ) :
    (Icc A B).indicator (1 : ℝ → ℝ) (α * n) = (Icc (A / α) (B / α)).indicator 1 (n : ℝ) := by
  simp only [indicator, mem_Icc, div_le_iff₀' hα, le_div_iff₀' hα, Pi.one_apply]

/-! ### Estimates (A.1) and (A.2) -/

/-- **Formula (A.12)**: a product of shifted indicator functions of `[-l, l]` is the indicator
function of an interval. -/
theorem prod_indicator_Icc_add {ι : Type*} [Fintype ι] [Nonempty ι] (l : ℝ) (Q : ι → ℝ)
    (t : ℝ) :
    ∏ j, (Icc (-l) l).indicator (1 : ℝ → ℝ) (Q j + t) =
      (Icc (-l - ⨅ j, Q j) (l - ⨆ j, Q j)).indicator 1 t := by
  have hmem : ∀ j, Q j + t ∈ Icc (-l) l ↔ t ∈ Icc (-l - Q j) (l - Q j) := fun j ↦ by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [← iInter_Icc_neg_sub_sub_of_finite]
  by_cases h : t ∈ ⋂ j, Icc (-l - Q j) (l - Q j)
  · rw [indicator_of_mem h, Pi.one_apply]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [indicator_of_mem ((hmem j).2 (mem_iInter.1 h j)), Pi.one_apply]
  · rw [indicator_of_notMem h]
    obtain ⟨j, hj⟩ : ∃ j, t ∉ Icc (-l - Q j) (l - Q j) := by simpa [mem_iInter] using h
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (indicator_of_notMem (fun h' ↦ hj ((hmem j).1 h')) _)

/-- **Estimates (A.1) and (A.2)** with an explicit bound for the error term: the lattice sum of a
product of shifted copies of `f_l` equals `2 * l / α`, up to an error which is controlled by the
number of factors and by the spread `(⨆ j, Q j) - ⨅ j, Q j` of the shifts. -/
theorem abs_tsum_prod_smoothedIndicator_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {α l : ℝ}
    (hα : 0 < α) (hl : 0 ≤ l) (Q : ι → ℝ) :
    Summable (fun n : ℤ ↦ ∏ j, smoothedIndicator l (Q j + α * n)) ∧
      |∑' n : ℤ, ∏ j, smoothedIndicator l (Q j + α * n) - 2 * l / α| ≤
        Fintype.card ι * (2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2)) + 1 +
          ((⨆ j, Q j) - ⨅ j, Q j) / α := by
  set F : ℤ → ℝ := fun n ↦ ∏ j, smoothedIndicator l (Q j + α * n)
  set G : ℤ → ℝ := fun n ↦ ∏ j, (Icc (-l) l).indicator (1 : ℝ → ℝ) (Q j + α * n)
  set D : ι → ℤ → ℝ := fun j n ↦
    |smoothedIndicator l (Q j + α * n) - (Icc (-l) l).indicator 1 (Q j + α * n)|
  have hDj : ∀ j, Summable (D j) := fun j ↦
    summable_abs_smoothedIndicator_sub_indicator hα.ne' hl (Q j)
  have hDs : Summable fun n ↦ ∑ j, D j n := summable_sum fun j _ ↦ hDj j
  have hFG : ∀ n, |F n - G n| ≤ ∑ j, D j n := fun n ↦
    abs_prod_sub_prod_le _ _ _ (fun j _ ↦ (abs_smoothedIndicator_lt_one l _).le) fun j _ ↦ by
      by_cases h : Q j + α * n ∈ Icc (-l) l <;> simp [h]
  have hFGs : Summable fun n ↦ |F n - G n| :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) hFG hDs
  set a := (-l - ⨅ j, Q j) / α with ha
  set b := (l - ⨆ j, Q j) / α with hb
  have hGab : G = fun n : ℤ ↦ (Icc a b).indicator (1 : ℝ → ℝ) n := by
    ext n
    change ∏ j, (Icc (-l) l).indicator (1 : ℝ → ℝ) (Q j + α * n) = _
    rw [prod_indicator_Icc_add, indicator_Icc_mul_intCast hα]
  have hGsum := hasSum_indicator_Icc_intCast a b
  rw [← hGab] at hGsum
  have hFs : Summable F := by
    have h := hFGs.of_abs.add hGsum.summable
    simpa using h
  refine ⟨hFs, ?_⟩
  have h₁ : |∑' n, F n - ∑' n, G n| ≤
      Fintype.card ι * (2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2)) := by
    have h := norm_tsum_le_tsum_norm (f := fun n ↦ F n - G n)
      (by simpa only [norm_eq_abs] using hFGs)
    simp only [norm_eq_abs] at h
    rw [← hFs.tsum_sub hGsum.summable]
    calc |∑' n, (F n - G n)|
      _ ≤ ∑' n, |F n - G n| := h
      _ ≤ ∑' n, ∑ j, D j n := hFGs.tsum_le_tsum hFG hDs
      _ = ∑ j, ∑' n, D j n := Summable.tsum_finsetSum fun j _ ↦ hDj j
      _ ≤ ∑ _j : ι, 2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2) :=
        Finset.sum_le_sum fun j _ ↦
          tsum_abs_smoothedIndicator_sub_indicator_le hα.ne' hl (Q j)
      _ = _ := by simp
  have hQ : ⨅ j, Q j ≤ ⨆ j, Q j :=
    ciInf_le_ciSup (Finite.bddBelow_range Q) (Finite.bddAbove_range Q)
  have hba : b - a = 2 * l / α - ((⨆ j, Q j) - ⨅ j, Q j) / α := by
    rw [ha, hb]
    ring
  have hd : 0 ≤ ((⨆ j, Q j) - ⨅ j, Q j) / α := div_nonneg (sub_nonneg.2 hQ) hα.le
  have hl' : 0 ≤ 2 * l / α := by positivity
  have h₂ : |∑' n, G n - 2 * l / α| ≤ 1 + ((⨆ j, Q j) - ⨅ j, Q j) / α := by
    rw [hGsum.tsum_eq, abs_le]
    constructor
    · linarith [le_max_left ((⌊b⌋ : ℝ) + 1 - ⌈a⌉) 0, Int.sub_one_lt_floor b,
        Int.ceil_lt_add_one a]
    · have h : max ((⌊b⌋ : ℝ) + 1 - ⌈a⌉) 0 ≤ max (b - a + 1) 0 :=
        max_le_max_right 0 (by linarith [Int.floor_le b, Int.le_ceil a])
      rcases max_cases (b - a + 1) 0 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  calc |∑' n, F n - 2 * l / α|
    _ = |(∑' n, F n - ∑' n, G n) + (∑' n, G n - 2 * l / α)| := by ring_nf
    _ ≤ |∑' n, F n - ∑' n, G n| + |∑' n, G n - 2 * l / α| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Estimates (A.1) and (A.2)**: the lattice sum of a product of shifted copies of `f_l`
equals `2 * l / α`, up to an error which is bounded by a constant multiple of
`1 + ∑ j, |Q j|`. The constant depends only on the lattice spacing `α` and on the index type
`ι`. Lemma A.1.1 (i) of the thesis is the case of the index type `Fin N` with `N ≥ 1`. -/
theorem exists_forall_abs_tsum_prod_smoothedIndicator_sub_le {α : ℝ} (hα : 0 < α) (ι : Type*)
    [Fintype ι] [Nonempty ι] :
    ∃ C, ∀ (l : ℝ) (Q : ι → ℝ), 0 ≤ l →
      Summable (fun n : ℤ ↦ ∏ j, smoothedIndicator l (Q j + α * n)) ∧
        |∑' n : ℤ, ∏ j, smoothedIndicator l (Q j + α * n) - 2 * l / α| ≤
          C * (1 + ∑ j, |Q j|) := by
  refine ⟨Fintype.card ι * (2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2)) + 1 +
    2 / α, fun l Q hl ↦ ?_⟩
  obtain ⟨hs, h⟩ := abs_tsum_prod_smoothedIndicator_sub_le hα hl Q
  refine ⟨hs, h.trans ?_⟩
  have hS : 0 ≤ ∑ j, |Q j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hj : ∀ j, |Q j| ≤ ∑ j, |Q j| := fun j ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (Q i)) (Finset.mem_univ j)
  have h₁ : ⨆ j, Q j ≤ ∑ j, |Q j| := ciSup_le fun j ↦ (le_abs_self _).trans (hj j)
  have h₂ : -∑ j, |Q j| ≤ ⨅ j, Q j :=
    le_ciInf fun j ↦ (neg_le_neg (hj j)).trans (neg_abs_le _)
  have h₃ : ((⨆ j, Q j) - ⨅ j, Q j) / α ≤ 2 / α * ∑ j, |Q j| := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hα]
    linarith
  have hC : 0 ≤ Fintype.card ι * (2 * exp (2 * α ^ 2) * ∑' n : ℤ, exp (-(α * n) ^ 2 / 2)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (tsum_nonneg fun n ↦ (exp_pos _).le))
  have hα' : 0 ≤ 2 / α := by positivity
  nlinarith [mul_nonneg hC hS]

/-! ### Estimate (A.3) -/

theorem smoothedIndicator_rpow_le {l q : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q) (x : ℝ) :
    smoothedIndicator l x ^ q ≤ (Icc (-l) l).indicator 1 x +
      (exp (-(x - l) ^ 2) + exp (-(x + l) ^ 2)) ^ q := by
  have h₀ := smoothedIndicator_nonneg hl x
  by_cases hx : |x| ≤ l
  · rw [indicator_of_mem (mem_Icc.2 (abs_le.1 hx)), Pi.one_apply]
    have h₁ : smoothedIndicator l x ^ q ≤ 1 := rpow_le_one h₀ (smoothedIndicator_le_one l x) hq
    have h₂ : 0 ≤ (exp (-(x - l) ^ 2) + exp (-(x + l) ^ 2)) ^ q := by positivity
    linarith
  · have hx' : x ∉ Icc (-l) l := fun h ↦ hx (abs_le.2 (mem_Icc.1 h))
    have h := abs_smoothedIndicator_sub_indicator_le_add hl x
    rw [indicator_of_notMem hx', sub_zero] at h
    rw [indicator_of_notMem hx', zero_add]
    exact rpow_le_rpow h₀ ((le_abs_self _).trans h) hq

/-- A sharper form of estimate (A.3): the sum of `f_l (w n) ^ q` over the integers is at most
`2 * l` plus a constant which depends only on `q` and `r`, whenever `|w n - n| ≤ r` for
all `n`. -/
theorem exists_forall_tsum_smoothedIndicator_rpow_le_add {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ∃ C, ∀ (l : ℝ) (w : ℤ → ℝ), 0 ≤ l → (∀ n, |w n - n| ≤ r) →
      Summable (fun n ↦ smoothedIndicator l (w n) ^ q) ∧
        ∑' n, smoothedIndicator l (w n) ^ q ≤ 2 * l + C := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_rpow_le_of_le_exp_add_exp hq one_pos zero_le_one r
  refine ⟨2 * r + 1 + C, fun l w hl hw ↦ ?_⟩
  have hr : 0 ≤ r := (abs_nonneg _).trans (hw 0)
  obtain ⟨hE_sum, hE_le⟩ := hC l w (fun n ↦ exp (-(w n - l) ^ 2) + exp (-(w n + l) ^ 2)) hw
    (fun n ↦ by positivity) (fun n ↦ by simp)
  have hI_le : ∀ n : ℤ, (Icc (-l) l).indicator (1 : ℝ → ℝ) (w n) ≤
      (Icc (-(l + r)) (l + r)).indicator (1 : ℝ → ℝ) n := by
    intro n
    by_cases h : w n ∈ Icc (-l) l
    · have h' := abs_le.1 (hw n)
      have hn : (n : ℝ) ∈ Icc (-(l + r)) (l + r) :=
        ⟨by linarith [h'.1, h.1], by linarith [h'.2, h.2]⟩
      rw [indicator_of_mem h, indicator_of_mem hn, Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem h]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hJ := hasSum_indicator_Icc_intCast (-(l + r)) (l + r)
  have hI_sum : Summable fun n : ℤ ↦ (Icc (-l) l).indicator (1 : ℝ → ℝ) (w n) :=
    Summable.of_nonneg_of_le (fun n ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) hI_le
      hJ.summable
  have hI_le' : ∑' n : ℤ, (Icc (-l) l).indicator (1 : ℝ → ℝ) (w n) ≤ 2 * l + (2 * r + 1) :=
    calc ∑' n : ℤ, (Icc (-l) l).indicator (1 : ℝ → ℝ) (w n)
      _ ≤ ∑' n : ℤ, (Icc (-(l + r)) (l + r)).indicator (1 : ℝ → ℝ) n :=
        hI_sum.tsum_le_tsum hI_le hJ.summable
      _ = max ((⌊l + r⌋ : ℝ) + 1 - ⌈-(l + r)⌉) 0 := hJ.tsum_eq
      _ ≤ 2 * l + (2 * r + 1) :=
        max_le (by linarith [Int.floor_le (l + r), Int.le_ceil (-(l + r))]) (by positivity)
  have key : ∀ n, smoothedIndicator l (w n) ^ q ≤ (Icc (-l) l).indicator 1 (w n) +
      (exp (-(w n - l) ^ 2) + exp (-(w n + l) ^ 2)) ^ q :=
    fun n ↦ smoothedIndicator_rpow_le hl hq.le (w n)
  have hsum : Summable fun n ↦ smoothedIndicator l (w n) ^ q :=
    Summable.of_nonneg_of_le (fun n ↦ rpow_nonneg (smoothedIndicator_nonneg hl _) q) key
      (hI_sum.add hE_sum)
  refine ⟨hsum, ?_⟩
  calc ∑' n, smoothedIndicator l (w n) ^ q
    _ ≤ ∑' n, ((Icc (-l) l).indicator 1 (w n) +
        (exp (-(w n - l) ^ 2) + exp (-(w n + l) ^ 2)) ^ q) :=
      hsum.tsum_le_tsum key (hI_sum.add hE_sum)
    _ = (∑' n, (Icc (-l) l).indicator 1 (w n)) +
        ∑' n, (exp (-(w n - l) ^ 2) + exp (-(w n + l) ^ 2)) ^ q := hI_sum.tsum_add hE_sum
    _ ≤ 2 * l + (2 * r + 1 + C) := by linarith

/-- **Estimate (A.3)**: the sum of `f_l (w n) ^ q` over the integers is bounded by a constant
multiple of `l`, uniformly in `l ≥ 1` and in the points `w n` with `|w n - n| ≤ r`. The constant
depends only on `q` and `r`. -/
theorem exists_forall_tsum_smoothedIndicator_rpow_le_mul {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ∃ C, ∀ (l : ℝ) (w : ℤ → ℝ), 1 ≤ l → (∀ n, |w n - n| ≤ r) →
      Summable (fun n ↦ smoothedIndicator l (w n) ^ q) ∧
        ∑' n, smoothedIndicator l (w n) ^ q ≤ C * l := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_smoothedIndicator_rpow_le_add hq r
  refine ⟨2 + |C|, fun l w hl hw ↦ ?_⟩
  obtain ⟨hs, h⟩ := hC l w (zero_le_one.trans hl) hw
  refine ⟨hs, h.trans ?_⟩
  nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left hl (abs_nonneg C)]

/-! ### Estimate (A.4) -/

theorem hasDerivAt_eval_mul_exp_neg_sq (P : ℝ[X]) (a x : ℝ) :
    HasDerivAt (fun x ↦ P.eval (x + a) * exp (-(x + a) ^ 2))
      ((Polynomial.derivative P - 2 * Polynomial.X * P).eval (x + a) * exp (-(x + a) ^ 2))
      x := by
  have h₁ := (P.hasDerivAt (x + a)).comp_add_const x a
  have h₂ : HasDerivAt (fun x ↦ exp (-(x + a) ^ 2))
      (exp (-(x + a) ^ 2) * -(2 * (x + a))) x := by
    simpa using (((hasDerivAt_id' x).add_const a).pow 2).neg.exp
  convert h₁.mul h₂ using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  ring

/-- The derivatives of `f_l` are differences of two translates of a polynomial multiple of the
Gaussian. The polynomial does not depend on `l`. -/
theorem exists_polynomial_iteratedDeriv_smoothedIndicator (m : ℕ) :
    ∃ P : ℝ[X], ∀ l x : ℝ, iteratedDeriv (m + 1) (smoothedIndicator l) x =
      (√π)⁻¹ * (P.eval (x + l) * exp (-(x + l) ^ 2) - P.eval (x - l) * exp (-(x - l) ^ 2)) := by
  induction m with
  | zero =>
    refine ⟨1, fun l x ↦ ?_⟩
    rw [zero_add, iteratedDeriv_one, deriv_smoothedIndicator]
    simp only [Polynomial.eval_one, one_mul]
    rw [add_comm l x, sub_sq_comm l x]
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun l x ↦ ?_⟩
    have h₁ := hasDerivAt_eval_mul_exp_neg_sq P l x
    have h₂ := hasDerivAt_eval_mul_exp_neg_sq P (-l) x
    simp only [← sub_eq_add_neg] at h₂
    rw [iteratedDeriv_succ, funext (hP l)]
    exact ((h₁.sub h₂).const_mul _).deriv

theorem abs_pow_mul_exp_neg_sq_div_two_le (j : ℕ) (t : ℝ) :
    |t| ^ j * exp (-t ^ 2 / 2) ≤ j.factorial * exp (1 / 2) := by
  have h₁ : |t| ^ j ≤ j.factorial * exp |t| := by
    have h := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) j
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  have h₂ : exp |t| * exp (-t ^ 2 / 2) ≤ exp (1 / 2) := by
    rw [← exp_add, exp_le_exp]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  calc |t| ^ j * exp (-t ^ 2 / 2)
    _ ≤ j.factorial * exp |t| * exp (-t ^ 2 / 2) := by gcongr
    _ = j.factorial * (exp |t| * exp (-t ^ 2 / 2)) := mul_assoc _ _ _
    _ ≤ j.factorial * exp (1 / 2) := by gcongr

/-- A polynomial multiple of the Gaussian `exp (-t ^ 2)` is bounded by a constant multiple of the
wider Gaussian `exp (-t ^ 2 / 2)`. -/
theorem exists_forall_abs_eval_mul_exp_neg_sq_le (P : ℝ[X]) :
    ∃ B, ∀ t : ℝ, |P.eval t| * exp (-t ^ 2) ≤ B * exp (-t ^ 2 / 2) := by
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (j.factorial * exp (1 / 2)),
    fun t ↦ ?_⟩
  have h₁ : exp (-t ^ 2) = exp (-t ^ 2 / 2) * exp (-t ^ 2 / 2) := by
    rw [← exp_add]
    ring_nf
  have h₂ : |P.eval t| * exp (-t ^ 2 / 2) ≤
      ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (j.factorial * exp (1 / 2)) :=
    calc |P.eval t| * exp (-t ^ 2 / 2)
      _ ≤ (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * |t| ^ j) *
          exp (-t ^ 2 / 2) := by
        gcongr
        rw [Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [abs_mul, abs_pow]
      _ = ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (|t| ^ j * exp (-t ^ 2 / 2)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_div_two_le j t) (abs_nonneg _)
  calc |P.eval t| * exp (-t ^ 2)
    _ = |P.eval t| * exp (-t ^ 2 / 2) * exp (-t ^ 2 / 2) := by rw [h₁, mul_assoc]
    _ ≤ _ := by gcongr

/-- Pointwise Gaussian bounds for the derivatives of `f_l`, see (A.22) in the thesis. The
constant does not depend on `l`. -/
theorem exists_forall_abs_iteratedDeriv_smoothedIndicator_le (m : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ l x : ℝ, |iteratedDeriv (m + 1) (smoothedIndicator l) x| ≤
      A * (exp (-(x - l) ^ 2 / 2) + exp (-(x + l) ^ 2 / 2)) := by
  obtain ⟨P, hP⟩ := exists_polynomial_iteratedDeriv_smoothedIndicator m
  obtain ⟨B, hB⟩ := exists_forall_abs_eval_mul_exp_neg_sq_le P
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (by simpa using hB 0)
  refine ⟨(√π)⁻¹ * B, by positivity, fun l x ↦ ?_⟩
  rw [hP, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√π)⁻¹), mul_assoc]
  gcongr
  calc |P.eval (x + l) * exp (-(x + l) ^ 2) - P.eval (x - l) * exp (-(x - l) ^ 2)|
    _ ≤ |P.eval (x + l) * exp (-(x + l) ^ 2)| + |P.eval (x - l) * exp (-(x - l) ^ 2)| :=
      abs_sub _ _
    _ = |P.eval (x + l)| * exp (-(x + l) ^ 2) + |P.eval (x - l)| * exp (-(x - l) ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
    _ ≤ B * exp (-(x + l) ^ 2 / 2) + B * exp (-(x - l) ^ 2 / 2) := add_le_add (hB _) (hB _)
    _ = B * (exp (-(x - l) ^ 2 / 2) + exp (-(x + l) ^ 2 / 2)) := by ring

/-- **Estimate (A.4)**: for `k ≠ 0`, the sum of `|f_l^(k) (w n)| ^ q` over the integers is
bounded uniformly in `l` and in the points `w n` with `|w n - n| ≤ r`. The constant depends only
on `k`, `q` and `r`. -/
theorem exists_forall_tsum_abs_iteratedDeriv_smoothedIndicator_rpow_le {k : ℕ} (hk : k ≠ 0)
    {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ∃ C, ∀ (l : ℝ) (w : ℤ → ℝ), (∀ n, |w n - n| ≤ r) →
      Summable (fun n ↦ |iteratedDeriv k (smoothedIndicator l) (w n)| ^ q) ∧
        ∑' n, |iteratedDeriv k (smoothedIndicator l) (w n)| ^ q ≤ C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨A, hA₀, hA⟩ := exists_forall_abs_iteratedDeriv_smoothedIndicator_le m
  obtain ⟨C, hC⟩ := exists_forall_tsum_rpow_le_of_le_exp_add_exp hq
    (by norm_num : (0 : ℝ) < 1 / 2) hA₀ r
  refine ⟨C, fun l w hw ↦ hC l w _ hw (fun n ↦ abs_nonneg _) fun n ↦ ?_⟩
  exact (hA l (w n)).trans_eq (by ring_nf)

/-! ### Estimate (A.5) -/

theorem integrable_abs_smoothedIndicator_sub_indicator (l : ℝ) :
    Integrable fun x ↦ |smoothedIndicator l x - (Icc (-l) l).indicator 1 x| :=
  ((integrable_smoothedIndicator l).sub
    (continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc)).abs

/-- **Estimate (A.5)**: the `q`-th powers of the integrals of `|f_l - 1_l|` over the intervals
`[n, n + 1]` are summable, with a bound which depends only on `q`. -/
theorem exists_forall_tsum_integral_abs_smoothedIndicator_sub_indicator_rpow_le {q : ℝ}
    (hq : 0 < q) :
    ∃ C, ∀ l : ℝ, 0 ≤ l →
      Summable (fun n : ℤ ↦ (∫ x in (n : ℝ)..(n + 1),
        |smoothedIndicator l x - (Icc (-l) l).indicator 1 x|) ^ q) ∧
      ∑' n : ℤ, (∫ x in (n : ℝ)..(n + 1),
        |smoothedIndicator l x - (Icc (-l) l).indicator 1 x|) ^ q ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_integral_rpow_le_of_le_exp_add_exp hq one_pos zero_le_one
  refine ⟨C, fun l hl ↦ hC l _ (fun x ↦ abs_nonneg _) fun x ↦ ?_⟩
  simpa using abs_smoothedIndicator_sub_indicator_le_add hl x

/-! ### Estimate (A.6) -/

theorem integrable_exp_neg_sq_mul_abs_smoothedIndicator_sub_indicator (l x : ℝ) :
    Integrable fun y ↦ exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)| := by
  refine ((integrable_abs_smoothedIndicator_sub_indicator l).comp_add_left x).bdd_mul (c := 1)
    (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  nlinarith [sq_nonneg y]

/-- The Gaussian average of `|f_l - 1_l|` is bounded by the sum of two Gaussians centered
at `±l`. -/
theorem integral_exp_neg_sq_mul_abs_smoothedIndicator_sub_indicator_le {l : ℝ} (hl : 0 ≤ l)
    (x : ℝ) :
    ∫ y, exp (-y ^ 2) * |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)| ≤
      √(2 * π) * (exp (-(x - l) ^ 2 / 3) + exp (-(x + l) ^ 2 / 3)) := by
  have key : ∀ a y : ℝ, exp (-y ^ 2) * exp (-(y + a) ^ 2) ≤
      exp (-(1 / 2) * y ^ 2) * exp (-a ^ 2 / 3) := by
    intro a y
    rw [← exp_add, ← exp_add, exp_le_exp]
    nlinarith [sq_nonneg (3 * y + 2 * a)]
  have hint : Integrable fun y : ℝ ↦ exp (-(1 / 2) * y ^ 2) *
      (exp (-(x - l) ^ 2 / 3) + exp (-(x + l) ^ 2 / 3)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).mul_const _
  calc ∫ y, exp (-y ^ 2) * |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|
    _ ≤ ∫ y, exp (-(1 / 2) * y ^ 2) * (exp (-(x - l) ^ 2 / 3) + exp (-(x + l) ^ 2 / 3)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ by positivity) hint
        (Filter.Eventually.of_forall fun y ↦ ?_)
      have h := abs_smoothedIndicator_sub_indicator_le_add hl (x + y)
      have h₁ := key (x - l) y
      have h₂ := key (x + l) y
      calc exp (-y ^ 2) *
            |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|
        _ ≤ exp (-y ^ 2) * (exp (-(x + y - l) ^ 2) + exp (-(x + y + l) ^ 2)) := by gcongr
        _ = exp (-y ^ 2) * exp (-(y + (x - l)) ^ 2) +
            exp (-y ^ 2) * exp (-(y + (x + l)) ^ 2) := by ring_nf
        _ ≤ _ := by linarith
    _ = √(2 * π) * (exp (-(x - l) ^ 2 / 3) + exp (-(x + l) ^ 2 / 3)) := by
      rw [integral_mul_const, integral_gaussian]
      congr 2
      ring

/-- The Gaussian average of `|f_l - 1_l|` is a continuous function. -/
theorem continuous_integral_exp_neg_sq_mul_abs_smoothedIndicator_sub_indicator (l : ℝ) :
    Continuous fun x ↦ ∫ y, exp (-y ^ 2) *
      |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)| := by
  have hb : BddAbove (range fun t : ℝ ↦ ‖exp (-t ^ 2)‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    change ‖exp (-t ^ 2)‖ ≤ 1
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    nlinarith [sq_nonneg t]
  have hc := hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_abs_smoothedIndicator_sub_indicator l) (by fun_prop)
  convert hc using 1
  ext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  calc ∫ y, exp (-y ^ 2) * |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|
    _ = ∫ y, (fun t ↦ |smoothedIndicator l t - (Icc (-l) l).indicator 1 t| *
        exp (-(x - t) ^ 2)) (x + y) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [sub_add_cancel_left, neg_sq]
      ring
    _ = ∫ t, |smoothedIndicator l t - (Icc (-l) l).indicator 1 t| * exp (-(x - t) ^ 2) :=
      integral_add_left_eq_self
        (fun t ↦ |smoothedIndicator l t - (Icc (-l) l).indicator 1 t| * exp (-(x - t) ^ 2)) x

/-- **Estimate (A.6)**: the `q`-th powers of the integrals over the intervals `[n, n + 1]` of the
Gaussian average of `|f_l - 1_l|` are summable, with a bound which depends only on `q`. -/
theorem exists_forall_tsum_integral_integral_abs_smoothedIndicator_sub_indicator_rpow_le
    {q : ℝ} (hq : 0 < q) :
    ∃ C, ∀ l : ℝ, 0 ≤ l →
      Summable (fun n : ℤ ↦ (∫ x in (n : ℝ)..(n + 1), ∫ y, exp (-y ^ 2) *
        |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) ^ q) ∧
      ∑' n : ℤ, (∫ x in (n : ℝ)..(n + 1), ∫ y, exp (-y ^ 2) *
        |smoothedIndicator l (x + y) - (Icc (-l) l).indicator 1 (x + y)|) ^ q ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_integral_rpow_le_of_le_exp_add_exp hq
    (by norm_num : (0 : ℝ) < 1 / 3) (sqrt_nonneg (2 * π))
  refine ⟨C, fun l hl ↦ hC l _ (fun x ↦ integral_nonneg fun y ↦ by positivity) fun x ↦ ?_⟩
  exact (integral_exp_neg_sq_mul_abs_smoothedIndicator_sub_indicator_le hl x).trans_eq
    (by ring_nf)

end EnhancedAreaLaws
