/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.Auxiliary.SmoothedIndicator
public import EnhancedAreaLaws.MainResults.Sets
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The bands and gaps of the set `Γ_α`

The set `Γ_α` of equation (3.13) of the thesis is the union of the bands `I_n = I_n(α)`, `n : ℤ`.
This file introduces the gaps `J_n = J_n(α)` of equation (5.1) between consecutive bands and
proves Lemma A.3.3 of the thesis: for `x` in a band `I_n` and `y` in a gap `J_m`, where `n` and
`m` are natural numbers, the Gaussian `exp (-(x - y) ^ 2 / 2)` and the function
`f_l ((x + y) / 2) ^ 2` with `f_l = smoothedIndicator l` are bounded by a constant times
`exp (-(c_{α,n} - c_{α,m}) ^ 2)` and `f_l ((c_{α,n} + c_{α,m}) / 2) ^ 2`, respectively. Here
`c_{α,n}` are the numbers of equation (A.61), which describe the growth of the left endpoints
`2 a_n(α)` of the bands.

## Main definitions

* `EnhancedAreaLaws.decayingGap α n`: the gaps `J_n(α)` of equation (5.1), for `n : ℤ`.
* `EnhancedAreaLaws.bandCoeff α n`: the numbers `c_{α,n}` of equation (A.61), for `n : ℕ`.

## Main statements

* `EnhancedAreaLaws.antitoneOn_smoothedIndicator`: the function `f_l` is antitone on `[0, ∞)` for
  `0 ≤ l`.
* `EnhancedAreaLaws.neg_decayingBand`, `EnhancedAreaLaws.neg_decayingGap`: the reflection at the
  origin exchanges bands and gaps, `-I_n = J_{-n-1}` and `-J_n = I_{-n-1}`. The same identities
  in the form `I_{-n} = -J_{n-1}` and `J_{-n} = -I_{n-1}` are `EnhancedAreaLaws.decayingBand_neg`
  and `EnhancedAreaLaws.decayingGap_neg`.
* `EnhancedAreaLaws.log_add_one_le_bandSum_one`, `EnhancedAreaLaws.bandSum_one_le_one_add_log`,
  `EnhancedAreaLaws.bandSum_one_sub_log_add_one_mem_Icc`: the estimates (A.64) and (A.65) for the
  partial sums `a_m(1)`.
* `EnhancedAreaLaws.rpow_sub_one_div_le_bandSum`,
  `EnhancedAreaLaws.bandSum_le_rpow_sub_one_div_add_one`,
  `EnhancedAreaLaws.rpow_div_sub_bandSum_mem_Icc`: the estimates (A.66) and (A.67) for the partial
  sums `a_m(α)` with `0 ≤ α < 1`.
* `EnhancedAreaLaws.exists_forall_exp_neg_sub_sq_div_two_le`: Lemma A.3.3, estimate (A.62).
* `EnhancedAreaLaws.exists_forall_smoothedIndicator_sq_le`: Lemma A.3.3, estimate (A.63).

## Implementation notes

* The reflection identities hold for all integers `n`, since `n ↦ -n - 1` exchanges the natural
  numbers with the negative integers.
* The partial sums `a_m(1)` are the harmonic numbers, see `EnhancedAreaLaws.bandSum_one_left`, so
  that (A.64) is a restatement of the bounds for `harmonic` in mathlib. The upper bound in (A.64)
  also holds for `m = 0`, because of the convention `Real.log 0 = 0`.
* The estimates (A.66) are proved by induction on `m` from the tangent line bound
  `EnhancedAreaLaws.rpow_sub_rpow_le_mul_sub` for the concave function `x ↦ x ^ (1 - α)`, instead
  of a comparison of the sum with an integral.
* The two cases `α = 1` and `α < 1` in the proof of Lemma A.3.3 are treated simultaneously: by
  (A.65) and (A.67) there is a number `κ ≥ 1`, namely `κ = 1` for `α = 1` and `κ = 1 / (1 - α)`
  for `α < 1`, such that `|a_m(α) - κ * c_{α,m}| ≤ κ` for all `m`, see
  `EnhancedAreaLaws.exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le`.
* The thesis states Lemma A.3.3 for `0 < α ≤ 1` and `l > 0`. The proof also covers the decay
  exponent `α = 0`, for which `c_{0,n} = n`, and estimate (A.63) holds for all real `l`, since
  `f_{-l} = -f_l`.
-/

@[expose] public section

open Set Real

open scoped Pointwise

namespace EnhancedAreaLaws

/-! ### Monotonicity of `f_l` and a variant of Lemma A.3.1 -/

/-- For `0 ≤ l`, the function `f_l` is antitone on `[0, ∞)`. -/
theorem antitoneOn_smoothedIndicator {l : ℝ} (hl : 0 ≤ l) :
    AntitoneOn (smoothedIndicator l) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuous_smoothedIndicator l).continuousOn
    (differentiable_smoothedIndicator l).differentiableOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have h : exp (-(l + x) ^ 2) ≤ exp (-(l - x) ^ 2) := by
    rw [exp_le_exp]
    linarith [mul_nonneg hl hx.le]
  rw [deriv_smoothedIndicator]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 h)

/-- A version of Lemma A.3.1 (i) for the Gaussian `exp (-x ^ 2 / 2)`, as it is used in the proofs
of (4.29) and of Lemma A.3.3. -/
theorem exp_neg_sub_sq_div_two_le_of_abs_le {x r : ℝ} (hx : |x| ≤ r) (y : ℝ) :
    exp (-(x - y) ^ 2 / 2) ≤ exp (r ^ 2) * exp (-y ^ 2 / 4) := by
  have h₂ : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  calc exp (-(x - y) ^ 2 / 2)
    _ = exp (-(x / √2 - y / √2) ^ 2) := by rw [← sub_div, div_pow, h₂, neg_div]
    _ ≤ exp (2 * (r / √2) ^ 2) * exp (-(y / √2) ^ 2 / 2) :=
      exp_neg_sub_sq_le_of_abs_le (by rw [abs_div, abs_of_nonneg (sqrt_nonneg 2)]; gcongr) _
    _ = exp (r ^ 2) * exp (-y ^ 2 / 4) := by
      rw [div_pow, div_pow, h₂]
      ring_nf

/-! ### The gaps `J_n(α)` -/

/-- The gaps `J_n(α)` of equation (5.1): the closed interval between the bands `I_n(α)` and
`I_{n+1}(α)`. Its length is `(n + 1) ^ (-α)` for `n ≥ 0` and `|n| ^ (-α)` for `n < 0`. -/
noncomputable def decayingGap (α : ℝ) : ℤ → Set ℝ
  | Int.ofNat n => Icc (2 * bandSum α n + ((n + 1 : ℕ) : ℝ) ^ (-α)) (2 * bandSum α (n + 1))
  | Int.negSucc n => Icc (-2 * bandSum α (n + 1) + ((n + 1 : ℕ) : ℝ) ^ (-α)) (-2 * bandSum α n)

@[measurability]
theorem measurableSet_decayingGap (α : ℝ) (n : ℤ) : MeasurableSet (decayingGap α n) := by
  cases n <;> exact measurableSet_Icc

/-- The band `I_n(α)` for a natural number `n`. -/
theorem decayingBand_natCast (α : ℝ) (n : ℕ) :
    decayingBand α n = Icc (2 * bandSum α n) (2 * bandSum α n + ((n : ℝ) + 1) ^ (-α)) := by
  rw [← Nat.cast_add_one]
  rfl

/-- The gap `J_n(α)` for a natural number `n`. -/
theorem decayingGap_natCast (α : ℝ) (n : ℕ) :
    decayingGap α n = Icc (2 * bandSum α n + ((n : ℝ) + 1) ^ (-α)) (2 * bandSum α (n + 1)) := by
  rw [← Nat.cast_add_one]
  rfl

/-- The reflection of the band `I_n` at the origin is the gap `J_{-n-1}`, see the remark after
equation (5.1). -/
theorem neg_decayingBand (α : ℝ) (n : ℤ) : -decayingBand α n = decayingGap α (-n - 1) := by
  cases n with
  | ofNat n =>
    rw [show -Int.ofNat n - 1 = Int.negSucc n by lia]
    simp only [decayingBand, decayingGap, neg_Icc, bandSum_succ]
    congr 1 <;> ring
  | negSucc n =>
    rw [show -Int.negSucc n - 1 = Int.ofNat n by lia]
    simp only [decayingBand, decayingGap, neg_Icc, bandSum_succ]
    congr 1 <;> ring

/-- The reflection of the gap `J_n` at the origin is the band `I_{-n-1}`, see the remark after
equation (5.1). -/
theorem neg_decayingGap (α : ℝ) (n : ℤ) : -decayingGap α n = decayingBand α (-n - 1) := by
  rw [← neg_neg (decayingBand α (-n - 1)), neg_decayingBand, neg_sub, sub_neg_eq_add,
    add_sub_cancel_left]

/-- The identity `I_{-n} = -J_{n-1}`, see the remark after equation (5.1). -/
theorem decayingBand_neg (α : ℝ) (n : ℤ) : decayingBand α (-n) = -decayingGap α (n - 1) := by
  rw [neg_decayingGap, neg_sub, sub_sub_cancel_left]

/-- The identity `J_{-n} = -I_{n-1}`, see the remark after equation (5.1). -/
theorem decayingGap_neg (α : ℝ) (n : ℤ) : decayingGap α (-n) = -decayingBand α (n - 1) := by
  rw [neg_decayingBand, neg_sub, sub_sub_cancel_left]

/-- A point of the band `I_n(α)` has distance at most `1` from `2 a_n(α)`. -/
theorem abs_sub_two_mul_bandSum_le_of_mem_decayingBand {α x : ℝ} {n : ℕ} (hα : 0 ≤ α)
    (hx : x ∈ decayingBand α n) : |x - 2 * bandSum α n| ≤ 1 := by
  rw [decayingBand_natCast] at hx
  have h : ((n : ℝ) + 1) ^ (-α) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 hα)
  exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A point of the gap `J_m(α)` has distance at most `2` from `2 a_m(α)`. -/
theorem abs_sub_two_mul_bandSum_le_of_mem_decayingGap {α y : ℝ} {m : ℕ} (hα : 0 ≤ α)
    (hy : y ∈ decayingGap α m) : |y - 2 * bandSum α m| ≤ 2 := by
  rw [decayingGap_natCast, bandSum_succ, Nat.cast_add_one] at hy
  have h₀ : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  have h₁ : ((m : ℝ) + 1) ^ (-α) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 hα)
  exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-! ### The partial sums `a_m(α)` for `α = 1` -/

/-- The partial sums `a_n(1)` are the harmonic numbers. -/
theorem bandSum_one_left (n : ℕ) : bandSum 1 n = harmonic n := by
  simp [bandSum, harmonic_eq_sum_Icc, rpow_neg_one]

/-- The lower bound in estimate (A.64). -/
theorem log_add_one_le_bandSum_one (m : ℕ) : log (m + 1) ≤ bandSum 1 m := by
  rw [bandSum_one_left]
  exact_mod_cast log_add_one_le_harmonic m

/-- The upper bound in estimate (A.64). -/
theorem bandSum_one_le_one_add_log (m : ℕ) : bandSum 1 m ≤ 1 + log m := by
  rw [bandSum_one_left]
  exact harmonic_le_one_add_log m

/-- Estimate (A.65): `0 ≤ a_m(1) - log (m + 1) ≤ 1`. -/
theorem bandSum_one_sub_log_add_one_mem_Icc (m : ℕ) :
    bandSum 1 m - log (m + 1) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.2 (log_add_one_le_bandSum_one m), ?_⟩
  have h₁ := bandSum_one_le_one_add_log m
  have h₂ : log m ≤ log (m + 1) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · exact log_le_log (by positivity) (by linarith)
  linarith

/-! ### The partial sums `a_m(α)` for `α < 1` -/

/-- The tangent line bound for the concave function `x ↦ x ^ p`, where `0 ≤ p ≤ 1`. -/
theorem rpow_sub_rpow_le_mul_sub {p x y : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hx : 0 ≤ x)
    (hy : 0 < y) : x ^ p - y ^ p ≤ p * y ^ (p - 1) * (x - y) := by
  have h := rpow_one_add_le_one_add_mul_self (s := x / y - 1)
    (by linarith [div_nonneg hx hy.le]) hp₀ hp₁
  rw [add_sub_cancel, div_rpow hx hy.le, div_le_iff₀ (rpow_pos_of_pos hy p)] at h
  calc x ^ p - y ^ p
    _ ≤ (1 + p * (x / y - 1)) * y ^ p - y ^ p := by linarith
    _ = p * y ^ (p - 1) * (x - y) := by
      rw [rpow_sub_one hy.ne']
      field_simp
      ring

/-- The lower bound in estimate (A.66). -/
theorem rpow_sub_one_div_le_bandSum {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) :
    (((m : ℝ) + 1) ^ (1 - α) - 1) / (1 - α) ≤ bandSum α m := by
  rw [div_le_iff₀ (sub_pos.2 hα₁)]
  induction m with
  | zero => simp
  | succ m ih =>
    have h := rpow_sub_rpow_le_mul_sub (sub_nonneg.2 hα₁.le) (sub_le_self 1 hα₀)
      (x := (m : ℝ) + 1 + 1) (y := (m : ℝ) + 1) (by positivity) (by positivity)
    rw [sub_sub_cancel_left] at h
    rw [bandSum_succ]
    push_cast
    linarith

/-- The upper bound in estimate (A.66). -/
theorem bandSum_le_rpow_sub_one_div_add_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ}
    (hm : m ≠ 0) : bandSum α m ≤ ((m : ℝ) ^ (1 - α) - 1) / (1 - α) + 1 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (sub_pos.2 hα₁)]
  rw [← Nat.one_le_iff_ne_zero] at hm
  induction m, hm using Nat.le_induction with
  | base => simp [bandSum]
  | succ m hm ih =>
    have h := rpow_sub_rpow_le_mul_sub (sub_nonneg.2 hα₁.le) (sub_le_self 1 hα₀)
      (x := (m : ℝ)) (y := (m : ℝ) + 1) (by positivity) (by positivity)
    rw [sub_sub_cancel_left] at h
    rw [bandSum_succ]
    push_cast
    linarith

/-- Estimate (A.67): `0 ≤ m ^ (1 - α) / (1 - α) - a_m(α) ≤ 1 / (1 - α)`. -/
theorem rpow_div_sub_bandSum_mem_Icc {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) :
    (m : ℝ) ^ (1 - α) / (1 - α) - bandSum α m ∈ Icc 0 (1 / (1 - α)) := by
  have hα : 0 < 1 - α := sub_pos.2 hα₁
  constructor
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [zero_rpow hα.ne']
    · have h₁ := bandSum_le_rpow_sub_one_div_add_one hα₀ hα₁ hm
      have h₂ : 1 ≤ 1 / (1 - α) := by
        rw [le_div_iff₀ hα]
        linarith
      rw [sub_div] at h₁
      linarith
  · have h₁ := rpow_sub_one_div_le_bandSum hα₀ hα₁ m
    have h₂ : (m : ℝ) ^ (1 - α) / (1 - α) ≤ ((m : ℝ) + 1) ^ (1 - α) / (1 - α) := by
      gcongr
      linarith
    rw [sub_div] at h₁
    linarith

/-! ### Lemma A.3.3 -/

/-- The numbers `c_{α,n}` of equation (A.61): `c_{α,n} = log (n + 1)` for `α = 1` and
`c_{α,n} = n ^ (1 - α)` for `α ≠ 1`. The thesis only considers decay exponents `0 < α ≤ 1`. -/
noncomputable def bandCoeff (α : ℝ) (n : ℕ) : ℝ :=
  if α = 1 then log (n + 1) else (n : ℝ) ^ (1 - α)

@[simp]
theorem bandCoeff_one_left (n : ℕ) : bandCoeff 1 n = log (n + 1) :=
  ite_eq_left rfl

theorem bandCoeff_of_ne_one {α : ℝ} (hα : α ≠ 1) (n : ℕ) : bandCoeff α n = (n : ℝ) ^ (1 - α) :=
  ite_eq_right hα

theorem bandCoeff_nonneg (α : ℝ) (n : ℕ) : 0 ≤ bandCoeff α n := by
  rw [bandCoeff]
  split_ifs
  · exact log_nonneg (by simp)
  · positivity

/-- The estimates (A.65) and (A.67) in a common form: the partial sums `a_m(α)` differ from
`κ * c_{α,m}` by at most `κ`, for some `κ ≥ 1` which only depends on `α`. One can take `κ = 1`
for `α = 1` and `κ = 1 / (1 - α)` for `α < 1`. -/
theorem exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ m : ℕ, |bandSum α m - κ * bandCoeff α m| ≤ κ := by
  rcases hα₁.eq_or_lt with rfl | hα₁
  · refine ⟨1, le_rfl, fun m ↦ ?_⟩
    have h := bandSum_one_sub_log_add_one_mem_Icc m
    rw [bandCoeff_one_left, one_mul, abs_of_nonneg h.1]
    exact h.2
  · have hα : 0 < 1 - α := sub_pos.2 hα₁
    refine ⟨1 / (1 - α), by rw [le_div_iff₀ hα]; linarith, fun m ↦ ?_⟩
    have h := rpow_div_sub_bandSum_mem_Icc hα₀ hα₁ m
    rw [bandCoeff_of_ne_one hα₁.ne, abs_sub_comm, one_div_mul_eq_div, abs_of_nonneg h.1]
    exact h.2

/-- **Lemma A.3.3**, estimate (A.62): for `0 ≤ α ≤ 1` there is a constant `C`, which only depends
on `α`, such that `exp (-(x - y) ^ 2 / 2) ≤ C * exp (-(c_{α,n} - c_{α,m}) ^ 2)` for all `x` in the
band `I_n(α)` and all `y` in the gap `J_m(α)`, where `n` and `m` are natural numbers. -/
theorem exists_forall_exp_neg_sub_sq_div_two_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ (n m : ℕ) (x y : ℝ), x ∈ decayingBand α n → y ∈ decayingGap α m →
      exp (-(x - y) ^ 2 / 2) ≤ C * exp (-(bandCoeff α n - bandCoeff α m) ^ 2) := by
  obtain ⟨κ, hκ, h⟩ := exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le hα₀ hα₁
  refine ⟨exp ((3 + 4 * κ) ^ 2), fun n m x y hx hy ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 (abs_sub_two_mul_bandSum_le_of_mem_decayingBand hα₀ hx)
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 (abs_sub_two_mul_bandSum_le_of_mem_decayingGap hα₀ hy)
  obtain ⟨hn₁, hn₂⟩ := abs_le.1 (h n)
  obtain ⟨hm₁, hm₂⟩ := abs_le.1 (h m)
  have hR : |x - y - 2 * κ * (bandCoeff α n - bandCoeff α m)| ≤ 3 + 4 * κ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  generalize bandCoeff α n - bandCoeff α m = d at hR ⊢
  calc exp (-(x - y) ^ 2 / 2)
    _ = exp (-(x - y - 2 * κ * d - -(2 * κ * d)) ^ 2 / 2) := by rw [sub_neg_eq_add, sub_add_cancel]
    _ ≤ exp ((3 + 4 * κ) ^ 2) * exp (-(-(2 * κ * d)) ^ 2 / 4) :=
      exp_neg_sub_sq_div_two_le_of_abs_le hR _
    _ ≤ exp ((3 + 4 * κ) ^ 2) * exp (-d ^ 2) := by
      have h₁ : d ^ 2 ≤ κ ^ 2 * d ^ 2 := le_mul_of_one_le_left (sq_nonneg d) (one_le_pow₀ hκ)
      gcongr
      linarith

/-- Estimate (A.63) of Lemma A.3.3 without the squares: for `0 ≤ α ≤ 1` there is a constant `C`,
which only depends on `α`, such that `f_l ((x + y) / 2) ≤ C * f_l ((c_{α,n} + c_{α,m}) / 2)` for
all `0 ≤ l`, all `x` in the band `I_n(α)` and all `y` in the gap `J_m(α)`, where `n` and `m` are
natural numbers. -/
theorem exists_forall_smoothedIndicator_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ (l : ℝ) (n m : ℕ) (x y : ℝ), 0 ≤ l → x ∈ decayingBand α n → y ∈ decayingGap α m →
      smoothedIndicator l ((x + y) / 2) ≤
        C * smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) := by
  obtain ⟨κ, hκ, h⟩ := exists_one_le_forall_abs_bandSum_sub_mul_bandCoeff_le hα₀ hα₁
  refine ⟨2 * exp (2 * (3 / 2 + 2 * κ) ^ 2), fun l n m x y hl hx hy ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 (abs_sub_two_mul_bandSum_le_of_mem_decayingBand hα₀ hx)
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 (abs_sub_two_mul_bandSum_le_of_mem_decayingGap hα₀ hy)
  obtain ⟨hn₁, hn₂⟩ := abs_le.1 (h n)
  obtain ⟨hm₁, hm₂⟩ := abs_le.1 (h m)
  have hc : 0 ≤ bandCoeff α n + bandCoeff α m :=
    add_nonneg (bandCoeff_nonneg α n) (bandCoeff_nonneg α m)
  have hR : |(x + y) / 2 - κ * (bandCoeff α n + bandCoeff α m)| ≤ 3 / 2 + 2 * κ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  generalize bandCoeff α n + bandCoeff α m = c at hc hR ⊢
  calc smoothedIndicator l ((x + y) / 2)
    _ = smoothedIndicator l ((x + y) / 2 - κ * c + κ * c) := by rw [sub_add_cancel]
    _ ≤ 2 * exp (2 * (3 / 2 + 2 * κ) ^ 2) * smoothedIndicator l (κ * c / 2) :=
      smoothedIndicator_add_le hl hR _
    _ ≤ 2 * exp (2 * (3 / 2 + 2 * κ) ^ 2) * smoothedIndicator l (c / 2) := by
      gcongr
      exact antitoneOn_smoothedIndicator hl (mem_Ici.2 (by positivity))
        (mem_Ici.2 (by positivity)) (by nlinarith)

/-- **Lemma A.3.3**, estimate (A.63): for `0 ≤ α ≤ 1` there is a constant `C`, which only depends
on `α`, such that `f_l ((x + y) / 2) ^ 2 ≤ C * f_l ((c_{α,n} + c_{α,m}) / 2) ^ 2` for all real
`l`, all `x` in the band `I_n(α)` and all `y` in the gap `J_m(α)`, where `n` and `m` are natural
numbers. -/
theorem exists_forall_smoothedIndicator_sq_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ (l : ℝ) (n m : ℕ) (x y : ℝ), x ∈ decayingBand α n → y ∈ decayingGap α m →
      smoothedIndicator l ((x + y) / 2) ^ 2 ≤
        C * smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_forall_smoothedIndicator_le hα₀ hα₁
  refine ⟨C ^ 2, fun l n m x y hx hy ↦ ?_⟩
  wlog hl : 0 ≤ l generalizing l
  · simpa using this (-l) (by linarith)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (smoothedIndicator_nonneg hl _) (hC l n m x y hl hx hy) 2

end EnhancedAreaLaws
