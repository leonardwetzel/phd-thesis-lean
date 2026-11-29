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
# The upper bound for the diagonal part (thesis, equations (5.39) to (5.49))

The proof of the upper bound in the second main result of the thesis (Lemma 5.2.1) splits the
pairs `(n, m)` of natural numbers, which label the integrals `𝒳_{n,m}(l)` of the squared modulus
of the kernel of `T_l` over a band `I_n` and a gap `J_m` of the set `Γ_α`, into three sets. This
file estimates the contribution of the diagonal pairs `(n, n)` and `(n, n - 1)`, for which the
band `I_n` and the gap `J_m` touch: for `0 ≤ α ≤ 1` and `l ≥ 2`, the sum of `𝒳_{n,m}(l)` over
these pairs is at most a constant times `l ^ (1 / (1 - α)) * log l` if `α < 1 / 2`, and at most a
constant times `l ^ 2` if `1 / 2 ≤ α`.

The proof has two steps. For a diagonal pair `(n, m)`, the Gaussian in the kernel is estimated by
`1`, the function `f_l ((x + y) / 2) ^ 2` by a constant times `f_l (c_{α,m}) ^ 2` (Lemma A.3.3),
and the remaining integral of the squared sine kernel by a constant times
`log (1 + l ^ 2 * ξ_{m+1} ^ 2)`, where `ξ_k = k ^ (-α)` (Lemma 5.2.2 (ii)). This reduces the
claim to an estimate for the series over `f_l (c_{α,m}) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)`, see
(5.42). In the second step, this series is estimated by means of the bound `f_l ≤ 1` and the
Gaussian decay of `f_l` outside of the interval `[-2 * l, 2 * l]`.

## Main statements

* `EnhancedAreaLaws.exists_forall_bandGapIntegral_le_of_mem_diagPairs`: estimates (5.39) to
  (5.43), `𝒳_{n,m}(l) ≤ C * f_l (c_{α,m}) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)` for diagonal pairs
  `(n, m)`.
* `EnhancedAreaLaws.exists_forall_sum_range_smoothedIndicator_bandCoeff_sq_mul_log_le`: estimates
  (5.44) to (5.49) for the partial sums of the series over the right-hand sides.
* `EnhancedAreaLaws.exists_forall_tsum_diagPairs_bandGapIntegral_le`: the upper bound for the sum
  of `𝒳_{n,m}(l)` over the diagonal pairs.

## Implementation notes

* The thesis treats the pairs `(n, n)` and `(n, n - 1)` separately, see (5.39) and (5.43), and
  bounds `f_l ((x + y) / 2)` by a constant times `f_l (c_{α,n})` in both cases. Here both cases
  follow from Lemma A.3.3: for `m ≤ n`, estimate (A.63) and the monotonicity of `f_l` on `[0, ∞)`
  give `f_l ((x + y) / 2) ^ 2 ≤ C * f_l (c_{α,m}) ^ 2`, with the index `m` of the gap. Since also
  `ξ_{n+1} ≤ ξ_{m+1}`, the two diagonal pairs with the gap `J_m` are estimated by the same term of
  the series in (5.42).
* The partial sums of the series are estimated by telescoping sums instead of integrals: the
  summands are dominated by the increments `Φ (m + 1) - Φ m` of an explicit sequence `Φ`, whose
  values are easily bounded.
* For `1 / 2 ≤ α ≤ 1` the bound `C * l ^ 2` is proved as follows; the argument works for all
  `0 ≤ α ≤ 1`. By `log (1 + u ^ 2) ≤ 2 * u`, the series is at most `2 * l` times the sum of
  `f_l (c_{α,m}) ^ 2 * ξ_{m+1}`, and `ξ_{m+1}` is at most a constant times the increment
  `c_{α,m+1} - c_{α,m}`, which is at most `1`. The resulting Riemann sum of `f_l ^ 2` is at most
  `2 * l + 1 + exp (3 / 2)`. The thesis proceeds differently: for `1 / 2 < α ≤ 1` it only uses
  `f_l ≤ 1` and obtains the stronger bound `C * l ^ (1 / α)`, see (5.44), and for `α = 1 / 2` it
  compares the main part of the series with an integral, see (5.49).
* For `α < 1 / 2` the proof follows (5.45) to (5.48): the terms with
  `c_{α,m} = m ^ (1 - α) > 2 * l` are estimated by the Gaussian tail of `f_l`, and each of the at
  most `(2 * l) ^ (1 / (1 - α)) + 1` remaining terms is at most `log (1 + l ^ 2) ≤ 3 * log l`.
* The thesis considers decay exponents `0 < α ≤ 1`. The case `α = 0` is included here.
* The set `𝒟` of (5.31) also contains the pair `(0, -1)`. It is not a pair of natural numbers and
  does not occur in this file, see `EnhancedAreaLaws.diagPairs`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace EnhancedAreaLaws

/-! ### The pointwise bound for the kernel -/

/-- The numbers `c_{α,n}` are monotone in `n`. -/
private theorem bandCoeff_le_bandCoeff {α : ℝ} (hα₁ : α ≤ 1) {m n : ℕ} (h : m ≤ n) :
    bandCoeff α m ≤ bandCoeff α n := by
  have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
  rw [bandCoeff, bandCoeff]
  split_ifs with hα
  · exact Real.log_le_log (by positivity) (by linarith)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg m) h' (sub_nonneg.2 hα₁)

/-- Estimate (A.63) of Lemma A.3.3 for `m ≤ n`: since `c_{α,m} ≤ (c_{α,n} + c_{α,m}) / 2` and
`f_l` is antitone on `[0, ∞)`, we have `f_l ((x + y) / 2) ^ 2 ≤ C * f_l (c_{α,m}) ^ 2` for all `x`
in the band `I_n` and all `y` in the gap `J_m`. -/
private theorem exists_forall_smoothedIndicator_sq_le_of_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n m : ℕ) (x y : ℝ), 0 ≤ l → m ≤ n → x ∈ decayingBand α n →
      y ∈ decayingGap α m →
      smoothedIndicator l ((x + y) / 2) ^ 2 ≤ C * smoothedIndicator l (bandCoeff α m) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_forall_smoothedIndicator_sq_le hα₀ hα₁
  refine ⟨|C|, abs_nonneg C, fun l n m x y hl hmn hx hy ↦ ?_⟩
  have hm := bandCoeff_nonneg α m
  have hmn' := bandCoeff_le_bandCoeff hα₁ hmn
  have h₁ : smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ≤
      smoothedIndicator l (bandCoeff α m) :=
    antitoneOn_smoothedIndicator hl (mem_Ici.2 hm) (mem_Ici.2 (by linarith)) (by linarith)
  have h₂ := smoothedIndicator_nonneg hl ((bandCoeff α n + bandCoeff α m) / 2)
  calc smoothedIndicator l ((x + y) / 2) ^ 2
    _ ≤ C * smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2 := hC l n m x y hx hy
    _ ≤ |C| * smoothedIndicator l ((bandCoeff α n + bandCoeff α m) / 2) ^ 2 := by
      gcongr
      exact le_abs_self C
    _ ≤ |C| * smoothedIndicator l (bandCoeff α m) ^ 2 := by gcongr

/-- The first step of (5.39) and (5.43): for `m ≤ n`, the integral `𝒳_{n,m}(l)` over the band
`I_n` and the gap `J_m` is at most `C * f_l (c_{α,m}) ^ 2 * g_{l,n,m}`, where `g_{l,n,m}` is the
integral of the squared sine kernel over `I_n ×ˢ J_m`. -/
private theorem exists_forall_bandGapIntegral_le_mul_bandGapSineIntegral {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n m : ℕ), 0 ≤ l → m ≤ n →
      bandGapIntegral α l n m ≤
        ENNReal.ofReal (C * smoothedIndicator l (bandCoeff α m) ^ 2) *
          bandGapSineIntegral α l n m := by
  obtain ⟨C, hC, h⟩ := exists_forall_smoothedIndicator_sq_le_of_le hα₀ hα₁
  refine ⟨C, hC, fun l n m hl hmn ↦ ?_⟩
  calc bandGapIntegral α l n m
    _ ≤ ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α m,
          ENNReal.ofReal (C * smoothedIndicator l (bandCoeff α m) ^ 2) *
            ENNReal.ofReal (sineKernel l (x - y) ^ 2) := by
      refine setLIntegral_mono' (measurableSet_decayingBand α n) fun x hx ↦
        setLIntegral_mono' (measurableSet_decayingGap α m) fun y hy ↦ ?_
      rw [eNorm_momentumKernel_one_sq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ := h l n m x y hl hmn hx hy
      have h₂ : Real.exp (-(x - y) ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - y)])
      calc sineKernel l (x - y) ^ 2 * Real.exp (-(x - y) ^ 2 / 2) *
            smoothedIndicator l ((x + y) / 2) ^ 2
        _ ≤ sineKernel l (x - y) ^ 2 * 1 *
            (C * smoothedIndicator l (bandCoeff α m) ^ 2) := by gcongr
        _ = C * smoothedIndicator l (bandCoeff α m) ^ 2 * sineKernel l (x - y) ^ 2 := by ring
    _ = ENNReal.ofReal (C * smoothedIndicator l (bandCoeff α m) ^ 2) *
          bandGapSineIntegral α l n m := by
      rw [bandGapSineIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Estimate (5.41) and its analogue in (5.43): for a diagonal pair `(n, m)`, i.e. `m = n` or
`m = n - 1`, Lemma 5.2.2 (ii) gives `g_{l,n,m} ≤ 9 / π ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)`,
since the band `I_n` and the gap `J_m` touch and `ξ_{n+1} ≤ ξ_{m+1}`. -/
private theorem bandGapSineIntegral_le_log_of_mem_diagPairs {α : ℝ} (hα₀ : 0 ≤ α) {l : ℝ}
    (hl : 0 ≤ l) {n m : ℕ} (h : (n, m) ∈ diagPairs) :
    bandGapSineIntegral α l n m ≤
      ENNReal.ofReal (9 / π ^ 2 * Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)) := by
  rw [mem_diagPairs] at h
  have hd : bandGapDist α n m = 0 := by
    rcases h with h | h
    · obtain rfl : m = n := h
      exact bandGapDist_self α m
    · obtain rfl : m + 1 = n := h
      exact bandGapDist_succ_self α m
  have hmn : (m : ℝ) ≤ n := by
    refine Nat.cast_le.2 ?_
    rcases h with h | h
    · exact le_of_eq h
    · exact (Nat.le_succ m).trans (le_of_eq h)
  have hm : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  have hnm : ((n : ℝ) + 1) ^ (-α) ≤ ((m : ℝ) + 1) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hα₀)
  have hπ : 0 ≤ 9 / π ^ 2 := by positivity
  refine (bandGapSineIntegral_le_log α hl n m).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hd, mul_zero, add_zero, one_pow, div_one]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hπ
  rw [mul_pow, sq (((m : ℝ) + 1) ^ (-α))]
  gcongr

/-- Estimates (5.39) to (5.43): for a diagonal pair `(n, m)`, i.e. `m = n` or `m = n - 1`, the
integral `𝒳_{n,m}(l)` over the band `I_n` and the gap `J_m` is at most
`C * f_l (c_{α,m}) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)`, where `ξ_k = k ^ (-α)`. -/
theorem exists_forall_bandGapIntegral_le_of_mem_diagPairs {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (n m : ℕ), 0 ≤ l → (n, m) ∈ diagPairs →
      bandGapIntegral α l n m ≤ ENNReal.ofReal (C * (smoothedIndicator l (bandCoeff α m) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2))) := by
  obtain ⟨C, hC, h⟩ := exists_forall_bandGapIntegral_le_mul_bandGapSineIntegral hα₀ hα₁
  refine ⟨C * (9 / π ^ 2), by positivity, fun l n m hl hnm ↦ ?_⟩
  have hmn : m ≤ n := by
    rcases mem_diagPairs.1 hnm with h | h
    · exact le_of_eq h
    · exact (Nat.le_succ m).trans (le_of_eq h)
  calc bandGapIntegral α l n m
    _ ≤ ENNReal.ofReal (C * smoothedIndicator l (bandCoeff α m) ^ 2) *
          bandGapSineIntegral α l n m := h l n m hl hmn
    _ ≤ ENNReal.ofReal (C * smoothedIndicator l (bandCoeff α m) ^ 2) *
          ENNReal.ofReal (9 / π ^ 2 * Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)) := by
      gcongr
      exact bandGapSineIntegral_le_log_of_mem_diagPairs hα₀ hl hnm
    _ = ENNReal.ofReal (C * (9 / π ^ 2) * (smoothedIndicator l (bandCoeff α m) ^ 2 *
          Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-! ### The sum over the diagonal pairs -/

/-- A sum over the diagonal pairs `(n, m)` is the sum over `m` of the terms with the indices
`(m, m)` and `(m + 1, m)`. -/
private theorem tsum_indicator_diagPairs (F : ℕ × ℕ → ℝ≥0∞) :
    ∑' p : ℕ × ℕ, diagPairs.indicator F p = ∑' m : ℕ, (F (m, m) + F (m + 1, m)) := by
  rw [tsum_prod', tsum_comm]
  refine tsum_congr fun m ↦ ?_
  have h : ∀ n : ℕ, diagPairs.indicator F (n, m) =
      (if n = m then F (n, m) else 0) + (if n = m + 1 then F (n, m) else 0) := by
    intro n
    by_cases h₁ : n = m
    · have h₂ : n ≠ m + 1 := by omega
      rw [indicator_of_mem (mem_diagPairs.2 (Or.inl h₁.symm)), ite_eq_left h₁, ite_eq_right h₂,
        add_zero]
    · by_cases h₂ : n = m + 1
      · rw [indicator_of_mem (mem_diagPairs.2 (Or.inr h₂.symm)), ite_eq_right h₁,
          ite_eq_left h₂, zero_add]
      · have h₃ : (n, m) ∉ diagPairs := by
          rw [mem_diagPairs]
          rintro (h | h)
          · exact h₁ h.symm
          · exact h₂ h.symm
        rw [indicator_of_notMem h₃, ite_eq_right h₁, ite_eq_right h₂, add_zero]
  simp_rw [h]
  rw [tsum_add, tsum_ite_eq, tsum_ite_eq]

/-! ### Elementary inequalities -/

/-- The bound `log (1 + u ^ 2) ≤ 2 * u` for `0 ≤ u`. -/
private theorem log_one_add_sq_le {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u ^ 2) ≤ 2 * u := by
  have h₁ : 1 + u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  calc Real.log (1 + u ^ 2)
    _ ≤ Real.log ((1 + u) ^ 2) := Real.log_le_log (by positivity) h₁
    _ = 2 * Real.log (1 + u) := by
      rw [Real.log_pow]
      norm_num
    _ ≤ 2 * u := by linarith

/-- For `2 * l ≤ c`, the Gaussian tail of `f_l` gives `f_l c ^ 2 ≤ exp (-c ^ 2 / 2)`, see
(5.46). -/
private theorem smoothedIndicator_sq_le_exp_of_two_mul_le {l c : ℝ} (hl : 0 ≤ l)
    (hc : 2 * l ≤ c) : smoothedIndicator l c ^ 2 ≤ Real.exp (-c ^ 2 / 2) := by
  have h₀ := smoothedIndicator_nonneg hl c
  have h₁ : smoothedIndicator l c ≤ Real.exp (-(c - l) ^ 2) / 2 :=
    smoothedIndicator_le_exp_of_le (by linarith)
  have h₂ : Real.exp (-(c - l) ^ 2) ≤ Real.exp (-c ^ 2 / 4) := by
    have h : 0 ≤ (c / 2 - l) * (3 * c / 2 - l) := mul_nonneg (by linarith) (by linarith)
    exact Real.exp_le_exp.2 (by linarith)
  have h₃ : smoothedIndicator l c ≤ Real.exp (-c ^ 2 / 4) := by
    linarith [Real.exp_pos (-(c - l) ^ 2)]
  calc smoothedIndicator l c ^ 2
    _ ≤ Real.exp (-c ^ 2 / 4) ^ 2 := pow_le_pow_left₀ h₀ h₃ 2
    _ = Real.exp (-c ^ 2 / 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring

/-- A telescoping bound for the exponential function: for `c ≤ c' ≤ c + 1`,
`exp (-c) * (c' - c) ≤ e * (exp (-c) - exp (-c'))`. -/
private theorem exp_neg_mul_sub_le {c c' : ℝ} (hcc' : c ≤ c') (hc' : c' ≤ c + 1) :
    Real.exp (-c) * (c' - c) ≤ Real.exp 1 * (Real.exp (-c) - Real.exp (-c')) := by
  have h₁ : Real.exp (-c') = Real.exp (-c) * Real.exp (-(c' - c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ : c' - c + 1 ≤ Real.exp (c' - c) := Real.add_one_le_exp _
  have h₃ : Real.exp (c' - c) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have h₄ : Real.exp (c' - c) * Real.exp (-(c' - c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₅ : 0 ≤ 1 - Real.exp (-(c' - c)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have h₆ : c' - c ≤ Real.exp 1 * (1 - Real.exp (-(c' - c))) :=
    calc c' - c
      _ ≤ Real.exp (c' - c) - 1 := by linarith
      _ = Real.exp (c' - c) * (1 - Real.exp (-(c' - c))) := by rw [mul_sub, mul_one, h₄]
      _ ≤ Real.exp 1 * (1 - Real.exp (-(c' - c))) := by gcongr
  calc Real.exp (-c) * (c' - c)
    _ ≤ Real.exp (-c) * (Real.exp 1 * (1 - Real.exp (-(c' - c)))) := by gcongr
    _ = Real.exp 1 * (Real.exp (-c) - Real.exp (-c')) := by
      rw [h₁]
      ring

/-- The summands `f_l (c) ^ 2 * (c' - c)` of a Riemann sum of `f_l ^ 2` with mesh at most `1`
are dominated by the increments of the function
`c ↦ min c (2 * l + 1) - exp (3 / 2) * exp (-c)`. -/
private theorem smoothedIndicator_sq_mul_sub_le {l c c' : ℝ} (hl : 0 ≤ l) (hcc' : c ≤ c')
    (hc' : c' ≤ c + 1) :
    smoothedIndicator l c ^ 2 * (c' - c) ≤
      min c' (2 * l + 1) - min c (2 * l + 1) +
        Real.exp (3 / 2) * (Real.exp (-c) - Real.exp (-c')) := by
  have hf₀ := smoothedIndicator_nonneg hl c
  have hf₁ := smoothedIndicator_le_one l c
  have hd : 0 ≤ c' - c := sub_nonneg.2 hcc'
  have hE : 0 < Real.exp (3 / 2) := Real.exp_pos _
  have hexp : 0 ≤ Real.exp (-c) - Real.exp (-c') :=
    sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hcc'))
  have hmin : 0 ≤ min c' (2 * l + 1) - min c (2 * l + 1) :=
    sub_nonneg.2 (min_le_min_right _ hcc')
  rcases le_or_gt c (2 * l) with h | h
  · have h₁ : smoothedIndicator l c ^ 2 ≤ 1 := pow_le_one₀ hf₀ hf₁
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith [mul_le_of_le_one_left hd h₁, mul_nonneg hE.le hexp]
  · have h₁ := smoothedIndicator_sq_le_exp_of_two_mul_le hl h.le
    have h₂ : Real.exp (-c ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-c) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (c - 1)])
    have h₃ := exp_neg_mul_sub_le hcc' hc'
    have h₄ : Real.exp (3 / 2) = Real.exp (1 / 2) * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    calc smoothedIndicator l c ^ 2 * (c' - c)
      _ ≤ Real.exp (1 / 2) * Real.exp (-c) * (c' - c) := by
        gcongr
        exact h₁.trans h₂
      _ = Real.exp (1 / 2) * (Real.exp (-c) * (c' - c)) := by ring
      _ ≤ Real.exp (1 / 2) * (Real.exp 1 * (Real.exp (-c) - Real.exp (-c'))) := by gcongr
      _ = Real.exp (3 / 2) * (Real.exp (-c) - Real.exp (-c')) := by
        rw [h₄]
        ring
      _ ≤ _ := by linarith

/-- A Riemann sum of `f_l ^ 2` over a nondecreasing sequence of nonnegative numbers with
increments at most `1` is at most `2 * l + 1 + exp (3 / 2)`. -/
private theorem sum_range_smoothedIndicator_sq_mul_sub_le {l : ℝ} (hl : 0 ≤ l) {c : ℕ → ℝ}
    (h₀ : 0 ≤ c 0) (hmono : ∀ m, c m ≤ c (m + 1)) (hstep : ∀ m, c (m + 1) ≤ c m + 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, smoothedIndicator l (c m) ^ 2 * (c (m + 1) - c m) ≤
      2 * l + 1 + Real.exp (3 / 2) := by
  calc ∑ m ∈ Finset.range N, smoothedIndicator l (c m) ^ 2 * (c (m + 1) - c m)
    _ ≤ ∑ m ∈ Finset.range N,
          ((min (c (m + 1)) (2 * l + 1) - Real.exp (3 / 2) * Real.exp (-c (m + 1))) -
            (min (c m) (2 * l + 1) - Real.exp (3 / 2) * Real.exp (-c m))) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have := smoothedIndicator_sq_mul_sub_le hl (hmono m) (hstep m)
      linarith
    _ = (min (c N) (2 * l + 1) - Real.exp (3 / 2) * Real.exp (-c N)) -
          (min (c 0) (2 * l + 1) - Real.exp (3 / 2) * Real.exp (-c 0)) :=
      Finset.sum_range_sub
        (fun m ↦ min (c m) (2 * l + 1) - Real.exp (3 / 2) * Real.exp (-c m)) N
    _ ≤ 2 * l + 1 + Real.exp (3 / 2) := by
      have h₁ : min (c N) (2 * l + 1) ≤ 2 * l + 1 := min_le_right _ _
      have h₂ : 0 ≤ min (c 0) (2 * l + 1) := le_min h₀ (by linarith)
      have h₃ : Real.exp (-c 0) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h₀)
      have h₄ := Real.exp_pos (-c N)
      have h₅ := Real.exp_pos (3 / 2 : ℝ)
      linarith [mul_le_of_le_one_right h₅.le h₃, mul_pos h₅ h₄]

/-! ### The increments of the numbers `c_{α,n}` -/

/-- The increments of the numbers `c_{α,n}` of equation (A.61) are at most `1`, and the lengths
`ξ_{m+1} = (m + 1) ^ (-α)` of the bands are bounded by a constant times these increments. -/
private theorem exists_forall_rpow_neg_le_mul_bandCoeff_sub {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ m : ℕ, bandCoeff α (m + 1) ≤ bandCoeff α m + 1 ∧
      ((m : ℝ) + 1) ^ (-α) ≤ κ * (bandCoeff α (m + 1) - bandCoeff α m) := by
  rcases hα₁.eq_or_lt with rfl | hα₁
  · refine ⟨2, zero_le_two, fun m ↦ ?_⟩
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hq : (0 : ℝ) < ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) := by positivity
    have h₁ : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) =
        Real.log (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h₂ := Real.log_le_sub_one_of_pos hq
    have h₃ := Real.one_sub_inv_le_log_of_pos hq
    have h₄ : ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have h₅ : 1 - (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1))⁻¹ = 1 / ((m : ℝ) + 2) := by
      field_simp
      ring
    have h₆ : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h₇ : ((m : ℝ) + 1) ^ (-(1 : ℝ)) = 1 / ((m : ℝ) + 1) := by
      rw [Real.rpow_neg_one, one_div]
    have h₈ : 1 / ((m : ℝ) + 1) ≤ 2 * (1 / ((m : ℝ) + 2)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [bandCoeff_one_left, bandCoeff_one_left, Nat.cast_add_one]
    constructor
    · linarith
    · rw [h₇]
      linarith
  · have hp : 0 < 1 - α := sub_pos.2 hα₁
    refine ⟨1 / (1 - α), by positivity, fun m ↦ ?_⟩
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [bandCoeff_of_ne_one hα₁.ne, bandCoeff_of_ne_one hα₁.ne, Nat.cast_add_one]
    constructor
    · have h := Real.rpow_add_le_add_rpow hm zero_le_one hp.le (sub_le_self 1 hα₀)
      rwa [Real.one_rpow] at h
    · have h := rpow_sub_rpow_le_mul_sub hp.le (sub_le_self 1 hα₀) (x := (m : ℝ))
        (y := (m : ℝ) + 1) hm (by positivity)
      rw [sub_sub_cancel_left] at h
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hp]
      linarith

/-! ### The sum for decay exponents `α ≥ 1 / 2` -/

/-- For all `0 ≤ α ≤ 1`, the sum of `f_l (c_{α,m}) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)` over `m`
is at most `C * l ^ 2`. This is the bound which is needed for `1 / 2 ≤ α`, see (5.44) and
(5.49). -/
private theorem exists_forall_sum_range_le_mul_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤ C * l ^ 2 := by
  obtain ⟨κ, hκ, h⟩ := exists_forall_rpow_neg_le_mul_bandCoeff_sub hα₀ hα₁
  refine ⟨2 * κ * (3 + Real.exp (3 / 2)), fun l hl N ↦ ?_⟩
  have hl₀ : 0 ≤ l := by linarith
  have hE := Real.exp_pos (3 / 2 : ℝ)
  have hsum := sum_range_smoothedIndicator_sq_mul_sub_le hl₀ (c := bandCoeff α)
    (bandCoeff_nonneg α 0) (fun m ↦ bandCoeff_le_bandCoeff hα₁ m.le_succ) (fun m ↦ (h m).1) N
  calc ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)
    _ ≤ ∑ m ∈ Finset.range N, 2 * l * κ * (smoothedIndicator l (bandCoeff α m) ^ 2 *
          (bandCoeff α (m + 1) - bandCoeff α m)) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hw : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
      have h₁ := log_one_add_sq_le (mul_nonneg hl₀ hw)
      have h₂ := (h m).2
      calc smoothedIndicator l (bandCoeff α m) ^ 2 *
            Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)
        _ ≤ smoothedIndicator l (bandCoeff α m) ^ 2 *
            (2 * (l * (κ * (bandCoeff α (m + 1) - bandCoeff α m)))) := by
          gcongr
          exact h₁.trans (by gcongr)
        _ = 2 * l * κ * (smoothedIndicator l (bandCoeff α m) ^ 2 *
            (bandCoeff α (m + 1) - bandCoeff α m)) := by ring
    _ = 2 * l * κ * ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
          (bandCoeff α (m + 1) - bandCoeff α m) := by rw [Finset.mul_sum]
    _ ≤ 2 * l * κ * (2 * l + 1 + Real.exp (3 / 2)) := by gcongr
    _ ≤ 2 * l * κ * ((3 + Real.exp (3 / 2)) * l) := by
      gcongr
      nlinarith
    _ = 2 * κ * (3 + Real.exp (3 / 2)) * l ^ 2 := by ring

/-! ### The sum for decay exponents `α < 1 / 2` -/

/-- For `α ≤ 1 / 2`, the squares of the numbers `c_{α,m} = m ^ (1 - α)` are at least `m`. -/
private theorem natCast_le_rpow_sq {α : ℝ} (hα : α ≤ 1 / 2) (m : ℕ) :
    (m : ℝ) ≤ ((m : ℝ) ^ (1 - α)) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero]
    positivity
  · have h₁ : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    have h₂ : √(m : ℝ) ≤ (m : ℝ) ^ (1 - α) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
    calc (m : ℝ)
      _ = √(m : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg m)).symm
      _ ≤ ((m : ℝ) ^ (1 - α)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2

/-- A telescoping bound for the geometric sequence `exp (-m / 4)`. -/
private theorem exp_neg_div_four_le (t : ℝ) :
    Real.exp (-t / 4) ≤ 5 * (Real.exp (-t / 4) - Real.exp (-(t + 1) / 4)) := by
  have h₁ : Real.exp (-(t + 1) / 4) = Real.exp (-t / 4) * Real.exp (-(1 / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ : (1 / 4 : ℝ) + 1 ≤ Real.exp (1 / 4) := Real.add_one_le_exp _
  have h₃ : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₄ : Real.exp (-(1 / 4)) ≤ 4 / 5 := by
    nlinarith [Real.exp_pos (-(1 / 4) : ℝ)]
  rw [h₁]
  nlinarith [Real.exp_pos (-t / 4)]

/-- The summands of (5.47) and (5.48): for `α < 1 / 2`, the numbers
`f_l (m ^ (1 - α)) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)` are dominated by the increments of the
sequence `m ↦ log (1 + l ^ 2) * min m ((2 * l) ^ (1 / (1 - α)) + 1) - 5 * exp (-m / 4)`. -/
private theorem smoothedIndicator_sq_mul_log_le_of_lt_half {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < 1 / 2) {l : ℝ} (hl : 0 ≤ l) (m : ℕ) :
    smoothedIndicator l ((m : ℝ) ^ (1 - α)) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤
      Real.log (1 + l ^ 2) * (min ((m : ℝ) + 1) ((2 * l) ^ (1 / (1 - α)) + 1) -
        min (m : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1)) +
      5 * (Real.exp (-(m : ℝ) / 4) - Real.exp (-((m : ℝ) + 1) / 4)) := by
  have hp : 0 < 1 - α := by linarith
  have hL₀ : 0 ≤ Real.log (1 + l ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg l])
  have hw₀ : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  have hw₁ : ((m : ℝ) + 1) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 hα₀)
  have hlog₀ : 0 ≤ Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (l * ((m : ℝ) + 1) ^ (-α))])
  have hlog : Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤ Real.log (1 + l ^ 2) := by
    refine Real.log_le_log (by positivity) ?_
    have h₁ : l * ((m : ℝ) + 1) ^ (-α) ≤ l := mul_le_of_le_one_right hl hw₁
    have h₂ : (l * ((m : ℝ) + 1) ^ (-α)) ^ 2 ≤ l ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hl hw₀) h₁ 2
    linarith
  have hf₀ := smoothedIndicator_nonneg hl ((m : ℝ) ^ (1 - α))
  have hf₁ := smoothedIndicator_le_one l ((m : ℝ) ^ (1 - α))
  have hmin : 0 ≤ min ((m : ℝ) + 1) ((2 * l) ^ (1 / (1 - α)) + 1) -
      min (m : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) :=
    sub_nonneg.2 (min_le_min_right _ (by linarith))
  have hexp := exp_neg_div_four_le (m : ℝ)
  have hexp₀ : 0 ≤ 5 * (Real.exp (-(m : ℝ) / 4) - Real.exp (-((m : ℝ) + 1) / 4)) :=
    (Real.exp_pos _).le.trans hexp
  rcases le_or_gt ((m : ℝ) ^ (1 - α)) (2 * l) with h | h
  · -- the main part: `f_l ≤ 1`
    have hmM : (m : ℝ) ≤ (2 * l) ^ (1 / (1 - α)) := by
      have h₁ := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 hp.le)
      rw [Real.rpow_rpow_inv (Nat.cast_nonneg m) hp.ne'] at h₁
      rwa [one_div]
    have h₁ : smoothedIndicator l ((m : ℝ) ^ (1 - α)) ^ 2 ≤ 1 := pow_le_one₀ hf₀ hf₁
    have h₂ : smoothedIndicator l ((m : ℝ) ^ (1 - α)) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤ 1 * Real.log (1 + l ^ 2) :=
      mul_le_mul h₁ hlog hlog₀ zero_le_one
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  · -- the Gaussian tail of `f_l`
    have h₁ := smoothedIndicator_sq_le_exp_of_two_mul_le hl h.le
    have h₂ := natCast_le_rpow_sq hα.le m
    have h₃ : Real.exp (-((m : ℝ) ^ (1 - α)) ^ 2 / 2) ≤
        Real.exp (-(m : ℝ) / 4) * Real.exp (-l ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have h₄ : Real.log (1 + l ^ 2) ≤ Real.exp (l ^ 2) := by
      have h₅ := Real.log_le_sub_one_of_pos (show 0 < 1 + l ^ 2 by positivity)
      have h₆ := Real.add_one_le_exp (l ^ 2)
      linarith
    have h₅ : Real.exp (-l ^ 2) * Real.exp (l ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h₆ : smoothedIndicator l ((m : ℝ) ^ (1 - α)) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤ Real.exp (-(m : ℝ) / 4) :=
      calc smoothedIndicator l ((m : ℝ) ^ (1 - α)) ^ 2 *
            Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)
        _ ≤ Real.exp (-(m : ℝ) / 4) * Real.exp (-l ^ 2) * Real.exp (l ^ 2) :=
          mul_le_mul (h₁.trans h₃) (hlog.trans h₄) hlog₀ (by positivity)
        _ = Real.exp (-(m : ℝ) / 4) := by rw [mul_assoc, h₅, mul_one]
    nlinarith

/-- For `0 ≤ α < 1 / 2`, the sum of `f_l (c_{α,m}) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)` over `m`
is at most `C * l ^ (1 / (1 - α)) * log l`, see (5.47) and (5.48). -/
private theorem exists_forall_sum_range_le_mul_rpow_mul_log {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < 1 / 2) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤
          C * (l ^ (1 / (1 - α)) * Real.log l) := by
  refine ⟨3 * ((2 : ℝ) ^ (1 / (1 - α)) + 1) + 10, fun l hl N ↦ ?_⟩
  have hl₀ : 0 ≤ l := by linarith
  have hp : 0 < 1 - α := by linarith
  have hL₀ : 0 ≤ Real.log (1 + l ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg l])
  have hM₀ : 0 ≤ (2 * l) ^ (1 / (1 - α)) := by positivity
  -- the logarithm
  have hL : Real.log (1 + l ^ 2) ≤ 3 * Real.log l := by
    have h₁ : 1 + l ^ 2 ≤ l ^ 3 := by nlinarith [mul_nonneg hl₀ hl₀]
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow] at h₂
    exact_mod_cast h₂
  have hlog : 1 / 2 ≤ Real.log l := by
    have h₁ := Real.log_two_gt_d9
    have h₂ := Real.log_le_log zero_lt_two hl
    norm_num at h₁
    linarith
  -- the number of indices in the main part
  have hM : (2 * l) ^ (1 / (1 - α)) = 2 ^ (1 / (1 - α)) * l ^ (1 / (1 - α)) :=
    Real.mul_rpow zero_le_two hl₀
  have hG : 1 ≤ l ^ (1 / (1 - α)) := Real.one_le_rpow (by linarith) (by positivity)
  have hA : 0 ≤ (2 : ℝ) ^ (1 / (1 - α)) := by positivity
  calc ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)
    _ ≤ ∑ m ∈ Finset.range N,
          ((Real.log (1 + l ^ 2) * min (((m + 1 : ℕ) : ℝ)) ((2 * l) ^ (1 / (1 - α)) + 1) -
              5 * Real.exp (-((m + 1 : ℕ) : ℝ) / 4)) -
            (Real.log (1 + l ^ 2) * min (m : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) -
              5 * Real.exp (-(m : ℝ) / 4))) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have h := smoothedIndicator_sq_mul_log_le_of_lt_half hα₀ hα hl₀ m
      rw [bandCoeff_of_ne_one (by linarith), Nat.cast_add_one]
      linarith
    _ = (Real.log (1 + l ^ 2) * min (N : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) -
            5 * Real.exp (-(N : ℝ) / 4)) -
          (Real.log (1 + l ^ 2) * min ((0 : ℕ) : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) -
            5 * Real.exp (-((0 : ℕ) : ℝ) / 4)) :=
      Finset.sum_range_sub (fun m : ℕ ↦ Real.log (1 + l ^ 2) *
        min (m : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) - 5 * Real.exp (-(m : ℝ) / 4)) N
    _ ≤ Real.log (1 + l ^ 2) * ((2 * l) ^ (1 / (1 - α)) + 1) + 5 := by
      have h₁ : Real.log (1 + l ^ 2) * min (N : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) ≤
          Real.log (1 + l ^ 2) * ((2 * l) ^ (1 / (1 - α)) + 1) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hL₀
      have h₂ : min ((0 : ℕ) : ℝ) ((2 * l) ^ (1 / (1 - α)) + 1) = 0 := by
        rw [Nat.cast_zero, min_eq_left (by linarith)]
      have h₃ := Real.exp_pos (-(N : ℝ) / 4)
      rw [h₂, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
      linarith
    _ ≤ 3 * Real.log l * (((2 : ℝ) ^ (1 / (1 - α)) + 1) * l ^ (1 / (1 - α))) +
          10 * (l ^ (1 / (1 - α)) * Real.log l) := by
      have h₁ : (2 * l) ^ (1 / (1 - α)) + 1 ≤
          ((2 : ℝ) ^ (1 / (1 - α)) + 1) * l ^ (1 / (1 - α)) := by
        rw [hM]
        linarith
      have h₂ : (5 : ℝ) ≤ 10 * (l ^ (1 / (1 - α)) * Real.log l) := by
        nlinarith [mul_le_mul hG hlog (by norm_num) (by linarith)]
      have h₃ : Real.log (1 + l ^ 2) * ((2 * l) ^ (1 / (1 - α)) + 1) ≤
          3 * Real.log l * (((2 : ℝ) ^ (1 / (1 - α)) + 1) * l ^ (1 / (1 - α))) :=
        mul_le_mul hL h₁ (by positivity) (by linarith)
      linarith
    _ = (3 * ((2 : ℝ) ^ (1 / (1 - α)) + 1) + 10) * (l ^ (1 / (1 - α)) * Real.log l) := by ring

/-! ### The upper bound for the diagonal part -/

/-- Estimates (5.44) to (5.49): the partial sums of the series over
`f_l (c_{α,m}) ^ 2 * log (1 + l ^ 2 * ξ_{m+1} ^ 2)` in (5.42), where `ξ_k = k ^ (-α)`, are
bounded by a constant times `l ^ (1 / (1 - α)) * log l` for `α < 1 / 2` and by a constant times
`l ^ 2` for `1 / 2 ≤ α`. -/
theorem exists_forall_sum_range_smoothedIndicator_bandCoeff_sq_mul_log_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
        Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) ≤ C * areaLawGrowth α l := by
  rcases lt_or_ge α (1 / 2) with hα | hα
  · obtain ⟨C, hC⟩ := exists_forall_sum_range_le_mul_rpow_mul_log hα₀ hα
    refine ⟨C, fun l hl N ↦ ?_⟩
    rw [areaLawGrowth, ite_eq_left hα]
    exact hC l hl N
  · obtain ⟨C, hC⟩ := exists_forall_sum_range_le_mul_sq hα₀ hα₁
    refine ⟨C, fun l hl N ↦ ?_⟩
    rw [areaLawGrowth, ite_eq_right (not_lt.2 hα)]
    exact hC l (by linarith) N

/-- **The diagonal part of the upper bound in Lemma 5.2.1**: the contribution of the diagonal
pairs `(n, n)` and `(n, n - 1)`, see (5.39)-(5.49). For `0 ≤ α ≤ 1` there is a constant `C`, which
only depends on `α`, such that for all `l ≥ 2` the sum of the integrals `𝒳_{n,m}(l)` over these
pairs is at most `C * l ^ (1 / (1 - α)) * log l` if `α < 1 / 2`, and at most `C * l ^ 2` if
`1 / 2 ≤ α`. -/
theorem exists_forall_tsum_diagPairs_bandGapIntegral_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ∑' p : ℕ × ℕ, diagPairs.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p ≤
        ENNReal.ofReal (C * areaLawGrowth α l) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_bandGapIntegral_le_of_mem_diagPairs hα₀ hα₁
  obtain ⟨C₂, h₂⟩ := exists_forall_sum_range_smoothedIndicator_bandCoeff_sq_mul_log_le hα₀ hα₁
  refine ⟨2 * C₁ * C₂, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := by linarith
  have hT : ∀ m : ℕ, 0 ≤ smoothedIndicator l (bandCoeff α m) ^ 2 *
      Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2) := fun m ↦
    mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by nlinarith [sq_nonneg (l * ((m : ℝ) + 1) ^ (-α))]))
  calc ∑' p : ℕ × ℕ, diagPairs.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p
    _ = ∑' m : ℕ, (bandGapIntegral α l m m + bandGapIntegral α l (m + 1 : ℕ) m) :=
      tsum_indicator_diagPairs _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (2 * C₁ * (smoothedIndicator l (bandCoeff α m) ^ 2 *
          Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2))) := by
      refine tsum_le_tsum fun m ↦ ?_
      have ha := h₁ l m m hl₀ (mem_diagPairs.2 (Or.inl rfl))
      have hb := h₁ l (m + 1) m hl₀ (mem_diagPairs.2 (Or.inr rfl))
      have hm := hT m
      calc bandGapIntegral α l m m + bandGapIntegral α l (m + 1 : ℕ) m
        _ ≤ ENNReal.ofReal (C₁ * (smoothedIndicator l (bandCoeff α m) ^ 2 *
              Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2))) +
            ENNReal.ofReal (C₁ * (smoothedIndicator l (bandCoeff α m) ^ 2 *
              Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2))) := add_le_add ha hb
        _ = ENNReal.ofReal (2 * C₁ * (smoothedIndicator l (bandCoeff α m) ^ 2 *
              Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    _ ≤ ENNReal.ofReal (2 * C₁ * C₂ * areaLawGrowth α l) := by
      refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (by positivity) (hT m)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum]
      calc 2 * C₁ * ∑ m ∈ Finset.range N, smoothedIndicator l (bandCoeff α m) ^ 2 *
            Real.log (1 + (l * ((m : ℝ) + 1) ^ (-α)) ^ 2)
        _ ≤ 2 * C₁ * (C₂ * areaLawGrowth α l) := by
          gcongr
          exact h₂ l hl N
        _ = 2 * C₁ * C₂ * areaLawGrowth α l := by ring

end EnhancedAreaLaws
