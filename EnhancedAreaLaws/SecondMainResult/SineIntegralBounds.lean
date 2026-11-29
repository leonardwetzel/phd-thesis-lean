/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.SecondMainResult.BandGapIntegral

/-!
# The integrals of the squared sine kernel over a band and a gap (thesis, Lemma 5.2.2)

For natural numbers `n` and `m`, Lemma 5.2.2 of the thesis contains two upper bounds for the
integral `g_{l,n,m} = ∫_{I_n} ∫_{J_m} sin (l (x - y)) ^ 2 / (π ^ 2 (x - y) ^ 2) dy dx` of equation
(5.66) over a band `I_n` and a gap `J_m` of the set `Γ_α`: a bound which is uniform in `l`, `n`
and `m`, provided that the gap `J_m` is not adjacent to the band `I_n`, and a logarithmic bound in
terms of the lengths `ξ_{n+1}` and `ξ_{m+1}` of `I_n` and `J_m`, where `ξ_k = k ^ (-α)`, and of
their distance `d_{n,m}`.

## Main definitions

* `EnhancedAreaLaws.bandGapDist α n m`: the distance `d_{n,m}` of equation (5.67) between the
  band `I_n` and the gap `J_m`.

## Main statements

* `EnhancedAreaLaws.bandGapDist_le_abs_sub`: points of `I_n` and `J_m` have distance at least
  `d_{n,m}`.
* `EnhancedAreaLaws.two_mul_max_rpow_le_abs_sub_of_mem_decayingBand`: estimate (5.70), points of
  `I_n` and `J_m` have distance at least `2 * max ξ_{n+2} ξ_{m+2}` if `m ≠ n` and `m ≠ n - 1`.
* `EnhancedAreaLaws.bandGapSineIntegral_le_of_ne`,
  `EnhancedAreaLaws.exists_forall_bandGapSineIntegral_le`: Lemma 5.2.2 (i), the bound
  `g_{l,n,m} ≤ 4 ^ α / (4 * π ^ 2)` for `m ≠ n` and `m ≠ n - 1`.
* `EnhancedAreaLaws.lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq`,
  `EnhancedAreaLaws.lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq_le`: equation (5.73), the
  integral of `l ^ 2 / (1 + l * (y - x)) ^ 2` over `x ∈ [a, b]` and `y ∈ [c, d]`, where
  `a ≤ b ≤ c ≤ d`.
* `EnhancedAreaLaws.lintegral_Icc_lintegral_Icc_sineKernel_sq_le`: the resulting logarithmic
  bound for the integral of the squared sine kernel over `[a, b] ×ˢ [c, d]`.
* `EnhancedAreaLaws.bandGapSineIntegral_le_log`,
  `EnhancedAreaLaws.exists_forall_bandGapSineIntegral_le_log`: Lemma 5.2.2 (ii), the bound
  `g_{l,n,m} ≤ 9 / π ^ 2 * log (1 + l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2)`.

## Implementation notes

* The thesis states Lemma 5.2.2 for `l ≥ 1` and decay exponents `0 < α ≤ 1`. Part (i) holds for
  all real `l` and all `α ≥ 0`, and part (ii) holds for all `l ≥ 0` and all real `α`, with a
  constant which does not depend on `α`. Likewise, the properties of `d_{n,m}` do not depend on
  the sign of `α`.
* In the proof of part (i), the lower bound `max {ξ_{n+1} + ξ_{n+2}, ξ_{m+1} + ξ_{m+2}}` of
  (5.69) for the distance of `I_n` and `J_m` is not correct for `n = m + 2` and `α > 0`, where
  this distance is `2 ξ_{m+2}`. Estimate (5.70) is correct; it is proved here as a lower bound for
  `d_{n,m}`, see `EnhancedAreaLaws.two_mul_max_rpow_le_bandGapDist`. The two cases of the proof
  are `n < m`, see (5.71), and `m < n - 1`, see (5.72), where the condition is misprinted as
  `n < m - 1`. They are treated simultaneously, since `ξ_{n+1}` and `ξ_{m+1}` are both at most
  `2 ^ α * max ξ_{n+2} ξ_{m+2}`.
* For `m < n` the gap `J_m` lies to the left of the band `I_n`. In this case (5.73) is applied
  after an interchange of the order of integration, see
  `EnhancedAreaLaws.lintegral_Icc_lintegral_Icc_sineKernel_sq_le'`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace EnhancedAreaLaws

/-! ### The distance between a band and a gap -/

/-- The number `d_{n,m}` of equation (5.67): the distance between the band `I_n` and the gap
`J_m`, for natural numbers `n` and `m`. -/
noncomputable def bandGapDist (α : ℝ) (n m : ℕ) : ℝ :=
  if n ≤ m then 2 * bandSum α m - 2 * bandSum α n + ((m : ℝ) + 1) ^ (-α) - ((n : ℝ) + 1) ^ (-α)
  else 2 * bandSum α n - 2 * bandSum α m - 2 * ((m : ℝ) + 1) ^ (-α)

/-- For `n ≤ m` the gap `J_m` lies to the right of the band `I_n`, and `d_{n,m}` is the difference
of the left endpoint of `J_m` and the right endpoint of `I_n`. -/
theorem bandGapDist_of_le (α : ℝ) {n m : ℕ} (h : n ≤ m) :
    bandGapDist α n m =
      2 * bandSum α m - 2 * bandSum α n + ((m : ℝ) + 1) ^ (-α) - ((n : ℝ) + 1) ^ (-α) :=
  ite_eq_left h

/-- For `m < n` the gap `J_m` lies to the left of the band `I_n`, and `d_{n,m}` is the difference
of the left endpoint of `I_n` and the right endpoint of `J_m`. -/
theorem bandGapDist_of_lt (α : ℝ) {n m : ℕ} (h : m < n) :
    bandGapDist α n m = 2 * bandSum α n - 2 * bandSum α m - 2 * ((m : ℝ) + 1) ^ (-α) :=
  ite_eq_right (not_le.2 h)

/-- The recursion `a_{n+1} = a_n + ξ_{n+1}` for the partial sums `a_n(α)`. -/
private theorem bandSum_succ' (α : ℝ) (n : ℕ) :
    bandSum α (n + 1) = bandSum α n + ((n : ℝ) + 1) ^ (-α) := by
  rw [bandSum_succ, Nat.cast_add_one]

/-- The recursion `a_{n+2} = a_n + ξ_{n+1} + ξ_{n+2}` for the partial sums `a_n(α)`. -/
private theorem bandSum_add_two (α : ℝ) (n : ℕ) :
    bandSum α (n + 2) = bandSum α n + ((n : ℝ) + 1) ^ (-α) + ((n : ℝ) + 2) ^ (-α) := by
  rw [bandSum_succ, bandSum_succ']
  congr 2
  push_cast
  ring

/-- The partial sums `a_n(α)` are monotone in `n`. -/
private theorem bandSum_le_bandSum (α : ℝ) {n m : ℕ} (h : n ≤ m) : bandSum α n ≤ bandSum α m := by
  refine monotone_nat_of_le_succ (fun k ↦ ?_) h
  rw [bandSum_succ]
  exact le_add_of_nonneg_right (by positivity)

/-- The right endpoints `2 a_n + ξ_{n+1}` of the bands `I_n` are monotone in `n`. -/
private theorem two_mul_bandSum_add_rpow_le (α : ℝ) {n m : ℕ} (h : n ≤ m) :
    2 * bandSum α n + ((n : ℝ) + 1) ^ (-α) ≤ 2 * bandSum α m + ((m : ℝ) + 1) ^ (-α) := by
  refine monotone_nat_of_le_succ (f := fun k : ℕ ↦ 2 * bandSum α k + ((k : ℝ) + 1) ^ (-α))
    (fun k ↦ ?_) h
  have h₁ : 0 ≤ ((k : ℝ) + 1) ^ (-α) := by positivity
  have h₂ : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (-α) := by positivity
  rw [bandSum_succ']
  linarith

/-- The gap `J_n` is adjacent to the band `I_n`. -/
@[simp]
theorem bandGapDist_self (α : ℝ) (n : ℕ) : bandGapDist α n n = 0 := by
  rw [bandGapDist_of_le α le_rfl]
  ring

/-- The gap `J_m` is adjacent to the band `I_{m+1}`. -/
@[simp]
theorem bandGapDist_succ_self (α : ℝ) (m : ℕ) : bandGapDist α (m + 1) m = 0 := by
  rw [bandGapDist_of_lt α m.lt_succ_self, bandSum_succ']
  ring

/-- The numbers `d_{n,m}` of equation (5.67) are nonnegative. -/
theorem bandGapDist_nonneg (α : ℝ) (n m : ℕ) : 0 ≤ bandGapDist α n m := by
  rcases le_or_gt n m with h | h
  · rw [bandGapDist_of_le α h]
    linarith [two_mul_bandSum_add_rpow_le α h]
  · rw [bandGapDist_of_lt α h]
    have h₁ := bandSum_le_bandSum α (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, bandSum_succ'] at h₁
    linarith

/-- Points of the band `I_n` and of the gap `J_m` have distance at least `d_{n,m}`. -/
theorem bandGapDist_le_abs_sub {α : ℝ} {n m : ℕ} {x y : ℝ}
    (hx : x ∈ decayingBand α n) (hy : y ∈ decayingGap α m) : bandGapDist α n m ≤ |x - y| := by
  rw [decayingBand_natCast] at hx
  rw [decayingGap_natCast, bandSum_succ'] at hy
  rcases le_or_gt n m with h | h
  · rw [bandGapDist_of_le α h, abs_sub_comm]
    exact le_trans (by linarith [hx.2, hy.1]) (le_abs_self _)
  · rw [bandGapDist_of_lt α h]
    exact le_trans (by linarith [hx.1, hy.2]) (le_abs_self _)

/-- If the gap `J_m` is not adjacent to the band `I_n`, i.e. `m ≠ n` and `m ≠ n - 1`, then the
distance `d_{n,m}` of `I_n` and `J_m` is at least `2 * max ξ_{n+2} ξ_{m+2}`, where
`ξ_k = k ^ (-α)`. This is estimate (5.70) in terms of `d_{n,m}`. -/
theorem two_mul_max_rpow_le_bandGapDist {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (h₁ : m ≠ n)
    (h₂ : m + 1 ≠ n) :
    2 * max (((n : ℝ) + 2) ^ (-α)) (((m : ℝ) + 2) ^ (-α)) ≤ bandGapDist α n m := by
  rcases lt_or_gt_of_ne h₁ with h | h
  · -- the band `I_{m+1}` and the gap `J_{m+1}` lie between the gap `J_m` and the band `I_n`
    have h₃ := bandSum_le_bandSum α (show m + 2 ≤ n by omega)
    rw [bandSum_add_two] at h₃
    have h₄ : ((n : ℝ) + 2) ^ (-α) ≤ ((m : ℝ) + 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.2 hα)
    rw [max_eq_right h₄, bandGapDist_of_lt α h]
    linarith
  · -- the gap `J_n` and the band `I_{n+1}` lie between the band `I_n` and the gap `J_m`
    have h₃ := two_mul_bandSum_add_rpow_le α (Nat.succ_le_of_lt h)
    have h₄ : ((m : ℝ) + 2) ^ (-α) ≤ ((n : ℝ) + 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.2 hα)
    have h₅ : ((n : ℝ) + 2) ^ (-α) ≤ ((n : ℝ) + 1) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hα)
    have h₆ : (((n + 1 : ℕ) : ℝ) + 1) ^ (-α) = ((n : ℝ) + 2) ^ (-α) := by
      congr 1
      push_cast
      ring
    rw [Nat.succ_eq_add_one, bandSum_succ', h₆] at h₃
    rw [max_eq_left h₄, bandGapDist_of_le α h.le]
    linarith

/-- **Estimate (5.70)**: if the gap `J_m` is not adjacent to the band `I_n`, i.e. `m ≠ n` and
`m ≠ n - 1`, then points of `I_n` and `J_m` have distance at least `2 * max ξ_{n+2} ξ_{m+2}`,
where `ξ_k = k ^ (-α)`. -/
theorem two_mul_max_rpow_le_abs_sub_of_mem_decayingBand {α : ℝ} (hα : 0 ≤ α) {n m : ℕ}
    (h₁ : m ≠ n) (h₂ : m + 1 ≠ n) {x y : ℝ} (hx : x ∈ decayingBand α n)
    (hy : y ∈ decayingGap α m) :
    2 * max (((n : ℝ) + 2) ^ (-α)) (((m : ℝ) + 2) ^ (-α)) ≤ |x - y| :=
  (two_mul_max_rpow_le_bandGapDist hα h₁ h₂).trans (bandGapDist_le_abs_sub hx hy)

/-! ### Lemma 5.2.2 (i) -/

/-- The length of the band `I_n` is `ξ_{n+1} = (n + 1) ^ (-α)`. -/
private theorem volume_decayingBand_natCast (α : ℝ) (n : ℕ) :
    volume (decayingBand α n) = ENNReal.ofReal (((n : ℝ) + 1) ^ (-α)) := by
  rw [decayingBand_natCast, Real.volume_Icc, add_sub_cancel_left]

/-- The length of the gap `J_m` is `ξ_{m+1} = (m + 1) ^ (-α)`. -/
private theorem volume_decayingGap_natCast (α : ℝ) (m : ℕ) :
    volume (decayingGap α m) = ENNReal.ofReal (((m : ℝ) + 1) ^ (-α)) := by
  rw [decayingGap_natCast, Real.volume_Icc, bandSum_succ']
  congr 1
  ring

/-- The quotients `ξ_{k+1} / ξ_{k+2}` are bounded by `2 ^ α`. -/
private theorem rpow_neg_le_two_rpow_mul {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    (t + 1) ^ (-α) ≤ 2 ^ α * (t + 2) ^ (-α) := by
  have h : ((t + 2) / 2) ^ (-α) = 2 ^ α * (t + 2) ^ (-α) := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  rw [← h]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hα)

/-- The integral of the squared sine kernel `k_l (x - y) ^ 2` over a product set `A ×ˢ B` whose
points satisfy `δ ≤ |x - y|`, estimated by means of `|k_l q| ≤ 1 / (π |q|)`. -/
private theorem setLIntegral_setLIntegral_sineKernel_sq_le {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ A, ∀ y ∈ B, δ ≤ |x - y|) (l : ℝ) :
    ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (sineKernel l (x - y) ^ 2) ≤
      ENNReal.ofReal ((1 / (π * δ)) ^ 2) * volume B * volume A :=
  calc ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (sineKernel l (x - y) ^ 2)
    _ ≤ ∫⁻ _ in A, ∫⁻ _ in B, ENNReal.ofReal ((1 / (π * δ)) ^ 2) := by
      refine setLIntegral_mono' hA fun x hx ↦ setLIntegral_mono' hB fun y hy ↦
        ENNReal.ofReal_le_ofReal ?_
      have hxy := h x hx y hy
      have hq : x - y ≠ 0 := abs_pos.1 (hδ.trans_le hxy)
      rw [← sq_abs (sineKernel l (x - y))]
      gcongr
      exact (abs_sineKernel_le_one_div l hq).trans (by gcongr)
    _ = ENNReal.ofReal ((1 / (π * δ)) ^ 2) * volume B * volume A := by
      rw [setLIntegral_const, setLIntegral_const]

/-- **Lemma 5.2.2 (i)** with an explicit constant: if the gap `J_m` is not adjacent to the band
`I_n`, i.e. `m ≠ n` and `m ≠ n - 1`, then `g_{l,n,m} ≤ 4 ^ α / (4 * π ^ 2)` for all `l`. -/
theorem bandGapSineIntegral_le_of_ne {α : ℝ} (hα : 0 ≤ α) (l : ℝ) {n m : ℕ} (h₁ : m ≠ n)
    (h₂ : m + 1 ≠ n) :
    bandGapSineIntegral α l n m ≤ ENNReal.ofReal (4 ^ α / (4 * π ^ 2)) := by
  -- let `M = max ξ_{n+2} ξ_{m+2}`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (((n : ℝ) + 2) ^ (-α)) (((m : ℝ) + 2) ^ (-α)) := ⟨_, rfl⟩
  have hM₀ : 0 < M := by
    rw [hM]
    exact lt_max_of_lt_left (by positivity)
  -- by (5.70), points of `I_n` and `J_m` have distance at least `2 * M`
  have hdist : ∀ x ∈ decayingBand α n, ∀ y ∈ decayingGap α m, 2 * M ≤ |x - y| := by
    rw [hM]
    exact fun x hx y hy ↦ two_mul_max_rpow_le_abs_sub_of_mem_decayingBand hα h₁ h₂ hx hy
  -- the lengths `ξ_{n+1}` of `I_n` and `ξ_{m+1}` of `J_m` are at most `2 ^ α * M`
  have hn : ((n : ℝ) + 1) ^ (-α) ≤ 2 ^ α * M := by
    rw [hM]
    exact (rpow_neg_le_two_rpow_mul hα n.cast_nonneg).trans (by gcongr; exact le_max_left _ _)
  have hm : ((m : ℝ) + 1) ^ (-α) ≤ 2 ^ α * M := by
    rw [hM]
    exact (rpow_neg_le_two_rpow_mul hα m.cast_nonneg).trans (by gcongr; exact le_max_right _ _)
  have h4 : (4 : ℝ) ^ α = 2 ^ α * 2 ^ α := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]
    norm_num
  calc bandGapSineIntegral α l n m
    _ ≤ ENNReal.ofReal ((1 / (π * (2 * M))) ^ 2) * volume (decayingGap α m) *
          volume (decayingBand α n) :=
      setLIntegral_setLIntegral_sineKernel_sq_le (measurableSet_decayingBand α n)
        (measurableSet_decayingGap α m) (by positivity) hdist l
    _ = ENNReal.ofReal
          ((1 / (π * (2 * M))) ^ 2 * ((m : ℝ) + 1) ^ (-α) * ((n : ℝ) + 1) ^ (-α)) := by
      rw [volume_decayingBand_natCast, volume_decayingGap_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4 ^ α / (4 * π ^ 2)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 / (π * (2 * M))) ^ 2 * ((m : ℝ) + 1) ^ (-α) * ((n : ℝ) + 1) ^ (-α)
        _ ≤ (1 / (π * (2 * M))) ^ 2 * (2 ^ α * M) * (2 ^ α * M) := by gcongr
        _ = 4 ^ α / (4 * π ^ 2) := by
          rw [h4]
          field_simp
          ring

/-- **Lemma 5.2.2 (i)**: for `0 ≤ α` there is a constant `C`, which only depends on `α`, such that
`g_{l,n,m} ≤ C` for all `l` and all natural numbers `n` and `m` with `m ≠ n` and `m ≠ n - 1`. -/
theorem exists_forall_bandGapSineIntegral_le {α : ℝ} (hα₀ : 0 ≤ α) :
    ∃ C : ℝ, ∀ (l : ℝ) (n m : ℕ), m ≠ n → m + 1 ≠ n →
      bandGapSineIntegral α l n m ≤ ENNReal.ofReal C :=
  ⟨4 ^ α / (4 * π ^ 2), fun l _ _ h₁ h₂ ↦ bandGapSineIntegral_le_of_ne hα₀ l h₁ h₂⟩

/-! ### The integral of equation (5.73) -/

/-- The denominators in equation (5.73) are positive. -/
private theorem one_add_mul_sub_pos {l x y : ℝ} (hl : 0 ≤ l) (hxy : x ≤ y) :
    0 < 1 + l * (y - x) :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hl (sub_nonneg.2 hxy))

/-- The inner integral in equation (5.73). -/
private theorem integral_sq_div_one_add_mul_sub_sq {l x c d : ℝ} (hl : 0 ≤ l) (hxc : x ≤ c)
    (hcd : c ≤ d) :
    ∫ y in c..d, l ^ 2 / (1 + l * (y - x)) ^ 2 =
      l / (1 + l * (c - x)) - l / (1 + l * (d - x)) := by
  have hpos : ∀ y ∈ uIcc c d, 0 < 1 + l * (y - x) := fun y hy ↦ by
    rw [uIcc_of_le hcd] at hy
    exact one_add_mul_sub_pos hl (hxc.trans hy.1)
  -- the function `y ↦ -l / (1 + l * (y - x))` is a primitive of the integrand
  have hderiv : ∀ y ∈ uIcc c d,
      HasDerivAt (fun y ↦ -(l / (1 + l * (y - x)))) (l ^ 2 / (1 + l * (y - x)) ^ 2) y := by
    intro y hy
    have h₁ : HasDerivAt (fun y ↦ 1 + l * (y - x)) l y := by
      simpa using (((hasDerivAt_id y).sub_const x).const_mul l).const_add 1
    convert ((hasDerivAt_const y l).div h₁ (hpos y hy).ne').neg using 1
    ring
  have hint : IntervalIntegrable (fun y ↦ l ^ 2 / (1 + l * (y - x)) ^ 2) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (by fun_prop) fun y hy ↦ (pow_pos (hpos y hy) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The outer integral in equation (5.73). -/
private theorem integral_div_one_add_mul_sub {l a b c : ℝ} (hl : 0 ≤ l) (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∫ x in a..b, l / (1 + l * (c - x)) =
      Real.log (1 + l * (c - a)) - Real.log (1 + l * (c - b)) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < 1 + l * (c - x) := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact one_add_mul_sub_pos hl (hx.2.trans hbc)
  -- the function `x ↦ -log (1 + l * (c - x))` is a primitive of the integrand
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x ↦ -Real.log (1 + l * (c - x))) (l / (1 + l * (c - x))) x := by
    intro x hx
    have h₁ : HasDerivAt (fun x ↦ 1 + l * (c - x)) (-l) x := by
      simpa using (((hasDerivAt_id x).const_sub c).const_mul l).const_add 1
    convert (h₁.log (hpos x hx).ne').neg using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ l / (1 + l * (c - x))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (by fun_prop) fun x hx ↦ (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The identity in **equation (5.73)**: for `a ≤ b ≤ c ≤ d` and `0 ≤ l`, the integral of
`l ^ 2 / (1 + l * (y - x)) ^ 2` over `x ∈ [a, b]` and `y ∈ [c, d]` is
`log (1 + l ^ 2 * (b - a) * (d - c) / ((1 + l * (c - b)) * (1 + l * (d - a))))`. -/
theorem lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq {a b c d l : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hl : 0 ≤ l) :
    ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) =
      ENNReal.ofReal (Real.log (1 + l ^ 2 * (b - a) * (d - c) /
        ((1 + l * (c - b)) * (1 + l * (d - a))))) := by
  -- the inner integral
  have hinner : ∀ x ∈ Icc a b,
      ∫⁻ y in Icc c d, ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) =
        ENNReal.ofReal (l / (1 + l * (c - x)) - l / (1 + l * (d - x))) := by
    intro x hx
    have hint : IntegrableOn (fun y ↦ l ^ 2 / (1 + l * (y - x)) ^ 2) (Icc c d) := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact continuousOn_const.div (by fun_prop) fun y hy ↦
        (pow_pos (one_add_mul_sub_pos hl (hx.2.trans (hbc.trans hy.1))) 2).ne'
    rw [← integral_sq_div_one_add_mul_sub_sq hl (hx.2.trans hbc) hcd,
      intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Icc hinner]
  -- the outer integral
  have hint₁ : ∀ {c : ℝ}, b ≤ c → IntegrableOn (fun x ↦ l / (1 + l * (c - x))) (Icc a b) := by
    intro c hbc
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_const.div (by fun_prop) fun x hx ↦
      (one_add_mul_sub_pos hl (hx.2.trans hbc)).ne'
  have hint₂ : IntegrableOn (fun x ↦ l / (1 + l * (c - x)) - l / (1 + l * (d - x))) (Icc a b) :=
    (hint₁ hbc).sub (hint₁ (hbc.trans hcd))
  have hnonneg : ∀ x ∈ Icc a b, 0 ≤ l / (1 + l * (c - x)) - l / (1 + l * (d - x)) := by
    intro x hx
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left hl (one_add_mul_sub_pos hl (hx.2.trans hbc)) (by gcongr)
  rw [← ofReal_integral_eq_lintegral_ofReal hint₂
      ((ae_restrict_mem measurableSet_Icc).mono hnonneg),
    integral_sub (hint₁ hbc) (hint₁ (hbc.trans hcd)), integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab, integral_div_one_add_mul_sub hl hab hbc,
    integral_div_one_add_mul_sub hl hab (hbc.trans hcd)]
  -- the sum of the four logarithms
  congr 1
  have h₁ := one_add_mul_sub_pos hl (hab.trans hbc)
  have h₂ := one_add_mul_sub_pos hl hbc
  have h₃ := one_add_mul_sub_pos hl (hab.trans (hbc.trans hcd))
  have h₄ := one_add_mul_sub_pos hl (hbc.trans hcd)
  have h : 1 + l ^ 2 * (b - a) * (d - c) / ((1 + l * (c - b)) * (1 + l * (d - a))) =
      (1 + l * (c - a)) * (1 + l * (d - b)) / ((1 + l * (c - b)) * (1 + l * (d - a))) := by
    field_simp
    ring
  rw [h, Real.log_div (mul_pos h₁ h₄).ne' (mul_pos h₂ h₃).ne', Real.log_mul h₁.ne' h₄.ne',
    Real.log_mul h₂.ne' h₃.ne']
  ring

/-- The inequality in **equation (5.73)**: for `a ≤ b ≤ c ≤ d` and `0 ≤ l`, the integral of
`l ^ 2 / (1 + l * (y - x)) ^ 2` over `x ∈ [a, b]` and `y ∈ [c, d]` is at most
`log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)`. -/
theorem lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq_le {a b c d l : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hl : 0 ≤ l) :
    ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) ≤
      ENNReal.ofReal (Real.log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)) := by
  rw [lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq hab hbc hcd hl]
  have h₁ : 0 < 1 + l * (c - b) := one_add_mul_sub_pos hl hbc
  have h₂ : 1 + l * (c - b) ≤ 1 + l * (d - a) := by
    have := mul_le_mul_of_nonneg_left (show c - b ≤ d - a by linarith) hl
    linarith
  have h₃ : 0 ≤ l ^ 2 * (b - a) * (d - c) :=
    mul_nonneg (mul_nonneg (sq_nonneg l) (sub_nonneg.2 hab)) (sub_nonneg.2 hcd)
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log ?_ ?_)
  · have := div_nonneg h₃ (mul_pos h₁ (h₁.trans_le h₂)).le
    linarith
  · have h₄ : (1 + l * (c - b)) ^ 2 ≤ (1 + l * (c - b)) * (1 + l * (d - a)) := by
      rw [sq]
      gcongr
    gcongr

/-! ### The squared sine kernel between two intervals -/

/-- Inequality (A.36) of Lemma A.2.1 for the squared sine kernel:
`k_l q ^ 2 ≤ 9 * l ^ 2 / (π ^ 2 * (1 + l |q|) ^ 2)` for `0 ≤ l`. -/
private theorem sineKernel_sq_le_mul_div_one_add_mul_abs_sq {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    sineKernel l q ^ 2 ≤ 9 / π ^ 2 * (l ^ 2 / (1 + l * |q|) ^ 2) := by
  have h := Real.abs_iteratedDeriv_sinc_le_three_div_one_add_abs 0 (l * q)
  rw [iteratedDeriv_zero, abs_mul, abs_of_nonneg hl] at h
  calc sineKernel l q ^ 2
    _ = (l / π) ^ 2 * |Real.sinc (l * q)| ^ 2 := by rw [sineKernel, mul_pow, sq_abs]
    _ ≤ (l / π) ^ 2 * (3 / (1 + l * |q|)) ^ 2 := by gcongr
    _ = 9 / π ^ 2 * (l ^ 2 / (1 + l * |q|) ^ 2) := by
      rw [div_pow, div_pow]
      ring

/-- The integral of the squared sine kernel `k_l (x - y) ^ 2` over `x ∈ [a, b]` and
`y ∈ [c, d]`, where `a ≤ b ≤ c ≤ d` and `0 ≤ l`, is at most
`9 / π ^ 2 * log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)`. This follows from
inequality (A.36) of Lemma A.2.1 and equation (5.73). -/
theorem lintegral_Icc_lintegral_Icc_sineKernel_sq_le {a b c d l : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hl : 0 ≤ l) :
    ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ENNReal.ofReal (sineKernel l (x - y) ^ 2) ≤
      ENNReal.ofReal (9 / π ^ 2 *
        Real.log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)) :=
  calc ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ENNReal.ofReal (sineKernel l (x - y) ^ 2)
    _ ≤ ∫⁻ x in Icc a b, ∫⁻ y in Icc c d,
          ENNReal.ofReal (9 / π ^ 2) * ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦
        setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := sineKernel_sq_le_mul_div_one_add_mul_abs_sq hl (x - y)
      rwa [abs_sub_comm, abs_of_nonneg (by linarith [hx.2, hy.1])] at h
    _ = ENNReal.ofReal (9 / π ^ 2) *
          ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ENNReal.ofReal (l ^ 2 / (1 + l * (y - x)) ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (9 / π ^ 2) *
          ENNReal.ofReal (Real.log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)) := by
      gcongr
      exact lintegral_Icc_lintegral_Icc_inv_one_add_mul_sq_le hab hbc hcd hl
    _ = ENNReal.ofReal (9 / π ^ 2 *
          Real.log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)) :=
      (ENNReal.ofReal_mul (by positivity)).symm

/-- The bound `lintegral_Icc_lintegral_Icc_sineKernel_sq_le` with the two intervals exchanged:
the integral of the squared sine kernel `k_l (x - y) ^ 2` over `x ∈ [c, d]` and `y ∈ [a, b]`,
where `a ≤ b ≤ c ≤ d` and `0 ≤ l`. -/
theorem lintegral_Icc_lintegral_Icc_sineKernel_sq_le' {a b c d l : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hl : 0 ≤ l) :
    ∫⁻ x in Icc c d, ∫⁻ y in Icc a b, ENNReal.ofReal (sineKernel l (x - y) ^ 2) ≤
      ENNReal.ofReal (9 / π ^ 2 *
        Real.log (1 + l ^ 2 * (b - a) * (d - c) / (1 + l * (c - b)) ^ 2)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (sineKernel l (p.1 - p.2) ^ 2) := by
    fun_prop
  calc ∫⁻ x in Icc c d, ∫⁻ y in Icc a b, ENNReal.ofReal (sineKernel l (x - y) ^ 2)
    _ = ∫⁻ y in Icc a b, ∫⁻ x in Icc c d, ENNReal.ofReal (sineKernel l (x - y) ^ 2) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y in Icc a b, ∫⁻ x in Icc c d, ENNReal.ofReal (sineKernel l (y - x) ^ 2) := by
      -- the sine kernel is an even function
      refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
      rw [← sineKernel_neg, neg_sub]
    _ ≤ _ := lintegral_Icc_lintegral_Icc_sineKernel_sq_le hab hbc hcd hl

/-! ### Lemma 5.2.2 (ii) -/

/-- **Lemma 5.2.2 (ii)** with an explicit constant: for `0 ≤ l` and all natural numbers `n`
and `m`, `g_{l,n,m} ≤ 9 / π ^ 2 * log (1 + l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2)`,
where `ξ_k = k ^ (-α)` and `d_{n,m}` is the distance of the band `I_n` and the gap `J_m`. -/
theorem bandGapSineIntegral_le_log (α : ℝ) {l : ℝ} (hl : 0 ≤ l) (n m : ℕ) :
    bandGapSineIntegral α l n m ≤ ENNReal.ofReal (9 / π ^ 2 * Real.log (1 +
      l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) /
        (1 + l * bandGapDist α n m) ^ 2)) := by
  have hn : 0 ≤ ((n : ℝ) + 1) ^ (-α) := by positivity
  have hm : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  have hd := bandGapDist_nonneg α n m
  rw [bandGapSineIntegral, decayingBand_natCast, decayingGap_natCast, bandSum_succ']
  rcases le_or_gt n m with h | h
  · -- the band `I_n` lies to the left of the gap `J_m`
    rw [bandGapDist_of_le α h] at hd ⊢
    refine (lintegral_Icc_lintegral_Icc_sineKernel_sq_le (by linarith) (by linarith)
      (by linarith) hl).trans_eq ?_
    congr 3
    ring
  · -- the gap `J_m` lies to the left of the band `I_n`
    rw [bandGapDist_of_lt α h] at hd ⊢
    refine (lintegral_Icc_lintegral_Icc_sineKernel_sq_le' (by linarith) (by linarith)
      (by linarith) hl).trans_eq ?_
    congr 3
    ring

/-- **Lemma 5.2.2 (ii)**: there is a constant `C` such that
`g_{l,n,m} ≤ C * log (1 + l ^ 2 * ξ_{n+1} * ξ_{m+1} / (1 + l * d_{n,m}) ^ 2)` for all `0 ≤ l`
and all natural numbers `n` and `m`, where `ξ_k = k ^ (-α)` and `d_{n,m}` is the distance of the
band `I_n` and the gap `J_m`. -/
theorem exists_forall_bandGapSineIntegral_le_log (α : ℝ) :
    ∃ C : ℝ, ∀ (l : ℝ) (n m : ℕ), 0 ≤ l →
      bandGapSineIntegral α l n m ≤ ENNReal.ofReal (C * Real.log (1 +
        l ^ 2 * (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)) / (1 + l * bandGapDist α n m) ^ 2)) :=
  ⟨9 / π ^ 2, fun _ n m hl ↦ bandGapSineIntegral_le_log α hl n m⟩

end EnhancedAreaLaws
