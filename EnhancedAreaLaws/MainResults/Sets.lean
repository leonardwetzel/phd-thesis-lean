/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# The momentum sets `Γ` and `Γ_α` (thesis, Chapter 3)

The half-filled lowest Landau levels of the thesis are parametrized by subsets of the real line
(momentum space). This file defines the two families of sets which occur in the main results.

## Main definitions

* `EnhancedAreaLaws.bandSet`: the set `Γ = ⋃ n : ℤ, [2n, 2n + 1]` of equation (3.3).
* `EnhancedAreaLaws.bandSum α n`: the partial sums `a_n(α) = ∑ k ∈ [1, n], k ^ (-α)` of (3.12).
* `EnhancedAreaLaws.decayingBand α n`: the intervals `I_n(α)` of equation (3.13), for `n : ℤ`.
* `EnhancedAreaLaws.decayingBandSet α`: the set `Γ_α = ⋃ n : ℤ, I_n(α)` of equation (3.13).

## Main statements

* `EnhancedAreaLaws.decayingBandSet_zero`: `Γ_0 = Γ`.
-/

@[expose] public section

open Set

namespace EnhancedAreaLaws

/-- The set `Γ = ⋃ n : ℤ, [2n, 2n + 1]` of equation (3.3): the union of the unit intervals whose
left endpoints are the even integers. -/
def bandSet : Set ℝ := ⋃ n : ℤ, Icc (2 * n : ℝ) (2 * n + 1)

theorem mem_bandSet {x : ℝ} : x ∈ bandSet ↔ ∃ n : ℤ, 2 * (n : ℝ) ≤ x ∧ x ≤ 2 * n + 1 := by
  simp [bandSet]

@[measurability]
theorem measurableSet_bandSet : MeasurableSet bandSet :=
  .iUnion fun _ ↦ measurableSet_Icc

/-- The set `Γ` is invariant under translations by even integers. -/
theorem add_two_mul_intCast_mem_bandSet {x : ℝ} (m : ℤ) :
    x + 2 * m ∈ bandSet ↔ x ∈ bandSet := by
  simp only [mem_bandSet]
  constructor
  · rintro ⟨n, h₁, h₂⟩
    exact ⟨n - m, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨n, h₁, h₂⟩
    exact ⟨n + m, by push_cast; linarith, by push_cast; linarith⟩

/-- The partial sums `a_n(α) = ∑ k ∈ [1, n], k ^ (-α)` of equation (3.12); in particular
`a_0(α) = 0`. -/
noncomputable def bandSum (α : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-α)

@[simp]
theorem bandSum_zero_right (α : ℝ) : bandSum α 0 = 0 := by
  simp [bandSum]

theorem bandSum_succ (α : ℝ) (n : ℕ) :
    bandSum α (n + 1) = bandSum α n + ((n + 1 : ℕ) : ℝ) ^ (-α) := by
  rw [bandSum, Finset.sum_Icc_succ_top (by omega), bandSum]

@[simp]
theorem bandSum_zero_left (n : ℕ) : bandSum 0 n = n := by
  simp [bandSum]

theorem bandSum_nonneg (α : ℝ) (n : ℕ) : 0 ≤ bandSum α n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The intervals `I_n(α)` of equation (3.13): for `n ≥ 0` the interval of length `(n + 1) ^ (-α)`
with left endpoint `2 a_n(α)`, and for `n < 0` the interval of length `|n| ^ (-α)` with left
endpoint `-2 a_{|n|}(α)`. -/
noncomputable def decayingBand (α : ℝ) : ℤ → Set ℝ
  | Int.ofNat n => Icc (2 * bandSum α n) (2 * bandSum α n + ((n + 1 : ℕ) : ℝ) ^ (-α))
  | Int.negSucc n =>
    Icc (-2 * bandSum α (n + 1)) (-2 * bandSum α (n + 1) + ((n + 1 : ℕ) : ℝ) ^ (-α))

/-- The set `Γ_α = ⋃ n : ℤ, I_n(α)` of equation (3.13). -/
noncomputable def decayingBandSet (α : ℝ) : Set ℝ := ⋃ n : ℤ, decayingBand α n

@[measurability]
theorem measurableSet_decayingBand (α : ℝ) (n : ℤ) : MeasurableSet (decayingBand α n) := by
  cases n <;> exact measurableSet_Icc

@[measurability]
theorem measurableSet_decayingBandSet (α : ℝ) : MeasurableSet (decayingBandSet α) :=
  .iUnion fun n ↦ measurableSet_decayingBand α n

theorem decayingBand_zero (n : ℤ) : decayingBand 0 n = Icc (2 * n : ℝ) (2 * n + 1) := by
  cases n with
  | ofNat n => simp [decayingBand]
  | negSucc n =>
    simp only [decayingBand, bandSum_zero_left, neg_zero, Real.rpow_zero, Int.cast_negSucc]
    congr 1 <;> push_cast <;> ring

/-- For `α = 0` the set `Γ_α` is the set `Γ` of equation (3.3), see Remark 3.2.3(i). -/
theorem decayingBandSet_zero : decayingBandSet 0 = bandSet := by
  simp only [decayingBandSet, bandSet, decayingBand_zero]

end EnhancedAreaLaws
