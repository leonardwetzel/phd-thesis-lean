/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Weak log-majorization implies weak majorization of powers

Let `a b : ℕ → ℝ≥0` with `a` non-increasing, and suppose that the partial products of `a` are
bounded by those of `b`: `∏ k ∈ range n, a k ≤ ∏ k ∈ range n, b k` for all `n` (for
non-increasing `b` this says that `a` is weakly log-majorized by `b`). Then for every `p > 0`
the partial sums satisfy `∑ k ∈ range n, a k ^ p ≤ ∑ k ∈ range n, b k ^ p`, and hence
`∑' k, a k ^ p ≤ ∑' k, b k ^ p` in `ℝ≥0∞`. This is a theorem of Weyl; together with Horn's
inequality for the singular values of a product of operators it gives Hölder's inequality for
Schatten quasi-norms.

The indices with `a k = 0` contribute nothing and are discarded first. For the remaining ones,
the tangent line inequality `1 + t ≤ exp t` gives `a ^ p + p a ^ p (log b - log a) ≤ b ^ p`, and
Abel's inequality `Finset.sum_mul_le_sum_mul_of_sum_range_le` with the non-negative and
non-increasing weights `p a_k ^ p` shows that the correction terms have a non-negative sum. This
argument does not need `b` to be non-increasing.

## Main statements

* `NNReal.sum_rpow_le_sum_rpow_of_prod_le_prod`: the inequality for the partial sums.
* `ENNReal.tsum_rpow_le_tsum_rpow_of_prod_le_prod`: the inequality for the sums in `ℝ≥0∞`.
-/

public section

open Finset
open scoped NNReal ENNReal

namespace NNReal

/-- The tangent line inequality for the convex function `t ↦ exp (p * t)` at `log a`, evaluated at
`log b`, written multiplicatively. -/
private theorem rpow_add_log_sub_log_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    a ^ p + (Real.log b - Real.log a) * (p * a ^ p) ≤ b ^ p := by
  have hb' : b ^ p = a ^ p * Real.exp (p * (Real.log b - Real.log a)) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
    congr 1
    ring
  calc a ^ p + (Real.log b - Real.log a) * (p * a ^ p)
      = a ^ p * (p * (Real.log b - Real.log a) + 1) := by ring
    _ ≤ a ^ p * Real.exp (p * (Real.log b - Real.log a)) := by
      gcongr
      exact Real.add_one_le_exp _
    _ = b ^ p := hb'.symm

/-- The case of `NNReal.sum_rpow_le_sum_rpow_of_prod_le_prod` where the first `n` terms of `a`
are positive. -/
private theorem sum_rpow_le_sum_rpow_of_prod_le_prod_of_pos {a b : ℕ → ℝ≥0} {n : ℕ}
    (ha : Antitone a) (h : ∀ m ≤ n, ∏ k ∈ Finset.range m, a k ≤ ∏ k ∈ Finset.range m, b k)
    {p : ℝ} (hp : 0 < p) (hpos : ∀ k < n, 0 < a k) :
    ∑ k ∈ Finset.range n, a k ^ p ≤ ∑ k ∈ Finset.range n, b k ^ p := by
  have hprod : ∀ m ≤ n, 0 < ∏ k ∈ Finset.range m, a k := fun m hm ↦
    Finset.prod_pos fun k hk ↦ hpos k ((mem_range.mp hk).trans_le hm)
  -- `b k > 0` for `k < n`, since `b k` is a factor of `∏ j ∈ range (k + 1), b j > 0`.
  have hbpos : ∀ k < n, 0 < b k := fun k hk ↦ by
    have h₁ := ((hprod (k + 1) hk).trans_le (h (k + 1) hk)).ne'
    exact pos_iff_ne_zero.mpr (prod_ne_zero_iff.mp h₁ k (self_mem_range_succ k))
  -- The partial sums of `log a` are bounded by those of `log b`.
  have hlog : ∀ m ≤ n,
      ∑ k ∈ Finset.range m, Real.log (a k) ≤ ∑ k ∈ Finset.range m, Real.log (b k) := by
    intro m hm
    have hA : ∀ k ∈ Finset.range m, (a k : ℝ) ≠ 0 := fun k hk ↦
      (coe_pos.mpr (hpos k ((mem_range.mp hk).trans_le hm))).ne'
    have hB : ∀ k ∈ Finset.range m, (b k : ℝ) ≠ 0 := fun k hk ↦
      (coe_pos.mpr (hbpos k ((mem_range.mp hk).trans_le hm))).ne'
    rw [← Real.log_prod hA, ← Real.log_prod hB, ← coe_prod, ← coe_prod]
    exact Real.log_le_log (coe_pos.mpr (hprod m hm)) (coe_le_coe.mpr (h m hm))
  -- Abel's inequality with the non-negative, non-increasing weights `p * a k ^ p`.
  have habel := sum_mul_le_sum_mul_of_sum_range_le hlog (g := fun k ↦ p * (a k : ℝ) ^ p)
    (fun k ↦ mul_nonneg hp.le (Real.rpow_nonneg (a k).coe_nonneg p))
    (fun i _ j _ hij ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (a j).coe_nonneg (coe_le_coe.mpr (ha hij)) hp.le) hp.le)
  rw [← coe_le_coe, coe_sum, coe_sum]
  simp only [coe_rpow]
  refine le_trans ?_ (sum_le_sum fun k hk ↦ rpow_add_log_sub_log_mul_le
    (coe_pos.mpr (hpos k (mem_range.mp hk))) (coe_pos.mpr (hbpos k (mem_range.mp hk))) p)
  rw [sum_add_distrib, le_add_iff_nonneg_right]
  simp only [sub_mul, sum_sub_distrib, sub_nonneg]
  exact habel

/-- A theorem of Weyl: if `a` is non-increasing and the partial products of `a` are bounded by
those of `b`, then so are the partial sums of the `p`-th powers, for every `p > 0`. For
non-increasing `b` this says that weak log-majorization implies weak majorization of the `p`-th
powers; the sequence `b` need not be non-increasing, however. -/
theorem sum_rpow_le_sum_rpow_of_prod_le_prod {a b : ℕ → ℝ≥0} (ha : Antitone a)
    (h : ∀ n, ∏ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, b k)
    {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k ^ p ≤ ∑ k ∈ Finset.range n, b k ^ p := by
  classical
  -- `Nat.find hex` is the first index below `n` at which `a` vanishes, or `n` if there is none.
  have hex : ∃ m, n ≤ m ∨ a m = 0 := ⟨n, Or.inl le_rfl⟩
  have hmn : Nat.find hex ≤ n := Nat.find_min' hex (Or.inl le_rfl)
  have hpos : ∀ k < Nat.find hex, 0 < a k := fun k hk ↦
    pos_iff_ne_zero.mpr (not_or.mp (Nat.find_min hex hk)).2
  have hzero : ∀ k ∈ Ico (Nat.find hex) n, a k ^ p = 0 := fun k hk ↦ by
    obtain ⟨hmk, hkn⟩ := mem_Ico.mp hk
    rcases Nat.find_spec hex with h' | h'
    · omega
    · rw [nonpos_iff_eq_zero.mp ((ha hmk).trans_eq h'), zero_rpow hp.ne']
  calc ∑ k ∈ Finset.range n, a k ^ p = ∑ k ∈ Finset.range (Nat.find hex), a k ^ p := by
        rw [← sum_range_add_sum_Ico (fun k ↦ a k ^ p) hmn, sum_eq_zero hzero, add_zero]
    _ ≤ ∑ k ∈ Finset.range (Nat.find hex), b k ^ p :=
        sum_rpow_le_sum_rpow_of_prod_le_prod_of_pos ha (fun m _ ↦ h m) hp hpos
    _ ≤ ∑ k ∈ Finset.range n, b k ^ p := sum_le_sum_of_subset (range_subset_range.mpr hmn)

end NNReal

namespace ENNReal

/-- A theorem of Weyl, for sums in `ℝ≥0∞`: if `a` is non-increasing and the partial products of
`a` are bounded by those of `b`, then `∑' k, a k ^ p ≤ ∑' k, b k ^ p` for every `p > 0`. The
sequence `b` need not be non-increasing. -/
theorem tsum_rpow_le_tsum_rpow_of_prod_le_prod {a b : ℕ → ℝ≥0} (ha : Antitone a)
    (h : ∀ n, ∏ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, b k)
    {p : ℝ} (hp : 0 < p) :
    ∑' k, (a k : ℝ≥0∞) ^ p ≤ ∑' k, (b k : ℝ≥0∞) ^ p := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine iSup_mono fun n ↦ ?_
  simp_rw [← coe_rpow_of_nonneg _ hp.le, ← ofNNReal_finsetSum, coe_le_coe]
  exact NNReal.sum_rpow_le_sum_rpow_of_prod_le_prod ha h hp n

end ENNReal
