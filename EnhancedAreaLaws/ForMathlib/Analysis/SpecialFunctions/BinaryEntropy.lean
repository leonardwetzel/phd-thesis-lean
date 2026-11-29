/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bounds on the binary entropy function

This file compares the binary entropy function `Real.binEntropy` with powers of `p * (1 - p)`.

## Main statements

* `Real.four_mul_log_two_mul_le_binEntropy`: Topsøe's lower bound
  `4 * log 2 * (p * (1 - p)) ≤ binEntropy p` for `p ∈ [0, 1]`.
* `Real.binEntropy_le_two_mul_log_two_mul_sqrt`: the upper bound
  `binEntropy p ≤ 2 * log 2 * √(p * (1 - p))`.

In both bounds equality holds at `p = 0`, `p = 1 / 2` and `p = 1`, so the constants are optimal.

## Implementation notes

Both bounds are proved by the same argument, applied to the difference `f` of the two sides. This
function is symmetric about `1 / 2`, vanishes at `0` and at `1 / 2`, and there is a threshold `c`
such that `f'' ≤ 0` where `p * (1 - p) ≤ c` and `0 ≤ f''` where `c ≤ p * (1 - p)`. Hence `f` is
convex on an interval `[a, 1 - a]` around `1 / 2`, where symmetry gives `f (1 / 2) ≤ f p`, and
concave on `[0, a]`, where it lies above the chord through `(0, f 0)` and `(a, f a)`.

## References

* F. Topsøe, *Bounds for entropy and divergence for distributions over a two-element set*,
  J. Inequal. Pure Appl. Math. 2 (2001), no. 2, Article 25.
-/

public section

namespace Real

open Set

variable {p : ℝ}

/-- Let `f` be symmetric about `1 / 2` and nonnegative at `0` and at `1 / 2`. If `f'' ≤ 0` at the
points of `(0, 1)` with `x * (1 - x) ≤ c` and `0 ≤ f''` at those with `c ≤ x * (1 - x)`, then `f` is
nonnegative on `[0, 1]`: it is concave near the endpoints and convex around `1 / 2`. -/
private lemma nonneg_of_hasDerivAt2 {f f' f'' : ℝ → ℝ} {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 4⁻¹)
    (hf : ContinuousOn f (Icc 0 1)) (hsymm : ∀ x, f (1 - x) = f x) (hf₀ : 0 ≤ f 0)
    (hf₂ : 0 ≤ f 2⁻¹) (hf' : ∀ x ∈ Ioo 0 1, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo 0 1, HasDerivAt f' (f'' x) x)
    (hconc : ∀ x ∈ Ioo 0 1, x * (1 - x) ≤ c → f'' x ≤ 0)
    (hconv : ∀ x ∈ Ioo 0 1, c ≤ x * (1 - x) → 0 ≤ f'' x) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ f p := by
  obtain ⟨a, ⟨ha₀, ha⟩, rfl⟩ : ∃ a ∈ Icc (0 : ℝ) 2⁻¹, a * (1 - a) = c :=
    intermediate_value_Icc (f := fun a : ℝ ↦ a * (1 - a)) (by norm_num) (by fun_prop)
      ⟨by simpa using hc₀, hc.trans_eq (by norm_num)⟩
  have h₁ : Ioo 0 a ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith)
  have h₂ : Ioo a (1 - a) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha₀ (by linarith)
  have hconc' : ConcaveOn ℝ (Icc 0 a) f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 a)
      (hf.mono <| Icc_subset_Icc_right <| by linarith) (f' := f') (f'' := f'') ?_ ?_ ?_ <;>
      rw [interior_Icc] <;> intro x hx
    · exact (hf' x (h₁ hx)).hasDerivWithinAt
    · exact (hf'' x (h₁ hx)).hasDerivWithinAt
    · exact hconc x (h₁ hx) (by nlinarith [hx.1, hx.2])
  have hconv' : ConvexOn ℝ (Icc a (1 - a)) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a (1 - a))
      (hf.mono <| Icc_subset_Icc ha₀ <| by linarith) (f' := f') (f'' := f'') ?_ ?_ ?_ <;>
      rw [interior_Icc] <;> intro x hx
    · exact (hf' x (h₂ hx)).hasDerivWithinAt
    · exact (hf'' x (h₂ hx)).hasDerivWithinAt
    · exact hconv x (h₂ hx) (by nlinarith [hx.1, hx.2])
  -- On `[a, 1 / 2]`, convexity and symmetry give `f (1 / 2) ≤ max (f q) (f (1 - q)) = f q`.
  have key : ∀ q, a ≤ q → q ≤ 2⁻¹ → 0 ≤ f q := fun q hq hq' ↦ by
    have h := hconv'.le_on_segment ⟨hq, by linarith⟩ ⟨by linarith, by linarith⟩
      (segment_eq_Icc (by linarith : q ≤ 1 - q) ▸ ⟨hq', by linarith⟩ : 2⁻¹ ∈ segment ℝ q (1 - q))
    rw [hsymm, max_self] at h
    exact hf₂.trans h
  wlog hp : p ≤ 2⁻¹ generalizing p
  · rw [← hsymm]
    exact this (by linarith) (by linarith) (by linarith)
  obtain hpa | hpa := le_total p a
  · exact (le_min hf₀ (key a le_rfl ha)).trans <|
      hconc'.ge_on_segment ⟨le_rfl, ha₀⟩ ⟨ha₀, le_rfl⟩ (segment_eq_Icc ha₀ ▸ ⟨hp₀, hpa⟩)
  · exact key p hpa hp

/-- **Topsøe's lower bound** on the binary entropy: `4 * log 2 * (p * (1 - p)) ≤ binEntropy p` for
`p ∈ [0, 1]`. Equality holds at `p = 0`, `p = 1 / 2` and `p = 1`. Both hypotheses are needed: the
inequality fails for `p` slightly outside `[0, 1]`. -/
theorem four_mul_log_two_mul_le_binEntropy (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    4 * log 2 * (p * (1 - p)) ≤ binEntropy p := by
  have hL : 2⁻¹ ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (x := 2) two_pos]
  have hc : (8 * log 2)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have hf' : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ binEntropy y - 4 * log 2 * (y * (1 - y)))
        (log (1 - x) - log x - 4 * log 2 * (1 - 2 * x)) x := fun x hx ↦ by
    convert (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).fun_sub
      (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).const_mul (4 * log 2)) using 1
    ring
  have hf'' : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ log (1 - y) - log y - 4 * log 2 * (1 - 2 * y))
        (8 * log 2 - (x * (1 - x))⁻¹) x := fun x hx ↦ by
    have hx₀ : x ≠ 0 := hx.1.ne'
    have hx₁ : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
    convert ((((hasDerivAt_id' x).const_sub 1).log hx₁).fun_sub (hasDerivAt_log hx₀)).fun_sub
      ((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul (4 * log 2)) using 1
    field_simp
    ring
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt2 (f := fun y ↦ binEntropy y - 4 * log 2 * (y * (1 - y)))
    (by positivity) hc (by fun_prop) (fun x ↦ ?_) (by simp) (le_of_eq ?_) hf' hf''
    (fun x hx hxc ↦ ?_) (fun x hx hxc ↦ ?_) hp₀ hp₁
  · simp only [binEntropy_one_sub]
    ring
  · simp only [binEntropy_two_inv]
    ring
  · exact sub_nonpos.2 <| (le_inv_comm₀ (by positivity) (mul_pos hx.1 (sub_pos.2 hx.2))).2 hxc
  · exact sub_nonneg.2 <| (inv_le_comm₀ (mul_pos hx.1 (sub_pos.2 hx.2)) (by positivity)).2 hxc

/-- The binary entropy is bounded by a multiple of `√(p * (1 - p))`. The constant `2 * log 2` is
optimal, since equality holds at `p = 1 / 2`. The bound holds for all real `p`: outside `[0, 1]`
the binary entropy is negative and the square root vanishes. -/
theorem binEntropy_le_two_mul_log_two_mul_sqrt (p : ℝ) :
    binEntropy p ≤ 2 * log 2 * √(p * (1 - p)) := by
  obtain hp₀ | hp₀ := le_total p 0
  · exact (binEntropy_nonpos_of_nonpos hp₀).trans (by positivity)
  obtain hp₁ | hp₁ := le_total 1 p
  · exact (binEntropy_nonpos_of_one_le hp₁).trans (by positivity)
  have hL : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (x := 2) two_pos]
  have hc : (log 2 / 2) ^ 2 ≤ 4⁻¹ := by nlinarith [log_nonneg one_le_two]
  have hf' : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ 2 * log 2 * √(y * (1 - y)) - binEntropy y)
        (log 2 * ((1 - 2 * x) / √(x * (1 - x))) - (log (1 - x) - log x)) x := fun x hx ↦ by
    have hx' : x * (1 - x) ≠ 0 := (mul_pos hx.1 (sub_pos.2 hx.2)).ne'
    convert ((((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).sqrt hx').const_mul
      (2 * log 2)).fun_sub (hasDerivAt_binEntropy hx.1.ne' hx.2.ne) using 1
    ring
  have hf'' : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ log 2 * ((1 - 2 * y) / √(y * (1 - y))) - (log (1 - y) - log y))
        ((x * (1 - x))⁻¹ * (1 - log 2 / (2 * √(x * (1 - x))))) x := fun x hx ↦ by
    have hx₀ : x ≠ 0 := hx.1.ne'
    have hx₁ : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
    have hx' : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
    have hs : 0 < √(x * (1 - x)) := sqrt_pos.2 hx'
    have hs2 : √(x * (1 - x)) ^ 2 = x * (1 - x) := sq_sqrt hx'.le
    convert (((((hasDerivAt_id' x).const_mul 2).const_sub 1).fun_div
      (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).sqrt hx'.ne') hs.ne').const_mul
      (log 2)).fun_sub ((((hasDerivAt_id' x).const_sub 1).log hx₁).fun_sub (hasDerivAt_log hx₀))
      using 1
    generalize √(x * (1 - x)) = s at *
    field_simp
    linear_combination ((4 * (x * (1 - x)) - 1) * log 2) * hs2
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt2 (f := fun y ↦ 2 * log 2 * √(y * (1 - y)) - binEntropy y)
    (by positivity) hc (by fun_prop) (fun x ↦ ?_) (by simp) (le_of_eq ?_) hf' hf''
    (fun x hx hxc ↦ ?_) (fun x hx hxc ↦ ?_) hp₀ hp₁
  · simp only [binEntropy_one_sub, sub_sub_cancel, mul_comm]
  · rw [show (2⁻¹ : ℝ) * (1 - 2⁻¹) = 2⁻¹ ^ 2 by norm_num, sqrt_sq (by norm_num),
      binEntropy_two_inv]
    ring
  · have hx' : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
    have hs : 2 * √(x * (1 - x)) ≤ log 2 := by
      linarith [(sqrt_le_left (by positivity)).2 hxc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.2 <| (one_le_div (by positivity)).2 hs)
  · have hx' : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
    have hs : log 2 ≤ 2 * √(x * (1 - x)) := by
      linarith [(le_sqrt (by positivity) hx'.le).2 hxc]
    exact mul_nonneg (by positivity) (sub_nonneg.2 <| (div_le_one (by positivity)).2 hs)

/-- A weaker form of `Real.binEntropy_le_two_mul_log_two_mul_sqrt` with a rational constant. -/
theorem binEntropy_le_four_mul_sqrt (p : ℝ) : binEntropy p ≤ 4 * √(p * (1 - p)) := by
  refine (binEntropy_le_two_mul_log_two_mul_sqrt p).trans ?_
  gcongr
  linarith [log_le_sub_one_of_pos (x := 2) two_pos]

end Real
