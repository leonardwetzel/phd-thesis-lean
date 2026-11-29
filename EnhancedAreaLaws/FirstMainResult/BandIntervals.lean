/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.CutoffKernel
public import EnhancedAreaLaws.MainResults.Sets
public import EnhancedAreaLaws.MainResults.Statements

/-!
# The connected components of `βΓ` and the sine kernel (thesis, Section 4.2)

The proof of Theorem 4.2.1 of the thesis decomposes the operator `1_{βΓ} T_l 1_{βΓ}` into blocks
which belong to the connected components `[2nβ, (2n + 1)β]`, `n : ℤ`, of the set `βΓ`, and
compares the diagonal blocks with the sine-kernel operator. This file contains the notation
which is common to all parts of this proof.

## Main definitions

* `EnhancedAreaLaws.bandInterval β n`: the interval `[2nβ, (2n + 1)β]`.
* `EnhancedAreaLaws.relevantBlocks β l`: the finite set of all `n : ℤ` with `|2nβ| ≤ l`.
* `EnhancedAreaLaws.sineKernel l`: the sine kernel `q ↦ sin (l q) / (π q)` of Definition 4.2.9.

## Main statements

* `EnhancedAreaLaws.dilate_bandSet`: `βΓ` is the union of the intervals `bandInterval β n`.
* `EnhancedAreaLaws.pairwise_disjoint_bandInterval`: these intervals are pairwise disjoint.
* `EnhancedAreaLaws.momentumKernel_one_apply`: the kernel (4.4) of `T_l` in terms of the sine
  kernel.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Real

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### The connected components of `βΓ` -/

/-- The interval `[2nβ, (2n + 1)β]`, the `n`-th connected component of the set `βΓ`. -/
def bandInterval (β : ℝ) (n : ℤ) : Set ℝ := Icc (2 * n * β) ((2 * n + 1) * β)

theorem mem_bandInterval {x : ℝ} {n : ℤ} :
    x ∈ bandInterval β n ↔ 2 * n * β ≤ x ∧ x ≤ (2 * n + 1) * β :=
  Iff.rfl

@[measurability]
theorem measurableSet_bandInterval (β : ℝ) (n : ℤ) : MeasurableSet (bandInterval β n) :=
  measurableSet_Icc

theorem volume_bandInterval (β : ℝ) (n : ℤ) : volume (bandInterval β n) = ENNReal.ofReal β := by
  rw [bandInterval, Real.volume_Icc]
  congr 1
  ring

/-- The set `βΓ` is the union of the intervals `[2nβ, (2n + 1)β]`. -/
theorem dilate_bandSet (hβ : 0 < β) : dilate β bandSet = ⋃ n : ℤ, bandInterval β n := by
  ext x
  simp only [dilate, mem_preimage, mem_bandSet, mem_iUnion, mem_bandInterval]
  refine exists_congr fun n ↦ ?_
  rw [inv_mul_eq_div, le_div_iff₀ hβ, div_le_iff₀ hβ]

theorem bandInterval_subset_dilate_bandSet (hβ : 0 < β) (n : ℤ) :
    bandInterval β n ⊆ dilate β bandSet := by
  rw [dilate_bandSet hβ]
  exact subset_iUnion _ n

/-- Points in different connected components of `βΓ` have distance at least `β`. -/
theorem le_abs_sub_of_mem_bandInterval (hβ : 0 < β) {m n : ℤ} (hmn : m ≠ n) {x y : ℝ}
    (hx : x ∈ bandInterval β m) (hy : y ∈ bandInterval β n) : β ≤ |x - y| := by
  rw [mem_bandInterval] at hx hy
  obtain h | h := lt_or_gt_of_ne hmn
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_nonneg (sub_nonneg.2 h') hβ.le]
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_nonneg (sub_nonneg.2 h') hβ.le]

/-- The connected components of `βΓ` are pairwise disjoint. -/
theorem pairwise_disjoint_bandInterval (hβ : 0 < β) :
    Pairwise (Function.onFun Disjoint (bandInterval β)) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  have h := le_abs_sub_of_mem_bandInterval hβ hmn hx hx'
  rw [sub_self, abs_zero] at h
  exact absurd h (not_le.2 hβ)

/-- The set `βΓ` without one of its connected components is the union of the other ones. -/
theorem dilate_bandSet_diff_bandInterval (hβ : 0 < β) (n : ℤ) :
    dilate β bandSet \ bandInterval β n = ⋃ m : {m : ℤ // m ≠ n}, bandInterval β m := by
  ext x
  simp only [dilate_bandSet hβ, mem_sdiff, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨⟨m, hm⟩, hn⟩
    exact ⟨m, fun h ↦ hn (h ▸ hm), hm⟩
  · rintro ⟨m, hmn, hm⟩
    exact ⟨⟨m, hm⟩, fun hn ↦ (pairwise_disjoint_bandInterval hβ hmn).le_bot ⟨hm, hn⟩⟩

/-- Points of `βΓ` outside of the `n`-th connected component have distance at least `β` from
it. -/
theorem le_abs_sub_of_mem_diff_bandInterval (hβ : 0 < β) {n : ℤ} {x y : ℝ}
    (hx : x ∈ dilate β bandSet \ bandInterval β n) (hy : y ∈ bandInterval β n) :
    β ≤ |x - y| := by
  rw [dilate_bandSet_diff_bandInterval hβ, mem_iUnion] at hx
  obtain ⟨m, hm⟩ := hx
  exact le_abs_sub_of_mem_bandInterval hβ m.property hm hy

/-! ### The blocks which meet the interval `[-l, l]` -/

/-- The finite set of all `n : ℤ` with `|2nβ| ≤ l`. For these `n` the `n`-th diagonal block of
`1_{βΓ} T_l 1_{βΓ}` is compared with the sine-kernel operator, the other blocks are negligible. -/
noncomputable def relevantBlocks (β l : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊l / (2 * β)⌋) ⌊l / (2 * β)⌋

theorem mem_relevantBlocks (hβ : 0 < β) {n : ℤ} :
    n ∈ relevantBlocks β l ↔ |2 * n * β| ≤ l := by
  have h : |2 * (n : ℝ) * β| = |(n : ℝ)| * (2 * β) := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hβ]
    ring
  rw [relevantBlocks, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs,
    le_div_iff₀ (by positivity), h]

theorem card_relevantBlocks (hl : 0 ≤ l) (hβ : 0 < β) :
    ((relevantBlocks β l).card : ℝ) = 2 * ⌊l / (2 * β)⌋ + 1 := by
  have h0 : 0 ≤ ⌊l / (2 * β)⌋ := Int.floor_nonneg.2 (by positivity)
  rw [relevantBlocks, Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

theorem card_relevantBlocks_le (hl : 0 ≤ l) (hβ : 0 < β) :
    ((relevantBlocks β l).card : ℝ) ≤ l / β + 1 := by
  have h := Int.floor_le (l / (2 * β))
  have h2 : l / β = 2 * (l / (2 * β)) := by
    field_simp
  rw [card_relevantBlocks hl hβ, h2]
  linarith

theorem le_card_relevantBlocks (hl : 0 ≤ l) (hβ : 0 < β) :
    l / β - 1 ≤ ((relevantBlocks β l).card : ℝ) := by
  have h := (Int.lt_floor_add_one (l / (2 * β))).le
  have h2 : l / β = 2 * (l / (2 * β)) := by
    field_simp
  rw [card_relevantBlocks hl hβ, h2]
  linarith

/-! ### The sine kernel -/

/-- The sine kernel `k_l (q) = sin (l q) / (π q)`, with the value `l / π` at `q = 0`, see
Definition 4.2.9 of the thesis. -/
noncomputable def sineKernel (l q : ℝ) : ℝ := l / π * Real.sinc (l * q)

@[simp]
theorem sineKernel_zero_right (l : ℝ) : sineKernel l 0 = l / π := by
  simp [sineKernel]

theorem sineKernel_neg (l q : ℝ) : sineKernel l (-q) = sineKernel l q := by
  rw [sineKernel, mul_neg, Real.sinc_neg, sineKernel]

theorem sineKernel_of_ne (l : ℝ) {q : ℝ} (hq : q ≠ 0) :
    sineKernel l q = Real.sin (l * q) / (π * q) := by
  rw [sineKernel, ← Real.mul_sinc (l * q)]
  field_simp

@[fun_prop]
theorem continuous_sineKernel (l : ℝ) : Continuous (sineKernel l) := by
  have := Real.continuous_sinc
  unfold sineKernel
  fun_prop

theorem abs_sineKernel_le (hl : 0 ≤ l) (q : ℝ) : |sineKernel l q| ≤ l / π := by
  rw [sineKernel, abs_mul, abs_of_nonneg (div_nonneg hl Real.pi_pos.le)]
  exact mul_le_of_le_one_right (div_nonneg hl Real.pi_pos.le) (Real.abs_sinc_le_one _)

theorem abs_sineKernel_le_one_div (l : ℝ) {q : ℝ} (hq : q ≠ 0) :
    |sineKernel l q| ≤ 1 / (π * |q|) := by
  rw [sineKernel_of_ne l hq, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  gcongr
  exact Real.abs_sin_le_one _

/-- The kernel (4.4) of `T_l` is the product of the sine kernel, a Gaussian and the function
`f_l`. -/
theorem momentumKernel_one_apply (l x y : ℝ) :
    momentumKernel 1 l (x, y) = ((sineKernel l (x - y) * Real.exp (-(x - y) ^ 2 / 4) *
      smoothedIndicator l ((x + y) / 2) : ℝ) : ℂ) :=
  momentumKernel_one l (x, y)

/-- The kernel (4.4) of `T_l` is bounded by the sine kernel. -/
theorem norm_momentumKernel_one_le_abs_sineKernel (hl : 0 ≤ l) (x y : ℝ) :
    ‖momentumKernel 1 l (x, y)‖ ≤ |sineKernel l (x - y)| := by
  have h₀ := smoothedIndicator_nonneg hl ((x + y) / 2)
  have h₁ := smoothedIndicator_le_one l ((x + y) / 2)
  have h₂ : Real.exp (-(x - y) ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - y)])
  rw [momentumKernel_one_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg h₀]
  calc |sineKernel l (x - y)| * Real.exp (-(x - y) ^ 2 / 4) * smoothedIndicator l ((x + y) / 2)
    _ ≤ |sineKernel l (x - y)| * 1 * 1 := by gcongr
    _ = |sineKernel l (x - y)| := by ring

end EnhancedAreaLaws
