/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.KernelBounds
public import EnhancedAreaLaws.SecondMainResult.BandGapDecomposition
public import EnhancedAreaLaws.SecondMainResult.IndexSets
public import EnhancedAreaLaws.SecondMainResult.SineIntegralBounds

/-!
# The upper bound: reduction to natural indices and the pairs far away from the diagonal

By equation (5.4) of the thesis, the squared Hilbert-Schmidt norm of `1_{Γ_α} T_l 1_{Γ_αᶜ}` is the
sum over all pairs `(n, m)` of integers of the integrals `𝒳_{n,m}(l)` of the squared modulus of
the kernel of `T_l` over `I_n ×ˢ J_m`, the product of a band and a gap of the set `Γ_α`. This file
contains two parts of the proof of the upper bound for this sum, Lemma 5.2.1 of the thesis. With
the exception of the pair `(0, -1)`, the distance of the band `I_n` and the gap `J_m` is bounded
from below for the pairs `(n, m)` which are treated here. For such pairs the squared sine kernel
`sin (l (x - y)) ^ 2 / (π ^ 2 (x - y) ^ 2)` is bounded uniformly in `l`, and their contribution is
at most a constant multiple of `l`.

* The reduction to natural indices, equations (5.26) to (5.30). The pairs of integers form the
  set `ℰ₁` of the pairs of natural numbers, the set `ℰ₂ = {(0, -1)}`, the set `ℰ₃` of the pairs of
  negative integers and the set `ℰ₄` of the remaining pairs, of which exactly one index is
  negative. Points of `I_n` and `J_m` with `(n, m) ∈ ℰ₄` have distance at least `2`, see (5.28),
  so that the contribution of `ℰ₄` is at most a multiple of `l`, see (5.29). The contributions of
  `ℰ₃` and `ℰ₁` agree by the reflection symmetry `𝒳_{-m-1,-n-1}(l) = 𝒳_{n,m}(l)`, see (5.30),
  and `𝒳_{0,-1}(l)` is at most `9 / π ^ 2 * log (1 + l ^ 2)`.
* The pairs `(n, m)` of natural numbers far away from the diagonal, the set `𝒜` of (5.33). The
  distance `d_{n,m}` of `I_n` and `J_m` is at least some `δ(α) > 0` for these pairs, see (5.34) to
  (5.37), so that the contribution of `𝒜` is at most a multiple of `l`, see (5.38).

## Main statements

* `EnhancedAreaLaws.exists_forall_tsum_indicator_bandGapIntegral_le_of_le_abs_sub`: if points of
  `I_n` and `J_m` have distance at least `δ > 0` for all `(n, m)` in a set of pairs of integers,
  then the sum of `𝒳_{n,m}(l)` over this set is at most `C * l`. This is the argument of (5.29)
  and (5.38).
* `EnhancedAreaLaws.bandGapIntegral_neg_sub_one`: the symmetry `𝒳_{-m-1,-n-1}(l) = 𝒳_{n,m}(l)`
  behind equation (5.30).
* `EnhancedAreaLaws.two_le_abs_sub_of_mem_decayingBand_of_mem_decayingGap`: estimate (5.28).
* `EnhancedAreaLaws.bandGapIntegral_zero_neg_one_le`: the bound for `𝒳_{0,-1}(l)`.
* `EnhancedAreaLaws.exists_forall_tsum_int_bandGapIntegral_le`: the sum of `𝒳_{n,m}(l)` over all
  pairs of integers is at most twice the sum over all pairs of natural numbers plus `C * l`.
* `EnhancedAreaLaws.two_mul_bandSum_sub_add_rpow_le_bandGapDist`,
  `EnhancedAreaLaws.one_div_four_mul_two_rpow_neg_le_two_mul_bandSum_sub_add_rpow`,
  `EnhancedAreaLaws.bandGapDist_eq_two_mul_bandSum_sub_add_rpow`: the estimates (5.34) and (5.35)
  and equation (5.37) for the distance `d_{n,m}`.
* `EnhancedAreaLaws.exists_pos_forall_le_bandGapDist_of_mem_farPairs`: `d_{n,m} ≥ δ(α) > 0` for
  all pairs `(n, m)` far away from the diagonal.
* `EnhancedAreaLaws.exists_forall_tsum_farPairs_bandGapIntegral_le`: the sum of `𝒳_{n,m}(l)` over
  the pairs far away from the diagonal is at most `C * l`.

## Implementation notes

* All sums are unconditional sums in `ℝ≥0∞`. A sum over a set of pairs is the sum of an indicator
  function, as in `EnhancedAreaLaws.tsum_bandGapIntegral_eq_add`.
* In the thesis the pair `(0, -1)` belongs to the diagonal part `𝒟` of (5.31) and is estimated
  together with the pairs `(n, n - 1)`. The sets `diagPairs`, `nearPairs α` and `farPairs α`
  consist of pairs of natural numbers. Therefore this term is treated here: the band
  `I_0 = [0, 1]` and the gap `J_{-1} = [-1, 0]` do not depend on `α`, and the bound for the
  squared sine kernel between two intervals, which is behind Lemma 5.2.2 (ii), gives
  `𝒳_{0,-1}(l) ≤ 9 / π ^ 2 * log (1 + l ^ 2) ≤ 18 / π ^ 2 * l`.
* The reduction to natural indices does not use the hypothesis `0 ≤ α`, and it holds for all
  `0 ≤ l`, see `EnhancedAreaLaws.exists_forall_tsum_int_bandGapIntegral_le_of_le_one`.
* The thesis states Lemma 5.2.1 for `0 < α ≤ 1`. A natural number `n₀` with `⌊n₀ ^ α⌋ ≥ 2`, as in
  (5.35) and (5.36), exists only for `α > 0`. For `α = 0` all bands and gaps have length `1`, and
  (5.34) and (5.37) give `d_{n,m} ≥ 1` for the pairs far away from the diagonal.
* For the pairs with `n > m + m ^ α + 1` the thesis only states equation (5.37) and proceeds
  "the same way as before". The estimate which corresponds to (5.35) is
  `2 a_n - 2 a_{m+2} + 2 ξ_{m+2} ≥ 1 / 4 * 3 ^ (-α)` if `⌊m ^ α⌋ ≥ 2`, where `ξ_k = k ^ (-α)`.
* In (5.29) the sum is over `ℰ₄`, not over `ℰ₃`, and the set `ℱ₃` in (5.38) is the set `𝒜`. In
  (5.34) and (5.37) the letters `x` and `y` are exchanged compared to (5.25): there `x` is a point
  of the gap `J_m` and `y` is a point of the band `I_n`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real Pointwise

namespace EnhancedAreaLaws

/-! ### Pairs of a band and a gap at a positive distance -/

/-- The argument of (5.29) and (5.38): if points of the band `I_n` and of the gap `J_m` have
distance at least `δ > 0` for all pairs `(n, m)` in a set `P` of pairs of integers, then the sum
of `𝒳_{n,m}(l)` over `P` is at most `C * l`, where the constant `C` does not depend on `l` and
`P`. Indeed, the rectangles `I_n ×ˢ J_m` are pairwise disjoint up to null sets and lie in the
region `δ ≤ |x - y|`, where the squared sine kernel is at most `1 / (π * δ) ^ 2`. -/
theorem exists_forall_tsum_indicator_bandGapIntegral_le_of_le_abs_sub {α : ℝ} (hα₁ : α ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l → ∀ P : Set (ℤ × ℤ),
      (∀ p ∈ P, ∀ x ∈ decayingBand α p.1, ∀ y ∈ decayingGap α p.2, δ ≤ |x - y|) →
        ∑' p : ℤ × ℤ, P.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p ≤
          ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_momentumKernel_sq_of_le_abs_sub_le hδ
  refine ⟨C, fun l hl P hP ↦ ?_⟩
  have hS : MeasurableSet {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hm : Measurable ({p : ℝ × ℝ | δ ≤ |p.1 - p.2|}.indicator
      fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) :=
    Measurable.indicator (by fun_prop) hS
  calc ∑' p : ℤ × ℤ, P.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p
    _ ≤ ∑' p : ℤ × ℤ, ∫⁻ x in decayingBand α p.1, ∫⁻ y in decayingGap α p.2,
          {p : ℝ × ℝ | δ ≤ |p.1 - p.2|}.indicator
            (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) := by
      -- for the pairs in `P`, the rectangle `I_n ×ˢ J_m` lies in the region `δ ≤ |x - y|`
      refine tsum_le_tsum fun p ↦ ?_
      by_cases hp : p ∈ P
      · rw [indicator_of_mem hp, bandGapIntegral]
        refine setLIntegral_mono' (measurableSet_decayingBand α p.1) fun x hx ↦
          setLIntegral_mono' (measurableSet_decayingGap α p.2) fun y hy ↦ ?_
        have h : (x, y) ∈ {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} := hP p hp x hx y hy
        rw [indicator_of_mem h]
      · rw [indicator_of_notMem hp]
        exact zero_le
    _ = ∫⁻ x in decayingBandSet α, ∫⁻ y in (decayingBandSet α)ᶜ,
          {p : ℝ × ℝ | δ ≤ |p.1 - p.2|}.indicator
            (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) :=
      -- the bands are pairwise disjoint, and so are the gaps
      (setLIntegral_decayingBandSet_setLIntegral_compl hα₁ hm).symm
    _ ≤ ∫⁻ x, ∫⁻ y, {p : ℝ × ℝ | δ ≤ |p.1 - p.2|}.indicator
          (fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (x, y) :=
      (setLIntegral_le_lintegral _ _).trans
        (lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _)
    _ ≤ ENNReal.ofReal (C * l) := hC l hl

/-- The estimate `exists_forall_tsum_indicator_bandGapIntegral_le_of_le_abs_sub` for a set of
pairs of natural numbers. -/
theorem exists_forall_tsum_indicator_bandGapIntegral_natCast_le_of_le_abs_sub {α : ℝ}
    (hα₁ : α ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l → ∀ P : Set (ℕ × ℕ),
      (∀ p ∈ P, ∀ x ∈ decayingBand α p.1, ∀ y ∈ decayingGap α p.2, δ ≤ |x - y|) →
        ∑' p : ℕ × ℕ, P.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p ≤
          ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_indicator_bandGapIntegral_le_of_le_abs_sub hα₁ hδ
  refine ⟨C, fun l hl P hP ↦ ?_⟩
  -- the pairs of natural numbers are embedded into the pairs of integers
  have hι : Function.Injective (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) :=
    Nat.cast_injective.prodMap Nat.cast_injective
  calc ∑' p : ℕ × ℕ, P.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p
    _ = ∑' p : ℕ × ℕ, (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) '' P).indicator
          (fun p ↦ bandGapIntegral α l p.1 p.2) (Prod.map Nat.cast Nat.cast p) := by
      refine tsum_congr fun p ↦ ?_
      by_cases hp : p ∈ P
      · rw [indicator_of_mem hp, indicator_of_mem (mem_image_of_mem _ hp)]
        rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem (by rwa [hι.mem_set_image])]
    _ ≤ ∑' q : ℤ × ℤ, (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) '' P).indicator
          (fun p ↦ bandGapIntegral α l p.1 p.2) q :=
      tsum_comp_le_tsum_of_injective hι _
    _ ≤ ENNReal.ofReal (C * l) := by
      refine hC l hl _ ?_
      rintro _ ⟨p, hp, rfl⟩ x hx y hy
      exact hP p hp x hx y hy

/-! ### The reflection symmetry -/

/-- The substitution `x ↦ -x` in an integral over a reflected set. -/
private theorem setLIntegral_neg_set (f : ℝ → ℝ≥0∞) (A : Set ℝ) :
    ∫⁻ x in -A, f x = ∫⁻ x in A, f (-x) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (-A)
  rw [neg_preimage, neg_neg] at h
  exact h.symm

/-- The kernel `t_l` of `T_l` is invariant under the reflection `(x, y) ↦ (-y, -x)`: it is
symmetric, and the sine kernel, the Gaussian and the function `f_l` are even. -/
private theorem momentumKernel_one_neg_neg (l x y : ℝ) :
    momentumKernel 1 l (-x, -y) = momentumKernel 1 l (y, x) := by
  rw [momentumKernel_one_apply, momentumKernel_one_apply, show -x - -y = y - x by ring,
    show (-x + -y) / 2 = -((y + x) / 2) by ring, smoothedIndicator_neg_right]

/-- The reflection symmetry behind **equation (5.30)**: `𝒳_{-m-1,-n-1}(l) = 𝒳_{n,m}(l)` for all
integers `n` and `m`, since `-J_m = I_{-m-1}`, `-I_n = J_{-n-1}` and the kernel `t_l` of `T_l` is
invariant under the reflection `(x, y) ↦ (-y, -x)`. -/
theorem bandGapIntegral_neg_sub_one (α l : ℝ) (n m : ℤ) :
    bandGapIntegral α l (-m - 1) (-n - 1) = bandGapIntegral α l n m := by
  have hK : Measurable fun p : ℝ × ℝ ↦ ‖momentumKernel 1 l (p.2, p.1)‖ₑ ^ 2 := by fun_prop
  calc bandGapIntegral α l (-m - 1) (-n - 1)
    _ = ∫⁻ x in -decayingGap α m, ∫⁻ y in -decayingBand α n,
          ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 := by
      rw [bandGapIntegral, neg_decayingGap, neg_decayingBand]
    _ = ∫⁻ x in decayingGap α m, ∫⁻ y in decayingBand α n,
          ‖momentumKernel 1 l (y, x)‖ₑ ^ 2 := by
      -- the substitutions `x ↦ -x` and `y ↦ -y`
      rw [setLIntegral_neg_set]
      refine lintegral_congr fun x ↦ ?_
      rw [setLIntegral_neg_set]
      simp only [momentumKernel_one_neg_neg]
    _ = ∫⁻ y in decayingBand α n, ∫⁻ x in decayingGap α m,
          ‖momentumKernel 1 l (y, x)‖ₑ ^ 2 :=
      lintegral_lintegral_swap hK.aemeasurable
    _ = bandGapIntegral α l n m := rfl

/-! ### Bands and gaps on different sides of the origin -/

/-- The partial sums `a_k(α)` with `k ≠ 0` are at least `1`. -/
private theorem one_le_bandSum (α : ℝ) {k : ℕ} (hk : k ≠ 0) : 1 ≤ bandSum α k := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ (j : ℝ) ^ (-α)) (s := Finset.Icc 1 k)
    (fun j _ ↦ by positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hk⟩)
  simpa [bandSum] using h

/-- The bands `I_n` with `0 ≤ n` lie in `[0, ∞)`. -/
private theorem nonneg_of_mem_decayingBand {α x : ℝ} {n : ℤ} (hn : 0 ≤ n)
    (hx : x ∈ decayingBand α n) : 0 ≤ x := by
  lift n to ℕ using hn
  rw [decayingBand_natCast] at hx
  linarith [hx.1, bandSum_nonneg α n]

/-- The bands `I_n` with `1 ≤ n` lie in `[2, ∞)`. -/
private theorem two_le_of_mem_decayingBand {α x : ℝ} {n : ℤ} (hn : 1 ≤ n)
    (hx : x ∈ decayingBand α n) : 2 ≤ x := by
  lift n to ℕ using by omega
  rw [decayingBand_natCast] at hx
  linarith [hx.1, one_le_bandSum α (k := n) (by omega)]

/-- The gaps `J_m` with `0 ≤ m` lie in `[1, ∞)`. -/
private theorem one_le_of_mem_decayingGap {α y : ℝ} {m : ℤ} (hm : 0 ≤ m)
    (hy : y ∈ decayingGap α m) : 1 ≤ y := by
  lift m to ℕ using hm
  rw [decayingGap_natCast] at hy
  rcases eq_or_ne m 0 with rfl | hm₀
  · simpa using hy.1
  · have h : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
    linarith [hy.1, one_le_bandSum α hm₀]

/-- The bands `I_n` with `n < 0` lie in `(-∞, -1]`, since `I_n = -J_{-n-1}`. -/
private theorem le_neg_one_of_mem_decayingBand {α x : ℝ} {n : ℤ} (hn : n < 0)
    (hx : x ∈ decayingBand α n) : x ≤ -1 := by
  have h := decayingBand_neg α (-n)
  rw [neg_neg] at h
  rw [h, Set.mem_neg] at hx
  linarith [one_le_of_mem_decayingGap (by omega) hx]

/-- The gaps `J_m` with `m < 0` lie in `(-∞, 0]`, since `J_m = -I_{-m-1}`. -/
private theorem nonpos_of_mem_decayingGap {α y : ℝ} {m : ℤ} (hm : m < 0)
    (hy : y ∈ decayingGap α m) : y ≤ 0 := by
  have h := decayingGap_neg α (-m)
  rw [neg_neg] at h
  rw [h, Set.mem_neg] at hy
  linarith [nonneg_of_mem_decayingBand (by omega) hy]

/-- The gaps `J_m` with `m < -1` lie in `(-∞, -2]`, since `J_m = -I_{-m-1}`. -/
private theorem le_neg_two_of_mem_decayingGap {α y : ℝ} {m : ℤ} (hm : m < -1)
    (hy : y ∈ decayingGap α m) : y ≤ -2 := by
  have h := decayingGap_neg α (-m)
  rw [neg_neg] at h
  rw [h, Set.mem_neg] at hy
  linarith [two_le_of_mem_decayingBand (by omega) hy]

/-- **Estimate (5.28)**: if exactly one of the integers `n` and `m` is negative and
`(n, m) ≠ (0, -1)`, i.e. if `(n, m)` belongs to the set `ℰ₄` of (5.27), then points of the band
`I_n` and of the gap `J_m` have distance at least `2`. -/
theorem two_le_abs_sub_of_mem_decayingBand_of_mem_decayingGap {α : ℝ} {n m : ℤ}
    (h : (0 ≤ n ∧ m < 0 ∧ ¬(n = 0 ∧ m = -1)) ∨ (n < 0 ∧ 0 ≤ m)) {x y : ℝ}
    (hx : x ∈ decayingBand α n) (hy : y ∈ decayingGap α m) : 2 ≤ |x - y| := by
  rcases h with ⟨hn, hm, hnm⟩ | ⟨hn, hm⟩
  · -- the band lies to the right of the gap
    refine le_trans ?_ (le_abs_self _)
    rcases lt_or_ge m (-1) with hm' | hm'
    · linarith [nonneg_of_mem_decayingBand hn hx, le_neg_two_of_mem_decayingGap hm' hy]
    · linarith [two_le_of_mem_decayingBand (by omega) hx, nonpos_of_mem_decayingGap hm hy]
  · -- the band lies to the left of the gap
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith [le_neg_one_of_mem_decayingBand hn hx, one_le_of_mem_decayingGap hm hy]

/-! ### The pair `(0, -1)` -/

/-- The squared modulus of the kernel `t_l` of `T_l` is bounded by the squared sine kernel. -/
private theorem eNorm_momentumKernel_one_sq_le_sineKernel_sq (l x y : ℝ) :
    ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 ≤ ENNReal.ofReal (sineKernel l (x - y) ^ 2) := by
  rw [eNorm_momentumKernel_one_sq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : Real.exp (-(x - y) ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - y)])
  have h₂ : smoothedIndicator l ((x + y) / 2) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact (abs_smoothedIndicator_lt_one l _).le
  calc sineKernel l (x - y) ^ 2 * Real.exp (-(x - y) ^ 2 / 2) *
        smoothedIndicator l ((x + y) / 2) ^ 2
    _ ≤ sineKernel l (x - y) ^ 2 * 1 * 1 := by gcongr
    _ = sineKernel l (x - y) ^ 2 := by ring

/-- The term `(0, -1)`: the band `I_0 = [0, 1]` and the gap `J_{-1} = [-1, 0]` touch at the
origin, and `𝒳_{0,-1}(l) ≤ 9 / π ^ 2 * log (1 + l ^ 2)` for `0 ≤ l`. -/
theorem bandGapIntegral_zero_neg_one_le (α : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    bandGapIntegral α l 0 (-1) ≤ ENNReal.ofReal (9 / π ^ 2 * Real.log (1 + l ^ 2)) := by
  have hI : decayingBand α 0 = Icc 0 1 := by
    simpa using decayingBand_natCast α 0
  have hJ : decayingGap α (-1) = Icc (-1) 0 := by
    have h := neg_decayingBand α 0
    rw [hI, neg_Icc] at h
    simpa using h.symm
  calc bandGapIntegral α l 0 (-1)
    _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Icc (-1 : ℝ) 0,
          ENNReal.ofReal (sineKernel l (x - y) ^ 2) := by
      rw [bandGapIntegral, hI, hJ]
      exact lintegral_mono fun x ↦ lintegral_mono fun y ↦
        eNorm_momentumKernel_one_sq_le_sineKernel_sq l x y
    _ ≤ ENNReal.ofReal (9 / π ^ 2 *
          Real.log (1 + l ^ 2 * (0 - -1) * (1 - 0) / (1 + l * (0 - 0)) ^ 2)) :=
      lintegral_Icc_lintegral_Icc_sineKernel_sq_le' (by norm_num) le_rfl zero_le_one hl
    _ = ENNReal.ofReal (9 / π ^ 2 * Real.log (1 + l ^ 2)) := by
      congr 4
      norm_num

/-- The elementary bound `log (1 + l ^ 2) ≤ 2 * l` for `0 ≤ l`. -/
private theorem log_one_add_sq_le_two_mul {l : ℝ} (hl : 0 ≤ l) : Real.log (1 + l ^ 2) ≤ 2 * l := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc 1 + l ^ 2 ≤ (l + 1) ^ 2 := by nlinarith
    _ ≤ Real.exp l ^ 2 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp l) 2
    _ = Real.exp (2 * l) := by
      rw [← Real.exp_natCast_mul]
      norm_num

/-! ### The reduction to natural indices -/

/-- The set `ℰ₄` of equation (5.27): the pairs `(n, m)` of integers of which exactly one is
negative, without the pair `(0, -1)`. -/
private def mixedSignPairs : Set (ℤ × ℤ) :=
  {p | (0 ≤ p.1 ∧ p.2 < 0 ∧ ¬(p.1 = 0 ∧ p.2 = -1)) ∨ (p.1 < 0 ∧ 0 ≤ p.2)}

/-- The decomposition `ℤ² = ℰ₁ ∪ ℰ₂ ∪ ℰ₃ ∪ ℰ₄` of equations (5.26) and (5.27) for a sum over all
pairs of integers: the pairs of natural numbers form the set `ℰ₁`, their images under
`(n, m) ↦ (-m - 1, -n - 1)` form the set `ℰ₃` of the pairs of negative integers, and
`ℰ₂ = {(0, -1)}`. -/
private theorem tsum_int_prod_le (B : ℤ × ℤ → ℝ≥0∞) :
    ∑' p : ℤ × ℤ, B p ≤
      ∑' q : ℕ × ℕ, B (q.1, q.2) + ∑' q : ℕ × ℕ, B (-(q.2 : ℤ) - 1, -(q.1 : ℤ) - 1) +
        B (0, -1) + ∑' p : ℤ × ℤ, mixedSignPairs.indicator B p := by
  -- the embeddings of `ℕ × ℕ` onto `ℰ₁` and onto `ℰ₃`
  obtain ⟨ι₁, hι₁⟩ : ∃ ι : ℕ × ℕ → ℤ × ℤ, ι = fun q ↦ ((q.1 : ℤ), (q.2 : ℤ)) := ⟨_, rfl⟩
  obtain ⟨ι₃, hι₃⟩ : ∃ ι : ℕ × ℕ → ℤ × ℤ, ι = fun q ↦ (-(q.2 : ℤ) - 1, -(q.1 : ℤ) - 1) :=
    ⟨_, rfl⟩
  have h₁ : Function.Injective ι₁ := fun q q' h ↦ by
    simp only [hι₁, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  have h₃ : Function.Injective ι₃ := fun q q' h ↦ by
    simp only [hι₃, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  -- every pair of integers belongs to one of the four sets
  have hcover : ∀ p : ℤ × ℤ, B p ≤ (range ι₁).indicator B p + (range ι₃).indicator B p +
      ({(0, -1)} : Set (ℤ × ℤ)).indicator B p + mixedSignPairs.indicator B p := by
    rintro ⟨n, m⟩
    rcases le_or_gt 0 n with hn | hn <;> rcases le_or_gt 0 m with hm | hm
    · have h : ((n, m) : ℤ × ℤ) ∈ range ι₁ :=
        ⟨(n.toNat, m.toNat), by simp [hι₁, hn, hm]⟩
      rw [indicator_of_mem h]
      exact le_add_right (le_add_right le_self_add)
    · by_cases h : n = 0 ∧ m = -1
      · obtain ⟨rfl, rfl⟩ := h
        rw [indicator_of_mem (mem_singleton _)]
        exact le_add_right le_add_self
      · have h' : ((n, m) : ℤ × ℤ) ∈ mixedSignPairs := Or.inl ⟨hn, hm, h⟩
        rw [indicator_of_mem h']
        exact le_add_self
    · have h' : ((n, m) : ℤ × ℤ) ∈ mixedSignPairs := Or.inr ⟨hn, hm⟩
      rw [indicator_of_mem h']
      exact le_add_self
    · have h : ((n, m) : ℤ × ℤ) ∈ range ι₃ :=
        ⟨((-m - 1).toNat, (-n - 1).toNat), by
          simp only [hι₃, Prod.mk.injEq]
          omega⟩
      rw [indicator_of_mem h]
      exact le_add_right (le_add_right le_add_self)
  calc ∑' p : ℤ × ℤ, B p
    _ ≤ ∑' p : ℤ × ℤ, ((range ι₁).indicator B p + (range ι₃).indicator B p +
          ({(0, -1)} : Set (ℤ × ℤ)).indicator B p + mixedSignPairs.indicator B p) :=
      tsum_le_tsum hcover
    _ = ∑' q : ℕ × ℕ, B (ι₁ q) + ∑' q : ℕ × ℕ, B (ι₃ q) + B (0, -1) +
          ∑' p : ℤ × ℤ, mixedSignPairs.indicator B p := by
      rw [tsum_add, tsum_add, tsum_add, ← tsum_subtype (range ι₁) B, ← tsum_subtype (range ι₃) B,
        ← tsum_subtype {((0 : ℤ), (-1 : ℤ))} B, tsum_range B h₁, tsum_range B h₃, tsum_singleton]
    _ = _ := by rw [hι₁, hι₃]

/-- The reduction to natural indices, see (5.26)-(5.30), for all `α ≤ 1` and all `0 ≤ l`: the sum
of `𝒳_{n,m}(l)` over all pairs of integers is at most twice the sum over all pairs of natural
numbers, up to `O(l)`. -/
theorem exists_forall_tsum_int_bandGapIntegral_le_of_le_one {α : ℝ} (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l →
      ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 ≤
        2 * ∑' p : ℕ × ℕ, bandGapIntegral α l p.1 p.2 + ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_indicator_bandGapIntegral_le_of_le_abs_sub hα₁ two_pos
  refine ⟨18 / π ^ 2 + max C 0, fun l hl ↦ ?_⟩
  -- the pairs of `ℰ₄`, see (5.28) and (5.29)
  have h₄ := hC l hl mixedSignPairs fun p hp x hx y hy ↦
    two_le_abs_sub_of_mem_decayingBand_of_mem_decayingGap hp hx hy
  -- the pair `(0, -1)`
  have h₂ : bandGapIntegral α l 0 (-1) ≤ ENNReal.ofReal (18 / π ^ 2 * l) := by
    refine (bandGapIntegral_zero_neg_one_le α hl).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 9 / π ^ 2 * Real.log (1 + l ^ 2)
      _ ≤ 9 / π ^ 2 * (2 * l) := by
        gcongr
        exact log_one_add_sq_le_two_mul hl
      _ = 18 / π ^ 2 * l := by ring
  have hadd : ENNReal.ofReal (18 / π ^ 2 * l) + ENNReal.ofReal (C * l) ≤
      ENNReal.ofReal ((18 / π ^ 2 + max C 0) * l) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (mul_nonneg (le_max_right C 0) hl)]
    gcongr
    exact le_max_left C 0
  calc ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2
    _ ≤ ∑' q : ℕ × ℕ, bandGapIntegral α l q.1 q.2 +
          ∑' q : ℕ × ℕ, bandGapIntegral α l (-(q.2 : ℤ) - 1) (-(q.1 : ℤ) - 1) +
          bandGapIntegral α l 0 (-1) +
          ∑' p : ℤ × ℤ, mixedSignPairs.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p :=
      tsum_int_prod_le fun p ↦ bandGapIntegral α l p.1 p.2
    _ ≤ ∑' q : ℕ × ℕ, bandGapIntegral α l q.1 q.2 + ∑' q : ℕ × ℕ, bandGapIntegral α l q.1 q.2 +
          ENNReal.ofReal (18 / π ^ 2 * l) + ENNReal.ofReal (C * l) := by
      -- the pairs of `ℰ₃`, see (5.30)
      refine add_le_add (add_le_add (add_le_add le_rfl (le_of_eq ?_)) h₂) h₄
      exact tsum_congr fun q ↦ bandGapIntegral_neg_sub_one α l q.1 q.2
    _ ≤ 2 * ∑' p : ℕ × ℕ, bandGapIntegral α l p.1 p.2 +
          ENNReal.ofReal ((18 / π ^ 2 + max C 0) * l) := by
      rw [two_mul, add_assoc]
      exact add_le_add le_rfl hadd

/-- The contributions of `ℰ₂`, `ℰ₃`, `ℰ₄`, see (5.26)-(5.30): the sum of `𝒳_{n,m}(l)` over all
pairs of integers is at most twice the sum over all pairs of natural numbers, up to `O(l)`. The
hypothesis `0 ≤ α` is not needed, and the estimate holds for all `0 ≤ l`, see
`exists_forall_tsum_int_bandGapIntegral_le_of_le_one`. -/
theorem exists_forall_tsum_int_bandGapIntegral_le {α : ℝ} (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 ≤
        2 * ∑' p : ℕ × ℕ, bandGapIntegral α l p.1 p.2 + ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_int_bandGapIntegral_le_of_le_one hα₁
  exact ⟨C, fun l hl ↦ hC l (zero_le_one.trans hl)⟩

/-! ### The distance of a band and a gap far away from the diagonal -/

/-- The partial sums `a_n(α)` are monotone in `n`. -/
private theorem monotone_bandSum (α : ℝ) : Monotone (bandSum α) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [bandSum_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- The partial sums `a_n(α)` increase by at least `(m - n) * m ^ (-α)` between `n` and `m`: the
sum of `k ^ (-α)` over `n < k ≤ m` has `m - n` terms, each of which is at least `m ^ (-α)`. -/
private theorem sub_mul_rpow_neg_le_bandSum_sub {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (h : n ≤ m) :
    ((m : ℝ) - n) * (m : ℝ) ^ (-α) ≤ bandSum α m - bandSum α n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h₁ : ((m : ℝ) - n) * ((m : ℝ) + 1) ^ (-α) ≤ ((m : ℝ) - n) * (m : ℝ) ^ (-α) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm₀
      · obtain rfl : n = 0 := Nat.le_zero.1 hm
        simp
      · have h₂ : (0 : ℝ) ≤ (m : ℝ) - n := sub_nonneg.2 (Nat.cast_le.2 hm)
        have h₃ : ((m : ℝ) + 1) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 hm₀) (by linarith) (neg_nonpos.2 hα)
        exact mul_le_mul_of_nonneg_left h₃ h₂
    rw [bandSum_succ]
    push_cast
    linarith

/-- **Estimate (5.34)**: for `n ≤ m` the distance `d_{n,m}` of the band `I_n` and the gap `J_m` is
at least `2 a_m - 2 a_{n+1} + ξ_{n+1}`, where `ξ_k = k ^ (-α)`. -/
theorem two_mul_bandSum_sub_add_rpow_le_bandGapDist (α : ℝ) {n m : ℕ} (h : n ≤ m) :
    2 * bandSum α m - 2 * bandSum α (n + 1) + ((n : ℝ) + 1) ^ (-α) ≤ bandGapDist α n m := by
  have h₁ : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  rw [bandGapDist_of_le α h, bandSum_succ, Nat.cast_add_one]
  linarith

/-- **Equation (5.37)**: for `m < n` the distance `d_{n,m}` of the band `I_n` and the gap `J_m` is
`2 a_n - 2 a_{m+1} = 2 a_n - 2 a_{m+2} + 2 ξ_{m+2}`, where `ξ_k = k ^ (-α)`. -/
theorem bandGapDist_eq_two_mul_bandSum_sub_add_rpow (α : ℝ) {n m : ℕ} (h : m < n) :
    bandGapDist α n m =
      2 * bandSum α n - 2 * bandSum α (m + 2) + 2 * ((m : ℝ) + 2) ^ (-α) := by
  have h₂ : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    push_cast
    ring
  rw [bandGapDist_of_lt α h, bandSum_succ α (m + 1), bandSum_succ α m, h₂, Nat.cast_add_one]
  ring

/-- The lower bound for the sum of `k ^ (-α)` over `N + 2 ≤ k ≤ N + ⌊t⌋` in estimate (5.35): for
`⌊t⌋ ≥ 2` this sum has `⌊t⌋ - 1 ≥ t / 4` terms, each of which is at least
`(N + ⌊t⌋) ^ (-α) ≥ (N + t) ^ (-α)`. -/
private theorem div_four_mul_rpow_neg_le_bandSum_sub {α : ℝ} (hα : 0 ≤ α) (N : ℕ) {t : ℝ}
    (ht : 2 ≤ ⌊t⌋₊) :
    t / 4 * ((N : ℝ) + t) ^ (-α) ≤ bandSum α (N + ⌊t⌋₊) - bandSum α (N + 1) := by
  have ht₀ : 0 ≤ t := (Nat.pos_of_floor_pos (by omega)).le
  have h₁ : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht₀
  have h₂ : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have h₃ : (2 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast ht
  have hS := sub_mul_rpow_neg_le_bandSum_sub hα (show N + 1 ≤ N + ⌊t⌋₊ by omega)
  push_cast at hS
  calc t / 4 * ((N : ℝ) + t) ^ (-α)
    _ ≤ ((⌊t⌋₊ : ℝ) - 1) * ((N : ℝ) + ⌊t⌋₊) ^ (-α) := by
      have h₄ : ((N : ℝ) + t) ^ (-α) ≤ ((N : ℝ) + ⌊t⌋₊) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.2 hα)
      exact mul_le_mul (by linarith) h₄ (Real.rpow_nonneg (by linarith) _) (by linarith)
    _ ≤ bandSum α (N + ⌊t⌋₊) - bandSum α (N + 1) := by
      convert hS using 2
      ring

/-- A natural number `n` with `⌊n ^ α⌋ ≥ 2` is at least `1`. -/
private theorem one_le_natCast_of_two_le_floor_rpow {α : ℝ} {n : ℕ}
    (hn : 2 ≤ ⌊(n : ℝ) ^ α⌋₊) : (1 : ℝ) ≤ n := by
  have hn₀ : n ≠ 0 := by
    rintro rfl
    have h := Nat.floor_le_floor (Real.zero_rpow_le_one α)
    rw [Nat.floor_one] at h
    rw [Nat.cast_zero] at hn
    omega
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hn₀

/-- **Estimate (5.35)**: if `⌊n ^ α⌋ ≥ 2` and `m ≥ n + n ^ α`, then
`2 a_m - 2 a_{n+1} + ξ_{n+1} ≥ 1 / 4 * 2 ^ (-α)`, where `ξ_k = k ^ (-α)`. The proof is the chain
of inequalities of (5.35): the left-hand side is at least the sum of `k ^ (-α)` over
`n + 2 ≤ k ≤ n + ⌊n ^ α⌋`, which is at least `(⌊n ^ α⌋ - 1) * (n + ⌊n ^ α⌋) ^ (-α)` and hence at
least `n ^ α / 4 * (n + n ^ α) ^ (-α) = 1 / 4 * (1 + 1 / n ^ (1 - α)) ^ (-α)`. -/
theorem one_div_four_mul_two_rpow_neg_le_two_mul_bandSum_sub_add_rpow {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {n m : ℕ} (hn : 2 ≤ ⌊(n : ℝ) ^ α⌋₊) (hm : (n : ℝ) + (n : ℝ) ^ α ≤ m) :
    1 / 4 * 2 ^ (-α) ≤ 2 * bandSum α m - 2 * bandSum α (n + 1) + ((n : ℝ) + 1) ^ (-α) := by
  have hn₁ : (1 : ℝ) ≤ n := one_le_natCast_of_two_le_floor_rpow hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hfl : ((⌊(n : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have hm' : n + ⌊(n : ℝ) ^ α⌋₊ ≤ m := by
    exact_mod_cast (show ((n + ⌊(n : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ m by push_cast; linarith)
  have hmono₁ : bandSum α (n + ⌊(n : ℝ) ^ α⌋₊) ≤ bandSum α m := monotone_bandSum α hm'
  have hmono₂ : bandSum α (n + 1) ≤ bandSum α (n + ⌊(n : ℝ) ^ α⌋₊) :=
    monotone_bandSum α (by omega)
  have hξ : 0 ≤ ((n : ℝ) + 1) ^ (-α) := by positivity
  -- the quotient `(n + n ^ α) / n = 1 + 1 / n ^ (1 - α)` lies in `(1, 2]`
  have hq : 1 / (n : ℝ) ^ (1 - α) ≤ 1 :=
    (div_le_one (by positivity)).2 (Real.one_le_rpow hn₁ (sub_nonneg.2 hα₁))
  have hq₀ : 0 < 1 / (n : ℝ) ^ (1 - α) := by positivity
  have hy : (n : ℝ) + (n : ℝ) ^ α = n * (1 + 1 / (n : ℝ) ^ (1 - α)) := by
    rw [Real.rpow_sub hn₀, Real.rpow_one]
    field_simp
  have hnn : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add hn₀, add_neg_cancel, Real.rpow_zero]
  calc 1 / 4 * 2 ^ (-α)
    _ ≤ 1 / 4 * (1 + 1 / (n : ℝ) ^ (1 - α)) ^ (-α) := by
      have h := Real.rpow_le_rpow_of_nonpos (by linarith)
        (show 1 + 1 / (n : ℝ) ^ (1 - α) ≤ 2 by linarith) (neg_nonpos.2 hα₀)
      linarith
    _ = (n : ℝ) ^ α / 4 * ((n : ℝ) + (n : ℝ) ^ α) ^ (-α) := by
      rw [hy, Real.mul_rpow hn₀.le (by linarith)]
      linear_combination (-(1 / 4) * (1 + 1 / (n : ℝ) ^ (1 - α)) ^ (-α)) * hnn
    _ ≤ bandSum α (n + ⌊(n : ℝ) ^ α⌋₊) - bandSum α (n + 1) :=
      div_four_mul_rpow_neg_le_bandSum_sub hα₀ n hn
    _ ≤ 2 * bandSum α m - 2 * bandSum α (n + 1) + ((n : ℝ) + 1) ^ (-α) := by linarith

/-- The analogue of estimate (5.35) for the pairs with `n > m + m ^ α + 1`: if `⌊m ^ α⌋ ≥ 2` and
`n ≥ m + m ^ α + 1`, then `2 a_n - 2 a_{m+2} + 2 ξ_{m+2} ≥ 1 / 4 * 3 ^ (-α)`, where
`ξ_k = k ^ (-α)`. Here the sum of `k ^ (-α)` over `m + 3 ≤ k ≤ m + 1 + ⌊m ^ α⌋` is at least
`m ^ α / 4 * (m + 1 + m ^ α) ^ (-α)`, and `m + 1 + m ^ α ≤ 3 * m`. -/
private theorem one_div_four_mul_three_rpow_neg_le_two_mul_bandSum_sub_add_rpow {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {n m : ℕ} (hm : 2 ≤ ⌊(m : ℝ) ^ α⌋₊)
    (hn : (m : ℝ) + (m : ℝ) ^ α + 1 ≤ n) :
    1 / 4 * 3 ^ (-α) ≤
      2 * bandSum α n - 2 * bandSum α (m + 2) + 2 * ((m : ℝ) + 2) ^ (-α) := by
  have hm₁ : (1 : ℝ) ≤ m := one_le_natCast_of_two_le_floor_rpow hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hfl : ((⌊(m : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (m : ℝ) ^ α := Nat.floor_le (by positivity)
  have hn' : m + 1 + ⌊(m : ℝ) ^ α⌋₊ ≤ n := by
    exact_mod_cast (show ((m + 1 + ⌊(m : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have hmono₁ : bandSum α (m + 1 + ⌊(m : ℝ) ^ α⌋₊) ≤ bandSum α n := monotone_bandSum α hn'
  have hmono₂ : bandSum α (m + 2) ≤ bandSum α (m + 1 + ⌊(m : ℝ) ^ α⌋₊) :=
    monotone_bandSum α (by omega)
  have hξ : 0 ≤ ((m : ℝ) + 2) ^ (-α) := by positivity
  have hle : (m : ℝ) ^ α ≤ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm₁ hα₁
  have hmm : (m : ℝ) ^ α * (m : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add hm₀, add_neg_cancel, Real.rpow_zero]
  calc 1 / 4 * 3 ^ (-α)
    _ = (m : ℝ) ^ α / 4 * (3 * (m : ℝ)) ^ (-α) := by
      rw [Real.mul_rpow (by norm_num) hm₀.le]
      linear_combination (-(1 / 4) * (3 : ℝ) ^ (-α)) * hmm
    _ ≤ (m : ℝ) ^ α / 4 * (((m + 1 : ℕ) : ℝ) + (m : ℝ) ^ α) ^ (-α) := by
      have h := Real.rpow_le_rpow_of_nonpos
        (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + (m : ℝ) ^ α by positivity)
        (show ((m + 1 : ℕ) : ℝ) + (m : ℝ) ^ α ≤ 3 * (m : ℝ) by push_cast; linarith)
        (neg_nonpos.2 hα₀)
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ bandSum α (m + 1 + ⌊(m : ℝ) ^ α⌋₊) - bandSum α (m + 2) :=
      div_four_mul_rpow_neg_le_bandSum_sub hα₀ (m + 1) hm
    _ ≤ 2 * bandSum α n - 2 * bandSum α (m + 2) + 2 * ((m : ℝ) + 2) ^ (-α) := by linarith

/-- **Estimates (5.34) to (5.37)**: for `0 ≤ α ≤ 1` there is a `δ > 0`, which only depends on `α`,
such that the distance `d_{n,m}` of the band `I_n` and the gap `J_m` is at least `δ` for all pairs
`(n, m)` far away from the diagonal. For `α > 0` one can take the minimum of `1 / 4 * 3 ^ (-α)`
and `(n₀ + 1) ^ (-α)`, where `n₀` is a natural number with `⌊n₀ ^ α⌋ ≥ 2`, and for `α = 0` one
can take `δ = 1`. -/
theorem exists_pos_forall_le_bandGapDist_of_mem_farPairs {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ farPairs α, δ ≤ bandGapDist α p.1 p.2 := by
  rcases hα₀.eq_or_lt with rfl | hα
  · -- for `α = 0` all bands and gaps have length `1`
    refine ⟨1, one_pos, ?_⟩
    rintro ⟨n, m⟩ hp
    rcases mem_farPairs.1 hp with h | h
    · dsimp only at h ⊢
      rw [Real.rpow_zero] at h
      have hnm : n + 1 < m := by exact_mod_cast h
      have h₁ := two_mul_bandSum_sub_add_rpow_le_bandGapDist 0 (show n ≤ m by omega)
      have h₂ := monotone_bandSum 0 hnm.le
      rw [neg_zero, Real.rpow_zero] at h₁
      linarith
    · dsimp only at h ⊢
      rw [Real.rpow_zero] at h
      have hmn : m + 1 + 1 < n := by exact_mod_cast h
      have h₂ := monotone_bandSum 0 (show m + 2 ≤ n by omega)
      rw [bandGapDist_eq_two_mul_bandSum_sub_add_rpow 0 (show m < n by omega), neg_zero,
        Real.rpow_zero]
      linarith
  · -- let `n₀` be a natural number with `⌊n₀ ^ α⌋ ≥ 2`
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 2 ≤ ⌊(n₀ : ℝ) ^ α⌋₊ := by
      refine ⟨⌈(2 : ℝ) ^ (1 / α)⌉₊, Nat.le_floor ?_⟩
      calc ((2 : ℕ) : ℝ) = ((2 : ℝ) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hα.ne', Real.rpow_one,
              Nat.cast_ofNat]
        _ ≤ ((⌈(2 : ℝ) ^ (1 / α)⌉₊ : ℕ) : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hα.le
    -- then `⌊n ^ α⌋ ≥ 2` for all `n ≥ n₀`
    have hfloor : ∀ n : ℕ, n₀ ≤ n → 2 ≤ ⌊(n : ℝ) ^ α⌋₊ := fun n hn ↦
      hn₀.trans (Nat.floor_le_floor
        (Real.rpow_le_rpow (Nat.cast_nonneg n₀) (Nat.cast_le.2 hn) hα.le))
    -- and `ξ_k ≥ (n₀ + 1) ^ (-α)` for all `1 ≤ k ≤ n₀ + 1`, see (5.36)
    have hsmall : ∀ k : ℕ, 0 < k → k ≤ n₀ + 1 → ((n₀ : ℝ) + 1) ^ (-α) ≤ (k : ℝ) ^ (-α) :=
      fun k hk₀ hk ↦ Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 hk₀) (by exact_mod_cast hk)
        (neg_nonpos.2 hα.le)
    have h32 : (3 : ℝ) ^ (-α) ≤ 2 ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos two_pos (by norm_num) (neg_nonpos.2 hα.le)
    refine ⟨min (1 / 4 * 3 ^ (-α)) (((n₀ : ℝ) + 1) ^ (-α)),
      lt_min (by positivity) (by positivity), ?_⟩
    rintro ⟨n, m⟩ hp
    rcases mem_farPairs.1 hp with h | h
    · -- the case `n + n ^ α < m`, see (5.34)
      dsimp only at h ⊢
      have hpow : (0 : ℝ) ≤ (n : ℝ) ^ α := by positivity
      have hnm : n < m := by exact_mod_cast (show (n : ℝ) < m by linarith)
      have h34 := two_mul_bandSum_sub_add_rpow_le_bandGapDist α hnm.le
      rcases le_or_gt n₀ n with hn | hn
      · -- estimate (5.35)
        have h35 := one_div_four_mul_two_rpow_neg_le_two_mul_bandSum_sub_add_rpow hα.le hα₁
          (hfloor n hn) h.le
        exact (min_le_left _ _).trans (by linarith)
      · -- estimate (5.36)
        have h36 := hsmall (n + 1) (by omega) (by omega)
        have hmono := monotone_bandSum α (Nat.succ_le_of_lt hnm)
        push_cast at h36
        exact (min_le_right _ _).trans (by linarith)
    · -- the case `m + m ^ α + 1 < n`, see (5.37)
      dsimp only at h ⊢
      have hpow : (0 : ℝ) ≤ (m : ℝ) ^ α := by positivity
      have hmn : m + 1 < n := by
        exact_mod_cast (show ((m + 1 : ℕ) : ℝ) < n by push_cast; linarith)
      rw [bandGapDist_eq_two_mul_bandSum_sub_add_rpow α (show m < n by omega)]
      rcases le_or_gt n₀ m with hm | hm
      · exact (min_le_left _ _).trans
          (one_div_four_mul_three_rpow_neg_le_two_mul_bandSum_sub_add_rpow hα.le hα₁
            (hfloor m hm) h.le)
      · have h36 := hsmall (m + 2) (by omega) (by omega)
        have hmono := monotone_bandSum α (show m + 2 ≤ n by omega)
        have hξ : 0 ≤ ((m : ℝ) + 2) ^ (-α) := by positivity
        push_cast at h36
        exact (min_le_right _ _).trans (by linarith)

/-! ### The pairs far away from the diagonal -/

/-- The contribution of the pairs far away from the diagonal, see (5.33)-(5.38): the sum of
`𝒳_{n,m}(l)` over the set `𝒜` of (5.33) is at most a constant multiple of `l`. -/
theorem exists_forall_tsum_farPairs_bandGapIntegral_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l →
      ∑' p : ℕ × ℕ, (farPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le_bandGapDist_of_mem_farPairs hα₀ hα₁
  obtain ⟨C, hC⟩ := exists_forall_tsum_indicator_bandGapIntegral_natCast_le_of_le_abs_sub hα₁ hδ
  exact ⟨C, fun l hl ↦ hC l hl (farPairs α) fun p hp x hx y hy ↦
    (h p hp).trans (bandGapDist_le_abs_sub hx hy)⟩

end EnhancedAreaLaws
