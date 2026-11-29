/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.TraceDefect
public import EnhancedAreaLaws.MainResults.PrintedStatements
public import EnhancedAreaLaws.SecondMainResult.BandGapDecomposition
public import EnhancedAreaLaws.SecondMainResult.IndexSets
public import EnhancedAreaLaws.SecondMainResult.LowerBound
public import EnhancedAreaLaws.SecondMainResult.Reduction
public import EnhancedAreaLaws.SecondMainResult.UpperBoundDiag
public import EnhancedAreaLaws.SecondMainResult.UpperBoundFar
public import EnhancedAreaLaws.SecondMainResult.UpperBoundNear

/-!
# The second main result: Theorem 3.2.2 (thesis, Chapter 5)

For the sets `Γ_α = ⋃ n, I_n` of Definition 3.2.1, `0 ≤ α ≤ 1`, whose bands `I_n` and gaps `J_n`
have the lengths `(|n| + 1) ^ (-α)`, Theorem 3.2.2 of the thesis determines the order of growth of
`tr |1_{Λᶜ} P_{Γ_α} 1_Λ|²`, `Λ = [-l, l]²`: it is `l ^ (1 / (1 - α)) log l` if `α < 1 / 2` and
`l ^ 2` if `1 / 2 ≤ α`. This file assembles the proof from the parts of Chapter 5:

* the corrected equation (5.2) of the erratum,
  `‖1_{Γᶜ} T_l 1_Γ‖₂² ≤ tr |1_{Λᶜ} P_Γ 1_Λ|² ≤ ‖1_{Γᶜ} T_l 1_Γ‖₂² + tr (T_l - T_l²)`
  (`SecondMainResult/Reduction.lean`), and Lemma 1 of the erratum for `p = 1`,
  `tr (T_l - T_l²) ≤ C l` (`FirstMainResult/TraceDefect.lean`);
* equation (5.4), `‖1_{Γ_αᶜ} T_l 1_{Γ_α}‖₂² = ∑ 𝒳_{n,m}(l)`
  (`SecondMainResult/BandGapDecomposition.lean`);
* Lemma 5.1.1, the lower bound (`SecondMainResult/LowerBound.lean`);
* Lemma 5.2.1, the upper bound, whose three parts (i)-(iii) are the estimates for the far pairs,
  the diagonal pairs and the near-diagonal pairs of bands and gaps
  (`SecondMainResult/UpperBoundFar.lean`, `UpperBoundDiag.lean`, `UpperBoundNear.lean`).

## Main statements

* `EnhancedAreaLaws.exists_forall_tsum_bandGapIntegral_le`: Lemma 5.2.1.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_two_sq_boxBoundaryOperator_decayingBandSet_le`,
  `EnhancedAreaLaws.exists_forall_le_eSchattenNorm_two_sq_boxBoundaryOperator_decayingBandSet`:
  the upper bound (for all `l ≥ 2`) and the lower bound (for large `l`) of Theorem 3.2.2.
* `EnhancedAreaLaws.anomalousEnhancement`: Theorem 3.2.2. No result from the literature is used:
  the bound of Leschke, Sobolev and Spitzer, which the erratum uses for `tr (T_l - T_l²) ≤ C l`,
  is replaced by a direct computation of this trace.
* `EnhancedAreaLaws.anomalousEnhancementTrace`: Theorem 3.2.2 as printed, with the trace of the
  operator `|1_{Λᶜ} P_{Γ_α} 1_Λ|²`.

## Implementation notes

For `α = 0` the set `Γ_α` is the periodic set `Γ` of the first main result, and the thesis refers
to Theorem 3.1.3 for this case (Remark 3.2.3 (i)); Lemma 5.1.1 and Lemma 5.2.1 are stated there
for `α ∈ ]0, 1]`. The formal proofs of the two lemmas include the case `α = 0`, so that
Theorem 3.2.2 depends neither on the first main result nor on the results from the literature
which are used in its proof.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal

namespace EnhancedAreaLaws

/-! ### The order of growth -/

theorem areaLawGrowth_nonneg {α l : ℝ} (hl : 1 ≤ l) : 0 ≤ areaLawGrowth α l := by
  unfold areaLawGrowth
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hl)
  · positivity

/-- The order of growth of Theorem 3.2.2 is at least linear. -/
theorem le_areaLawGrowth_div_log_two {α l : ℝ} (hα₀ : 0 ≤ α) (hl : 2 ≤ l) :
    l ≤ areaLawGrowth α l / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos zero_lt_two
    linarith
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  rw [le_div_iff₀ hlog2]
  unfold areaLawGrowth
  split_ifs with hα
  · have h1 : l ≤ l ^ (1 / (1 - α)) := by
      have he : 1 ≤ 1 / (1 - α) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      calc l = l ^ (1 : ℝ) := (Real.rpow_one l).symm
        _ ≤ l ^ (1 / (1 - α)) := Real.rpow_le_rpow_of_exponent_le hl1 he
    have h2 : Real.log 2 ≤ Real.log l := Real.log_le_log zero_lt_two hl
    exact mul_le_mul h1 h2 hlog2.le (Real.rpow_nonneg hl0 _)
  · calc l * Real.log 2 ≤ l * 1 := mul_le_mul_of_nonneg_left hlog2' hl0
      _ = l := mul_one l
      _ ≤ l ^ 2 := by nlinarith

/-! ### Lemma 5.2.1 -/

/-- **Lemma 5.2.1**: for `0 ≤ α ≤ 1` there is a constant `C` such that
`‖1_{Γ_α} T_l 1_{Γ_αᶜ}‖₂ ^ 2 = ∑ 𝒳_{n,m}(l) ≤ C l ^ (1 / (1 - α)) log l` if `α < 1 / 2`, and
`≤ C l ^ 2` if `1 / 2 ≤ α`, for all `l ≥ 2`. -/
theorem exists_forall_tsum_bandGapIntegral_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 ≤ ENNReal.ofReal (C * areaLawGrowth α l) := by
  obtain ⟨C₀, hC₀⟩ := exists_forall_tsum_int_bandGapIntegral_le hα₀ hα₁
  obtain ⟨C₁, hC₁⟩ := exists_forall_tsum_diagPairs_bandGapIntegral_le hα₀ hα₁
  obtain ⟨C₂, hC₂⟩ := exists_forall_tsum_nearPairs_bandGapIntegral_le hα₀ hα₁
  obtain ⟨C₃, hC₃⟩ := exists_forall_tsum_farPairs_bandGapIntegral_le hα₀ hα₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * (|C₁| + |C₂| + |C₃| / Real.log 2) + |C₀| / Real.log 2, by positivity,
    fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hg := areaLawGrowth_nonneg (α := α) hl1
  have hlg := le_areaLawGrowth_div_log_two hα₀ hl
  have hmono : ∀ {C : ℝ}, ENNReal.ofReal (C * l) ≤
      ENNReal.ofReal (|C| / Real.log 2 * areaLawGrowth α l) := fun {C} ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    calc C * l ≤ |C| * l := mul_le_mul_of_nonneg_right (le_abs_self C) hl0
      _ ≤ |C| * (areaLawGrowth α l / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlg (abs_nonneg C)
      _ = |C| / Real.log 2 * areaLawGrowth α l := by ring
  have habs : ∀ {C : ℝ}, ENNReal.ofReal (C * areaLawGrowth α l) ≤
      ENNReal.ofReal (|C| * areaLawGrowth α l) := fun {C} ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hg)
  refine (hC₀ l hl1).trans ?_
  rw [tsum_bandGapIntegral_eq_add]
  have h1 := (hC₁ l hl).trans habs
  have h2 := (hC₂ l hl).trans habs
  have h3 := (hC₃ l hl0).trans hmono
  refine (add_le_add (mul_le_mul' le_rfl (add_le_add (add_le_add h1 h2) h3)) hmono).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ### Theorem 3.2.2 -/

/-- The upper bound of Theorem 3.2.2: `tr |1_{Λᶜ} P_{Γ_α} 1_Λ|² ≤ C l ^ (1 / (1 - α)) log l` if
`α < 1 / 2`, and `≤ C l ^ 2` if `1 / 2 ≤ α`, for all `l ≥ 2`, where `Λ = [-l, l]²`. By the
corrected equation (5.2) this follows from Lemma 5.2.1 and Lemma 1 of the erratum. -/
theorem exists_forall_eSchattenNorm_two_sq_boxBoundaryOperator_decayingBandSet_le {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      (boxBoundaryOperator one_pos (measurableSet_decayingBandSet α) l).eSchattenNorm 2 ^ 2 ≤
        ENNReal.ofReal (C * areaLawGrowth α l) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_tsum_bandGapIntegral_le hα₀ hα₁
  obtain ⟨C₂, hC₂⟩ := traceDefectBound
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + C₂ / Real.log 2, by positivity, fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hg := areaLawGrowth_nonneg (α := α) hl1
  have hlg := le_areaLawGrowth_div_log_two hα₀ hl
  refine (eSchattenNorm_two_sq_boxBoundaryOperator_le one_pos
    (measurableSet_decayingBandSet α) l).trans ?_
  rw [eSchattenNorm_two_sq_bandBoundaryOperator_decayingBandSet hα₁ hl0, add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (hC₁ l hl) ((hC₂ l hl1).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (C₂ : ℝ) * l ≤ C₂ * (areaLawGrowth α l / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlg C₂.coe_nonneg
    _ = C₂ / Real.log 2 * areaLawGrowth α l := by ring

/-- The lower bound of Theorem 3.2.2: `tr |1_{Λᶜ} P_{Γ_α} 1_Λ|² ≥ C l ^ (1 / (1 - α)) log l` if
`α < 1 / 2`, and `≥ C l ^ 2` if `1 / 2 ≤ α`, for all sufficiently large `l`, with `C > 0`. By the
corrected equation (5.2) this follows from Lemma 5.1.1. -/
theorem exists_forall_le_eSchattenNorm_two_sq_boxBoundaryOperator_decayingBandSet {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ l₀ C : ℝ, 0 < C ∧ ∀ l : ℝ, l₀ ≤ l →
      ENNReal.ofReal (C * areaLawGrowth α l) ≤
        (boxBoundaryOperator one_pos (measurableSet_decayingBandSet α) l).eSchattenNorm 2 ^ 2 := by
  obtain ⟨l₀, C, hC0, hC⟩ := exists_forall_le_tsum_bandGapIntegral hα₀ hα₁
  refine ⟨max l₀ 0, C, hC0, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := (le_max_right _ _).trans hl
  refine le_trans ?_ (eSchattenNorm_two_sq_bandBoundaryOperator_le one_pos
    (measurableSet_decayingBandSet α) l)
  rw [eSchattenNorm_two_sq_bandBoundaryOperator_decayingBandSet hα₁ hl0]
  exact hC l ((le_max_left _ _).trans hl)

/-- **Theorem 3.2.2**: for the sets `Γ_α`, `α ∈ [0, 1]`, and `B = 1`,
`tr |1_{ℝ² \ [-l,l]²} P_{Γ_α} 1_{[-l,l]²}|²` is of the order `l ^ (1 / (1 - α)) log l` if
`α < 1 / 2` and of the order `l ^ 2` if `1 / 2 ≤ α`, as `l → ∞`. The proof does not use any result
from the literature. -/
theorem anomalousEnhancement : AnomalousEnhancement := by
  intro α hα
  obtain ⟨hα₀, hα₁⟩ := hα
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_forall_eSchattenNorm_two_sq_boxBoundaryOperator_decayingBandSet_le hα₀ hα₁
  obtain ⟨l₀, C₂, hC₂0, hC₂⟩ :=
    exists_forall_le_eSchattenNorm_two_sq_boxBoundaryOperator_decayingBandSet hα₀ hα₁
  change (fun l : ℝ ↦ ((boxBoundaryOperator one_pos (measurableSet_decayingBandSet α)
    l).eSchattenNorm 2 ^ 2).toReal) =Θ[atTop] areaLawGrowth α
  refine ⟨IsBigO.of_bound C₁ ?_, IsBigO.of_bound (1 / C₂) ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with l hl
    have hg := areaLawGrowth_nonneg (α := α) (by linarith : (1 : ℝ) ≤ l)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hg]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁0 hg) (hC₁ l hl)
  · filter_upwards [eventually_ge_atTop (max l₀ 2)] with l hl
    have hl2 : 2 ≤ l := (le_max_right _ _).trans hl
    have hg := areaLawGrowth_nonneg (α := α) (by linarith : (1 : ℝ) ≤ l)
    have hfin : (boxBoundaryOperator one_pos (measurableSet_decayingBandSet α)
        l).eSchattenNorm 2 ^ 2 ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC₁ l hl2)
    have h := (ENNReal.ofReal_le_iff_le_toReal hfin).1 (hC₂ l ((le_max_left _ _).trans hl))
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hg, one_div,
      inv_mul_eq_div, le_div_iff₀ hC₂0, mul_comm]
    exact h

/-- **Theorem 3.2.2** as printed: for the sets `Γ_α`, `α ∈ [0, 1]`, and `B = 1`, the trace
`tr |1_{ℝ² \ [-l,l]²} P_{Γ_α} 1_{[-l,l]²}|²` of the positive operator
`|1_{ℝ² \ [-l,l]²} P_{Γ_α} 1_{[-l,l]²}|²` is of the order `l ^ (1 / (1 - α)) log l` if
`α < 1 / 2` and of the order `l ^ 2` if `1 / 2 ≤ α`, as `l → ∞`. -/
theorem anomalousEnhancementTrace : AnomalousEnhancementTrace :=
  anomalousEnhancementTrace_iff.mpr anomalousEnhancement

end EnhancedAreaLaws
