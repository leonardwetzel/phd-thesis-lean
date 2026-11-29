/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Positive
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLMSum

/-!
# Operators on `L²` cut into blocks by indicator functions

Let `S i` be pairwise disjoint measurable sets, and let `1_s` denote the operator
`MeasureTheory.Lp.indicatorCLM` of multiplication by the indicator function of a measurable set
`s`. On `L²`, the operators `1_{S i}` are orthogonal projections with mutually orthogonal ranges.
They cut an operator `X` on `L²` into the blocks `1_{S i} X 1_{S j}`. This file compares the
Hilbert-Schmidt norm, the trace norm and the operator norm of `X` with those of its pieces.

## Main statements

* `MeasureTheory.Lp.tsum_eNorm_sq_indicatorCLM_apply`: for a function `f` in `L²` and countably
  many sets, `∑ i, ‖1_{S i} f‖ ^ 2 = ‖1_{⋃ i, S i} f‖ ^ 2`.
* `MeasureTheory.Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le`: cutting off does not
  increase Schatten norms, `‖1_s X 1_t‖_p ≤ ‖X‖_p`.
* `MeasureTheory.Lp.tsum_eSchattenNorm_two_sq_indicatorCLM_comp`,
  `MeasureTheory.Lp.tsum_eSchattenNorm_two_sq_comp_indicatorCLM`: squared Hilbert-Schmidt norms
  add up over countably many sets, `∑ i, ‖1_{S i} X‖₂ ^ 2 = ‖1_{⋃ i, S i} X‖₂ ^ 2` and
  `∑ i, ‖X 1_{S i}‖₂ ^ 2 = ‖X 1_{⋃ i, S i}‖₂ ^ 2`.
* `MeasureTheory.Lp.tsum_eSchattenNorm_one_indicatorCLM_comp_comp_indicatorCLM_le`: the pinching
  inequality `∑ i, ‖1_{S i} Δ 1_{S i}‖₁ ≤ ‖Δ‖₁` for the trace norm of a positive operator `Δ`.
* `MeasureTheory.Lp.norm_sum_indicatorCLM_comp_comp_indicatorCLM_le`,
  `MeasureTheory.Lp.norm_tsum_indicatorCLM_comp_comp_indicatorCLM_le`: the operator norm of a
  block-diagonal sum `∑ i, 1_{S i} R_i 1_{S i}` is at most `c` if `‖R_i‖ ≤ c` for all `i`.
-/

public section

open scoped ENNReal NNReal InnerProduct Function

namespace MeasureTheory.Lp

variable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  {S : ι → Set α}

/-! ### Functions in `L²` cut into pieces -/

section Apply

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- For countably many pairwise disjoint measurable sets `S i` and a function `f` in `L²`, the
squared norms of the functions `(S i).indicator f` add up to the squared norm of
`(⋃ i, S i).indicator f`. -/
theorem tsum_eNorm_sq_indicatorCLM_apply [Countable ι] (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (f : Lp E 2 μ) :
    ∑' i, ‖indicatorCLM 𝕜 2 μ (hS i) f‖ₑ ^ 2 = ‖indicatorCLM 𝕜 2 μ (.iUnion hS) f‖ₑ ^ 2 := by
  simp_rw [eNorm_sq_indicatorCLM_apply]
  exact (lintegral_iUnion hS hd _).symm

/-- For finitely many pairwise disjoint measurable sets `S i` and a function `f` in `L²`, the
squared norms of the functions `(S i).indicator f` add up to the squared norm of
`(⋃ i ∈ t, S i).indicator f`. -/
theorem sum_eNorm_sq_indicatorCLM_apply (hS : ∀ i, MeasurableSet (S i)) (t : Finset ι)
    (hd : (t : Set ι).PairwiseDisjoint S) (f : Lp E 2 μ) :
    ∑ i ∈ t, ‖indicatorCLM 𝕜 2 μ (hS i) f‖ₑ ^ 2 =
      ‖indicatorCLM 𝕜 2 μ (t.measurableSet_biUnion fun i _ ↦ hS i) f‖ₑ ^ 2 := by
  simp_rw [eNorm_sq_indicatorCLM_apply]
  exact (lintegral_biUnion_finset hd (fun i _ ↦ hS i) _).symm

/-- The Pythagorean theorem for functions in `L²` which vanish outside of pairwise disjoint
measurable sets `S i`: the squared norm of `∑ i ∈ t, (S i).indicator (g i)` is the sum of the
squared norms of the functions `(S i).indicator (g i)`. -/
theorem eNorm_sq_sum_indicatorCLM_apply (hS : ∀ i, MeasurableSet (S i)) (t : Finset ι)
    (hd : (t : Set ι).PairwiseDisjoint S) (g : ι → Lp E 2 μ) :
    ‖∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) (g i)‖ₑ ^ 2 =
      ∑ i ∈ t, ‖indicatorCLM 𝕜 2 μ (hS i) (g i)‖ₑ ^ 2 := by
  -- multiplication by the indicator function of `S j` singles out the `j`-th summand
  have h (j : ι) (hj : j ∈ t) :
      indicatorCLM 𝕜 2 μ (hS j) (∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) (g i)) =
        indicatorCLM 𝕜 2 μ (hS j) (g j) := by
    rw [map_sum]
    refine (Finset.sum_eq_single_of_mem j hj fun i hi hij ↦ ?_).trans ?_
    · exact DFunLike.congr_fun
        (indicatorCLM_comp_indicatorCLM_of_disjoint 𝕜 (hS j) (hS i) (hd hj hi hij.symm)) (g i)
    · exact DFunLike.congr_fun (isIdempotentElem_indicatorCLM 𝕜 (hS j)) (g j)
  -- hence the sum is fixed by multiplication by the indicator function of `⋃ j ∈ t, S j`
  have hsum : indicatorCLM 𝕜 2 μ (t.measurableSet_biUnion fun i _ ↦ hS i)
      (∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) (g i)) = ∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) (g i) := by
    rw [← sum_indicatorCLM 𝕜 hS t hd, sum_apply]
    exact Finset.sum_congr rfl h
  rw [← hsum, ← sum_eNorm_sq_indicatorCLM_apply 𝕜 hS t hd]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]

end Apply

/-! ### Cutting off does not increase Schatten norms -/

section Cutoff

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H] {q : ℝ≥0∞} [Fact (1 ≤ q)] {s : Set α}

variable (𝕜) in
/-- The operator norm of `indicatorCLM 𝕜 q μ hs` is at most `1`, as an inequality in `ℝ≥0∞`. -/
private theorem eNorm_indicatorCLM_le (hs : MeasurableSet s) :
    ‖(indicatorCLM 𝕜 q μ hs : Lp E q μ →L[𝕜] Lp E q μ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.mpr (norm_indicatorCLM_le 𝕜 hs)

/-- Multiplying an operator `X` with values in `Lp` by an indicator function from the left does not
increase its Schatten norms: `‖1_s X‖_p ≤ ‖X‖_p`, where `1_s` denotes multiplication by the
indicator function of `s`. -/
theorem eSchattenNorm_indicatorCLM_comp_le (hs : MeasurableSet s) (X : H →L[𝕜] Lp E q μ)
    (p : ℝ≥0∞) : (indicatorCLM 𝕜 q μ hs ∘L X).eSchattenNorm p ≤ X.eSchattenNorm p :=
  (ContinuousLinearMap.eSchattenNorm_comp_le_left _ X p).trans <|
    mul_le_of_le_one_left' (eNorm_indicatorCLM_le 𝕜 hs)

/-- Multiplying an operator `X` defined on `Lp` by an indicator function from the right does not
increase its Schatten norms: `‖X 1_s‖_p ≤ ‖X‖_p`, where `1_s` denotes multiplication by the
indicator function of `s`. -/
theorem eSchattenNorm_comp_indicatorCLM_le (hs : MeasurableSet s) (X : Lp E q μ →L[𝕜] H)
    (p : ℝ≥0∞) : (X ∘L indicatorCLM 𝕜 q μ hs).eSchattenNorm p ≤ X.eSchattenNorm p :=
  (ContinuousLinearMap.eSchattenNorm_comp_le_right X _ p).trans <|
    mul_le_of_le_one_right' (eNorm_indicatorCLM_le 𝕜 hs)

/-- Cutting off an operator `X` between `Lp` spaces by indicator functions from both sides does
not increase its Schatten norms: `‖1_s X 1_t‖_p ≤ ‖X‖_p`, where `1_s` denotes multiplication by
the indicator function of `s`. -/
theorem eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le {β F : Type*}
    {mβ : MeasurableSpace β} {ν : Measure β} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℝ≥0∞}
    [Fact (1 ≤ r)] {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (X : Lp F r ν →L[𝕜] Lp E q μ) (p : ℝ≥0∞) :
    (indicatorCLM 𝕜 q μ hs ∘L X ∘L indicatorCLM 𝕜 r ν ht).eSchattenNorm p ≤ X.eSchattenNorm p :=
  (eSchattenNorm_indicatorCLM_comp_le hs _ p).trans (eSchattenNorm_comp_indicatorCLM_le ht X p)

end Cutoff

/-! ### Hilbert-Schmidt norms -/

section HilbertSchmidt

variable {𝕜 H : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For countably many pairwise disjoint measurable sets `S i` and an operator `X` with values in
`L²`, the squared Hilbert-Schmidt norms of the operators `1_{S i} X` add up to the squared
Hilbert-Schmidt norm of `1_{⋃ i, S i} X`, where `1_s` denotes multiplication by the indicator
function of `s`. -/
theorem tsum_eSchattenNorm_two_sq_indicatorCLM_comp [Countable ι] (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (X : H →L[𝕜] Lp E 2 μ) :
    ∑' i, (indicatorCLM 𝕜 2 μ (hS i) ∘L X).eSchattenNorm 2 ^ 2 =
      (indicatorCLM 𝕜 2 μ (.iUnion hS) ∘L X).eSchattenNorm 2 ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  simp_rw [ContinuousLinearMap.eSchattenNorm_two_sq _ b]
  rw [tsum_comm]
  exact tsum_congr fun k ↦ tsum_eNorm_sq_indicatorCLM_apply 𝕜 hS hd (X (b k))

/-- For countably many pairwise disjoint measurable sets `S i` and an operator `X` defined on
`L²`, the squared Hilbert-Schmidt norms of the operators `X 1_{S i}` add up to the squared
Hilbert-Schmidt norm of `X 1_{⋃ i, S i}`, where `1_s` denotes multiplication by the indicator
function of `s`. -/
theorem tsum_eSchattenNorm_two_sq_comp_indicatorCLM [Countable ι] (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (X : Lp E 2 μ →L[𝕜] H) :
    ∑' i, (X ∘L indicatorCLM 𝕜 2 μ (hS i)).eSchattenNorm 2 ^ 2 =
      (X ∘L indicatorCLM 𝕜 2 μ (.iUnion hS)).eSchattenNorm 2 ^ 2 := by
  have h {s : Set α} (hs : MeasurableSet s) :
      (X ∘L indicatorCLM 𝕜 2 μ hs).eSchattenNorm 2 =
        (indicatorCLM 𝕜 2 μ hs ∘L X†).eSchattenNorm 2 := by
    rw [← ContinuousLinearMap.eSchattenNorm_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_indicatorCLM]
  simp_rw [h]
  exact tsum_eSchattenNorm_two_sq_indicatorCLM_comp hS hd (X†)

/-- For countably many pairwise disjoint measurable sets `S i` and an operator `X` with values in
`L²`, `∑ i, ‖1_{S i} X‖₂ ^ 2 ≤ ‖X‖₂ ^ 2`, where `1_s` denotes multiplication by the indicator
function of `s`. -/
theorem tsum_eSchattenNorm_two_sq_indicatorCLM_comp_le [Countable ι]
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) (X : H →L[𝕜] Lp E 2 μ) :
    ∑' i, (indicatorCLM 𝕜 2 μ (hS i) ∘L X).eSchattenNorm 2 ^ 2 ≤ X.eSchattenNorm 2 ^ 2 := by
  rw [tsum_eSchattenNorm_two_sq_indicatorCLM_comp hS hd X]
  gcongr
  exact eSchattenNorm_indicatorCLM_comp_le _ X 2

/-- For countably many pairwise disjoint measurable sets `S i` and an operator `X` defined on
`L²`, `∑ i, ‖X 1_{S i}‖₂ ^ 2 ≤ ‖X‖₂ ^ 2`, where `1_s` denotes multiplication by the indicator
function of `s`. -/
theorem tsum_eSchattenNorm_two_sq_comp_indicatorCLM_le [Countable ι]
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) (X : Lp E 2 μ →L[𝕜] H) :
    ∑' i, (X ∘L indicatorCLM 𝕜 2 μ (hS i)).eSchattenNorm 2 ^ 2 ≤ X.eSchattenNorm 2 ^ 2 := by
  rw [tsum_eSchattenNorm_two_sq_comp_indicatorCLM hS hd X]
  gcongr
  exact eSchattenNorm_comp_indicatorCLM_le _ X 2

end HilbertSchmidt

/-! ### The trace norm of the diagonal blocks of a positive operator -/

section Pinching

variable [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For countably many pairwise disjoint measurable sets `S i` and a positive operator `Δ` on a
complex `L²` space, the trace norms of the diagonal blocks `1_{S i} Δ 1_{S i}` add up to the trace
norm of `1_{⋃ i, S i} Δ 1_{⋃ i, S i}`, where `1_s` denotes multiplication by the indicator function
of `s`. -/
theorem tsum_eSchattenNorm_one_indicatorCLM_comp_comp_indicatorCLM [Countable ι]
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    {Δ : Lp E 2 μ →L[ℂ] Lp E 2 μ} (hΔ : Δ.IsPositive) :
    ∑' i, (indicatorCLM ℂ 2 μ (hS i) ∘L Δ ∘L indicatorCLM ℂ 2 μ (hS i)).eSchattenNorm 1 =
      (indicatorCLM ℂ 2 μ (.iUnion hS) ∘L Δ ∘L
        indicatorCLM ℂ 2 μ (.iUnion hS)).eSchattenNorm 1 := by
  obtain ⟨G, rfl⟩ := hΔ.exists_adjoint_comp_self_eq
  -- the trace norm of `1_s G† G 1_s` is the squared Hilbert-Schmidt norm of `G 1_s`
  have h {s : Set α} (hs : MeasurableSet s) :
      (indicatorCLM ℂ 2 μ hs ∘L (G† ∘L G) ∘L indicatorCLM ℂ 2 μ hs).eSchattenNorm 1 =
        (G ∘L indicatorCLM ℂ 2 μ hs).eSchattenNorm 2 ^ 2 := by
    rw [← ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self,
      ContinuousLinearMap.adjoint_comp, adjoint_indicatorCLM]
    rfl
  simp_rw [h]
  exact tsum_eSchattenNorm_two_sq_comp_indicatorCLM hS hd G

/-- The **pinching inequality** for the trace norm of a positive operator `Δ` on a complex `L²`
space: for countably many pairwise disjoint measurable sets `S i`,
`∑ i, ‖1_{S i} Δ 1_{S i}‖₁ ≤ ‖Δ‖₁`, where `1_s` denotes multiplication by the indicator function
of `s`. -/
theorem tsum_eSchattenNorm_one_indicatorCLM_comp_comp_indicatorCLM_le [Countable ι]
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    {Δ : Lp E 2 μ →L[ℂ] Lp E 2 μ} (hΔ : Δ.IsPositive) :
    ∑' i, (indicatorCLM ℂ 2 μ (hS i) ∘L Δ ∘L indicatorCLM ℂ 2 μ (hS i)).eSchattenNorm 1 ≤
      Δ.eSchattenNorm 1 :=
  (tsum_eSchattenNorm_one_indicatorCLM_comp_comp_indicatorCLM hS hd hΔ).trans_le
    (eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le _ _ Δ 1)

end Pinching

/-! ### Block-diagonal operators -/

section BlockDiagonal

/-- Blocks which belong to disjoint sets annihilate each other: `(1_s X 1_s) (1_t Y 1_t) = 0` if
`s` and `t` are disjoint, where `1_s` denotes multiplication by the indicator function of `s`. -/
theorem indicatorCLM_comp_comp_indicatorCLM_comp_eq_zero {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : Disjoint s t) (X Y : Lp E q μ →L[𝕜] Lp E q μ) :
    (indicatorCLM 𝕜 q μ hs ∘L X ∘L indicatorCLM 𝕜 q μ hs) ∘L
      (indicatorCLM 𝕜 q μ ht ∘L Y ∘L indicatorCLM 𝕜 q μ ht) = 0 := by
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (indicatorCLM 𝕜 q μ hs) (indicatorCLM 𝕜 q μ ht),
    indicatorCLM_comp_indicatorCLM_of_disjoint 𝕜 hs ht hst, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- The operator norm of a finite block-diagonal sum: for pairwise disjoint measurable sets `S i`
and operators `R i` on `L²` with `‖R i‖ ≤ c`, the operator `∑ i ∈ t, 1_{S i} (R i) 1_{S i}` has
norm at most `c`, where `1_s` denotes multiplication by the indicator function of `s`. -/
theorem norm_sum_indicatorCLM_comp_comp_indicatorCLM_le (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (t : Finset ι) {R : ι → Lp E 2 μ →L[𝕜] Lp E 2 μ} {c : ℝ}
    (hc : 0 ≤ c) (hR : ∀ i ∈ t, ‖R i‖ ≤ c) :
    ‖∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) ∘L R i ∘L indicatorCLM 𝕜 2 μ (hS i)‖ ≤ c := by
  have hdt : (t : Set ι).PairwiseDisjoint S := hd.pairwiseDisjoint _
  lift c to ℝ≥0 using hc
  rw [← coe_nnNorm, NNReal.coe_le_coe]
  refine ContinuousLinearMap.opNNNorm_le_bound _ c fun f ↦ ?_
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ← ENNReal.pow_le_pow_left_iff two_ne_zero]
  calc ‖(∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) ∘L R i ∘L indicatorCLM 𝕜 2 μ (hS i)) f‖ₑ ^ 2
    _ = ∑ i ∈ t, ‖indicatorCLM 𝕜 2 μ (hS i) (R i (indicatorCLM 𝕜 2 μ (hS i) f))‖ₑ ^ 2 := by
      rw [sum_apply]
      exact eNorm_sq_sum_indicatorCLM_apply 𝕜 hS t hdt fun i ↦ R i (indicatorCLM 𝕜 2 μ (hS i) f)
    _ ≤ ∑ i ∈ t, (c * ‖indicatorCLM 𝕜 2 μ (hS i) f‖ₑ) ^ 2 := by
      gcongr with i hi
      exact (eNorm_le_iff_norm_le.mpr (norm_indicatorCLM_apply_le 𝕜 _ _)).trans
        ((R i).le_of_opENorm_le (eNorm_le_coe.mpr (hR i hi)) _)
    _ = c ^ 2 * ‖indicatorCLM 𝕜 2 μ (t.measurableSet_biUnion fun i _ ↦ hS i) f‖ₑ ^ 2 := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, sum_eNorm_sq_indicatorCLM_apply 𝕜 hS t hdt]
    _ ≤ (c * ‖f‖ₑ) ^ 2 := by
      rw [mul_pow]
      gcongr
      exact eNorm_le_iff_norm_le.mpr (norm_indicatorCLM_apply_le 𝕜 _ f)

/-- The operator norm of an infinite block-diagonal sum: for pairwise disjoint measurable sets
`S i` and operators `R i` on `L²` with `‖R i‖ ≤ c`, the operator `∑' i, 1_{S i} (R i) 1_{S i}` has
norm at most `c`, where `1_s` denotes multiplication by the indicator function of `s`. The series
is taken in operator norm; its sum is `0` if the family is not summable. -/
theorem norm_tsum_indicatorCLM_comp_comp_indicatorCLM_le (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) {R : ι → Lp E 2 μ →L[𝕜] Lp E 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ i, ‖R i‖ ≤ c) :
    ‖∑' i, indicatorCLM 𝕜 2 μ (hS i) ∘L R i ∘L indicatorCLM 𝕜 2 μ (hS i)‖ ≤ c := by
  by_cases h : Summable fun i ↦ indicatorCLM 𝕜 2 μ (hS i) ∘L R i ∘L indicatorCLM 𝕜 2 μ (hS i)
  · exact le_of_tendsto' h.hasSum.norm fun t ↦
      norm_sum_indicatorCLM_comp_comp_indicatorCLM_le hS hd t hc fun i _ ↦ hR i
  · rwa [tsum_eq_zero_of_not_summable h, _root_.norm_zero]

end BlockDiagonal

end MeasureTheory.Lp
