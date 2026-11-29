/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.OrthogonalSum
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLM

/-!
# Additivity of multiplication by indicator functions on `Lp`

Let `S i` be pairwise disjoint measurable sets. The operators `MeasureTheory.Lp.indicatorCLM` of
multiplication by the indicator functions of the sets `S i` add up to the operator of
multiplication by the indicator function of their union: as an identity of operators on `Lp` for
finitely many sets, and in the strong operator topology on `L²` for countably many sets. For
countably many sets, the series does not converge in operator norm in general.

On `L²`, these operators have mutually orthogonal ranges. Hence the Schatten norms of an operator
`X` with values in `L²` satisfy `‖1_{⋃ i, S i} X‖_q ^ q ≤ ∑ i, ‖1_{S i} X‖_q ^ q` for every
exponent `0 < q ≤ 2`, where `1_s` denotes multiplication by the indicator function of `s`. The
exponent is written as `q = 2 * p` with `0 < p ≤ 1`.

## Main statements

* `MeasureTheory.Lp.sum_indicatorCLM`: finite additivity on `Lp`.
* `MeasureTheory.Lp.hasSum_indicatorCLM_apply`: countable additivity on `L²` in the strong operator
  topology.
* `MeasureTheory.Lp.eSchattenNorm_rpow_indicatorCLM_iUnion_comp_le`,
  `MeasureTheory.Lp.eSchattenNorm_rpow_comp_indicatorCLM_iUnion_le`: the inequality for Schatten
  norms, with the multiplication operators to the left and to the right of `X`, respectively.
-/

public section

open Set
open scoped ENNReal InnerProduct Function

namespace MeasureTheory.Lp

variable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  {S : ι → Set α}

section NormedRing

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The sum of the multiplication operators by the indicator functions of finitely many pairwise
disjoint measurable sets is the multiplication operator by the indicator function of their
union. -/
theorem sum_indicatorCLM (hS : ∀ i, MeasurableSet (S i)) (t : Finset ι)
    (hd : (t : Set ι).PairwiseDisjoint S) :
    ∑ i ∈ t, (indicatorCLM 𝕜 p μ (hS i) : Lp E p μ →L[𝕜] Lp E p μ) =
      indicatorCLM 𝕜 p μ (t.measurableSet_biUnion fun i _ ↦ hS i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem (Finset.mem_coe.not.2 ha)] at hd
    rw [Finset.sum_insert ha, ih hd.1,
      ← indicatorCLM_union 𝕜 (hS a) _ (disjoint_iUnion₂_right.2 hd.2)]
    exact indicatorCLM_congr_set 𝕜 _ _ (.of_eq (Finset.set_biUnion_insert a t S).symm)

/-- For countably many pairwise disjoint measurable sets `S i`, the multiplication operators on
`L²` by the indicator functions of the sets `S i` sum to the multiplication operator by the
indicator function of `⋃ i, S i` in the strong operator topology. -/
theorem hasSum_indicatorCLM_apply [Countable ι] (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (f : Lp E 2 μ) :
    HasSum (fun i ↦ indicatorCLM 𝕜 2 μ (hS i) f) (indicatorCLM 𝕜 2 μ (.iUnion hS) f) := by
  have hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := (Lp.memLp f).integrable_norm_pow two_ne_zero
  -- the squared distance between the partial sum over `t` and the limit is a tail of the series
  -- `∑ i, ∫ x in S i, ‖f x‖ ^ 2 ∂μ`
  have key (t : Finset ι) :
      ‖∑ i ∈ t, indicatorCLM 𝕜 2 μ (hS i) f - indicatorCLM 𝕜 2 μ (.iUnion hS) f‖ ^ 2 =
        ∑' i : {i // i ∉ t}, ∫ x in S i, ‖f x‖ ^ 2 ∂μ := by
    have ht : MeasurableSet (⋃ i ∈ t, S i) := t.measurableSet_biUnion fun i _ ↦ hS i
    have ht' : MeasurableSet (⋃ i : {i // i ∉ t}, S i) := .iUnion fun i ↦ hS i
    have hdisj : Disjoint (⋃ i ∈ t, S i) (⋃ i : {i // i ∉ t}, S i) :=
      disjoint_iUnion₂_left.2 fun i hi ↦ disjoint_iUnion_right.2 fun j ↦
        hd fun hij ↦ j.prop (hij ▸ hi)
    have hunion : ⋃ i, S i = (⋃ i ∈ t, S i) ∪ ⋃ i : {i // i ∉ t}, S i := by
      rw [iUnion_subtype]
      exact iSup_split S (· ∈ t)
    rw [indicatorCLM_congr_set 𝕜 (.iUnion hS) (ht.union ht') (.of_eq hunion),
      indicatorCLM_union 𝕜 ht ht' hdisj, ← sum_indicatorCLM 𝕜 hS t (hd.set_pairwise _),
      add_apply, sum_apply, sub_add_cancel_left, norm_neg, norm_sq_indicatorCLM_apply,
      integral_iUnion (fun i : {i // i ∉ t} ↦ hS i) (hd.comp_of_injective Subtype.val_injective)
        hf.integrableOn]
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_tsum_compl_atTop_zero fun i ↦ ∫ x in S i, ‖f x‖ ^ 2 ∂μ).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t ↦ by rw [← key, Real.sqrt_sq (norm_nonneg _)]

end NormedRing

section InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For countably many pairwise disjoint measurable sets `S i`, an operator `X` with values in
`L²` and `0 < p ≤ 1`, `‖1_{⋃ i, S i} X‖_{2p} ^ (2p) ≤ ∑ i, ‖1_{S i} X‖_{2p} ^ (2p)`, where `1_s`
denotes multiplication by the indicator function of `s`. -/
theorem eSchattenNorm_rpow_indicatorCLM_iUnion_comp_le [Countable ι]
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) (X : H →L[𝕜] Lp E 2 μ)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (indicatorCLM 𝕜 2 μ (.iUnion hS) ∘L X).eSchattenNorm (2 * p) ^ (2 * p).toReal ≤
      ∑' i, (indicatorCLM 𝕜 2 μ (hS i) ∘L X).eSchattenNorm (2 * p) ^ (2 * p).toReal := by
  refine ContinuousLinearMap.eSchattenNorm_rpow_le_tsum_of_orthogonal ?_ (fun x ↦ ?_) hp₀ hp
  · intro i j hij
    rw [ContinuousLinearMap.adjoint_comp, adjoint_indicatorCLM, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc _ _ X,
      indicatorCLM_comp_indicatorCLM_of_disjoint 𝕜 _ _ (hd hij), ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  · exact hasSum_indicatorCLM_apply 𝕜 hS hd (X x)

/-- For countably many pairwise disjoint measurable sets `S i`, an operator `X` defined on `L²`
and `0 < p ≤ 1`, `‖X 1_{⋃ i, S i}‖_{2p} ^ (2p) ≤ ∑ i, ‖X 1_{S i}‖_{2p} ^ (2p)`, where `1_s` denotes
multiplication by the indicator function of `s`. -/
theorem eSchattenNorm_rpow_comp_indicatorCLM_iUnion_le [Countable ι]
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) (X : Lp E 2 μ →L[𝕜] H)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (X ∘L indicatorCLM 𝕜 2 μ (.iUnion hS)).eSchattenNorm (2 * p) ^ (2 * p).toReal ≤
      ∑' i, (X ∘L indicatorCLM 𝕜 2 μ (hS i)).eSchattenNorm (2 * p) ^ (2 * p).toReal := by
  have h {s : Set α} (hs : MeasurableSet s) :
      (X ∘L indicatorCLM 𝕜 2 μ hs).eSchattenNorm (2 * p) =
        (indicatorCLM 𝕜 2 μ hs ∘L X†).eSchattenNorm (2 * p) := by
    rw [← ContinuousLinearMap.eSchattenNorm_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_indicatorCLM]
  simp_rw [h]
  exact eSchattenNorm_rpow_indicatorCLM_iUnion_comp_le hS hd (X†) hp₀ hp

end InnerProductSpace

end MeasureTheory.Lp
