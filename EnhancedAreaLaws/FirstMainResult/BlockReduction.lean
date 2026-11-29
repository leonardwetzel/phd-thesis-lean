/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockKernelBounds
public import EnhancedAreaLaws.FirstMainResult.DiagonalBlocks
public import EnhancedAreaLaws.FirstMainResult.KernelBounds
public import EnhancedAreaLaws.FirstMainResult.OffDiagonalBound
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorTrace

/-!
# Reduction to the diagonal blocks (thesis, Section 4.2.1)

Let `A_l = 1_{βΓ} T_l 1_{βΓ}` and let `B_l = ∑ n, 1_{I_n} T_l 1_{I_n}` be its block-diagonal part
with respect to the connected components `I_n = [2nβ, (2n + 1)β]` of `βΓ`, see equation (4.12) of
the thesis. This file proves Lemma 4.2.2 and Lemma 4.2.4 of the thesis: for the polynomials
`s_J (λ) = (λ (1 - λ)) ^ J` and `a_J (λ) = λ s_J (λ)`, the operators `s_J (A_l) - s_J (B_l)` and
`a_J (A_l) - a_J (B_l)` are small in trace norm. The proof of Lemma 4.2.2 follows the corrected
proof of the erratum.

## Main definitions

* `EnhancedAreaLaws.bandCut β l`: the operator `A_l = 1_{βΓ} T_l 1_{βΓ}`.

## Main statements

* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_bandCut_sub_blockOperator_le`: Lemma 4.2.2 for
  `J = 1`.
* `EnhancedAreaLaws.norm_bandCut_mul_one_sub_le`,
  `EnhancedAreaLaws.norm_blockOperator_mul_one_sub_le`: the bounds (4.13).
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_symm_sub_le`: **Lemma 4.2.2**,
  `‖s_J (A_l) - s_J (B_l)‖₁ ≤ C l` for `l ≥ 1`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_two_sq_bandCut_sub_blockOperator_le`: estimate
  (4.44), `‖A_l - B_l‖₂ ^ 2 ≤ C l`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_blockOperator_mul_one_sub_le`: the bound
  `‖s_1 (B_l)‖₁ ≤ C l log l`, which implies (4.45).
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_asymm_sub_le`: **Lemma 4.2.4**,
  `‖a_J (A_l) - a_J (B_l)‖₁ ≤ C l √(log l)` for `l ≥ 2`.

## Implementation notes

* The statements depend on the bound `‖T_l - T_l²‖₁ ≤ C l` of Lemma 1 of the erratum
  (`EnhancedAreaLaws.TraceDefectBound`), which enters as a hypothesis.
* The thesis derives the bound (4.45) for `‖s_J (B_l)‖₂` from Lemma 4.2.7 and Lemma 4.2.8, that is,
  from the Widom formula. Here it is derived directly from kernel estimates:
  `‖s_J (B_l)‖₂ ^ 2 ≤ ‖s_1 (B_l)‖₁ ≤ ∑ n, ‖1_{I_nᶜ} T_l 1_{I_n}‖₂ ^ 2 + ‖T_l - T_l²‖₁`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive contraction `A`, the operator `A (1 - A)` is a contraction. -/
theorem IsPositive.norm_mul_one_sub_le {A : H →L[ℂ] H} (hA : A.IsPositive) (hA1 : ‖A‖ ≤ 1) :
    ‖A * (1 - A)‖ ≤ 1 := by
  have h0 : 0 ≤ A := hA.nonneg
  have h1 : A ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg A h0).1 hA1
  have h2 : 0 ≤ 1 - A := sub_nonneg.2 h1
  have h3 : 1 - A ≤ 1 := sub_le_self _ h0
  have h4 : ‖1 - A‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (1 - A) h2).2 h3
  calc ‖A * (1 - A)‖ ≤ ‖A‖ * ‖1 - A‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-- The sum of a family of positive operators which is summable in operator norm is positive. -/
theorem isPositive_of_hasSum {ι : Type*} {R : ι → H →L[ℂ] H} {T : H →L[ℂ] H} (h : HasSum R T)
    (hR : ∀ i, (R i).IsPositive) : T.IsPositive :=
  nonneg_iff_isPositive.1 (h.nonneg fun i ↦ (hR i).nonneg)

end ContinuousLinearMap

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### The operators of the proof of Lemma 4.2.2 -/

theorem measurableSet_dilate_bandSet (β : ℝ) : MeasurableSet (dilate β bandSet) :=
  measurableSet_dilate β measurableSet_bandSet

/-- The operator `A_l = 1_{βΓ} T_l 1_{βΓ}` of equation (4.12), for `B = 1`. -/
noncomputable def bandCut (β l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_dilate_bandSet β) (measurableSet_dilate_bandSet β)

theorem bandCut_eq_bandOperator (β l : ℝ) :
    bandCut β l = bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l :=
  rfl

/-- The operator `1_{(βΓ)ᶜ} T_l 1_{βΓ}`. -/
noncomputable def gapCut (β l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_dilate_bandSet β).compl (measurableSet_dilate_bandSet β)

/-- The operator `1_{(βΓ)ᶜ} T_l 1_{I_n}`. -/
noncomputable def gapBlock (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_dilate_bandSet β).compl (measurableSet_bandInterval β n)

/-- The operator `1_{(βΓ)ᶜ} T_l 1_{βΓ \ I_n}`. -/
noncomputable def gapRest (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_dilate_bandSet β).compl
    ((measurableSet_dilate_bandSet β).diff (measurableSet_bandInterval β n))

/-- The operator `1_{βΓ \ I_n} T_l 1_{I_n}`. -/
noncomputable def offBlock (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l ((measurableSet_dilate_bandSet β).diff (measurableSet_bandInterval β n))
    (measurableSet_bandInterval β n)

/-- The operator `1_{βΓ} (T_l - T_l²) 1_{βΓ}`. -/
noncomputable def defectCut (β l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L momentumDefect l ∘L
    Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β)

/-- **Equation (4.19′) of the erratum**. -/
theorem bandCut_mul_one_sub (β l : ℝ) :
    bandCut β l * (1 - bandCut β l) = (gapCut β l)† ∘L gapCut β l + defectCut β l := by
  rw [mul_sub, mul_one]
  exact momentumCut_sub_comp_self l (measurableSet_dilate_bandSet β)

theorem compl_bandInterval_eq (hβ : 0 < β) (n : ℤ) :
    (bandInterval β n)ᶜ = (dilate β bandSet)ᶜ ∪ (dilate β bandSet \ bandInterval β n) := by
  have hsub := bandInterval_subset_dilate_bandSet hβ n
  ext x
  simp only [mem_compl_iff, mem_union, mem_sdiff]
  constructor
  · intro hx
    by_cases hΓ : x ∈ dilate β bandSet
    · exact Or.inr ⟨hΓ, hx⟩
    · exact Or.inl hΓ
  · rintro (h | h)
    · exact fun hx ↦ h (hsub hx)
    · exact h.2

theorem boundaryBlock_eq_add (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    boundaryBlock β l n = gapBlock β l n + offBlock β l n := by
  rw [gapBlock, offBlock, momentumCut_add_left l _ _ (disjoint_compl_left.mono_right sdiff_subset)]
  exact momentumCut_congr l _ _ _ _ (compl_bandInterval_eq hβ n) rfl

theorem adjoint_boundaryBlock_comp_boundaryBlock (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    (boundaryBlock β l n)† ∘L boundaryBlock β l n =
      (gapBlock β l n)† ∘L gapBlock β l n + (offBlock β l n)† ∘L offBlock β l n := by
  have hd : Disjoint (dilate β bandSet)ᶜ (dilate β bandSet \ bandInterval β n) :=
    disjoint_compl_left.mono_right sdiff_subset
  have h1 : (gapBlock β l n)† ∘L offBlock β l n = 0 :=
    adjoint_momentumCut_comp_momentumCut_of_disjoint l _ _ hd _ _
  have h2 : (offBlock β l n)† ∘L gapBlock β l n = 0 :=
    adjoint_momentumCut_comp_momentumCut_of_disjoint l _ _ hd.symm _ _
  rw [boundaryBlock_eq_add hβ, map_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, h1, h2, add_zero, zero_add]

theorem gapCut_eq_add (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    gapCut β l = gapBlock β l n + gapRest β l n := by
  rw [gapBlock, gapRest, momentumCut_add_right l _ _ _ disjoint_sdiff_right]
  exact momentumCut_congr l _ _ _ _ rfl
    (union_sdiff_cancel (bandInterval_subset_dilate_bandSet hβ n)).symm

/-- The operator `(1_{(βΓ)ᶜ} T_l 1_{βΓ})† (1_{(βΓ)ᶜ} T_l 1_{βΓ})` is the sum of its rows with
respect to the decomposition of `βΓ` into the intervals `I_n`, in the strong operator
topology. -/
theorem hasSum_adjoint_gapBlock_comp_gapCut_apply (hβ : 0 < β) (l : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℤ ↦ ((gapBlock β l n)† ∘L gapCut β l) u)
      (((gapCut β l)† ∘L gapCut β l) u) := by
  have key1 : ∀ n : ℤ, Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
      (gapCut β l)† = (gapBlock β l n)† := fun n ↦ by
    rw [gapCut, gapBlock, adjoint_momentumCut, adjoint_momentumCut, indicatorCLM_comp_momentumCut]
    exact momentumCut_congr l _ _ _ _
      (inter_eq_left.2 (bandInterval_subset_dilate_bandSet hβ n)) rfl
  have key2 : Lp.indicatorCLM ℂ 2 volume
      (MeasurableSet.iUnion fun n : ℤ ↦ measurableSet_bandInterval β n) ∘L (gapCut β l)† =
        (gapCut β l)† := by
    rw [gapCut, adjoint_momentumCut, indicatorCLM_comp_momentumCut]
    exact momentumCut_congr l _ _ _ _ (by rw [← dilate_bandSet hβ, inter_self]) rfl
  have h := Lp.hasSum_indicatorCLM_apply ℂ (fun n : ℤ ↦ measurableSet_bandInterval β n)
    (pairwise_disjoint_bandInterval hβ) (((gapCut β l)† ∘L gapCut β l) u)
  have e1 : (fun n : ℤ ↦ Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n)
      (((gapCut β l)† ∘L gapCut β l) u)) = fun n ↦ ((gapBlock β l n)† ∘L gapCut β l) u :=
    funext fun n ↦ by
      rw [← key1 n]
      rfl
  have e2 : Lp.indicatorCLM ℂ 2 volume
      (MeasurableSet.iUnion fun n : ℤ ↦ measurableSet_bandInterval β n)
        (((gapCut β l)† ∘L gapCut β l) u) = ((gapCut β l)† ∘L gapCut β l) u := by
    conv_rhs => rw [← key2]
    rfl
  rw [e1, e2] at h
  exact h

theorem eSchattenNorm_one_adjoint_gapBlock_comp_gapRest_le (β : ℝ) {l : ℝ} (hl : 0 ≤ l) (n : ℤ) :
    ((gapBlock β l n)† ∘L gapRest β l n).eSchattenNorm 1 ≤
      ∫⁻ z in (dilate β bandSet)ᶜ,
        (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  unfold gapBlock gapRest momentumCut
  rw [momentumBoxOperator_eq_integralOperator one_pos hl]
  exact eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le
    (memLp_momentumKernel one_pos hl) _ _ _

theorem eSchattenNorm_two_sq_offBlock (β : ℝ) {l : ℝ} (hl : 0 ≤ l) (n : ℤ) :
    (offBlock β l n).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in dilate β bandSet \ bandInterval β n, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 :=
  eSchattenNorm_two_sq_momentumCut hl _ _

theorem adjoint_gapBlock_comp_gapRest_sub (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    (gapBlock β l n)† ∘L gapRest β l n - (offBlock β l n)† ∘L offBlock β l n =
      (gapBlock β l n)† ∘L gapCut β l - (boundaryBlock β l n)† ∘L boundaryBlock β l n := by
  rw [gapCut_eq_add hβ l n, adjoint_boundaryBlock_comp_boundaryBlock hβ,
    ContinuousLinearMap.comp_add]
  abel

theorem hasSum_adjoint_comp_boundaryBlock_apply (hβ : 0 < β) (l : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n ↦ ((boundaryBlock β l n)† ∘L boundaryBlock β l n) u)
      ((∑' n, (boundaryBlock β l n)† ∘L boundaryBlock β l n) u) :=
  (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (volume : Measure ℝ)) u).hasSum
    (summable_adjoint_comp_boundaryBlock hβ l).hasSum

/-- The difference of `(1_{(βΓ)ᶜ} T_l 1_{βΓ})† (1_{(βΓ)ᶜ} T_l 1_{βΓ})` and its block-diagonal
part is the sum of the operators `(1_{(βΓ)ᶜ} T_l 1_{I_n})† (1_{(βΓ)ᶜ} T_l 1_{βΓ \ I_n}) -
(1_{βΓ \ I_n} T_l 1_{I_n})† (1_{βΓ \ I_n} T_l 1_{I_n})`, in the strong operator topology. This is
equation (4.21) of the thesis. -/
theorem hasSum_adjoint_gapBlock_comp_gapRest_sub_apply (hβ : 0 < β) (l : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum
      (fun n ↦ ((gapBlock β l n)† ∘L gapRest β l n - (offBlock β l n)† ∘L offBlock β l n) u)
      (((gapCut β l)† ∘L gapCut β l -
        ∑' n, (boundaryBlock β l n)† ∘L boundaryBlock β l n) u) := by
  have h := (hasSum_adjoint_gapBlock_comp_gapCut_apply hβ l u).sub
    (hasSum_adjoint_comp_boundaryBlock_apply hβ l u)
  have e : (fun n ↦ ((gapBlock β l n)† ∘L gapRest β l n -
      (offBlock β l n)† ∘L offBlock β l n) u) = fun n ↦ ((gapBlock β l n)† ∘L gapCut β l) u -
        ((boundaryBlock β l n)† ∘L boundaryBlock β l n) u := funext fun n ↦ by
    rw [adjoint_gapBlock_comp_gapRest_sub hβ l n, sub_apply]
  rw [e, sub_apply]
  exact h

/-- The off-diagonal part of `(1_{(βΓ)ᶜ} T_l 1_{βΓ})† (1_{(βΓ)ᶜ} T_l 1_{βΓ})`, see (4.21) and
(4.22). -/
theorem eSchattenNorm_one_adjoint_gapCut_comp_sub_le (hβ : 0 < β) (l : ℝ) :
    ((gapCut β l)† ∘L gapCut β l -
        ∑' n, (boundaryBlock β l n)† ∘L boundaryBlock β l n).eSchattenNorm 1 ≤
      ∑' n, (((gapBlock β l n)† ∘L gapRest β l n).eSchattenNorm 1 +
        (offBlock β l n).eSchattenNorm 2 ^ 2) := by
  refine (ContinuousLinearMap.eSchattenNorm_one_le_tsum_of_hasSum
    (hasSum_adjoint_gapBlock_comp_gapRest_sub_apply hβ l)).trans (tsum_le_tsum fun n ↦ ?_)
  rw [sub_eq_add_neg]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans ?_
  rw [ContinuousLinearMap.eSchattenNorm_neg,
    ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

/-- The contribution of `T_l - T_l²`, see (E13)-(E15) of the erratum. -/
theorem eSchattenNorm_one_defectCut_sub_le (hβ : 0 < β) (l : ℝ) :
    (defectCut β l - ∑' n, defectBlock β l n).eSchattenNorm 1 ≤
      2 * (momentumDefect l).eSchattenNorm 1 := by
  rw [sub_eq_add_neg, two_mul]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans ?_
  rw [ContinuousLinearMap.eSchattenNorm_neg]
  exact add_le_add (Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le _ _ _ 1)
    ((ContinuousLinearMap.eSchattenNorm_one_tsum_le _).trans
      (tsum_eSchattenNorm_one_defectBlock_le hβ l))

/-- **Lemma 4.2.2** for `J = 1`: `‖A_l (1 - A_l) - B_l (1 - B_l)‖₁ ≤ C l`. -/
theorem exists_forall_eSchattenNorm_one_bandCut_sub_blockOperator_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      (bandCut β l * (1 - bandCut β l) -
        blockOperator β l * (1 - blockOperator β l)).eSchattenNorm 1 ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_tsum_lintegral_diff_bandInterval_le hβ
  obtain ⟨C₂, hC₂⟩ := exists_forall_tsum_lintegral_compl_rpow_mul_rpow_le hβ
  obtain ⟨C₃, hC₃⟩ := hΔ
  refine ⟨|C₂| + |C₁| + 2 * C₃, by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hsplit : bandCut β l * (1 - bandCut β l) -
      blockOperator β l * (1 - blockOperator β l) =
      ((gapCut β l)† ∘L gapCut β l - ∑' n, (boundaryBlock β l n)† ∘L boundaryBlock β l n) +
        (defectCut β l - ∑' n, defectBlock β l n) := by
    rw [bandCut_mul_one_sub, blockOperator_mul_one_sub_eq_add hβ]
    abel
  rw [hsplit]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans ?_
  have h1 : ((gapCut β l)† ∘L gapCut β l -
      ∑' n, (boundaryBlock β l n)† ∘L boundaryBlock β l n).eSchattenNorm 1 ≤
      ENNReal.ofReal (|C₂| * l) + ENNReal.ofReal (|C₁| * l) := by
    refine (eSchattenNorm_one_adjoint_gapCut_comp_sub_le hβ l).trans ?_
    rw [tsum_add]
    refine add_le_add ?_ ?_
    · refine (tsum_le_tsum fun n ↦
        eSchattenNorm_one_adjoint_gapBlock_comp_gapRest_le β hl0 n).trans
        ((hC₂ l hl).trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hl0
    · simp_rw [eSchattenNorm_two_sq_offBlock β hl0]
      exact (hC₁ l hl0).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hl0))
  have h2 : (defectCut β l - ∑' n, defectBlock β l n).eSchattenNorm 1 ≤
      ENNReal.ofReal (2 * C₃ * l) := by
    refine (eSchattenNorm_one_defectCut_sub_le hβ l).trans ?_
    calc 2 * (momentumDefect l).eSchattenNorm 1
      _ ≤ 2 * (C₃ * ENNReal.ofReal l) := by
        gcongr
        exact hC₃ l hl
      _ = ENNReal.ofReal (2 * C₃ * l) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, mul_assoc]
  calc _ ≤ ENNReal.ofReal (|C₂| * l) + ENNReal.ofReal (|C₁| * l) + ENNReal.ofReal (2 * C₃ * l) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal ((|C₂| + |C₁| + 2 * C₃) * l) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-! ### The bounds (4.13) -/

theorem isPositive_bandCut (β l : ℝ) : (bandCut β l).IsPositive :=
  isPositive_bandOperator one_pos (measurableSet_dilate_bandSet β) l

theorem norm_bandCut_le (β l : ℝ) : ‖bandCut β l‖ ≤ 1 :=
  norm_momentumCut_le l _ _

/-- The first bound of (4.13): `‖s_1 (A_l)‖ ≤ 1`. -/
theorem norm_bandCut_mul_one_sub_le (β l : ℝ) : ‖bandCut β l * (1 - bandCut β l)‖ ≤ 1 :=
  (isPositive_bandCut β l).norm_mul_one_sub_le (norm_bandCut_le β l)

theorem isPositive_bandBlock (β l : ℝ) (n : ℤ) : (bandBlock β l n).IsPositive :=
  isPositive_bandOperator one_pos (measurableSet_bandInterval β n) l

/-- The block-diagonal operator `B_l` is positive, see (E12) of the erratum. -/
theorem isPositive_blockOperator (hβ : 0 < β) (l : ℝ) : (blockOperator β l).IsPositive :=
  ContinuousLinearMap.isPositive_of_hasSum (hasSum_blockOperator hβ l) (isPositive_bandBlock β l)

/-- The second bound of (4.13): `‖s_1 (B_l)‖ ≤ 1`. -/
theorem norm_blockOperator_mul_one_sub_le (hβ : 0 < β) (l : ℝ) :
    ‖blockOperator β l * (1 - blockOperator β l)‖ ≤ 1 :=
  (isPositive_blockOperator hβ l).norm_mul_one_sub_le (norm_blockOperator_le hβ l)

private theorem eNorm_le_one_of_norm_le_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

/-! ### Lemma 4.2.2 -/

/-- **Lemma 4.2.2**: for every `J` there is a constant `C` such that
`‖s_J (A_l) - s_J (B_l)‖₁ ≤ C l` for all `l ≥ 1`, where `s_J (λ) = (λ (1 - λ)) ^ J`. The case of a
general `J` follows from the case `J = 1` by the telescoping identity (4.17) and the bounds
(4.13). -/
theorem exists_forall_eSchattenNorm_one_symm_sub_le (hβ : 0 < β) (hΔ : TraceDefectBound)
    (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ((bandCut β l * (1 - bandCut β l)) ^ J -
        (blockOperator β l * (1 - blockOperator β l)) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_bandCut_sub_blockOperator_le hβ hΔ
  refine ⟨J * C, by positivity, fun l hl ↦ ?_⟩
  have h1 : ‖bandCut β l * (1 - bandCut β l)‖₊ ≤ 1 := norm_bandCut_mul_one_sub_le β l
  have h2 : ‖blockOperator β l * (1 - blockOperator β l)‖₊ ≤ 1 :=
    norm_blockOperator_mul_one_sub_le hβ l
  refine (ContinuousLinearMap.eSchattenNorm_one_pow_sub_pow_le h1 h2 J).trans ?_
  rw [ENNReal.coe_one, one_pow, mul_one, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg J),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hC l hl) _

/-! ### Estimate (4.44) -/

theorem blockOperator_comp_indicatorCLM (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    blockOperator β l ∘L Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) =
      bandBlock β l n := by
  have h := (hasSum_blockOperator hβ l).mul_right
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n))
  have e : (fun m ↦ bandBlock β l m *
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n)) =
        fun m ↦ if m = n then bandBlock β l n else 0 := by
    funext m
    split_ifs with hmn
    · subst hmn
      rw [ContinuousLinearMap.mul_def, bandBlock, momentumCut_comp_indicatorCLM]
      exact momentumCut_congr l _ _ _ _ rfl (inter_self _)
    · rw [ContinuousLinearMap.mul_def, bandBlock, momentumCut, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, Lp.indicatorCLM_comp_indicatorCLM_of_disjoint ℂ _ _
          (pairwise_disjoint_bandInterval hβ hmn),
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  rw [e] at h
  exact h.unique (hasSum_ite_eq n _)

theorem blockOperator_comp_indicatorCLM_iUnion (hβ : 0 < β) (l : ℝ) :
    blockOperator β l ∘L Lp.indicatorCLM ℂ 2 volume
      (MeasurableSet.iUnion fun n : ℤ ↦ measurableSet_bandInterval β n) = blockOperator β l := by
  have h := (hasSum_blockOperator hβ l).mul_right (Lp.indicatorCLM ℂ 2 volume
    (MeasurableSet.iUnion fun n : ℤ ↦ measurableSet_bandInterval β n))
  have e : (fun m ↦ bandBlock β l m * Lp.indicatorCLM ℂ 2 volume
      (MeasurableSet.iUnion fun n : ℤ ↦ measurableSet_bandInterval β n)) = bandBlock β l := by
    funext m
    rw [ContinuousLinearMap.mul_def, bandBlock, momentumCut_comp_indicatorCLM]
    exact momentumCut_congr l _ _ _ _ rfl (inter_eq_left.2 (subset_iUnion _ m))
  rw [e] at h
  exact h.unique (hasSum_blockOperator hβ l)

theorem bandCut_sub_blockOperator_comp_indicatorCLM (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    (bandCut β l - blockOperator β l) ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) = offBlock β l n := by
  have hsub := bandInterval_subset_dilate_bandSet hβ n
  rw [ContinuousLinearMap.sub_comp, blockOperator_comp_indicatorCLM hβ, bandCut,
    momentumCut_comp_indicatorCLM, offBlock, bandBlock, sub_eq_iff_eq_add,
    momentumCut_add_left l _ _ disjoint_sdiff_left]
  refine momentumCut_congr l _ _ _ _ ?_ (inter_eq_right.2 hsub)
  ext x
  simp only [mem_union, mem_sdiff]
  constructor
  · intro hx
    by_cases hn : x ∈ bandInterval β n
    · exact Or.inr hn
    · exact Or.inl ⟨hx, hn⟩
  · rintro (h | h)
    · exact h.1
    · exact hsub h

theorem bandCut_sub_blockOperator_comp_indicatorCLM_iUnion (hβ : 0 < β) (l : ℝ) :
    (bandCut β l - blockOperator β l) ∘L Lp.indicatorCLM ℂ 2 volume
      (MeasurableSet.iUnion fun n : ℤ ↦ measurableSet_bandInterval β n) =
        bandCut β l - blockOperator β l := by
  rw [ContinuousLinearMap.sub_comp, blockOperator_comp_indicatorCLM_iUnion hβ, bandCut,
    momentumCut_comp_indicatorCLM]
  congr 1
  exact momentumCut_congr l _ _ _ _ rfl (by rw [← dilate_bandSet hβ, inter_self])

/-- The first equality of (4.44): `‖A_l - B_l‖₂ ^ 2` is the sum of the squared Hilbert-Schmidt
norms of the operators `1_{βΓ \ I_n} T_l 1_{I_n}`. -/
theorem eSchattenNorm_two_sq_bandCut_sub_blockOperator (hβ : 0 < β) (l : ℝ) :
    (bandCut β l - blockOperator β l).eSchattenNorm 2 ^ 2 =
      ∑' n, (offBlock β l n).eSchattenNorm 2 ^ 2 := by
  have h := Lp.tsum_eSchattenNorm_two_sq_comp_indicatorCLM
    (fun n ↦ measurableSet_bandInterval β n) (pairwise_disjoint_bandInterval hβ)
    (bandCut β l - blockOperator β l)
  rw [bandCut_sub_blockOperator_comp_indicatorCLM_iUnion hβ] at h
  rw [← h]
  exact tsum_congr fun n ↦ by rw [bandCut_sub_blockOperator_comp_indicatorCLM hβ]

/-- **Estimate (4.44)**: `‖A_l - B_l‖₂ ^ 2 ≤ C l`. -/
theorem exists_forall_eSchattenNorm_two_sq_bandCut_sub_blockOperator_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l →
      (bandCut β l - blockOperator β l).eSchattenNorm 2 ^ 2 ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_lintegral_diff_bandInterval_le hβ
  refine ⟨|C|, abs_nonneg C, fun l hl ↦ ?_⟩
  rw [eSchattenNorm_two_sq_bandCut_sub_blockOperator hβ]
  simp_rw [eSchattenNorm_two_sq_offBlock β hl]
  exact (hC l hl).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hl))

/-! ### The trace norm of `s_1 (B_l)` -/

private theorem tsum_eq_sum_add_tsum_ite {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ≥0∞) :
    ∑' i, f i = ∑ i ∈ s, f i + ∑' i, if i ∈ s then 0 else f i := by
  have h1 : ∑ i ∈ s, f i = ∑' i, if i ∈ s then f i else 0 := by
    rw [tsum_eq_sum (s := s) fun i hi ↦ ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
  rw [h1, ← tsum_add]
  exact tsum_congr fun i ↦ by split_ifs <;> simp

private theorem le_mul_log_div {l : ℝ} (hl : 2 ≤ l) : l ≤ l * Real.log l / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : Real.log 2 ≤ Real.log l := Real.log_le_log zero_lt_two hl
  rw [le_div_iff₀ h2]
  exact mul_le_mul_of_nonneg_left h3 (by linarith)

/-- The sum of the squared Hilbert-Schmidt norms of the operators `1_{I_nᶜ} T_l 1_{I_n}` is of
order `l log l`. -/
theorem exists_forall_tsum_eSchattenNorm_two_sq_boundaryBlock_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ∑' n : ℤ, (boundaryBlock β l n).eSchattenNorm 2 ^ 2 ≤
        ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_lintegral_compl_bandInterval_le hβ
  obtain ⟨C₂, hC₂⟩ := exists_forall_tsum_not_mem_relevantBlocks_lintegral_le hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨|C₁| * (1 / β + 1) + |C₂| / Real.log 2, by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  simp_rw [eSchattenNorm_two_sq_boundaryBlock β hl0]
  rw [tsum_eq_sum_add_tsum_ite (relevantBlocks β l)]
  have h1 : ∑ n ∈ relevantBlocks β l, ∫⁻ x in (bandInterval β n)ᶜ, ∫⁻ y in bandInterval β n,
      ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 ≤
        ENNReal.ofReal (|C₁| * (1 / β + 1) * (l * Real.log l)) := by
    calc ∑ n ∈ relevantBlocks β l, ∫⁻ x in (bandInterval β n)ᶜ, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2
      _ ≤ ∑ _n ∈ relevantBlocks β l, ENNReal.ofReal (|C₁| * Real.log l) :=
        Finset.sum_le_sum fun n _ ↦ ((hC₁ l hl n).1).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hlog))
      _ = ENNReal.ofReal ((relevantBlocks β l).card * (|C₁| * Real.log l)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (|C₁| * (1 / β + 1) * (l * Real.log l)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc := card_relevantBlocks_le hl0 hβ
        have hc' : ((relevantBlocks β l).card : ℝ) ≤ (1 / β + 1) * l := by
          have : l / β + 1 ≤ (1 / β + 1) * l := by
            rw [add_mul, one_div, inv_mul_eq_div]
            linarith
          linarith
        calc ((relevantBlocks β l).card : ℝ) * (|C₁| * Real.log l)
          _ ≤ (1 / β + 1) * l * (|C₁| * Real.log l) := by gcongr
          _ = |C₁| * (1 / β + 1) * (l * Real.log l) := by ring
  have h2 : ∑' n : ℤ, (if n ∈ relevantBlocks β l then 0 else
      ∫⁻ x in (bandInterval β n)ᶜ, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2) ≤
        ENNReal.ofReal (|C₂| / Real.log 2 * (l * Real.log l)) := by
    refine (tsum_le_tsum fun n ↦ ?_).trans ((hC₂ l hl1).trans (ENNReal.ofReal_le_ofReal ?_))
    · split_ifs
      · exact le_rfl
      · exact setLIntegral_le_lintegral _ _
    · calc C₂ * l ≤ |C₂| * l := mul_le_mul_of_nonneg_right (le_abs_self _) hl0
        _ ≤ |C₂| * (l * Real.log l / Real.log 2) :=
          mul_le_mul_of_nonneg_left (le_mul_log_div hl) (abs_nonneg _)
        _ = |C₂| / Real.log 2 * (l * Real.log l) := by ring
  calc _ ≤ ENNReal.ofReal (|C₁| * (1 / β + 1) * (l * Real.log l)) +
        ENNReal.ofReal (|C₂| / Real.log 2 * (l * Real.log l)) := add_le_add h1 h2
    _ = ENNReal.ofReal ((|C₁| * (1 / β + 1) + |C₂| / Real.log 2) * (l * Real.log l)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The trace norm of `s_1 (B_l) = B_l (1 - B_l)` is of order `l log l`. Together with
`‖s_J (B_l)‖₂ ^ 2 ≤ ‖s_1 (B_l)‖₁` this gives the bound (4.45) of the thesis. -/
theorem exists_forall_eSchattenNorm_one_blockOperator_mul_one_sub_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      (blockOperator β l * (1 - blockOperator β l)).eSchattenNorm 1 ≤
        ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_tsum_eSchattenNorm_two_sq_boundaryBlock_le hβ
  obtain ⟨C₂, hC₂⟩ := hΔ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + C₂ / Real.log 2, by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  rw [blockOperator_mul_one_sub hβ]
  refine (ContinuousLinearMap.eSchattenNorm_one_tsum_le _).trans ?_
  refine (tsum_le_tsum fun n ↦ eSchattenNorm_one_bandBlock_mul_one_sub_le β l n).trans ?_
  rw [tsum_add]
  have h2 : ∑' n : ℤ, (defectBlock β l n).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₂ / Real.log 2 * (l * Real.log l)) := by
    refine (tsum_eSchattenNorm_one_defectBlock_le hβ l).trans ((hC₂ l hl1).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (C₂ : ℝ) * l ≤ C₂ * (l * Real.log l / Real.log 2) :=
        mul_le_mul_of_nonneg_left (le_mul_log_div hl) C₂.coe_nonneg
      _ = C₂ / Real.log 2 * (l * Real.log l) := by ring
  calc _ ≤ ENNReal.ofReal (C₁ * (l * Real.log l)) +
        ENNReal.ofReal (C₂ / Real.log 2 * (l * Real.log l)) := add_le_add (hC₁ l hl) h2
    _ = ENNReal.ofReal ((C₁ + C₂ / Real.log 2) * (l * Real.log l)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-! ### Lemma 4.2.4 -/

private theorem le_ofReal_sqrt_of_sq_le {a : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : a ^ 2 ≤ ENNReal.ofReal c) : a ≤ ENNReal.ofReal (√c) := by
  have h2 : ENNReal.ofReal c = ENNReal.ofReal (√c) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]
  rw [h2] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- The bound (4.45): `‖s_J (B_l)‖₂ ^ 2 ≤ C l log l` for `J ≥ 1`. -/
theorem exists_forall_eSchattenNorm_two_sq_blockOperator_symm_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), J ≠ 0 → ∀ l : ℝ, 2 ≤ l →
      ((blockOperator β l * (1 - blockOperator β l)) ^ J).eSchattenNorm 2 ^ 2 ≤
        ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_blockOperator_mul_one_sub_le hβ hΔ
  refine ⟨C, hC0, fun J hJ l hl ↦ ?_⟩
  have hn := eNorm_le_one_of_norm_le_one (norm_blockOperator_mul_one_sub_le hβ l)
  have hnJ : ‖(blockOperator β l * (1 - blockOperator β l)) ^ J‖ₑ ≤ 1 :=
    eNorm_le_one_of_norm_le_one ((norm_pow_le' _ (Nat.pos_of_ne_zero hJ)).trans
      (pow_le_one₀ (norm_nonneg _) (norm_blockOperator_mul_one_sub_le hβ l)))
  calc ((blockOperator β l * (1 - blockOperator β l)) ^ J).eSchattenNorm 2 ^ 2
    _ ≤ ‖(blockOperator β l * (1 - blockOperator β l)) ^ J‖ₑ *
        ((blockOperator β l * (1 - blockOperator β l)) ^ J).eSchattenNorm 1 :=
      ContinuousLinearMap.eSchattenNorm_two_sq_le_mul_eSchattenNorm_one _
    _ ≤ 1 * (‖blockOperator β l * (1 - blockOperator β l)‖ₑ ^ (J - 1) *
        (blockOperator β l * (1 - blockOperator β l)).eSchattenNorm 1) :=
      mul_le_mul' hnJ (ContinuousLinearMap.eSchattenNorm_one_pow_le _ hJ)
    _ ≤ 1 * (1 ^ (J - 1) * ENNReal.ofReal (C * (l * Real.log l))) := by
      gcongr
      exact hC l hl
    _ = ENNReal.ofReal (C * (l * Real.log l)) := by rw [one_pow, one_mul, one_mul]

/-- **Lemma 4.2.4**: for every `J ≥ 1` there is a constant `C` such that
`‖a_J (A_l) - a_J (B_l)‖₁ ≤ C l √(log l)` for all `l ≥ 2`, where `a_J (λ) = λ (λ (1 - λ)) ^ J`. -/
theorem exists_forall_eSchattenNorm_one_asymm_sub_le (hβ : 0 < β) (hΔ : TraceDefectBound)
    {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      (bandCut β l * (bandCut β l * (1 - bandCut β l)) ^ J -
        blockOperator β l * (blockOperator β l * (1 - blockOperator β l)) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * (l * √(Real.log l))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_eSchattenNorm_one_symm_sub_le hβ hΔ J
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_eSchattenNorm_two_sq_bandCut_sub_blockOperator_le hβ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_eSchattenNorm_two_sq_blockOperator_symm_le hβ hΔ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ / √(Real.log 2) + √(C₂ * C₃), by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  set A := bandCut β l with hA
  set B := blockOperator β l with hB
  -- equation (4.42)
  have hsplit : A * (A * (1 - A)) ^ J - B * (B * (1 - B)) ^ J =
      A * ((A * (1 - A)) ^ J - (B * (1 - B)) ^ J) + (A - B) * (B * (1 - B)) ^ J := by
    noncomm_ring
  rw [hsplit]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans ?_
  have h1 : (A * ((A * (1 - A)) ^ J - (B * (1 - B)) ^ J)).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₁ * l) :=
    (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
      ((mul_le_mul' (eNorm_le_one_of_norm_le_one (norm_bandCut_le β l)) (hC₁ l hl1)).trans_eq
        (one_mul _))
  have h2 : ((A - B) * (B * (1 - B)) ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (√(C₂ * l)) * ENNReal.ofReal (√(C₃ * (l * Real.log l))) :=
    (ContinuousLinearMap.eSchattenNorm_one_comp_le _ _).trans
      (mul_le_mul' (le_ofReal_sqrt_of_sq_le (by positivity) (hC₂ l hl0))
        (le_ofReal_sqrt_of_sq_le (by positivity) (hC₃ J hJ l hl)))
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : √(C₂ * l) * √(C₃ * (l * Real.log l)) = √(C₂ * C₃) * (l * √(Real.log l)) := by
    rw [Real.sqrt_mul hC₂0, Real.sqrt_mul hC₃0, Real.sqrt_mul hl0, Real.sqrt_mul hC₂0]
    calc √C₂ * √l * (√C₃ * (√l * √(Real.log l)))
      _ = √C₂ * √C₃ * (√l * √l * √(Real.log l)) := by ring
      _ = √C₂ * √C₃ * (l * √(Real.log l)) := by rw [Real.mul_self_sqrt hl0]
  have e2 : C₁ * l ≤ C₁ / √(Real.log 2) * (l * √(Real.log l)) := by
    have hs : 0 < √(Real.log 2) := Real.sqrt_pos.2 hlog2
    have hs' : √(Real.log 2) ≤ √(Real.log l) :=
      Real.sqrt_le_sqrt (Real.log_le_log zero_lt_two hl)
    calc C₁ * l = C₁ / √(Real.log 2) * (l * √(Real.log 2)) := by field_simp
      _ ≤ C₁ / √(Real.log 2) * (l * √(Real.log l)) := by gcongr
  rw [e1, add_mul]
  exact add_le_add e2 le_rfl

end EnhancedAreaLaws
