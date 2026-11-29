/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.MomentumCut
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Positive
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceSum
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLMBlock

/-!
# The block-diagonal part of `1_{βΓ} T_l 1_{βΓ}` (thesis, Section 4.2.1)

The set `βΓ` is the disjoint union of the intervals `I_n = [2nβ, (2n + 1)β]`, `n : ℤ`. This file
introduces the diagonal blocks `1_{I_n} T_l 1_{I_n}` of the operator `A_l = 1_{βΓ} T_l 1_{βΓ}` and
their sum `B_l`, the operator of equation (4.12) of the thesis, and proves the decomposition
(4.20′) of the erratum.

## Main definitions

* `EnhancedAreaLaws.bandBlock β l n`: the diagonal block `1_{I_n} T_l 1_{I_n}`.
* `EnhancedAreaLaws.blockOperator β l`: the block-diagonal operator `B_l = ∑ n, 1_{I_n} T_l 1_{I_n}`
  of equation (4.12).
* `EnhancedAreaLaws.boundaryBlock β l n`: the operator `M_n = 1_{I_nᶜ} T_l 1_{I_n}`.
* `EnhancedAreaLaws.defectBlock β l n`: the operator `F_n = 1_{I_n} (T_l - T_l²) 1_{I_n}`.

## Main statements

* `EnhancedAreaLaws.norm_blockOperator_le`: `‖B_l‖ ≤ 1`, see (4.13) and (E12) of the erratum.
* `EnhancedAreaLaws.blockOperator_mul_one_sub_pow`, `EnhancedAreaLaws.blockOperator_mul_pow`:
  the polynomials `s_J` and `a_J` of `B_l` are the sums of the corresponding polynomials of the
  diagonal blocks.
* `EnhancedAreaLaws.blockOperator_mul_one_sub_eq_add`: equation (4.20′) of the erratum,
  `B_l (1 - B_l) = ∑ n, M_n† M_n + ∑ n, F_n`.
* `EnhancedAreaLaws.tsum_eSchattenNorm_one_defectBlock_le`: the pinching inequality (E14) of the
  erratum, `∑ n, ‖F_n‖₁ ≤ ‖T_l - T_l²‖₁`.

## Implementation notes

The series which defines `B_l` converges in trace norm, in particular in operator norm, because
`∑ n, ‖1_{I_n} T_l 1_{I_n}‖₁ ≤ tr T_l < ∞`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### The diagonal blocks -/

/-- The diagonal block `1_{I_n} T_l 1_{I_n}` of `1_{βΓ} T_l 1_{βΓ}` which belongs to the interval
`I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def bandBlock (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_bandInterval β n) (measurableSet_bandInterval β n)

theorem norm_bandBlock_le (β l : ℝ) (n : ℤ) : ‖bandBlock β l n‖ ≤ 1 :=
  norm_momentumCut_le l _ _

theorem norm_one_sub_bandBlock_le (β l : ℝ) (n : ℤ) : ‖1 - bandBlock β l n‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  linarith [norm_bandBlock_le β l n]

/-- The trace norm of a diagonal block. -/
theorem eSchattenNorm_one_bandBlock (β l : ℝ) (n : ℤ) :
    (bandBlock β l n).eSchattenNorm 1 = (boxCutoff one_pos l ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n)).eSchattenNorm 2 ^ 2 :=
  eSchattenNorm_one_bandOperator one_pos (measurableSet_bandInterval β n) l

theorem tsum_eSchattenNorm_one_bandBlock_le (hβ : 0 < β) (l : ℝ) :
    ∑' n, (bandBlock β l n).eSchattenNorm 1 ≤ (boxCutoff one_pos l).eSchattenNorm 2 ^ 2 := by
  simp_rw [eSchattenNorm_one_bandBlock]
  exact Lp.tsum_eSchattenNorm_two_sq_comp_indicatorCLM_le
    (fun n ↦ measurableSet_bandInterval β n) (pairwise_disjoint_bandInterval hβ) _

/-- The diagonal blocks are summable in trace norm. -/
theorem tsum_eSchattenNorm_one_bandBlock_ne_top (hβ : 0 < β) (l : ℝ) :
    ∑' n, (bandBlock β l n).eSchattenNorm 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (tsum_eSchattenNorm_one_bandBlock_le hβ l)
  rw [eSchattenNorm_two_boxCutoff_sq, volume_box]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem summable_norm_bandBlock (hβ : 0 < β) (l : ℝ) : Summable fun n ↦ ‖bandBlock β l n‖ :=
  ContinuousLinearMap.summable_norm_of_tsum_eSchattenNorm_one_ne_top
    (tsum_eSchattenNorm_one_bandBlock_ne_top hβ l)

/-- Different diagonal blocks annihilate each other. -/
theorem bandBlock_mul_bandBlock_of_ne (hβ : 0 < β) (l : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    bandBlock β l m * bandBlock β l n = 0 :=
  momentumCut_comp_momentumCut_of_disjoint l _ _ _ (pairwise_disjoint_bandInterval hβ hmn) _

theorem summable_norm_bandBlock_mul_one_sub (hβ : 0 < β) (l : ℝ) :
    Summable fun n ↦ ‖bandBlock β l n * (1 - bandBlock β l n)‖ := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_bandBlock hβ l).mul_right 2)
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_one_sub_bandBlock_le β l n) (norm_nonneg _))

theorem bandBlock_mul_one_sub_mul_of_ne (hβ : 0 < β) (l : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    bandBlock β l m * (1 - bandBlock β l m) * (bandBlock β l n * (1 - bandBlock β l n)) = 0 := by
  have h := bandBlock_mul_bandBlock_of_ne hβ l hmn
  calc bandBlock β l m * (1 - bandBlock β l m) * (bandBlock β l n * (1 - bandBlock β l n))
    _ = (1 - bandBlock β l m) * (bandBlock β l m * bandBlock β l n) * (1 - bandBlock β l n) := by
      noncomm_ring
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-! ### The block-diagonal part -/

/-- The block-diagonal part `B_l = ∑ n, 1_{I_n} T_l 1_{I_n}` of the operator `1_{βΓ} T_l 1_{βΓ}`,
see equation (4.12) of the thesis. The series converges in trace norm. -/
noncomputable def blockOperator (β l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ∑' n : ℤ, bandBlock β l n

theorem hasSum_blockOperator (hβ : 0 < β) (l : ℝ) :
    HasSum (bandBlock β l) (blockOperator β l) :=
  (summable_norm_bandBlock hβ l).of_norm.hasSum

/-- The block-diagonal part is a contraction, see (4.13) and (E12). -/
theorem norm_blockOperator_le (hβ : 0 < β) (l : ℝ) : ‖blockOperator β l‖ ≤ 1 :=
  Lp.norm_tsum_indicatorCLM_comp_comp_indicatorCLM_le
    (fun n ↦ measurableSet_bandInterval β n) (pairwise_disjoint_bandInterval hβ) zero_le_one
    fun _ ↦ norm_momentumBoxOperator_le one_pos l

/-- `B_l (1 - B_l)` is the sum of the operators `B_n (1 - B_n)` over the diagonal blocks `B_n`. -/
theorem blockOperator_mul_one_sub (hβ : 0 < β) (l : ℝ) :
    blockOperator β l * (1 - blockOperator β l) =
      ∑' n, bandBlock β l n * (1 - bandBlock β l n) := by
  have hs := summable_norm_bandBlock hβ l
  have h2 := hasSum_mul_of_pairwise_mul_eq_zero hs hs
    fun m n hmn ↦ bandBlock_mul_bandBlock_of_ne hβ l hmn
  have h3 := (hasSum_blockOperator hβ l).sub h2
  rw [mul_sub, mul_one]
  refine (h3.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)).symm.symm
  rw [mul_sub, mul_one]

theorem blockOperator_mul_one_sub_pow (hβ : 0 < β) (l : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    (blockOperator β l * (1 - blockOperator β l)) ^ J =
      ∑' n, (bandBlock β l n * (1 - bandBlock β l n)) ^ J := by
  rw [blockOperator_mul_one_sub hβ]
  exact tsum_pow_of_pairwise_mul_eq_zero (summable_norm_bandBlock_mul_one_sub hβ l)
    (fun m n hmn ↦ bandBlock_mul_one_sub_mul_of_ne hβ l hmn) hJ

theorem blockOperator_mul_pow (hβ : 0 < β) (l : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    blockOperator β l * (blockOperator β l * (1 - blockOperator β l)) ^ J =
      ∑' n, bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J := by
  rw [blockOperator_mul_one_sub_pow hβ l hJ]
  refine (hasSum_mul_of_pairwise_mul_eq_zero (summable_norm_bandBlock hβ l)
    (summable_norm_pow_of_summable_norm (summable_norm_bandBlock_mul_one_sub hβ l) hJ)
    fun m n hmn ↦ ?_).tsum_eq.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  rw [pow_succ', ← mul_assoc, ← mul_assoc, bandBlock_mul_bandBlock_of_ne hβ l hmn, zero_mul,
    zero_mul]

/-! ### The decomposition of `B_n (1 - B_n)` -/

/-- The operator `M_n = 1_{I_nᶜ} T_l 1_{I_n}`, where `I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def boundaryBlock (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_bandInterval β n).compl (measurableSet_bandInterval β n)

/-- The operator `F_n = 1_{I_n} (T_l - T_l²) 1_{I_n}`, where `I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def defectBlock (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L momentumDefect l ∘L
    Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n)

/-- **Equation (4.20′) of the erratum** for one block: `B_n (1 - B_n) = M_n† M_n + F_n`. -/
theorem bandBlock_mul_one_sub (β l : ℝ) (n : ℤ) :
    bandBlock β l n * (1 - bandBlock β l n) =
      (boundaryBlock β l n)† ∘L boundaryBlock β l n + defectBlock β l n := by
  rw [mul_sub, mul_one]
  exact momentumCut_sub_comp_self l (measurableSet_bandInterval β n)

theorem eSchattenNorm_one_bandBlock_mul_one_sub_le (β l : ℝ) (n : ℤ) :
    (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1 ≤
      (boundaryBlock β l n).eSchattenNorm 2 ^ 2 + (defectBlock β l n).eSchattenNorm 1 := by
  rw [bandBlock_mul_one_sub, ← ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]
  exact ContinuousLinearMap.eSchattenNorm_one_add_le _ _

/-- The Hilbert-Schmidt norm of `M_n` in terms of the kernel (4.4). -/
theorem eSchattenNorm_two_sq_boundaryBlock (β : ℝ) {l : ℝ} (hl : 0 ≤ l) (n : ℤ) :
    (boundaryBlock β l n).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in (bandInterval β n)ᶜ, ∫⁻ y in bandInterval β n, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 :=
  eSchattenNorm_two_sq_momentumCut hl _ _

/-- The pinching inequality (E14) of the erratum: `∑ n, ‖F_n‖₁ ≤ ‖T_l - T_l²‖₁`. -/
theorem tsum_eSchattenNorm_one_defectBlock_le (hβ : 0 < β) (l : ℝ) :
    ∑' n : ℤ, (defectBlock β l n).eSchattenNorm 1 ≤ (momentumDefect l).eSchattenNorm 1 :=
  Lp.tsum_eSchattenNorm_one_indicatorCLM_comp_comp_indicatorCLM_le
    (fun n ↦ measurableSet_bandInterval β n) (pairwise_disjoint_bandInterval hβ)
    (isPositive_momentumDefect l)

/-! ### Trace class properties of `T_l` -/

theorem eSchattenNorm_one_momentumBoxOperator_ne_top (l : ℝ) :
    (momentumBoxOperator one_pos l).eSchattenNorm 1 ≠ ∞ := by
  rw [← adjoint_boxCutoff_comp, ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self,
    eSchattenNorm_two_boxCutoff_sq, volume_box]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem eSchattenNorm_two_momentumBoxOperator_ne_top (l : ℝ) :
    (momentumBoxOperator one_pos l).eSchattenNorm 2 ≠ ∞ :=
  ne_top_of_le_ne_top (eSchattenNorm_one_momentumBoxOperator_ne_top l)
    ((momentumBoxOperator one_pos l).eSchattenNorm_le_eSchattenNorm one_ne_zero
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- The operator `T_l - T_l²` is trace class. -/
theorem eSchattenNorm_one_momentumDefect_ne_top (l : ℝ) :
    (momentumDefect l).eSchattenNorm 1 ≠ ∞ := by
  have h1 := eSchattenNorm_one_momentumBoxOperator_ne_top l
  have h2 : (momentumBoxOperator one_pos l ∘L momentumBoxOperator one_pos l).eSchattenNorm 1 ≠
      ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h1)
    (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1)
  rw [momentumDefect, sub_eq_add_neg]
  refine ne_top_of_le_ne_top ?_ (ContinuousLinearMap.eSchattenNorm_one_add_le _ _)
  rw [ContinuousLinearMap.eSchattenNorm_neg]
  exact ENNReal.add_ne_top.2 ⟨h1, h2⟩

theorem summable_defectBlock (hβ : 0 < β) (l : ℝ) : Summable (defectBlock β l) :=
  (ContinuousLinearMap.summable_norm_of_tsum_eSchattenNorm_one_ne_top
    (ne_top_of_le_ne_top (eSchattenNorm_one_momentumDefect_ne_top l)
      (tsum_eSchattenNorm_one_defectBlock_le hβ l))).of_norm

theorem summable_adjoint_comp_boundaryBlock (hβ : 0 < β) (l : ℝ) :
    Summable fun n ↦ (boundaryBlock β l n)† ∘L boundaryBlock β l n :=
  ((summable_norm_bandBlock_mul_one_sub hβ l).of_norm.sub (summable_defectBlock hβ l)).congr
    fun n ↦ by rw [bandBlock_mul_one_sub, add_sub_cancel_right]

/-- **Equation (4.20′) of the erratum**: `B_l (1 - B_l) = ∑ n, M_n† M_n + ∑ n, F_n`. -/
theorem blockOperator_mul_one_sub_eq_add (hβ : 0 < β) (l : ℝ) :
    blockOperator β l * (1 - blockOperator β l) =
      (∑' n, (boundaryBlock β l n)† ∘L boundaryBlock β l n) + ∑' n, defectBlock β l n := by
  rw [blockOperator_mul_one_sub hβ,
    ← (summable_adjoint_comp_boundaryBlock hβ l).tsum_add (summable_defectBlock hβ l)]
  exact tsum_congr fun n ↦ bandBlock_mul_one_sub β l n

end EnhancedAreaLaws
