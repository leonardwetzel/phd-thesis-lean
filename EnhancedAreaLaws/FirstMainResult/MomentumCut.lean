/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandIntervals
public import EnhancedAreaLaws.FirstMainResult.Compactness
public import EnhancedAreaLaws.FirstMainResult.Kernel
public import EnhancedAreaLaws.FirstMainResult.ProjectionDefect

/-!
# Cut-offs of the operator `T_l` (thesis, Section 4.2.1)

The proof of Theorem 4.2.1 of the thesis works with the operators `1_S T_l 1_{S'}` on `L²(ℝ)` for
various measurable sets `S` and `S'`, where `T_l` is the operator of equation (4.3) for `B = 1`.
This file introduces a name for these operators and collects their algebraic properties, together
with the operator `T_l - T_l²` which replaces the false identity `T_l² = T_l` of the thesis.

## Main definitions

* `EnhancedAreaLaws.momentumCut l hS hS'`: the operator `1_S T_l 1_{S'}`.
* `EnhancedAreaLaws.momentumDefect l`: the positive operator `T_l - T_l²`.
* `EnhancedAreaLaws.TraceDefectBound`: the statement `‖T_l - T_l²‖₁ ≤ C l` for `l ≥ 1`, which is
  Lemma 1 of the erratum for `p = 1`.

## Main statements

* `EnhancedAreaLaws.momentumCut_sub_comp_self`: equations (4.19′) and (4.20′) of the erratum.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_momentumCut`: the Hilbert-Schmidt norm of
  `1_S T_l 1_{S'}` in terms of the kernel (4.4).
* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound.traceDefectBound`: the bound
  `‖T_l - T_l²‖₁ ≤ C l` follows from the area-law bound of Leschke, Sobolev and Spitzer.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct

namespace EnhancedAreaLaws

variable {l : ℝ} {S S' S₁ S₂ P : Set ℝ}

/-! ### The operators `1_S T_l 1_{S'}` -/

/-- The operator `1_S T_l 1_{S'}` on `L²(ℝ)`, where `T_l` is the operator of equation (4.3) of
the thesis for `B = 1`. -/
noncomputable def momentumCut (l : ℝ) (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume hS ∘L momentumBoxOperator one_pos l ∘L Lp.indicatorCLM ℂ 2 volume hS'

theorem bandOperator_eq_momentumCut (hS : MeasurableSet S) (l : ℝ) :
    bandOperator one_pos hS l = momentumCut l hS hS :=
  rfl

theorem bandBoundaryOperator_eq_momentumCut (hS : MeasurableSet S) (l : ℝ) :
    bandBoundaryOperator one_pos hS l = momentumCut l hS.compl hS :=
  rfl

/-- The operator `1_S T_l 1_{S'}` only depends on the sets `S` and `S'`. -/
theorem momentumCut_congr (l : ℝ) {S₁' S₂' : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₁' : MeasurableSet S₁') (hS₂ : MeasurableSet S₂) (hS₂' : MeasurableSet S₂') (h : S₁ = S₂)
    (h' : S₁' = S₂') : momentumCut l hS₁ hS₁' = momentumCut l hS₂ hS₂' := by
  subst h h'
  rfl

theorem adjoint_momentumCut (l : ℝ) (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    (momentumCut l hS hS')† = momentumCut l hS' hS := by
  rw [momentumCut, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    Lp.adjoint_indicatorCLM, Lp.adjoint_indicatorCLM,
    (isSelfAdjoint_momentumBoxOperator one_pos l).adjoint_eq, ContinuousLinearMap.comp_assoc]
  rfl

private theorem norm_indicatorCLM_le' (hS : MeasurableSet S) :
    ‖(Lp.indicatorCLM ℂ 2 volume hS :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ ≤ 1 :=
  Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hS

theorem norm_momentumCut_le (l : ℝ) (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    ‖momentumCut l hS hS'‖ ≤ 1 := by
  have h1 := norm_indicatorCLM_le' hS
  have h2 := norm_indicatorCLM_le' hS'
  have h3 := norm_momentumBoxOperator_le one_pos l
  unfold momentumCut
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The Hilbert-Schmidt norm of `1_S T_l 1_{S'}` is the `L²` norm of the kernel (4.4) on
`S × S'`. -/
theorem eSchattenNorm_two_sq_momentumCut (hl : 0 ≤ l) (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    (momentumCut l hS hS').eSchattenNorm 2 ^ 2 =
      ∫⁻ x in S, ∫⁻ y in S', ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 :=
  eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator one_pos hl hS hS'

theorem indicatorCLM_comp_momentumCut (l : ℝ) (hP : MeasurableSet P) (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    Lp.indicatorCLM ℂ 2 volume hP ∘L momentumCut l hS hS' = momentumCut l (hP.inter hS) hS' := by
  rw [momentumCut, ← ContinuousLinearMap.comp_assoc, Lp.indicatorCLM_comp_indicatorCLM]
  rfl

theorem momentumCut_comp_indicatorCLM (l : ℝ) (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hP : MeasurableSet P) :
    momentumCut l hS hS' ∘L Lp.indicatorCLM ℂ 2 volume hP = momentumCut l hS (hS'.inter hP) := by
  rw [momentumCut, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    Lp.indicatorCLM_comp_indicatorCLM]
  rfl

/-- Additivity of `1_S T_l 1_{S'}` in the set `S`. -/
theorem momentumCut_add_left (l : ℝ) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hd : Disjoint S₁ S₂) (hS' : MeasurableSet S') :
    momentumCut l hS₁ hS' + momentumCut l hS₂ hS' = momentumCut l (hS₁.union hS₂) hS' := by
  rw [momentumCut, momentumCut, momentumCut, Lp.indicatorCLM_union ℂ hS₁ hS₂ hd,
    ContinuousLinearMap.add_comp]

/-- Additivity of `1_S T_l 1_{S'}` in the set `S'`. -/
theorem momentumCut_add_right (l : ℝ) (hS : MeasurableSet S) (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hd : Disjoint S₁ S₂) :
    momentumCut l hS hS₁ + momentumCut l hS hS₂ = momentumCut l hS (hS₁.union hS₂) := by
  rw [momentumCut, momentumCut, momentumCut, Lp.indicatorCLM_union ℂ hS₁ hS₂ hd,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]

/-- Cut-offs with disjoint sets on the left have orthogonal ranges. -/
theorem adjoint_momentumCut_comp_momentumCut_of_disjoint (l : ℝ) (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hd : Disjoint S₁ S₂) (hS : MeasurableSet S)
    (hS' : MeasurableSet S') : (momentumCut l hS₁ hS)† ∘L momentumCut l hS₂ hS' = 0 := by
  have h := Lp.indicatorCLM_comp_indicatorCLM_of_disjoint (E := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ℂ hS₁ hS₂ hd
  rw [adjoint_momentumCut]
  ext1 f
  have h' := congrArg
    (fun X ↦ X (momentumBoxOperator one_pos l (Lp.indicatorCLM ℂ 2 volume hS' f))) h
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h'
  simp only [momentumCut, ContinuousLinearMap.comp_apply, zero_apply]
  rw [h', map_zero, map_zero]

/-- Cut-offs with disjoint sets in the middle annihilate each other. -/
theorem momentumCut_comp_momentumCut_of_disjoint (l : ℝ) (hS : MeasurableSet S)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hd : Disjoint S₁ S₂)
    (hS' : MeasurableSet S') : momentumCut l hS hS₁ ∘L momentumCut l hS₂ hS' = 0 := by
  rw [← adjoint_momentumCut l hS₁ hS]
  exact adjoint_momentumCut_comp_momentumCut_of_disjoint l hS₁ hS₂ hd hS hS'

/-! ### The operator `T_l - T_l²` -/

/-- The operator `T_l - T_l²` on `L²(ℝ)`, for `B = 1`. It is positive and trace class, but it
does not vanish, because `T_l` is not a projection (see the erratum). -/
noncomputable def momentumDefect (l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumBoxOperator one_pos l - momentumBoxOperator one_pos l ∘L momentumBoxOperator one_pos l

theorem isPositive_momentumDefect (l : ℝ) : (momentumDefect l).IsPositive :=
  isPositive_momentumBoxOperator_sub_comp_self one_pos l

/-- **Equations (4.19′) and (4.20′) of the erratum**: for `A = 1_S T_l 1_S`,
`A - A² = (1_{Sᶜ} T_l 1_S)† (1_{Sᶜ} T_l 1_S) + 1_S (T_l - T_l²) 1_S`. -/
theorem momentumCut_sub_comp_self (l : ℝ) (hS : MeasurableSet S) :
    momentumCut l hS hS - momentumCut l hS hS ∘L momentumCut l hS hS =
      (momentumCut l hS.compl hS)† ∘L momentumCut l hS.compl hS +
        Lp.indicatorCLM ℂ 2 volume hS ∘L momentumDefect l ∘L Lp.indicatorCLM ℂ 2 volume hS :=
  bandOperator_sub_comp_self one_pos hS l

/-- The statement of **Lemma 1 of the erratum** for `p = 1`: there is a constant `C` such that
`‖T_l - T_l²‖₁ ≤ C l` for all `l ≥ 1`. -/
def TraceDefectBound : Prop :=
  ∃ C : ℝ≥0, ∀ l : ℝ, 1 ≤ l → (momentumDefect l).eSchattenNorm 1 ≤ C * ENNReal.ofReal l

/-- The bound `‖T_l - T_l²‖₁ ≤ C l` follows from the area-law bound of Leschke, Sobolev and
Spitzer. -/
theorem LowestLandauLevelAreaLawBound.traceDefectBound (h : LowestLandauLevelAreaLawBound) :
    TraceDefectBound := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_sub_le one_pos
  refine ⟨C, fun l hl ↦ ?_⟩
  have h1 := hC l hl
  rwa [ENNReal.ofReal_one, ENNReal.rpow_one] at h1

end EnhancedAreaLaws
