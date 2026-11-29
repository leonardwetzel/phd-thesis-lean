/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.ProjectionDefect
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Positive

/-!
# Reduction to an operator on `L²(ℝ)` for the second main result (thesis, equation (5.2))

The proof of the second main result starts from equation (5.2) of the thesis, which expresses the
quantity `tr |1_{Λᶜ} P_Γ 1_Λ|²`, `Λ = [-L, L]²`, through the operator `T_L` on `L²(ℝ)`.

Equation (5.2) is stated in the thesis as `tr |1_{Λᶜ} P_Γ 1_Λ|² = ‖1_Γ T_L 1_{Γᶜ}‖₂²`. This uses
that `T_L` is a projection, which is not the case (see the erratum to the thesis). The correct
identity, proved in this file, has an additional term:
`‖1_{Λᶜ} P_Γ 1_Λ‖₂² = ‖1_{Γᶜ} T_L 1_Γ‖₂² + ‖1_Γ (T_L - T_L²) 1_Γ‖₁`.
The additional term is non-negative and at most `‖T_L - T_L²‖₁`, which is of order `L` by Lemma 1
of the erratum. Therefore the orders of growth in the second main result are not affected.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_two_sq_boxBoundaryOperator`: the corrected equation (5.2).
* `EnhancedAreaLaws.eSchattenNorm_two_sq_bandBoundaryOperator_le`: the lower bound
  `‖1_{Γᶜ} T_L 1_Γ‖₂² ≤ ‖1_{Λᶜ} P_Γ 1_Λ‖₂²`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_boxBoundaryOperator_le`: the upper bound
  `‖1_{Λᶜ} P_Γ 1_Λ‖₂² ≤ ‖1_{Γᶜ} T_L 1_Γ‖₂² + ‖T_L - T_L²‖₁`.
* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound.exists_forall_eSchattenNorm_two_sq_le`: given the
  area-law bound of Leschke, Sobolev and Spitzer,
  `‖1_{Λᶜ} P_Γ 1_Λ‖₂² ≤ ‖1_{Γᶜ} T_l 1_Γ‖₂² + C l` for `B = 1` and all `l ≥ 1`.

## Implementation notes

Note that `‖1_{Γᶜ} T_L 1_Γ‖₂ = ‖1_Γ T_L 1_{Γᶜ}‖₂`, since the two operators are adjoints of each
other.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

variable {B : ℝ} {Γ : Set ℝ}

/-- The operator `1_Γ (T_L - T_L²) 1_Γ` is positive. -/
theorem isPositive_indicatorCLM_comp_sub_comp (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (Lp.indicatorCLM ℂ 2 volume hΓ ∘L
      (momentumBoxOperator hB L - momentumBoxOperator hB L ∘L momentumBoxOperator hB L) ∘L
        Lp.indicatorCLM ℂ 2 volume hΓ).IsPositive := by
  have h := (isPositive_momentumBoxOperator_sub_comp_self hB L).conj_adjoint
    (Lp.indicatorCLM ℂ 2 (volume : Measure ℝ) hΓ)
  rwa [Lp.adjoint_indicatorCLM] at h

/-- **Equation (5.2), corrected**: with `Λ = [-L, L]²`,
`‖1_{Λᶜ} P_Γ 1_Λ‖₂² = ‖1_{Γᶜ} T_L 1_Γ‖₂² + ‖1_Γ (T_L - T_L²) 1_Γ‖₁`. -/
theorem eSchattenNorm_two_sq_boxBoundaryOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2 =
      (bandBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2 +
        (Lp.indicatorCLM ℂ 2 volume hΓ ∘L
          (momentumBoxOperator hB L - momentumBoxOperator hB L ∘L momentumBoxOperator hB L) ∘L
            Lp.indicatorCLM ℂ 2 volume hΓ).eSchattenNorm 1 := by
  have h2 : ((bandBoundaryOperator hB hΓ L)† ∘L bandBoundaryOperator hB hΓ L).IsPositive :=
    ContinuousLinearMap.isPositive_adjoint_comp_self _
  calc (boxBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2
      = ((boxBoundaryOperator hB hΓ L)† ∘L boxBoundaryOperator hB hΓ L).eSchattenNorm 1 :=
        (ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self _).symm
    _ = (boxOperator hB hΓ L - boxOperator hB hΓ L ∘L boxOperator hB hΓ L).eSchattenNorm 1 := by
        rw [boxOperator_sub_comp_self]
    _ = (bandOperator hB hΓ L -
          bandOperator hB hΓ L ∘L bandOperator hB hΓ L).eSchattenNorm 1 := by
        rw [← boxIntertwiner_comp_adjoint, ← adjoint_boxIntertwiner_comp,
          ContinuousLinearMap.eSchattenNorm_adjoint_comp_self_sub _
            (norm_boxIntertwiner_le hB hΓ L)]
    _ = _ := by
        rw [bandOperator_sub_comp_self,
          h2.eSchattenNorm_one_add (isPositive_indicatorCLM_comp_sub_comp hB hΓ L),
          ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

/-- The lower bound `‖1_{Γᶜ} T_L 1_Γ‖₂² ≤ ‖1_{Λᶜ} P_Γ 1_Λ‖₂²`. -/
theorem eSchattenNorm_two_sq_bandBoundaryOperator_le (hB : 0 < B) (hΓ : MeasurableSet Γ)
    (L : ℝ) :
    (bandBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2 ≤
      (boxBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2 := by
  rw [eSchattenNorm_two_sq_boxBoundaryOperator]
  exact le_self_add

/-- The upper bound `‖1_{Λᶜ} P_Γ 1_Λ‖₂² ≤ ‖1_{Γᶜ} T_L 1_Γ‖₂² + ‖T_L - T_L²‖₁`. -/
theorem eSchattenNorm_two_sq_boxBoundaryOperator_le (hB : 0 < B) (hΓ : MeasurableSet Γ)
    (L : ℝ) :
    (boxBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2 ≤
      (bandBoundaryOperator hB hΓ L).eSchattenNorm 2 ^ 2 +
        (momentumBoxOperator hB L -
          momentumBoxOperator hB L ∘L momentumBoxOperator hB L).eSchattenNorm 1 := by
  have h1 : ‖(Lp.indicatorCLM ℂ 2 volume hΓ :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hΓ)
  rw [eSchattenNorm_two_sq_boxBoundaryOperator]
  gcongr
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ _).trans ?_
  refine (mul_le_of_le_one_left' h1).trans ?_
  exact (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ _).trans (mul_le_of_le_one_right' h1)

/-- Given the area-law bound of Leschke, Sobolev and Spitzer, there is a constant `C` such that
`‖1_{Λᶜ} P_Γ 1_Λ‖₂² ≤ ‖1_{Γᶜ} T_l 1_Γ‖₂² + C l` for `B = 1`, every measurable set `Γ` and all
`l ≥ 1`, where `Λ = [-l, l]²`. -/
theorem LowestLandauLevelAreaLawBound.exists_forall_eSchattenNorm_two_sq_le
    (h : LowestLandauLevelAreaLawBound) :
    ∃ C : ℝ≥0, ∀ (Γ : Set ℝ) (hΓ : MeasurableSet Γ) (l : ℝ), 1 ≤ l →
      (boxBoundaryOperator one_pos hΓ l).eSchattenNorm 2 ^ 2 ≤
        (bandBoundaryOperator one_pos hΓ l).eSchattenNorm 2 ^ 2 + C * ENNReal.ofReal l := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_sub_le one_pos
  refine ⟨C, fun Γ hΓ l hl ↦ ?_⟩
  have h1 := hC l hl
  rw [ENNReal.ofReal_one, ENNReal.rpow_one] at h1
  exact (eSchattenNorm_two_sq_boxBoundaryOperator_le one_pos hΓ l).trans (by gcongr)

end EnhancedAreaLaws
