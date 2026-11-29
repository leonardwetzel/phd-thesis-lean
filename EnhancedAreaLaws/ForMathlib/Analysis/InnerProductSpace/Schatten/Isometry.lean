/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Defs

/-!
# Approximation numbers and Schatten norms under composition with isometries

Approximation numbers, and hence Schatten norms, do not change under composition with a surjective
linear isometry on either side. Between Hilbert spaces, composition on the left with an arbitrary
linear isometry and composition on the right with the adjoint of a linear isometry do not change
them either. In particular, unitarily equivalent operators have the same singular values.

## Main statements

* `ContinuousLinearMap.approxNumber_comp_linearIsometryEquiv`,
  `ContinuousLinearMap.approxNumber_linearIsometryEquiv_comp`: invariance of approximation numbers
  under composition with surjective linear isometries.
* `ContinuousLinearMap.approxNumber_linearIsometry_comp`,
  `ContinuousLinearMap.approxNumber_comp_adjoint_linearIsometry`: invariance under composition on
  the left with a linear isometry `J` and on the right with `J†`, between Hilbert spaces.
* The corresponding statements for `ContinuousLinearMap.eSchattenNorm`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct

namespace ContinuousLinearMap

section NormedSpace

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

theorem nnNorm_coe_linearIsometryEquiv_le (U : E ≃ₗᵢ[𝕜] F) : ‖(U : E →L[𝕜] F)‖₊ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- Operators with the same approximation numbers have the same Schatten norms. -/
theorem eSchattenNorm_congr_of_approxNumber_eq {S : E' →L[𝕜] F'} {T : E →L[𝕜] F}
    (h : ∀ n, S.approxNumber n = T.approxNumber n) (p : ℝ≥0∞) :
    S.eSchattenNorm p = T.eSchattenNorm p := by
  refine le_antisymm ?_ ?_
  · simpa using eSchattenNorm_le_mul_of_approxNumber_le (T := T) (S := S) (c := 1)
      (fun n ↦ by simp [h n]) p
  · simpa using eSchattenNorm_le_mul_of_approxNumber_le (T := S) (S := T) (c := 1)
      (fun n ↦ by simp [h n]) p

/-- Composition on the right with a surjective linear isometry does not change the approximation
numbers. -/
theorem approxNumber_comp_linearIsometryEquiv (T : E →L[𝕜] F) (U : E' ≃ₗᵢ[𝕜] E) (n : ℕ) :
    (T ∘L (U : E' →L[𝕜] E)).approxNumber n = T.approxNumber n := by
  refine le_antisymm ?_ ?_
  · exact (approxNumber_comp_le_right T _ n).trans
      (mul_le_of_le_one_right' (nnNorm_coe_linearIsometryEquiv_le U))
  · have h : T = (T ∘L (U : E' →L[𝕜] E)) ∘L (U.symm : E →L[𝕜] E') := by
      ext x
      simp
    calc T.approxNumber n
        = ((T ∘L (U : E' →L[𝕜] E)) ∘L (U.symm : E →L[𝕜] E')).approxNumber n := by rw [← h]
      _ ≤ (T ∘L (U : E' →L[𝕜] E)).approxNumber n :=
        (approxNumber_comp_le_right _ _ n).trans
          (mul_le_of_le_one_right' (nnNorm_coe_linearIsometryEquiv_le U.symm))

/-- Composition on the left with a surjective linear isometry does not change the approximation
numbers. -/
theorem approxNumber_linearIsometryEquiv_comp (U : F ≃ₗᵢ[𝕜] F') (T : E →L[𝕜] F) (n : ℕ) :
    ((U : F →L[𝕜] F') ∘L T).approxNumber n = T.approxNumber n := by
  refine le_antisymm ?_ ?_
  · exact (approxNumber_comp_le_left _ T n).trans
      (mul_le_of_le_one_left' (nnNorm_coe_linearIsometryEquiv_le U))
  · have h : T = (U.symm : F' →L[𝕜] F) ∘L ((U : F →L[𝕜] F') ∘L T) := by
      ext x
      simp
    calc T.approxNumber n
        = ((U.symm : F' →L[𝕜] F) ∘L ((U : F →L[𝕜] F') ∘L T)).approxNumber n := by rw [← h]
      _ ≤ ((U : F →L[𝕜] F') ∘L T).approxNumber n :=
        (approxNumber_comp_le_left _ _ n).trans
          (mul_le_of_le_one_left' (nnNorm_coe_linearIsometryEquiv_le U.symm))

/-- Composition on the right with a surjective linear isometry does not change the Schatten
norms. -/
theorem eSchattenNorm_comp_linearIsometryEquiv (T : E →L[𝕜] F) (U : E' ≃ₗᵢ[𝕜] E) (p : ℝ≥0∞) :
    (T ∘L (U : E' →L[𝕜] E)).eSchattenNorm p = T.eSchattenNorm p :=
  eSchattenNorm_congr_of_approxNumber_eq (approxNumber_comp_linearIsometryEquiv T U) p

/-- Composition on the left with a surjective linear isometry does not change the Schatten
norms. -/
theorem eSchattenNorm_linearIsometryEquiv_comp (U : F ≃ₗᵢ[𝕜] F') (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    ((U : F →L[𝕜] F') ∘L T).eSchattenNorm p = T.eSchattenNorm p :=
  eSchattenNorm_congr_of_approxNumber_eq (approxNumber_linearIsometryEquiv_comp U T) p

end NormedSpace

section Hilbert

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace E] in
/-- Composition on the left with a linear isometry between Hilbert spaces does not change the
approximation numbers. -/
theorem approxNumber_linearIsometry_comp (J : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (J.toContinuousLinearMap ∘L T).approxNumber n = T.approxNumber n := by
  have hJ : ‖J.toContinuousLinearMap‖₊ ≤ 1 := J.norm_toContinuousLinearMap_le
  have hJ' : ‖J.toContinuousLinearMap†‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  refine le_antisymm ((approxNumber_comp_le_left _ T n).trans (mul_le_of_le_one_left' hJ)) ?_
  have h : T = (J.toContinuousLinearMap†) ∘L (J.toContinuousLinearMap ∘L T) := by
    rw [← comp_assoc, (norm_map_iff_adjoint_comp_self _).1 J.norm_map, one_def, id_comp]
  calc T.approxNumber n
      = ((J.toContinuousLinearMap†) ∘L (J.toContinuousLinearMap ∘L T)).approxNumber n := by
        rw [← h]
    _ ≤ (J.toContinuousLinearMap ∘L T).approxNumber n :=
      (approxNumber_comp_le_left _ _ n).trans (mul_le_of_le_one_left' hJ')

omit [CompleteSpace F] in
/-- Composition on the right with the adjoint of a linear isometry between Hilbert spaces does not
change the approximation numbers. -/
theorem approxNumber_comp_adjoint_linearIsometry (T : E →L[𝕜] F) (J : E →ₗᵢ[𝕜] G) (n : ℕ) :
    (T ∘L J.toContinuousLinearMap†).approxNumber n = T.approxNumber n := by
  have hJ : ‖J.toContinuousLinearMap‖₊ ≤ 1 := J.norm_toContinuousLinearMap_le
  have hJ' : ‖J.toContinuousLinearMap†‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  refine le_antisymm ((approxNumber_comp_le_right T _ n).trans (mul_le_of_le_one_right' hJ')) ?_
  have h : T = (T ∘L J.toContinuousLinearMap†) ∘L J.toContinuousLinearMap := by
    rw [comp_assoc, (norm_map_iff_adjoint_comp_self _).1 J.norm_map, one_def, comp_id]
  calc T.approxNumber n
      = ((T ∘L J.toContinuousLinearMap†) ∘L J.toContinuousLinearMap).approxNumber n := by
        rw [← h]
    _ ≤ (T ∘L J.toContinuousLinearMap†).approxNumber n :=
      (approxNumber_comp_le_right _ _ n).trans (mul_le_of_le_one_right' hJ)

omit [CompleteSpace E] in
/-- Composition on the left with a linear isometry between Hilbert spaces does not change the
Schatten norms. -/
theorem eSchattenNorm_linearIsometry_comp (J : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (J.toContinuousLinearMap ∘L T).eSchattenNorm p = T.eSchattenNorm p :=
  eSchattenNorm_congr_of_approxNumber_eq (approxNumber_linearIsometry_comp J T) p

omit [CompleteSpace F] in
/-- Composition on the right with the adjoint of a linear isometry between Hilbert spaces does not
change the Schatten norms. -/
theorem eSchattenNorm_comp_adjoint_linearIsometry (T : E →L[𝕜] F) (J : E →ₗᵢ[𝕜] G)
    (p : ℝ≥0∞) : (T ∘L J.toContinuousLinearMap†).eSchattenNorm p = T.eSchattenNorm p :=
  eSchattenNorm_congr_of_approxNumber_eq (approxNumber_comp_adjoint_linearIsometry T J) p

end Hilbert

end ContinuousLinearMap
