/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf

/-!
# The operators `T† T - (T† T)²` and `T T† - (T T†)²` have the same Schatten norms

For a contraction `T` between complex Hilbert spaces, the positive operators `T† T - (T† T)²` and
`T T† - (T T†)²` have the same Schatten norms. Indeed, with `D = (1 - T T†) ^ (1/2)` and `S = D T`
one has `S† S = T† T - (T† T)²` and `S S† = T T† - (T T†)²`.

For the operator `T = 1_{[-l,l]²} U*` this is the identity (E7) in the erratum to the thesis.

## Main statements

* `ContinuousLinearMap.exists_adjoint_comp_self_eq_sub`: the factorization through `S`.
* `ContinuousLinearMap.eSchattenNorm_adjoint_comp_self_sub`: the equality of the Schatten norms.
-/

public section

open scoped ENNReal InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For a contraction `T` there is an operator `S` with `S† S = T† T - (T† T)²` and
`S S† = T T† - (T T†)²`. -/
theorem exists_adjoint_comp_self_eq_sub (T : E →L[ℂ] F) (hT : ‖T‖ ≤ 1) :
    ∃ S : E →L[ℂ] F, S† ∘L S = T† ∘L T - (T† ∘L T) ∘L (T† ∘L T) ∧
      S ∘L S† = T ∘L T† - (T ∘L T†) ∘L (T ∘L T†) := by
  set a : F →L[ℂ] F := T ∘L T† with ha_def
  have ha : 0 ≤ a := (isPositive_self_comp_adjoint T).nonneg
  have ha1 : a ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg a ha]
    calc ‖a‖ ≤ ‖T‖ * ‖T†‖ := opNorm_comp_le _ _
      _ = ‖T‖ * ‖T‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  set D : F →L[ℂ] F := CFC.sqrt (1 - a) with hD_def
  have hDD : D * D = 1 - a := CFC.sqrt_mul_sqrt_self (1 - a) hb
  have hDadj : D† = D := (CFC.sqrt_nonneg (1 - a)).isSelfAdjoint.adjoint_eq
  have hcomm : Commute D a :=
    Commute.cfcₙ_nnreal ((Commute.one_left a).sub_left (Commute.refl a)) _
  refine ⟨D ∘L T, ?_, ?_⟩
  · rw [adjoint_comp, hDadj]
    calc (T† ∘L D) ∘L (D ∘L T) = T† ∘L (D * D) ∘L T := rfl
      _ = T† ∘L T - (T† ∘L T) ∘L (T† ∘L T) := by
        rw [hDD, ha_def]
        ext x
        simp
  · rw [adjoint_comp, hDadj]
    calc (D ∘L T) ∘L (T† ∘L D) = D * a * D := rfl
      _ = a * (D * D) := by rw [hcomm.eq, mul_assoc]
      _ = T ∘L T† - (T ∘L T†) ∘L (T ∘L T†) := by
        rw [hDD, mul_sub, mul_one]
        rfl

/-- For a contraction `T` between complex Hilbert spaces, the operators `T† T - (T† T)²` and
`T T† - (T T†)²` have the same Schatten norms. -/
theorem eSchattenNorm_adjoint_comp_self_sub (T : E →L[ℂ] F) (hT : ‖T‖ ≤ 1) (p : ℝ≥0∞) :
    (T† ∘L T - (T† ∘L T) ∘L (T† ∘L T)).eSchattenNorm p =
      (T ∘L T† - (T ∘L T†) ∘L (T ∘L T†)).eSchattenNorm p := by
  obtain ⟨S, h1, h2⟩ := exists_adjoint_comp_self_eq_sub T hT
  rw [← h1, ← h2, eSchattenNorm_adjoint_comp_self, eSchattenNorm_self_comp_adjoint]

end ContinuousLinearMap
