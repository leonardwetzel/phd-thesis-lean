/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceClass

/-!
# The trace norm of positive operators

For a positive operator `T` on a complex Hilbert space, the trace norm can be computed in an
arbitrary Hilbert basis, `‖T‖₁ = ∑ i, ⟪b i, T (b i)⟫`, and it coincides with the trace of `T`. In
particular a positive operator is trace class as soon as `∑ i, ⟪b i, T (b i)⟫` is finite for one
Hilbert basis `b`.

## Main statements

* `ContinuousLinearMap.IsPositive.eSchattenNorm_one_eq_tsum`: `‖T‖₁ = ∑ i, ‖⟪b i, T (b i)⟫‖` for a
  positive operator `T` and every Hilbert basis `b`.
* `ContinuousLinearMap.IsPositive.trace_eq`: the trace of a positive operator is its trace norm.
* `ContinuousLinearMap.IsPositive.eSchattenNorm_one_add`: the trace norm is additive on positive
  operators.
* `ContinuousLinearMap.IsPositive.eSchattenNorm_one_le_of_le`: the trace norm is monotone on
  positive operators.
* `ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self_eq_tsum`:
  `‖T† ∘L T‖₁ = ∑ i, ‖T (b i)‖ ^ 2`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The trace norm of `T† ∘L T` is `∑ i, ‖T (b i)‖ ^ 2`, for every Hilbert basis `b`. -/
theorem eSchattenNorm_one_adjoint_comp_self_eq_tsum (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (T† ∘L T).eSchattenNorm 1 = ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  rw [eSchattenNorm_one_adjoint_comp_self, eSchattenNorm_two_sq T b]

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- A positive operator on a complex Hilbert space is of the form `S† ∘L S`. -/
theorem IsPositive.exists_adjoint_comp_self_eq (hT : T.IsPositive) :
    ∃ S : H →L[ℂ] H, S† ∘L S = T := by
  refine ⟨CFC.sqrt T, ?_⟩
  have hS : (CFC.sqrt T)† = CFC.sqrt T := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  rw [hS, ← mul_def]
  exact CFC.sqrt_mul_sqrt_self T hT.nonneg

/-- The trace norm of a positive operator `T` is `∑ i, ‖⟪b i, T (b i)⟫‖`, for every Hilbert basis
`b`. In particular `T` is trace class if this sum is finite for one Hilbert basis. -/
theorem IsPositive.eSchattenNorm_one_eq_tsum (hT : T.IsPositive) (b : HilbertBasis ι ℂ H) :
    T.eSchattenNorm 1 = ∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ := by
  obtain ⟨S, rfl⟩ := hT.exists_adjoint_comp_self_eq
  rw [eSchattenNorm_one_adjoint_comp_self_eq_tsum S b]
  refine tsum_congr fun i ↦ ?_
  rw [coe_comp, Function.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  congr 1
  rw [← NNReal.coe_inj]
  simp

/-- The trace of a positive operator is its trace norm. -/
theorem IsPositive.trace_eq (hT : T.IsPositive) : T.trace = ((T.eSchattenNorm 1).toReal : ℂ) := by
  obtain ⟨S, rfl⟩ := hT.exists_adjoint_comp_self_eq
  rw [trace_adjoint_comp_self, eSchattenNorm_one_adjoint_comp_self]
  rfl

omit [CompleteSpace H] in
private theorem IsPositive.eNorm_inner_apply (hT : T.IsPositive) (x : H) :
    ‖⟪x, T x⟫_ℂ‖ₑ = ENNReal.ofReal (RCLike.re ⟪x, T x⟫_ℂ) := by
  have h1 : ((RCLike.re ⟪x, T x⟫_ℂ : ℝ) : ℂ) = ⟪x, T x⟫_ℂ :=
    RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm]; exact hT.inner_left_eq_inner_right x x)
  conv_lhs => rw [← h1]
  rw [← ofReal_norm]
  congr 1
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg (hT.re_inner_nonneg_right x))

/-- The trace norm of a positive operator `T` is `∑ i, re ⟪b i, T (b i)⟫`, for every Hilbert basis
`b`. -/
theorem IsPositive.eSchattenNorm_one_eq_tsum_ofReal (hT : T.IsPositive) (b : HilbertBasis ι ℂ H) :
    T.eSchattenNorm 1 = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, T (b i)⟫_ℂ) := by
  rw [hT.eSchattenNorm_one_eq_tsum b]
  exact tsum_congr fun i ↦ hT.eNorm_inner_apply (b i)

/-- The trace norm is additive on positive operators. -/
theorem IsPositive.eSchattenNorm_one_add {A B : H →L[ℂ] H} (hA : A.IsPositive)
    (hB : B.IsPositive) : (A + B).eSchattenNorm 1 = A.eSchattenNorm 1 + B.eSchattenNorm 1 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [(hA.add hB).eSchattenNorm_one_eq_tsum_ofReal b, hA.eSchattenNorm_one_eq_tsum_ofReal b,
    hB.eSchattenNorm_one_eq_tsum_ofReal b, ← tsum_add]
  refine tsum_congr fun i ↦ ?_
  rw [add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (hA.re_inner_nonneg_right _) (hB.re_inner_nonneg_right _)]

/-- The trace norm is monotone on positive operators. -/
theorem IsPositive.eSchattenNorm_one_le_of_le {A B : H →L[ℂ] H} (hA : A.IsPositive)
    (hAB : (B - A).IsPositive) : A.eSchattenNorm 1 ≤ B.eSchattenNorm 1 := by
  have h := hA.eSchattenNorm_one_add hAB
  rw [add_sub_cancel] at h
  rw [h]
  exact le_self_add

end Complex

end ContinuousLinearMap
