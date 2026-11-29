/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumComp

/-!
# Convergence of eigenvalue sums

This file contains criteria for the convergence of the sum `∑ μ, mult(μ) • h μ` over the eigenvalues
of an operator, and the identification of the sum of the eigenvalues of a positive trace class
operator with its trace norm.

## Main statements

* `ContinuousLinearMap.eigenvalueSum_ofReal_eq_ofReal`: for a function which is non-negative on
  the eigenvalues and has a convergent eigenvalue sum, the `ℝ≥0∞`-valued eigenvalue sum is the
  real-valued one.
* `ContinuousLinearMap.summable_finrank_eigenspace_smul_of_abs_le_of_ne_top`: a real function
  which is dominated on the eigenvalues by a function `w` with finite `ℝ≥0∞`-valued eigenvalue sum
  has a convergent eigenvalue sum.
* `ContinuousLinearMap.IsPositive.eigenvalueSum_ofReal_eq_eSchattenNorm_one`: for a positive
  compact operator, the sum of the eigenvalues is the trace norm.
* `ContinuousLinearMap.summable_finrank_eigenspace_smul_comp_comm`: for `h 0 = 0`, the eigenvalue
  sum of `h` for `S ∘ T` converges if and only if the one for `T ∘ S` converges.
-/

public section

open Module End Set
open scoped ENNReal InnerProductSpace InnerProduct

namespace ContinuousLinearMap

section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The eigenvalues of a positive contraction lie in `[0, 1]`. -/
theorem IsPositive.eigenvalue_mem_Icc_of_norm_le {A : E →L[𝕜] E} (hA : A.IsPositive)
    (hA' : ‖A‖ ≤ 1) {μ : ℝ} (hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)) : μ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right, ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h : A v = (μ : 𝕜) • v := hv.apply_eq_smul
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have h1 : |μ| * ‖v‖ ≤ 1 * ‖v‖ := by
    calc |μ| * ‖v‖ = ‖A v‖ := by rw [h, norm_smul, RCLike.norm_ofReal]
      _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ ≤ 1 * ‖v‖ := by gcongr
  exact (le_abs_self μ).trans (le_of_mul_le_mul_right h1 hv0)

/-- The eigenvalue sum of a real-valued function, considered as a complex-valued function. -/
theorem eigenvalueSum_ofReal (A : E →L[𝕜] E) (g : ℝ → ℝ) :
    A.eigenvalueSum (fun x ↦ ((g x : ℝ) : ℂ)) = ((A.eigenvalueSum g : ℝ) : ℂ) := by
  simp only [eigenvalueSum, Complex.ofReal_tsum]
  exact tsum_congr fun μ ↦ by simp

/-- If the eigenvalue sum of a real-valued function `g` converges and `g` is non-negative on the
eigenvalues of `A`, then the `ℝ≥0∞`-valued eigenvalue sum of `g` is finite and equal to the
real-valued one. -/
theorem eigenvalueSum_ofReal_eq_ofReal {A : E →L[𝕜] E} {g : ℝ → ℝ}
    (hs : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ)
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ g μ) :
    A.eigenvalueSum (fun x ↦ ENNReal.ofReal (g x)) = ENNReal.ofReal (A.eigenvalueSum g) := by
  have hnn : ∀ μ : ℝ, 0 ≤ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ := fun μ ↦ by
    by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
    · exact nsmul_nonneg (hg μ hμ) _
    · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]
  simp only [eigenvalueSum]
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
  refine tsum_congr fun μ ↦ ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {A : E →L[𝕜] E}

/-- A real function `g` which is dominated on the eigenvalues of `A` by a function `w` whose
`ℝ≥0∞`-valued eigenvalue sum is finite has a convergent eigenvalue sum. -/
theorem summable_finrank_eigenspace_smul_of_abs_le_of_ne_top {w g : ℝ → ℝ}
    (hs : A.eigenvalueSum (fun t ↦ ENNReal.ofReal (w t)) ≠ ∞)
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → |g μ| ≤ w μ) :
    Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ := by
  have h1 := ENNReal.summable_toReal hs
  refine Summable.of_norm_bounded h1 fun μ ↦ ?_
  by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
  · have h0 : 0 ≤ w μ := (abs_nonneg _).trans (hg μ hμ)
    rw [ENNReal.toReal_nsmul, ENNReal.toReal_ofReal h0, nsmul_eq_mul, nsmul_eq_mul, norm_mul,
      Real.norm_natCast, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg μ hμ) (Nat.cast_nonneg _)
  · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]

/-- The real-valued eigenvalue sum of a function `w` which is non-negative on the eigenvalues and
has a finite `ℝ≥0∞`-valued eigenvalue sum. -/
theorem eigenvalueSum_eq_toReal_of_ne_top {w : ℝ → ℝ}
    (hs : A.eigenvalueSum (fun t ↦ ENNReal.ofReal (w t)) ≠ ∞)
    (hw : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ w μ) :
    A.eigenvalueSum w = (A.eigenvalueSum fun t ↦ ENNReal.ofReal (w t)).toReal := by
  have hsum := summable_finrank_eigenspace_smul_of_abs_le_of_ne_top hs
    fun μ hμ ↦ (abs_of_nonneg (hw μ hμ)).le
  rw [eigenvalueSum_ofReal_eq_ofReal hsum hw, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun μ ↦ by
    by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
    · exact nsmul_nonneg (hw μ hμ) _
    · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]

/-- For a positive compact operator, the sum of the eigenvalues, counted with multiplicity, is the
trace norm. -/
theorem IsPositive.eigenvalueSum_ofReal_eq_eSchattenNorm_one [CompleteSpace E]
    (hA : A.IsPositive) (hc : IsCompactOperator A) :
    A.eigenvalueSum (fun t ↦ ENNReal.ofReal t) = A.eSchattenNorm 1 := by
  have h := eSchattenNorm_rpow_eq_eigenvalueSum hA.isSelfAdjoint hc one_ne_zero ENNReal.one_ne_top
  rw [ENNReal.toReal_one, ENNReal.rpow_one] at h
  rw [h]
  refine eigenvalueSum_congr fun μ hμ ↦ ?_
  have h0 : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right
  rw [ENNReal.rpow_one, ← ofReal_norm, Real.norm_of_nonneg h0]

/-- For a positive compact trace class operator, the eigenvalue sum of the identity function
converges, and its value is the trace norm. -/
theorem IsPositive.eigenvalueSum_id [CompleteSpace E] (hA : A.IsPositive)
    (hc : IsCompactOperator A) (h1 : A.eSchattenNorm 1 ≠ ∞) :
    (Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • μ) ∧
      A.eigenvalueSum (fun t : ℝ ↦ t) = (A.eSchattenNorm 1).toReal := by
  have hs : A.eigenvalueSum (fun t ↦ ENNReal.ofReal t) ≠ ∞ := by
    rwa [hA.eigenvalueSum_ofReal_eq_eSchattenNorm_one hc]
  have hnn : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ μ := fun μ hμ ↦
    eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right
  refine ⟨summable_finrank_eigenspace_smul_of_abs_le_of_ne_top hs
    fun μ hμ ↦ (abs_of_nonneg (hnn μ hμ)).le, ?_⟩
  rw [eigenvalueSum_eq_toReal_of_ne_top hs hnn, hA.eigenvalueSum_ofReal_eq_eSchattenNorm_one hc]

/-- For a function `h` with `h 0 = 0`, the summands of the eigenvalue sums of `h` for `S ∘ T` and
for `T ∘ S` coincide. -/
theorem finrank_eigenspace_smul_comp_comm {M : Type*} [AddCommMonoid M] (S : F →L[𝕜] E)
    (T : E →L[𝕜] F) {h : ℝ → M} (h0 : h 0 = 0) (μ : ℝ) :
    finrank 𝕜 (eigenspace ((S ∘L T : E →L[𝕜] E) : End 𝕜 E) (μ : 𝕜)) • h μ =
      finrank 𝕜 (eigenspace ((T ∘L S : F →L[𝕜] F) : End 𝕜 F) (μ : 𝕜)) • h μ := by
  obtain rfl | hμ := eq_or_ne μ 0
  · simp [h0]
  · have hμ' : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ
    exact congrArg (· • h μ) (finrank_eigenspace_comp (T : E →ₗ[𝕜] F) (S : F →ₗ[𝕜] E) hμ')

/-- For a function `h` with `h 0 = 0`, the eigenvalue sum of `h` for `S ∘ T` converges if and only
if the one for `T ∘ S` converges. -/
theorem summable_finrank_eigenspace_smul_comp_comm {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (S : F →L[𝕜] E) (T : E →L[𝕜] F) {h : ℝ → M} (h0 : h 0 = 0) :
    (Summable fun μ : ℝ ↦
      finrank 𝕜 (eigenspace ((S ∘L T : E →L[𝕜] E) : End 𝕜 E) (μ : 𝕜)) • h μ) ↔
      Summable fun μ : ℝ ↦
        finrank 𝕜 (eigenspace ((T ∘L S : F →L[𝕜] F) : End 𝕜 F) (μ : 𝕜)) • h μ := by
  rw [funext (finrank_eigenspace_smul_comp_comm S T h0)]

end ContinuousLinearMap
