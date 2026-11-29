/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceClassIff

/-!
# The trace norm of an integral of rank one operators

Let `T` be an operator between Hilbert spaces which is given, in the weak sense, as an integral of
rank one operators: `⟪y, T x⟫ = ∫ z, ⟪y, p z⟫ * ⟪q z, x⟫ ∂μ`. Then the trace norm of `T` is at most
`∫ z, ‖p z‖ * ‖q z‖ ∂μ`. This is Lemma 4.2.3 of the thesis, which is taken there from
[Landau and Widom, Eq. (12)] and [Pfirsch and Sobolev, Lemma 5.1].

## Main statements

* `ContinuousLinearMap.eSchattenNorm_one_le_lintegral`: the trace norm estimate.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open MeasureTheory

namespace ContinuousLinearMap

universe u v

variable {𝕜 : Type*} {E : Type u} {F : Type v} {M : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [MeasurableSpace M] {μ : Measure M}

/-- The trace norm of a weak integral of rank one operators `x ↦ ⟪q z, x⟫ • p z` is bounded by the
integral of `‖p z‖ * ‖q z‖`. -/
theorem eSchattenNorm_one_le_lintegral {p : M → F} {q : M → E} {T : E →L[𝕜] F}
    (hp : ∀ y : F, AEMeasurable (fun z ↦ ⟪y, p z⟫_𝕜) μ)
    (hq : ∀ x : E, AEMeasurable (fun z ↦ ⟪q z, x⟫_𝕜) μ)
    (hT : ∀ (y : F) (x : E), ⟪y, T x⟫_𝕜 = ∫ z, ⟪y, p z⟫_𝕜 * ⟪q z, x⟫_𝕜 ∂μ) :
    T.eSchattenNorm 1 ≤ ∫⁻ z, ‖p z‖ₑ * ‖q z‖ₑ ∂μ := by
  refine eSchattenNorm_one_le_of_forall_orthonormal T fun κ φ ψ hφ hψ ↦ ?_
  have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hpt : ∀ z, ∑' k, ‖⟪φ k, p z⟫_𝕜‖ₑ * ‖⟪q z, ψ k⟫_𝕜‖ₑ ≤ ‖p z‖ₑ * ‖q z‖ₑ := fun z ↦ by
    have hsymm : ∀ k, ‖⟪q z, ψ k⟫_𝕜‖ₑ = ‖⟪ψ k, q z⟫_𝕜‖ₑ := fun k ↦ by
      rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]
    calc ∑' k, ‖⟪φ k, p z⟫_𝕜‖ₑ * ‖⟪q z, ψ k⟫_𝕜‖ₑ
        ≤ (∑' k, ‖⟪φ k, p z⟫_𝕜‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∑' k, ‖⟪q z, ψ k⟫_𝕜‖ₑ ^ 2) ^ (1 / 2 : ℝ) := ENNReal.tsum_mul_le_sqrt_tsum_sq_mul _ _
      _ ≤ (‖p z‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (‖q z‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
          · exact hφ.tsum_eNorm_inner_sq_le _
          · simp_rw [hsymm]
            exact hψ.tsum_eNorm_inner_sq_le _
      _ = ‖p z‖ₑ * ‖q z‖ₑ := by rw [hsq, hsq]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  calc ∑ k ∈ s, ‖⟪φ k, T (ψ k)⟫_𝕜‖ₑ
      ≤ ∑ k ∈ s, ∫⁻ z, ‖⟪φ k, p z⟫_𝕜‖ₑ * ‖⟪q z, ψ k⟫_𝕜‖ₑ ∂μ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hT]
        exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun z ↦ eNorm_mul ..)
    _ = ∫⁻ z, ∑ k ∈ s, ‖⟪φ k, p z⟫_𝕜‖ₑ * ‖⟪q z, ψ k⟫_𝕜‖ₑ ∂μ :=
        (lintegral_finsetSum' s fun k _ ↦ ((hp (φ k)).eNorm.mul (hq (ψ k)).eNorm)).symm
    _ ≤ ∫⁻ z, ‖p z‖ₑ * ‖q z‖ₑ ∂μ :=
        lintegral_mono fun z ↦ (sum_le_tsum s).trans (hpt z)

end ContinuousLinearMap
