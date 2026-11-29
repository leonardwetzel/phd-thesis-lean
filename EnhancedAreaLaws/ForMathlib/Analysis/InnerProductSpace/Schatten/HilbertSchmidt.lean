/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Defs
public import EnhancedAreaLaws.ForMathlib.Analysis.MeanInequalities

/-!
# Hilbert-Schmidt operators

The Schatten `2`-norm of an operator `T` between Hilbert spaces is its *Hilbert-Schmidt norm*. It
can be computed in an arbitrary Hilbert basis `b` of the domain: `‖T‖₂ ^ 2 = ∑ i, ‖T (b i)‖ ^ 2`.

## Main statements

* `ContinuousLinearMap.tsum_eNorm_apply_sq_eq`: the sum `∑ i, ‖T (b i)‖ ^ 2` does not depend on
  the Hilbert basis `b`.
* `ContinuousLinearMap.eSchattenNorm_two_sq`: `‖T‖₂ ^ 2 = ∑ i, ‖T (b i)‖ ^ 2` for every Hilbert
  basis `b`.
* `ContinuousLinearMap.isCompactOperator_of_tsum_eNorm_apply_sq_ne_top`: Hilbert-Schmidt operators
  are compact.
* `ContinuousLinearMap.eSchattenNorm_two_add_le`: the triangle inequality for the Hilbert-Schmidt
  norm.
* `ContinuousLinearMap.tsum_eNorm_apply_sq_le`: Bessel's inequality
  `∑ k, ‖T (v k)‖ ^ 2 ≤ ‖T‖₂ ^ 2` for an orthonormal family `v`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology

/-- **Bessel's inequality** in `ℝ≥0∞`. -/
theorem Orthonormal.tsum_eNorm_inner_sq_le {𝕜 E κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v : κ → E} (hv : Orthonormal 𝕜 v) (x : E) :
    ∑' k, ‖⟪v k, x⟫_𝕜‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have h := ENNReal.ofReal_le_ofReal (hv.sum_inner_products_le (x := x) (s := s))
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity] at h
  simpa [ENNReal.ofReal_pow, ofReal_norm] using h

namespace ContinuousLinearMap

variable {𝕜 E F ι ι' κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem eNorm_inner_apply_eq (T : E →L[𝕜] F) (x : E) (y : F) :
    ‖⟪y, T x⟫_𝕜‖ₑ = ‖⟪x, (T†) y⟫_𝕜‖ₑ := by
  rw [← adjoint_inner_left, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- The Hilbert-Schmidt sums of `T` and `T†` agree, for arbitrary Hilbert bases of the domain and
the codomain. -/
theorem tsum_eNorm_apply_sq_eq_tsum_eNorm_adjoint_apply_sq (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (b' : HilbertBasis ι' 𝕜 F) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' j, ‖(T†) (b' j)‖ₑ ^ 2 := by
  calc ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' i, ∑' j, ‖⟪b' j, T (b i)⟫_𝕜‖ₑ ^ 2 := by
        simp_rw [b'.tsum_eNorm_inner_sq]
    _ = ∑' j, ∑' i, ‖⟪b' j, T (b i)⟫_𝕜‖ₑ ^ 2 := tsum_comm
    _ = ∑' j, ∑' i, ‖⟪b i, (T†) (b' j)⟫_𝕜‖ₑ ^ 2 :=
        tsum_congr fun j ↦ tsum_congr fun i ↦ by rw [eNorm_inner_apply_eq]
    _ = ∑' j, ‖(T†) (b' j)‖ₑ ^ 2 := by simp_rw [b.tsum_eNorm_inner_sq]

/-- The Hilbert-Schmidt sum `∑ i, ‖T (b i)‖ ^ 2` does not depend on the Hilbert basis `b`. -/
theorem tsum_eNorm_apply_sq_eq (T : E →L[𝕜] F) (b₁ : HilbertBasis ι 𝕜 E)
    (b₂ : HilbertBasis ι' 𝕜 E) : ∑' i, ‖T (b₁ i)‖ₑ ^ 2 = ∑' i, ‖T (b₂ i)‖ₑ ^ 2 := by
  obtain ⟨w, b', -⟩ := exists_hilbertBasis 𝕜 F
  rw [T.tsum_eNorm_apply_sq_eq_tsum_eNorm_adjoint_apply_sq b₁ b',
    T.tsum_eNorm_apply_sq_eq_tsum_eNorm_adjoint_apply_sq b₂ b']

omit [CompleteSpace E] [CompleteSpace F] in
/-- The expansion of `T x` with respect to an arbitrary Hilbert basis. -/
theorem hasSum_inner_smul_apply (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • T (b i)) (T x) := by
  simpa [b.repr_apply_apply] using (b.hasSum_repr x).mapL T

omit [CompleteSpace E] in
/-- An operator with finite Hilbert-Schmidt sum is compact. -/
theorem isCompactOperator_of_tsum_eNorm_apply_sq_ne_top {T : E →L[𝕜] F} (b : HilbertBasis ι 𝕜 E)
    (h : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto_approxNumber ?_
  refine tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩
  have hε2 : (0 : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) ^ 2 := by
    have : 0 < ε / 2 := half_pos hε
    positivity
  obtain ⟨J, hJ⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero h).eventually (gt_mem_nhds hε2)).exists
  have hbound : T.approxNumber J.card ≤ ε / 2 := by
    refine approxNumber_card_le_of_forall_inner_eq_zero b fun x hx ↦ ?_
    set s : Set ι := {i | i ∉ J} with hs
    have h1 : ‖T x‖ₑ ≤ ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ * s.indicator (fun i ↦ ‖T (b i)‖ₑ) i := by
      rw [← (T.hasSum_inner_smul_apply b x).tsum_eq]
      refine eNorm_tsum_le_tsum_eNorm.trans (le_of_eq (tsum_congr fun i ↦ ?_))
      by_cases hi : i ∈ J
      · simp [hx i hi]
      · simp [hs, hi, eNorm_smul]
    have h2 := ENNReal.tsum_mul_le_sqrt_tsum_sq_mul (fun i ↦ ‖⟪b i, x⟫_𝕜‖ₑ)
      (s.indicator fun i ↦ ‖T (b i)‖ₑ)
    have h3 : ∑' i, s.indicator (fun i ↦ ‖T (b i)‖ₑ) i ^ 2 = ∑' i : s, ‖T (b i)‖ₑ ^ 2 := by
      rw [tsum_subtype s fun i ↦ ‖T (b i)‖ₑ ^ 2]
      refine tsum_congr fun i ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi]
    have h4 : (∑' i : s, ‖T (b i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [one_div, ENNReal.rpow_inv_le_iff (by positivity), ENNReal.rpow_two]
      exact hJ.le
    have h5 : (‖x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ‖x‖ₑ := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    rw [b.tsum_eNorm_inner_sq, h3, h5] at h2
    have h6 : ‖T x‖ₑ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) * ‖x‖ₑ := by
      rw [mul_comm]
      exact (h1.trans h2).trans (by gcongr)
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm] at h6
    exact_mod_cast h6
  exact eventually_atTop.mpr ⟨J.card, fun n hn ↦
    ((T.antitone_approxNumber hn).trans hbound).trans_lt (NNReal.half_lt_self hε.ne')⟩

/-- The square of the Hilbert-Schmidt norm (the Schatten `2`-norm) of `T` is the sum of the squares
of the norms `‖T (b i)‖`, for every Hilbert basis `b` of the domain. -/
theorem eSchattenNorm_two_sq (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.eSchattenNorm 2 ^ 2 = ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  by_cases hT : IsCompactOperator T
  · obtain ⟨w, b₀, hb₀⟩ := hT.exists_isSchmidtBasis
    have h := hb₀.eSchattenNorm_rpow hT (p := 2) (by simp) (by simp)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    rw [h, T.tsum_eNorm_apply_sq_eq b₀ b]
  · have h1 : T.eSchattenNorm 2 = ∞ := by
      by_contra h
      exact hT (isCompactOperator_of_eSchattenNorm_ne_top (by simp) (by simp) h)
    have h2 : ∑' i, ‖T (b i)‖ₑ ^ 2 = ∞ := by
      by_contra h
      exact hT (isCompactOperator_of_tsum_eNorm_apply_sq_ne_top b h)
    rw [h1, h2]
    simp

/-- The Hilbert-Schmidt norm of `T` in terms of an arbitrary Hilbert basis of the domain. -/
theorem eSchattenNorm_two_eq (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.eSchattenNorm 2 = (∑' i, ‖T (b i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← T.eSchattenNorm_two_sq b, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- **Bessel's inequality** for the Hilbert-Schmidt norm: the sum `∑ k, ‖T (v k)‖ ^ 2` over an
orthonormal family `v` is bounded by the square of the Hilbert-Schmidt norm of `T`. -/
theorem tsum_eNorm_apply_sq_le (T : E →L[𝕜] F) {v : κ → E} (hv : Orthonormal 𝕜 v) :
    ∑' k, ‖T (v k)‖ₑ ^ 2 ≤ T.eSchattenNorm 2 ^ 2 := by
  obtain ⟨w, b', -⟩ := exists_hilbertBasis 𝕜 F
  calc ∑' k, ‖T (v k)‖ₑ ^ 2 = ∑' k, ∑' j, ‖⟪b' j, T (v k)⟫_𝕜‖ₑ ^ 2 := by
        simp_rw [b'.tsum_eNorm_inner_sq]
    _ = ∑' j, ∑' k, ‖⟪b' j, T (v k)⟫_𝕜‖ₑ ^ 2 := tsum_comm
    _ = ∑' j, ∑' k, ‖⟪v k, (T†) (b' j)⟫_𝕜‖ₑ ^ 2 :=
        tsum_congr fun j ↦ tsum_congr fun k ↦ by rw [eNorm_inner_apply_eq]
    _ ≤ ∑' j, ‖(T†) (b' j)‖ₑ ^ 2 := tsum_le_tsum fun j ↦ hv.tsum_eNorm_inner_sq_le _
    _ = T.eSchattenNorm 2 ^ 2 := by rw [← (T†).eSchattenNorm_two_sq b', eSchattenNorm_adjoint]

/-- The triangle inequality for the Hilbert-Schmidt norm. -/
theorem eSchattenNorm_two_add_le (S T : E →L[𝕜] F) :
    (S + T).eSchattenNorm 2 ≤ S.eSchattenNorm 2 + T.eSchattenNorm 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  simp only [eSchattenNorm_two_eq _ b, ← ENNReal.rpow_two]
  refine le_trans ?_ (ENNReal.Lp_add_le_tsum _ _ one_le_two)
  gcongr with i
  exact eNorm_add_le _ _

end ContinuousLinearMap
