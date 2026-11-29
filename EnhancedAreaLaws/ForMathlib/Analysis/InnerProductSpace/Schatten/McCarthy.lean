/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidt

/-!
# McCarthy's inequality

For an operator `T` between Hilbert spaces, an exponent `0 < q ≤ 2` and an arbitrary Hilbert basis
`e` of the domain, `‖T‖_q ^ q ≤ ∑ k, ‖T (e k)‖ ^ q`. For `q = 2` this is an equality
(`ContinuousLinearMap.eSchattenNorm_two_sq`), and for Schmidt bases it is an equality for all `q`
(`ContinuousLinearMap.IsSchmidtBasis.eSchattenNorm_rpow`). The inequality is the main tool for
bounding Schatten quasi-norms with exponent below one from above.

## Main statements

* `ENNReal.tsum_mul_rpow_le_rpow_tsum_mul`: Jensen's inequality for the concave function
  `x ↦ x ^ r`, `0 < r ≤ 1`, and infinite convex combinations.
* `ContinuousLinearMap.eSchattenNorm_rpow_le_tsum_eNorm_apply_rpow`: McCarthy's inequality.

## References

* C. A. McCarthy, *c_p*, Israel J. Math. 5 (1967), 249–271.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct

namespace ENNReal

/-- **Jensen's inequality** for the concave function `x ↦ x ^ r`, `0 < r ≤ 1`, and weights of
total mass at most one. -/
theorem tsum_mul_rpow_le_rpow_tsum_mul {ι : Type*} (w a : ι → ℝ≥0∞) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) (hw : ∑' i, w i ≤ 1) : ∑' i, w i * a i ^ r ≤ (∑' i, w i * a i) ^ r := by
  obtain rfl | hr := hr₁.eq_or_lt
  · simp
  have hr' : 0 < 1 - r := sub_pos.mpr hr
  have hpq : (1 / r).HolderConjugate (1 / (1 - r)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by rw [lt_div_iff₀ hr₀]; linarith, by simp⟩
  have h := inner_le_Lp_mul_Lq_tsum (fun i ↦ (w i * a i) ^ r) (fun i ↦ w i ^ (1 - r)) hpq
  have h1 : ∀ i, (w i * a i) ^ r * w i ^ (1 - r) = w i * a i ^ r := fun i ↦ by
    rw [mul_rpow_of_nonneg _ _ hr₀.le, mul_right_comm, ← rpow_add_of_nonneg _ _ hr₀.le hr'.le,
      add_sub_cancel, rpow_one]
  have h2 : ∀ i, ((w i * a i) ^ r) ^ (1 / r) = w i * a i := fun i ↦ by
    rw [← rpow_mul, mul_one_div_cancel hr₀.ne', rpow_one]
  have h3 : ∀ i, (w i ^ (1 - r)) ^ (1 / (1 - r)) = w i := fun i ↦ by
    rw [← rpow_mul, mul_one_div_cancel hr'.ne', rpow_one]
  simp only [h1, h2, h3, one_div_one_div] at h
  calc ∑' i, w i * a i ^ r ≤ (∑' i, w i * a i) ^ r * (∑' i, w i) ^ (1 - r) := h
    _ ≤ (∑' i, w i * a i) ^ r * 1 := by
        gcongr
        exact rpow_le_one hw hr'.le
    _ = (∑' i, w i * a i) ^ r := mul_one _

end ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The key identity for a Schmidt basis, in `ℝ≥0∞`. -/
theorem IsSchmidtBasis.tsum_eNorm_inner_sq_mul {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}
    (hb : T.IsSchmidtBasis b) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ ^ 2 * ‖T (b i)‖ₑ ^ 2 = ‖T x‖ₑ ^ 2 := by
  have h := hb.hasSum_norm_apply_sq x
  have h' := ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) h.summable
  rw [h.tsum_eq] at h'
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h']
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]

/-- **McCarthy's inequality**: for `0 < q ≤ 2` and every Hilbert basis `e` of the domain, the
`q`-th power of the Schatten `q`-norm of `T` is bounded by `∑ k, ‖T (e k)‖ ^ q`. -/
theorem eSchattenNorm_rpow_le_tsum_eNorm_apply_rpow (T : E →L[𝕜] F) {q : ℝ≥0∞} (hq₀ : q ≠ 0)
    (hq : q ≤ 2) (e : HilbertBasis κ 𝕜 E) :
    T.eSchattenNorm q ^ q.toReal ≤ ∑' k, ‖T (e k)‖ₑ ^ q.toReal := by
  have hq' : q ≠ ∞ := (hq.trans_lt ENNReal.ofNat_lt_top).ne
  have hpos : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq'
  have hle : q.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq
  set r : ℝ := q.toReal / 2 with hr
  have hr₀ : 0 < r := by positivity
  have hr₁ : r ≤ 1 := by rw [hr]; linarith
  have hpow : ∀ x : ℝ≥0∞, (x ^ 2) ^ r = x ^ q.toReal := fun x ↦ by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, hr]
    congr 1
    ring
  by_cases hT : IsCompactOperator T
  · obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
    have hbe : ∀ i, ∑' k, ‖⟪b i, e k⟫_𝕜‖ₑ ^ 2 = 1 := fun i ↦ by
      have h1 : ∀ k, ‖⟪b i, e k⟫_𝕜‖ₑ = ‖⟪e k, b i⟫_𝕜‖ₑ := fun k ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]
      simp_rw [h1, e.tsum_eNorm_inner_sq, ← ofReal_norm, b.orthonormal.1 i]
      simp
    have heb : ∀ k, ∑' i, ‖⟪b i, e k⟫_𝕜‖ₑ ^ 2 = 1 := fun k ↦ by
      simp_rw [b.tsum_eNorm_inner_sq, ← ofReal_norm, e.orthonormal.1 k]
      simp
    calc T.eSchattenNorm q ^ q.toReal = ∑' i, ‖T (b i)‖ₑ ^ q.toReal :=
          hb.eSchattenNorm_rpow hT hq₀ hq'
      _ = ∑' i, ∑' k, ‖⟪b i, e k⟫_𝕜‖ₑ ^ 2 * (‖T (b i)‖ₑ ^ 2) ^ r := by
          refine tsum_congr fun i ↦ ?_
          rw [ENNReal.tsum_mul_right, hbe i, one_mul, hpow]
      _ = ∑' k, ∑' i, ‖⟪b i, e k⟫_𝕜‖ₑ ^ 2 * (‖T (b i)‖ₑ ^ 2) ^ r := tsum_comm
      _ ≤ ∑' k, (∑' i, ‖⟪b i, e k⟫_𝕜‖ₑ ^ 2 * ‖T (b i)‖ₑ ^ 2) ^ r :=
          tsum_le_tsum fun k ↦
            ENNReal.tsum_mul_rpow_le_rpow_tsum_mul _ _ hr₀ hr₁ (heb k).le
      _ = ∑' k, ‖T (e k)‖ₑ ^ q.toReal := by
          refine tsum_congr fun k ↦ ?_
          rw [hb.tsum_eNorm_inner_sq_mul, hpow]
  · suffices h : ∑' k, ‖T (e k)‖ₑ ^ q.toReal = ∞ by
      rw [h]
      exact le_top
    by_contra h
    refine hT (isCompactOperator_of_tsum_eNorm_apply_sq_ne_top e ?_)
    have hbound : ∀ k, ‖T (e k)‖ₑ ^ 2 ≤ ‖T‖ₑ ^ (2 - q.toReal) * ‖T (e k)‖ₑ ^ q.toReal := by
      intro k
      have h1 : ‖T (e k)‖ₑ ≤ ‖T‖ₑ := by
        have h2 := T.le_opNNNorm (e k)
        have h3 : ‖e k‖₊ = 1 := by
          rw [← NNReal.coe_inj]
          simpa using e.orthonormal.1 k
        rw [h3, mul_one] at h2
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
        exact_mod_cast h2
      calc ‖T (e k)‖ₑ ^ 2 = ‖T (e k)‖ₑ ^ (2 - q.toReal) * ‖T (e k)‖ₑ ^ q.toReal := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hpos.le, sub_add_cancel,
              ENNReal.rpow_two]
        _ ≤ ‖T‖ₑ ^ (2 - q.toReal) * ‖T (e k)‖ₑ ^ q.toReal := by
            gcongr
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) h

end ContinuousLinearMap
