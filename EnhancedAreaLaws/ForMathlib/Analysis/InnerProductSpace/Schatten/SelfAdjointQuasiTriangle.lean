/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenCalculus
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Monotone
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.QuasiTriangle

/-!
# The `p`-triangle inequality for self-adjoint operators

For `0 < p ≤ 1` the Schatten `p`-quasi-norm satisfies the `p`-triangle inequality
`‖A + B‖_p ^ p ≤ ‖A‖_p ^ p + ‖B‖_p ^ p` for self-adjoint operators `A` and `B` on a complex Hilbert
space. This extends `ContinuousLinearMap.IsPositive.eSchattenNorm_rpow_add_le` from positive to
self-adjoint operators.

A compact self-adjoint operator `A` is the difference `A = A₊ - A₋` of its positive part
`A₊ = max(A, 0)` and its negative part `A₋ = max(-A, 0)`, which are defined by the functional
calculus `ContinuousLinearMap.eigenCalculus`, and `‖A‖_p ^ p = ‖A₊‖_p ^ p + ‖A₋‖_p ^ p`. For
`Z = A + B` we have `Z ≤ A₊ + B₊` and `-Z ≤ A₋ + B₋`. A version of Weyl's monotonicity principle
for the positive part gives `‖Z₊‖_p ≤ ‖A₊ + B₊‖_p` and `‖Z₋‖_p = ‖(-Z)₊‖_p ≤ ‖A₋ + B₋‖_p`, and
the `p`-triangle inequality for positive operators applies to `A₊ + B₊` and `A₋ + B₋`.

## Main statements

* `ContinuousLinearMap.eigenCalculus_comp_neg`: the functional calculus of `-A`.
* `ContinuousLinearMap.eigenCalculus_max_sub_eigenCalculus_max_neg`: `A = A₊ - A₋` for a compact
  self-adjoint operator `A`.
* `ContinuousLinearMap.approxNumber_eigenCalculus_max_le`: Weyl's monotonicity principle for the
  positive part, `a_n(A₊) ≤ a_n(B)` if `A ≤ B` and `A` is compact and self-adjoint.
* `ContinuousLinearMap.eSchattenNorm_rpow_eq_add_eigenCalculus_max`:
  `‖A‖_p ^ p = ‖A₊‖_p ^ p + ‖A₋‖_p ^ p` for a compact self-adjoint operator `A`.
* `IsSelfAdjoint.eSchattenNorm_rpow_add_le`: the `p`-triangle inequality for self-adjoint
  operators on a complex Hilbert space.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Module End

namespace ContinuousLinearMap

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The functional calculus of `-A`: `h(-A) = g(A)` for `g μ = h (-μ)`. -/
theorem eigenCalculus_comp_neg (A : E →L[𝕜] E) (h : ℝ → 𝕜) :
    eigenCalculus A (fun μ ↦ h (-μ)) = eigenCalculus (-A) h := by
  by_cases hA : IsSelfAdjoint A
  swap
  · rw [eigenCalculus_of_not_isSelfAdjoint hA,
      eigenCalculus_of_not_isSelfAdjoint fun h' ↦ hA (by simpa using h'.neg)]
  by_cases hc : IsCompactOperator A
  swap
  · rw [eigenCalculus_of_not_isCompactOperator hc,
      eigenCalculus_of_not_isCompactOperator fun h' ↦ hc (by simpa using h'.neg)]
  by_cases hh : BoundedOnEigenvalues A fun μ ↦ h (-μ)
  · refine eq_eigenCalculus_of_apply hA.neg hc.neg fun x μ hx ↦ ?_
    have hx' : A x = ((-μ : ℝ) : 𝕜) • x := by
      rw [RCLike.ofReal_neg, neg_smul, ← hx, neg_apply, neg_neg]
    rw [eigenCalculus_apply_of_apply_eq_smul hA hc hh hx', neg_neg]
  · rw [eigenCalculus_of_not_boundedOnEigenvalues hh, eigenCalculus_of_not_boundedOnEigenvalues]
    rintro ⟨C, hC⟩
    refine hh ⟨C, fun μ hμ ↦ hC (-μ) ?_⟩
    rw [toLinearMap_neg, hasEigenvalue_neg_iff, RCLike.ofReal_neg, neg_neg]
    exact hμ

end RCLike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The function `μ ↦ max μ 0` is bounded on the eigenvalues of every operator. -/
theorem boundedOnEigenvalues_max (A : E →L[ℂ] E) :
    BoundedOnEigenvalues A fun μ ↦ ((max μ 0 : ℝ) : ℂ) := by
  refine ⟨‖A‖, fun μ hμ ↦ le_trans ?_ (abs_le_norm_of_hasEigenvalue hμ)⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_total μ 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]

/-- The function `μ ↦ max (-μ) 0` is bounded on the eigenvalues of every operator. -/
theorem boundedOnEigenvalues_max_neg (A : E →L[ℂ] E) :
    BoundedOnEigenvalues A fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ) := by
  refine ⟨‖A‖, fun μ hμ ↦ le_trans ?_ (abs_le_norm_of_hasEigenvalue hμ)⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_total μ 0 with h | h
  · rw [max_eq_left (neg_nonneg.mpr h), abs_neg]
  · simp [max_eq_right (neg_nonpos.mpr h)]

variable [CompleteSpace E]

/-- The positive part `A₊ = max(A, 0)` of an operator is positive. -/
theorem isPositive_eigenCalculus_max (A : E →L[ℂ] E) :
    (eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)).IsPositive :=
  isPositive_eigenCalculus A fun _ _ ↦ le_max_right _ _

/-- The negative part `A₋ = max(-A, 0)` of an operator is positive. -/
theorem isPositive_eigenCalculus_max_neg (A : E →L[ℂ] E) :
    (eigenCalculus A fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ)).IsPositive :=
  isPositive_eigenCalculus A fun _ _ ↦ le_max_right _ _

/-- A compact self-adjoint operator is the difference `A = A₊ - A₋` of its positive part and its
negative part. -/
theorem eigenCalculus_max_sub_eigenCalculus_max_neg {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) :
    (eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)) -
      (eigenCalculus A fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ)) = A := by
  rw [← eigenCalculus_sub hA hc (boundedOnEigenvalues_max A) (boundedOnEigenvalues_max_neg A)]
  refine (eigenCalculus_congr fun μ _ ↦ ?_).trans (eigenCalculus_id hA hc)
  rw [Pi.sub_apply, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
  rfl

/-- The positive part of `-A` is the negative part of `A`. -/
theorem eigenCalculus_neg_max (A : E →L[ℂ] E) :
    (eigenCalculus (-A) fun μ ↦ ((max μ 0 : ℝ) : ℂ)) =
      eigenCalculus A fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ) :=
  (eigenCalculus_comp_neg A _).symm

/-- **Weyl's monotonicity principle** for the positive part: if `A` is compact and self-adjoint
and `A ≤ B`, then the singular values of the positive part `A₊ = max(A, 0)` are dominated by those
of `B`. Neither positivity nor compactness of `B` is required. -/
theorem approxNumber_eigenCalculus_max_le {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) (hAB : (B - A).IsPositive) (n : ℕ) :
    (eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)).approxNumber n ≤ B.approxNumber n := by
  classical
  set P := eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  have hPb : ∀ i, P (b i) = ((max (l i) 0 : ℝ) : ℂ) • b i := fun i ↦
    eigenCalculus_apply_of_apply_eq_smul hA hc (boundedOnEigenvalues_max A) (hb i)
  have hS : P.IsSchmidtBasis b := fun i j hij ↦ by
    change ⟪P (b i), P (b j)⟫_ℂ = 0
    rw [hPb i, hPb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm : ∀ i, ‖P (b i)‖ = max (l i) 0 := fun i ↦ by
    rw [hPb i, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_of_nonneg (le_max_right _ _)]
  refine le_of_forall_lt fun t ht ↦ ?_
  rw [hS.lt_approxNumber_iff] at ht
  obtain ⟨s, hs, hscard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt ht)
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe (k := n + 1) (by simpa using hscard)
  have hJcard : hsfin.toFinset.card = n + 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), ← hsfin.encard_eq_coe_toFinset_card]
    simpa using hscard
  have hJne : hsfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  set m : ℝ≥0 := hsfin.toFinset.inf' hJne fun i ↦ ‖P (b i)‖₊
  have hm : t < m := (Finset.lt_inf'_iff _).mpr fun i hi ↦ hs (hsfin.mem_toFinset.mp hi)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt t.coe_nonneg (by exact_mod_cast hm)
  have hli : LinearIndependent ℂ fun i : hsfin.toFinset ↦ b i :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : hsfin.toFinset ↦ b i)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine hm.trans_le (le_approxNumber_of_forall_mem
    (Submodule.span ℂ (Set.range fun i : hsfin.toFinset ↦ b i)) ?_ fun x hx ↦ ?_)
  · rw [finrank_span_eq_card hli, Fintype.card_coe, hJcard]
    omega
  · have h0 : ∀ i ∉ hsfin.toFinset, ⟪b i, x⟫_ℂ = 0 := fun i hi ↦ by
      have hle : Submodule.span ℂ (Set.range fun j : hsfin.toFinset ↦ b j) ≤
          LinearMap.ker ((innerSL ℂ (b i) : E →L[ℂ] ℂ) : E →ₗ[ℂ] ℂ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hij : i ≠ j := fun h ↦ hi (h ▸ j.property)
        simpa using b.orthonormal.2 hij
      simpa using hle hx
    have h1 : (m : ℝ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ := by
      refine hasSum_le (fun i ↦ ?_) ((b.hasSum_norm_inner_sq x).mul_left _)
        (hasSum_re_inner_apply_of_eigenbasis hA hb x)
      by_cases hi : i ∈ hsfin.toFinset
      · have hmi : (m : ℝ) ≤ max (l i) 0 := by
          rw [← hnorm i, ← coe_nnNorm]
          exact_mod_cast Finset.inf'_le _ hi
        have hl0 : 0 ≤ l i := by
          by_contra! hneg
          rw [max_eq_right hneg.le] at hmi
          linarith
        rw [max_eq_left hl0] at hmi
        gcongr
      · simp [h0 i hi]
    have h2 : RCLike.re ⟪x, A x⟫_ℂ ≤ RCLike.re ⟪x, B x⟫_ℂ := by
      have h := hAB.re_inner_nonneg_right x
      rw [sub_apply, inner_sub_right, map_sub] at h
      linarith
    have h3 : RCLike.re ⟪x, B x⟫_ℂ ≤ ‖x‖ * ‖B x‖ := re_inner_le_norm x (B x)
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h4 : (m : ℝ) * ‖x‖ ≤ ‖B x‖ := by
      refine le_of_mul_le_mul_left ?_ hxpos
      calc ‖x‖ * (m * ‖x‖) = m * ‖x‖ ^ 2 := by ring
        _ ≤ ‖x‖ * ‖B x‖ := (h1.trans h2).trans h3
    exact_mod_cast h4

/-- If `A` is compact and self-adjoint and `A ≤ B`, then every Schatten norm of the positive part
`A₊ = max(A, 0)` is dominated by the corresponding Schatten norm of `B`. -/
theorem eSchattenNorm_eigenCalculus_max_le {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) (hAB : (B - A).IsPositive) (p : ℝ≥0∞) :
    (eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)).eSchattenNorm p ≤ B.eSchattenNorm p := by
  simpa using eSchattenNorm_le_mul_of_approxNumber_le (T := B)
    (S := eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)) (c := 1)
    (fun n ↦ by simpa using approxNumber_eigenCalculus_max_le hA hc hAB n) p

/-- For a compact self-adjoint operator `A`, the `p`-th power of the Schatten `p`-norm of `A` is
the sum of the corresponding powers for its positive part `A₊` and its negative part `A₋`. -/
theorem eSchattenNorm_rpow_eq_add_eigenCalculus_max {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    A.eSchattenNorm p ^ p.toReal =
      (eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)).eSchattenNorm p ^ p.toReal +
        (eigenCalculus A fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ)).eSchattenNorm p ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eSchattenNorm_rpow_eq_eigenvalueSum hA hc hp₀ hp,
    eSchattenNorm_rpow_eigenCalculus hA hc (boundedOnEigenvalues_max A) (by simp) hp₀ hp,
    eSchattenNorm_rpow_eigenCalculus hA hc (boundedOnEigenvalues_max_neg A) (by simp) hp₀ hp,
    ← eigenvalueSum_add]
  congr 1
  funext μ
  rw [Pi.add_apply]
  rcases le_total μ 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    simp [eNorm_eq_nnNorm, ENNReal.zero_rpow_of_pos hpos]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    simp [eNorm_eq_nnNorm, ENNReal.zero_rpow_of_pos hpos]

/-- The **`p`-triangle inequality** for the Schatten `p`-quasi-norm, `0 < p ≤ 1`, and
self-adjoint operators on a complex Hilbert space. No compactness is assumed: if `A` or `B` is not
compact, then the right-hand side is infinite. -/
theorem _root_.IsSelfAdjoint.eSchattenNorm_rpow_add_le {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (A + B).eSchattenNorm p ^ p.toReal ≤
      A.eSchattenNorm p ^ p.toReal + B.eSchattenNorm p ^ p.toReal := by
  have hp' : p ≠ ∞ := (hp.trans_lt ENNReal.one_lt_top).ne
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  by_cases hcA : IsCompactOperator A
  swap
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp' hcA, ENNReal.top_rpow_of_pos hpos]
    simp
  by_cases hcB : IsCompactOperator B
  swap
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp' hcB, ENNReal.top_rpow_of_pos hpos]
    simp
  have hPA := isPositive_eigenCalculus_max A
  have hNA := isPositive_eigenCalculus_max_neg A
  have hPB := isPositive_eigenCalculus_max B
  have hNB := isPositive_eigenCalculus_max_neg B
  have hA' := eigenCalculus_max_sub_eigenCalculus_max_neg hA hcA
  have hB' := eigenCalculus_max_sub_eigenCalculus_max_neg hB hcB
  set PA := eigenCalculus A fun μ ↦ ((max μ 0 : ℝ) : ℂ)
  set NA := eigenCalculus A fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ)
  set PB := eigenCalculus B fun μ ↦ ((max μ 0 : ℝ) : ℂ)
  set NB := eigenCalculus B fun μ ↦ ((max (-μ) 0 : ℝ) : ℂ)
  have hZ : IsSelfAdjoint (A + B) := hA.add hB
  have hcZ : IsCompactOperator (A + B) := hcA.add hcB
  have h1 : (PA + PB) - (A + B) = NA + NB := by
    calc (PA + PB) - (A + B) = (PA + PB) - ((PA - NA) + (PB - NB)) := by rw [hA', hB']
      _ = NA + NB := by abel
  have h2 : (NA + NB) - -(A + B) = PA + PB := by
    calc (NA + NB) - -(A + B) = (NA + NB) + ((PA - NA) + (PB - NB)) := by
          rw [hA', hB', sub_neg_eq_add]
      _ = PA + PB := by abel
  have hP := eSchattenNorm_eigenCalculus_max_le hZ hcZ (B := PA + PB)
    (by rw [h1]; exact hNA.add hNB) p
  have hN := eSchattenNorm_eigenCalculus_max_le hZ.neg hcZ.neg (B := NA + NB)
    (by rw [h2]; exact hPA.add hPB) p
  rw [eigenCalculus_neg_max] at hN
  rw [eSchattenNorm_rpow_eq_add_eigenCalculus_max hZ hcZ hp₀ hp',
    eSchattenNorm_rpow_eq_add_eigenCalculus_max hA hcA hp₀ hp',
    eSchattenNorm_rpow_eq_add_eigenCalculus_max hB hcB hp₀ hp', add_add_add_comm]
  calc _ ≤ (PA + PB).eSchattenNorm p ^ p.toReal + (NA + NB).eSchattenNorm p ^ p.toReal := by
        gcongr
    _ ≤ _ := add_le_add (hPA.eSchattenNorm_rpow_add_le hPB hp₀ hp)
        (hNA.eSchattenNorm_rpow_add_le hNB hp₀ hp)

end ContinuousLinearMap
