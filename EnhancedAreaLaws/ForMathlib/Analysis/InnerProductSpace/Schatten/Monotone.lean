/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum

/-!
# Monotonicity of singular values and Schatten norms

If `0 ≤ A ≤ B` are operators on a Hilbert space and `A` is compact, then the singular values of
`A` are dominated by those of `B` (Weyl's monotonicity principle), and hence so are all Schatten
norms.

## Main statements

* `ContinuousLinearMap.le_approxNumber_of_forall_mem`: if `T` is bounded below by `c` on a
  subspace of dimension greater than `n`, then `c ≤ a_n(T)`.
* `ContinuousLinearMap.IsPositive.approxNumber_le_of_le`: Weyl's monotonicity principle,
  `a_n(A) ≤ a_n(B)` for `0 ≤ A ≤ B` with `A` compact.
* `ContinuousLinearMap.IsPositive.eSchattenNorm_le_of_le`: `‖A‖_p ≤ ‖B‖_p` for `0 ≤ A ≤ B` with
  `A` compact.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Module

namespace ContinuousLinearMap

section NormedSpace

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `T` is bounded below by `c` on a subspace of dimension greater than `n`, then the `n`-th
approximation number of `T` is at least `c`. -/
theorem le_approxNumber_of_forall_mem {T : E →L[𝕜] F} (W : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 W] {c : ℝ≥0} {n : ℕ} (hn : n < finrank 𝕜 W)
    (h : ∀ x ∈ W, c * ‖x‖₊ ≤ ‖T x‖₊) : c ≤ T.approxNumber n := by
  refine le_approxNumber fun R hR ↦ ?_
  have := LinearMap.finiteDimensional_range_of_rank_le_natCast hR
  let f : W →ₗ[𝕜] F := (R : E →ₗ[𝕜] F) ∘ₗ W.subtype
  have h1 : finrank 𝕜 (LinearMap.range f) ≤ n :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (LinearMap.finrank_range_le_of_rank_le_natCast hR)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have hker : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot, add_zero] at h2
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hRx : R (x : E) = 0 := hx
  have h3 := h x x.property
  have h4 : ‖T (x : E)‖₊ ≤ ‖T - R‖₊ * ‖(x : E)‖₊ := by
    simpa [hRx] using (T - R).le_opNNNorm (x : E)
  exact le_of_mul_le_mul_right (h3.trans h4) (pos_iff_ne_zero.mpr (by simpa using hx0))

end NormedSpace

section Hilbert

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The expansion of the quadratic form of a self-adjoint operator in a Hilbert basis of
eigenvectors. -/
theorem hasSum_re_inner_apply_of_eigenbasis {A : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    {b : HilbertBasis ι 𝕜 E} {l : ι → ℝ} (hb : ∀ i, A (b i) = (l i : 𝕜) • b i) (x : E) :
    HasSum (fun i ↦ l i * ‖⟪b i, x⟫_𝕜‖ ^ 2) (RCLike.re ⟪x, A x⟫_𝕜) := by
  have h := b.hasSum_inner_mul_inner x (A x)
  have h1 : ∀ i, ⟪x, b i⟫_𝕜 * ⟪b i, A x⟫_𝕜 = ((l i * ‖⟪b i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
    have h2 : ⟪b i, A x⟫_𝕜 = ⟪A (b i), x⟫_𝕜 := (hA.isSymmetric (b i) x).symm
    rw [h2, hb i, inner_smul_left, RCLike.conj_ofReal, mul_left_comm,
      ← inner_conj_symm x (b i), RCLike.conj_mul]
    push_cast
    ring
  simp only [h1] at h
  simpa using RCLike.reCLM.hasSum h

/-- **Weyl's monotonicity principle**: if `0 ≤ A ≤ B` and `A` is compact, then the singular
values of `A` are dominated by those of `B`. -/
theorem IsPositive.approxNumber_le_of_le {A B : E →L[𝕜] E} (hA : A.IsPositive)
    (hAB : (B - A).IsPositive) (hc : IsCompactOperator A) (n : ℕ) :
    A.approxNumber n ≤ B.approxNumber n := by
  classical
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA.isSelfAdjoint hc
  have hl : ∀ i, 0 ≤ l i := fun i ↦ by
    have h := hA.re_inner_nonneg_right (b i)
    rw [hb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
    simpa using h
  have hS : A.IsSchmidtBasis b := fun i j hij ↦ by
    change ⟪A (b i), A (b j)⟫_𝕜 = 0
    rw [hb i, hb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm : ∀ i, ‖A (b i)‖ = l i := fun i ↦ by
    rw [hb i, norm_smul, b.orthonormal.1 i, mul_one, RCLike.norm_ofReal, abs_of_nonneg (hl i)]
  refine le_of_forall_lt fun t ht ↦ ?_
  rw [hS.lt_approxNumber_iff] at ht
  obtain ⟨s, hs, hscard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt ht)
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe (k := n + 1) (by simpa using hscard)
  have hJcard : hsfin.toFinset.card = n + 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), ← hsfin.encard_eq_coe_toFinset_card]
    simpa using hscard
  have hJne : hsfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  set m : ℝ≥0 := hsfin.toFinset.inf' hJne fun i ↦ ‖A (b i)‖₊ with hm_def
  have hm : t < m := (Finset.lt_inf'_iff _).mpr fun i hi ↦ hs (hsfin.mem_toFinset.mp hi)
  have hli : LinearIndependent 𝕜 fun i : hsfin.toFinset ↦ b i :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun i : hsfin.toFinset ↦ b i)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  refine hm.trans_le (le_approxNumber_of_forall_mem
    (Submodule.span 𝕜 (Set.range fun i : hsfin.toFinset ↦ b i)) ?_ fun x hx ↦ ?_)
  · rw [finrank_span_eq_card hli, Fintype.card_coe, hJcard]
    omega
  · have h0 : ∀ i ∉ hsfin.toFinset, ⟪b i, x⟫_𝕜 = 0 := fun i hi ↦ by
      have hle : Submodule.span 𝕜 (Set.range fun j : hsfin.toFinset ↦ b j) ≤
          LinearMap.ker ((innerSL 𝕜 (b i) : E →L[𝕜] 𝕜) : E →ₗ[𝕜] 𝕜) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hij : i ≠ j := fun h ↦ hi (h ▸ j.property)
        simpa using b.orthonormal.2 hij
      simpa using hle hx
    have h1 : (m : ℝ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_𝕜 := by
      refine hasSum_le (fun i ↦ ?_) ((b.hasSum_norm_inner_sq x).mul_left _)
        (hasSum_re_inner_apply_of_eigenbasis hA.isSelfAdjoint hb x)
      by_cases hi : i ∈ hsfin.toFinset
      · have hmi : (m : ℝ) ≤ l i := by
          rw [← hnorm i, ← coe_nnNorm]
          exact_mod_cast Finset.inf'_le _ hi
        gcongr
      · simp [h0 i hi]
    have h2 : RCLike.re ⟪x, A x⟫_𝕜 ≤ RCLike.re ⟪x, B x⟫_𝕜 := by
      have h := hAB.re_inner_nonneg_right x
      rw [sub_apply, inner_sub_right, map_sub] at h
      linarith
    have h3 : RCLike.re ⟪x, B x⟫_𝕜 ≤ ‖x‖ * ‖B x‖ := re_inner_le_norm x (B x)
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h4 : (m : ℝ) * ‖x‖ ≤ ‖B x‖ := by
      refine le_of_mul_le_mul_left ?_ hxpos
      calc ‖x‖ * (m * ‖x‖) = m * ‖x‖ ^ 2 := by ring
        _ ≤ ‖x‖ * ‖B x‖ := (h1.trans h2).trans h3
    exact_mod_cast h4

/-- If `0 ≤ A ≤ B` and `A` is compact, then every Schatten norm of `A` is dominated by the
corresponding Schatten norm of `B`. -/
theorem IsPositive.eSchattenNorm_le_of_le {A B : E →L[𝕜] E} (hA : A.IsPositive)
    (hAB : (B - A).IsPositive) (hc : IsCompactOperator A) (p : ℝ≥0∞) :
    A.eSchattenNorm p ≤ B.eSchattenNorm p := by
  simpa using eSchattenNorm_le_mul_of_approxNumber_le (T := B) (S := A) (c := 1)
    (fun n ↦ by simpa using hA.approxNumber_le_of_le hAB hc n) p

end Hilbert

end ContinuousLinearMap
