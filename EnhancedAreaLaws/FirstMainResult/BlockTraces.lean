/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockReduction
public import EnhancedAreaLaws.FirstMainResult.GaussSineKernelBounds
public import EnhancedAreaLaws.FirstMainResult.GaussSineOperator

/-!
# The traces of `s_J (B_l)` and `a_J (B_l)` by block comparison (thesis, Lemma 4.2.7)

Let `B_l = ∑ n, 1_{I_n} T_l 1_{I_n}` be the block-diagonal part of `1_{βΓ} T_l 1_{βΓ}`, where
`I_n = [2nβ, (2n + 1)β]`. This file proves Lemma 4.2.7 of the thesis in the corrected form of the
erratum, for the set `βΓ` (equations (4.49′), (4.50′) and (4.182), (4.183)):
`tr s_J (B_l) = (l / β) tr X_l ^ J + O(l)` and
`tr a_J (B_l) = (l / β) tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J) + O(l)`, where
`X_l = 1_{[0,β]} S_l 1_{ℝ \ [0,β]} S_l 1_{[0,β]}` is the operator of equation (4.48) and `S_l` is
the convolution operator of Definition 4.2.5.

## Main definitions

* `EnhancedAreaLaws.gaussSineBoundary l a b`: the operator `1_{[a,b]ᶜ} S_l 1_{[a,b]}`.
* `EnhancedAreaLaws.gaussSineX l a b`: the operator `X_l` of equation (4.48) for the interval
  `[a, b]`, defined as `N† N` with `N = 1_{[a,b]ᶜ} S_l 1_{[a,b]}`.
* `EnhancedAreaLaws.gaussSineBlock l a b`: the operator `1_{[a,b]} S_l 1_{[a,b]}`.

## Main statements

* `ContinuousLinearMap.trace_conj_linearIsometryEquiv`: the trace is invariant under unitary
  conjugation.
* `EnhancedAreaLaws.trace_bandGaussSineX_pow`: `tr X_l ^ J` does not depend on the position of the
  interval.
* `EnhancedAreaLaws.exists_forall_norm_trace_symm_blockOperator_sub_le_of_blockComparison`:
  equation (4.49′), by block comparison.
* `EnhancedAreaLaws.exists_forall_norm_trace_asymm_blockOperator_sub_le_of_blockComparison`:
  equation (4.50′), by block comparison.

## Implementation notes

* The operator `S_l` is not introduced as an operator on `L²(ℝ)`, only its cut-offs
  `S_l 1_{[a,b]}` (`EnhancedAreaLaws.gaussSineCutoff`), which are Hilbert-Schmidt operators.
* The proof of Lemma 4.2.7 in this file differs from the one in the thesis, which is formalized
  in `FirstMainResult/BlockChainSums.lean` and used for the main results; the proof here is an
  alternative. The thesis writes the traces as integrals over `ℝ ^ (2J)` and evaluates the sum
  over the blocks with Lemma A.1.1, see (4.52)-(4.70). Here each
  diagonal block `B_n = 1_{I_n} T_l 1_{I_n}` is compared with the translate of `X_l` to `I_n` in
  trace norm: by (4.20′), `s_1 (B_n) = M_n† M_n + F_n` with `M_n = 1_{I_nᶜ} T_l 1_{I_n}` and
  `F_n = 1_{I_n} (T_l - T_l²) 1_{I_n}`, and `X_l = N† N`, so that
  `‖s_1 (B_n) - X_n‖₁ ≤ (‖M_n‖₂ + ‖N_n‖₂) ‖M_n - N_n‖₂ + ‖F_n‖₁`. For the blocks inside
  `[-l, l]` the kernels of `T_l` and of `S_l` differ by a Gaussian in the distance of the block to
  the points `± l`; the blocks outside of `[-l, l]` contribute `O(l)` in total; and the number of
  blocks inside `[-l, l]` is `l / β + O(1)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct

/-! ### The trace is invariant under unitary conjugation -/

namespace HilbertBasis

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The image of a Hilbert basis under a unitary operator. -/
noncomputable def mapLinearIsometryEquiv (b : HilbertBasis ι 𝕜 E) (U : E ≃ₗᵢ[𝕜] F) :
    HilbertBasis ι 𝕜 F :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

@[simp]
theorem mapLinearIsometryEquiv_apply (b : HilbertBasis ι 𝕜 E) (U : E ≃ₗᵢ[𝕜] F) (i : ι) :
    b.mapLinearIsometryEquiv U i = U (b i) := by
  classical
  rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]
  rfl

end HilbertBasis

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The trace of a trace class operator is invariant under conjugation with a unitary
operator. -/
theorem trace_conj_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] F) {T : E →L[𝕜] E}
    (hT : T.eSchattenNorm 1 ≠ ∞) :
    ((U : E →L[𝕜] F) ∘L T ∘L (U.symm : F →L[𝕜] E)).trace = T.trace := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hT' : ((U : E →L[𝕜] F) ∘L T ∘L (U.symm : F →L[𝕜] E)).eSchattenNorm 1 ≠ ∞ := by
    rw [eSchattenNorm_linearIsometryEquiv_comp, eSchattenNorm_comp_linearIsometryEquiv]
    exact hT
  rw [trace_eq_tsum hT' (b.mapLinearIsometryEquiv U), trace_eq_tsum hT b]
  refine tsum_congr fun k ↦ ?_
  rw [HilbertBasis.mapLinearIsometryEquiv_apply, comp_apply, comp_apply]
  simp

/-- Conjugation with a unitary operator maps `S† ∘ S` to `(U S U⁻¹)† ∘ (U S U⁻¹)`. -/
theorem adjoint_conj_comp_conj (U : E ≃ₗᵢ[𝕜] F) (S : E →L[𝕜] E) :
    ((U : E →L[𝕜] F) ∘L S ∘L (U.symm : F →L[𝕜] E))† ∘L
        ((U : E →L[𝕜] F) ∘L S ∘L (U.symm : F →L[𝕜] E)) =
      (U : E →L[𝕜] F) ∘L (S† ∘L S) ∘L (U.symm : F →L[𝕜] E) := by
  have h1 : (U : E →L[𝕜] F)† = (U.symm : F →L[𝕜] E) := U.adjoint_eq_symm
  have h2 : (U.symm : F →L[𝕜] E)† = (U : E →L[𝕜] F) := by
    rw [← h1, adjoint_adjoint]
  rw [adjoint_comp, adjoint_comp, h1, h2]
  ext x
  simp

omit [CompleteSpace E] [CompleteSpace F] in
/-- Conjugation with a unitary operator commutes with products. -/
theorem conj_mul_conj (U : E ≃ₗᵢ[𝕜] F) (S T : E →L[𝕜] E) :
    ((U : E →L[𝕜] F) ∘L S ∘L (U.symm : F →L[𝕜] E)) *
        ((U : E →L[𝕜] F) ∘L T ∘L (U.symm : F →L[𝕜] E)) =
      (U : E →L[𝕜] F) ∘L (S * T) ∘L (U.symm : F →L[𝕜] E) := by
  ext x
  simp

omit [CompleteSpace E] [CompleteSpace F] in
/-- Conjugation with a unitary operator commutes with powers. -/
theorem conj_pow (U : E ≃ₗᵢ[𝕜] F) (S : E →L[𝕜] E) (J : ℕ) :
    ((U : E →L[𝕜] F) ∘L S ∘L (U.symm : F →L[𝕜] E)) ^ J =
      (U : E →L[𝕜] F) ∘L (S ^ J) ∘L (U.symm : F →L[𝕜] E) := by
  induction J with
  | zero =>
    ext x
    simp
  | succ J ih => rw [pow_succ, ih, conj_mul_conj, pow_succ]

end ContinuousLinearMap

namespace MeasureTheory.Lp

variable {α : Type*} {m : MeasurableSpace α} {E : Type*} [NormedAddCommGroup E]
  (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure α}

/-- The operator `indicatorCLM 𝕜 p μ hs` only depends on the set `s`. -/
theorem indicatorCLM_congr {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s = t) :
    (indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ) = indicatorCLM 𝕜 p μ ht := by
  subst h
  rfl

end MeasureTheory.Lp

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### The operators `X_l` and `1_{[a,b]} S_l 1_{[a,b]}` -/

/-- The operator `1_{[a,b]ᶜ} S_l 1_{[a,b]}` on `L²(ℝ)`. -/
noncomputable def gaussSineBoundary (l a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
    gaussSineCutoff l a b

/-- The operator `X_l = 1_{[a,b]} S_l 1_{ℝ \ [a,b]} S_l 1_{[a,b]}` of equation (4.48) of the
thesis (there for `[a, b] = [0, 1]`), written as `N† N` with `N = 1_{[a,b]ᶜ} S_l 1_{[a,b]}`. -/
noncomputable def gaussSineX (l a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (gaussSineBoundary l a b)† ∘L gaussSineBoundary l a b

/-- The operator `1_{[a,b]} S_l 1_{[a,b]}` on `L²(ℝ)`. -/
noncomputable def gaussSineBlock (l a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L
    gaussSineCutoff l a b

private theorem norm_indicatorCLM_le'' {S : Set ℝ} (hS : MeasurableSet S) :
    ‖(Lp.indicatorCLM ℂ 2 volume hS :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ ≤ 1 :=
  Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hS

theorem norm_gaussSineBoundary_le (hl : 0 < l) (a b : ℝ) : ‖gaussSineBoundary l a b‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul (norm_indicatorCLM_le'' _) (norm_gaussSineCutoff_le hl a b) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

theorem norm_gaussSineBlock_le (hl : 0 < l) (a b : ℝ) : ‖gaussSineBlock l a b‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul (norm_indicatorCLM_le'' _) (norm_gaussSineCutoff_le hl a b) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- The operator `X_l` is a contraction. -/
theorem norm_gaussSineX_le (hl : 0 < l) (a b : ℝ) : ‖gaussSineX l a b‖ ≤ 1 := by
  have h := norm_gaussSineBoundary_le hl a b
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul h h (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The trace norm of `X_l` is the square of the Hilbert-Schmidt norm of
`1_{[a,b]ᶜ} S_l 1_{[a,b]}`. -/
theorem eSchattenNorm_one_gaussSineX (l a b : ℝ) :
    (gaussSineX l a b).eSchattenNorm 1 = (gaussSineBoundary l a b).eSchattenNorm 2 ^ 2 :=
  ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self _

/-- The Hilbert-Schmidt norm of `1_{[a,b]ᶜ} S_l 1_{[a,b]}` in terms of the function `s_l`. -/
theorem eSchattenNorm_two_sq_gaussSineBoundary (l a b : ℝ) :
    (gaussSineBoundary l a b).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in (Icc a b)ᶜ, ∫⁻ y in Icc a b, ‖((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 :=
  eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff l a b _

/-! ### Translation invariance -/

/-- The operator `1_{[a,b]ᶜ} S_l 1_{[a,b]}` on a translated interval is unitarily equivalent to
the one on the original interval. -/
theorem affineUnitary_comp_gaussSineBoundary_comp_symm (l a b c : ℝ) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
        gaussSineBoundary l (a + c) (b + c) ∘L
        ((affineUnitary c one_pos).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
      gaussSineBoundary l a b := by
  have h := affineUnitary_comp_indicatorCLM_comp_gaussSineCutoff_comp_symm l a b c
    (measurableSet_Icc : MeasurableSet (Icc a b)).compl
  have hset : (fun x : ℝ ↦ x - c) ⁻¹' (Icc a b)ᶜ = (Icc (a + c) (b + c))ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]
  rw [gaussSineBoundary, gaussSineBoundary, ← h]
  congr 3
  exact Lp.indicatorCLM_congr ℂ _ _ hset.symm

/-- The operator `1_{[a,b]} S_l 1_{[a,b]}` on a translated interval is unitarily equivalent to
the one on the original interval. -/
theorem affineUnitary_comp_gaussSineBlock_comp_symm (l a b c : ℝ) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
        gaussSineBlock l (a + c) (b + c) ∘L
        ((affineUnitary c one_pos).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
      gaussSineBlock l a b := by
  have h := affineUnitary_comp_indicatorCLM_comp_gaussSineCutoff_comp_symm l a b c
    (measurableSet_Icc : MeasurableSet (Icc a b))
  have hset : (fun x : ℝ ↦ x - c) ⁻¹' (Icc a b) = Icc (a + c) (b + c) := by
    ext x
    simp only [mem_preimage, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]
  rw [gaussSineBlock, gaussSineBlock, ← h]
  congr 3
  exact Lp.indicatorCLM_congr ℂ _ _ hset.symm

/-- The operator `X_l` on a translated interval is unitarily equivalent to the one on the
original interval. -/
theorem affineUnitary_comp_gaussSineX_comp_symm (l a b c : ℝ) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
        gaussSineX l (a + c) (b + c) ∘L
        ((affineUnitary c one_pos).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
      gaussSineX l a b := by
  rw [gaussSineX, gaussSineX, ← ContinuousLinearMap.adjoint_conj_comp_conj,
    affineUnitary_comp_gaussSineBoundary_comp_symm]

/-- The operator `X_l ^ J` is trace class for `J ≠ 0` if `X_l` is. -/
theorem eSchattenNorm_one_gaussSineX_pow_le (hl : 0 < l) (a b : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    ((gaussSineX l a b) ^ J).eSchattenNorm 1 ≤ (gaussSineBoundary l a b).eSchattenNorm 2 ^ 2 := by
  refine (ContinuousLinearMap.eSchattenNorm_one_pow_le _ hJ).trans ?_
  rw [eSchattenNorm_one_gaussSineX]
  refine mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (norm_gaussSineX_le hl a b)

theorem eSchattenNorm_two_gaussSineBoundary_ne_top (l a b : ℝ) :
    (gaussSineBoundary l a b).eSchattenNorm 2 ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (eSchattenNorm_two_gaussSineCutoff_ne_top l a b))
    (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 2)

/-- The operator `X_l ^ J` is trace class for `J ≠ 0`. -/
theorem eSchattenNorm_one_gaussSineX_pow_ne_top (hl : 0 < l) (a b : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    ((gaussSineX l a b) ^ J).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (eSchattenNorm_two_gaussSineBoundary_ne_top l a b))
    (eSchattenNorm_one_gaussSineX_pow_le hl a b hJ)

/-- The operator `1_{[a,b]} S_l 1_{[a,b]} X_l ^ J` is trace class for `J ≠ 0`. -/
theorem eSchattenNorm_one_gaussSineBlock_mul_pow_ne_top (hl : 0 < l) (a b : ℝ) {J : ℕ}
    (hJ : J ≠ 0) : (gaussSineBlock l a b * (gaussSineX l a b) ^ J).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (eSchattenNorm_one_gaussSineX_pow_ne_top hl a b hJ))
    (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1)

end EnhancedAreaLaws

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The trace of a series of operators which converges absolutely in trace norm, compared with a
multiple of a fixed number `x`: the terms with index in a finite set `r` are compared with `x`,
the other ones are estimated by their trace norms. -/
theorem eNorm_trace_tsum_sub_card_mul_le {ι : Type*} [Countable ι] [DecidableEq ι]
    {R : ι → E →L[𝕜] E} (hR : ∑' i, (R i).eSchattenNorm 1 ≠ ∞) (r : Finset ι) (x : 𝕜) :
    ‖(∑' i, R i).trace - (r.card : 𝕜) * x‖ₑ ≤
      ∑ i ∈ r, ‖(R i).trace - x‖ₑ + ∑' i, if i ∈ r then 0 else (R i).eSchattenNorm 1 := by
  have h1 := hasSum_trace_tsum hR
  have h2 : HasSum (fun i ↦ if i ∈ r then x else 0) ((r.card : 𝕜) * x) := by
    have h : HasSum (fun i ↦ if i ∈ r then x else 0) (∑ i ∈ r, if i ∈ r then x else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
    have e : ∑ i ∈ r, (if i ∈ r then x else 0) = (r.card : 𝕜) * x := by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
    rwa [e] at h
  have h3 := h1.sub h2
  rw [← h3.tsum_eq]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have h4 : ∑ i ∈ r, ‖(R i).trace - x‖ₑ =
      ∑' i, if i ∈ r then ‖(R i).trace - x‖ₑ else 0 := by
    rw [tsum_eq_sum (s := r) fun i hi ↦ ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
  rw [h4, ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  by_cases hi : i ∈ r
  · simp only [ite_eq_left hi, add_zero, le_refl]
  · simp only [ite_eq_right hi, sub_zero, zero_add]
    exact eNorm_trace_le _

end ContinuousLinearMap

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### The operators `X_l` on the connected components of `βΓ` -/

/-- The operator `1_{I_nᶜ} S_l 1_{I_n}`, where `I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def bandGaussSineBoundary (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  gaussSineBoundary l (2 * n * β) ((2 * n + 1) * β)

/-- The operator `X_l` for the interval `I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def bandGaussSineX (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  gaussSineX l (2 * n * β) ((2 * n + 1) * β)

/-- The operator `1_{I_n} S_l 1_{I_n}`, where `I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def bandGaussSineBlock (β l : ℝ) (n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  gaussSineBlock l (2 * n * β) ((2 * n + 1) * β)

theorem bandGaussSineX_eq (β l : ℝ) (n : ℤ) :
    bandGaussSineX β l n = (bandGaussSineBoundary β l n)† ∘L bandGaussSineBoundary β l n :=
  rfl

private theorem band_endpoints (β : ℝ) (n : ℤ) :
    (2 * (n : ℝ) + 1) * β = 2 * n * β + β := by
  ring

/-- The Hilbert-Schmidt norm of `1_{I_nᶜ} S_l 1_{I_n}` grows at most logarithmically, uniformly
in `n`. -/
theorem exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l → ∀ n : ℤ,
      (bandGaussSineBoundary β l n).eSchattenNorm 2 ^ 2 ≤ ENNReal.ofReal (C * Real.log l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_compl_Icc_gaussSineKernel_sq_le hβ
  refine ⟨|C|, abs_nonneg C, fun l hl n ↦ ?_⟩
  have hlog : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
  rw [bandGaussSineBoundary, eSchattenNorm_two_sq_gaussSineBoundary, band_endpoints]
  exact (hC l hl _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hlog))

/-- The traces of the powers of `X_l` do not depend on the position of the interval. -/
theorem trace_bandGaussSineX_pow {l : ℝ} (hl : 2 ≤ l) (hβ : 0 < β) (n : ℤ) {J : ℕ} (hJ : J ≠ 0) :
    ((bandGaussSineX β l n) ^ J).trace = ((gaussSineX l 0 β) ^ J).trace := by
  obtain ⟨C, -, hC⟩ := exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le hβ
  have hl0 : 0 < l := by linarith
  have h1 : ((bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eSchattenNorm_one_gaussSineX_pow_le hl0 _ _ hJ).trans (hC l hl n))
  have h2 := affineUnitary_comp_gaussSineX_comp_symm l 0 β (2 * n * β)
  have h3 : gaussSineX l (0 + 2 * n * β) (β + 2 * n * β) = bandGaussSineX β l n := by
    rw [bandGaussSineX, zero_add, band_endpoints, add_comm]
  rw [h3] at h2
  rw [← h2, ContinuousLinearMap.conj_pow, ContinuousLinearMap.trace_conj_linearIsometryEquiv _ h1]

/-- The traces of `1_I S_l 1_I X_l ^ J` do not depend on the position of the interval `I`. -/
theorem trace_bandGaussSineBlock_mul_pow {l : ℝ} (hl : 2 ≤ l) (hβ : 0 < β) (n : ℤ) {J : ℕ}
    (hJ : J ≠ 0) :
    (bandGaussSineBlock β l n * (bandGaussSineX β l n) ^ J).trace =
      (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace := by
  obtain ⟨C, -, hC⟩ := exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le hβ
  have hl0 : 0 < l := by linarith
  have h0 : ((bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eSchattenNorm_one_gaussSineX_pow_le hl0 _ _ hJ).trans (hC l hl n))
  have h1 : (bandGaussSineBlock β l n * (bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h0)
      (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1)
  have h2 := affineUnitary_comp_gaussSineX_comp_symm l 0 β (2 * n * β)
  have h3 : gaussSineX l (0 + 2 * n * β) (β + 2 * n * β) = bandGaussSineX β l n := by
    rw [bandGaussSineX, zero_add, band_endpoints, add_comm]
  have h4 := affineUnitary_comp_gaussSineBlock_comp_symm l 0 β (2 * n * β)
  have h5 : gaussSineBlock l (0 + 2 * n * β) (β + 2 * n * β) = bandGaussSineBlock β l n := by
    rw [bandGaussSineBlock, zero_add, band_endpoints, add_comm]
  rw [h3] at h2
  rw [h5] at h4
  rw [← h2, ← h4, ContinuousLinearMap.conj_pow, ContinuousLinearMap.conj_mul_conj,
    ContinuousLinearMap.trace_conj_linearIsometryEquiv _ h1]

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### Comparison of the diagonal blocks with `X_l` -/

private theorem le_rpow_half_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ y ^ (1 / 2 : ℝ) := by
  have h1 : x = (x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private theorem le_ofReal_sqrt_of_sq_le' {a : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : a ^ 2 ≤ ENNReal.ofReal c) : a ≤ ENNReal.ofReal (√c) := by
  have h2 : ENNReal.ofReal c = ENNReal.ofReal (√c) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]
  rw [h2] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

private theorem tsum_eq_sum_add_tsum_ite' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ≥0∞) :
    ∑' i, f i = ∑ i ∈ s, f i + ∑' i, if i ∈ s then 0 else f i := by
  have h1 : ∑ i ∈ s, f i = ∑' i, if i ∈ s then f i else 0 := by
    rw [tsum_eq_sum (s := s) fun i hi ↦ ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
  rw [h1, ← tsum_add]
  exact tsum_congr fun i ↦ by split_ifs <;> simp

theorem boundaryBlock_sub_bandGaussSineBoundary (β l : ℝ) (n : ℤ) :
    boundaryBlock β l n - bandGaussSineBoundary β l n =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl ∘L
        (momentumBoxOperator one_pos l ∘L
            Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) -
          gaussSineCutoff l (2 * n * β) ((2 * n + 1) * β)) := by
  rw [ContinuousLinearMap.comp_sub]
  rfl

theorem bandBlock_sub_bandGaussSineBlock (β l : ℝ) (n : ℤ) :
    bandBlock β l n - bandGaussSineBlock β l n =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
        (momentumBoxOperator one_pos l ∘L
            Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) -
          gaussSineCutoff l (2 * n * β) ((2 * n + 1) * β)) := by
  rw [ContinuousLinearMap.comp_sub]
  rfl

/-- The Hilbert-Schmidt norm of `1_{I_nᶜ} (T_l - S_l) 1_{I_n}` is bounded by the `L²` norm of the
difference of the kernels on `ℝ × I_n`. -/
theorem eSchattenNorm_two_boundaryBlock_sub_le (hl : 0 ≤ l) (n : ℤ) :
    (boundaryBlock β l n - bandGaussSineBoundary β l n).eSchattenNorm 2 ≤
      (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^
          (1 / 2 : ℝ) := by
  refine le_rpow_half_of_sq_le ?_
  rw [boundaryBlock_sub_bandGaussSineBoundary]
  exact (eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator_sub_gaussSineCutoff hl _ _
    _).trans_le (setLIntegral_le_lintegral _ _)

/-- The Hilbert-Schmidt norm of `1_{I_n} (T_l - S_l) 1_{I_n}` is bounded by the `L²` norm of the
difference of the kernels on `ℝ × I_n`. -/
theorem eSchattenNorm_two_bandBlock_sub_le (hl : 0 ≤ l) (n : ℤ) :
    (bandBlock β l n - bandGaussSineBlock β l n).eSchattenNorm 2 ≤
      (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^
          (1 / 2 : ℝ) := by
  refine le_rpow_half_of_sq_le ?_
  rw [bandBlock_sub_bandGaussSineBlock]
  exact (eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator_sub_gaussSineCutoff hl _ _
    _).trans_le (setLIntegral_le_lintegral _ _)

/-- The trace norm of `s_1 (B_n) - X_n`, where `B_n = 1_{I_n} T_l 1_{I_n}`: by (4.20′),
`s_1 (B_n) = M_n† M_n + F_n` with `M_n = 1_{I_nᶜ} T_l 1_{I_n}`, and `X_n = N_n† N_n` with
`N_n = 1_{I_nᶜ} S_l 1_{I_n}`. -/
theorem eSchattenNorm_one_bandBlock_mul_one_sub_sub_le (β l : ℝ) (n : ℤ) :
    (bandBlock β l n * (1 - bandBlock β l n) - bandGaussSineX β l n).eSchattenNorm 1 ≤
      ((boundaryBlock β l n).eSchattenNorm 2 + (bandGaussSineBoundary β l n).eSchattenNorm 2) *
          (boundaryBlock β l n - bandGaussSineBoundary β l n).eSchattenNorm 2 +
        (defectBlock β l n).eSchattenNorm 1 := by
  rw [bandBlock_mul_one_sub, bandGaussSineX_eq, add_sub_right_comm]
  exact (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans
    (add_le_add (ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_sub_adjoint_comp_le _ _)
      le_rfl)

theorem nnNorm_bandBlock_mul_one_sub_le (β l : ℝ) (n : ℤ) :
    ‖bandBlock β l n * (1 - bandBlock β l n)‖₊ ≤ 1 :=
  (isPositive_bandBlock β l n).norm_mul_one_sub_le (norm_bandBlock_le β l n)

/-- The telescoping estimate for the powers of `s_1 (B_n)` and of `X_n`. -/
theorem eSchattenNorm_one_bandBlock_symm_sub_le (hl : 0 < l) (n : ℤ) (J : ℕ) :
    ((bandBlock β l n * (1 - bandBlock β l n)) ^ J -
        (bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≤
      J * (bandBlock β l n * (1 - bandBlock β l n) - bandGaussSineX β l n).eSchattenNorm 1 := by
  have h2 : ‖bandGaussSineX β l n‖₊ ≤ 1 := norm_gaussSineX_le hl _ _
  refine (ContinuousLinearMap.eSchattenNorm_one_pow_sub_pow_le
    (nnNorm_bandBlock_mul_one_sub_le β l n) h2 J).trans_eq ?_
  rw [ENNReal.coe_one, one_pow, mul_one]

private theorem sqrt_mul_log_mul_sqrt_le {c l : ℝ} (hc : 0 ≤ c) (hl : 1 ≤ l) :
    √(c * Real.log l) * √l ≤ √c * l := by
  have hl0 : 0 ≤ l := by linarith
  have h1 : Real.log l ≤ l := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc √(c * Real.log l) * √l ≤ √(c * l) * √l := by gcongr
    _ = √c * (√l * √l) := by rw [Real.sqrt_mul hc, mul_assoc]
    _ = √c * l := by rw [Real.mul_self_sqrt hl0]

/-- The sum over the blocks inside `[-l, l]` of the trace norms of `s_1 (B_n) - X_n` is of order
`l`. -/
theorem exists_forall_sum_relevantBlocks_eSchattenNorm_one_sub_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ∑ n ∈ relevantBlocks β l,
        (bandBlock β l n * (1 - bandBlock β l n) - bandGaussSineX β l n).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_lintegral_compl_bandInterval_le hβ
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le hβ
  obtain ⟨C₃, hC₃⟩ := exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_le hβ
  obtain ⟨C₄, hC₄⟩ := hΔ
  refine ⟨(√|C₁| + √C₂) * |C₃| + C₄, by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hM : ∀ n, (boundaryBlock β l n).eSchattenNorm 2 ≤
      ENNReal.ofReal (√(|C₁| * Real.log l)) := fun n ↦ by
    refine le_ofReal_sqrt_of_sq_le' (by positivity) ?_
    rw [eSchattenNorm_two_sq_boundaryBlock β hl0]
    exact ((hC₁ l hl n).1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hlog))
  have hN : ∀ n, (bandGaussSineBoundary β l n).eSchattenNorm 2 ≤
      ENNReal.ofReal (√(C₂ * Real.log l)) := fun n ↦
    le_ofReal_sqrt_of_sq_le' (by positivity) (hC₂ l hl n)
  have h1 : ∑ n ∈ relevantBlocks β l,
      (bandBlock β l n * (1 - bandBlock β l n) - bandGaussSineX β l n).eSchattenNorm 1 ≤
      (ENNReal.ofReal (√(|C₁| * Real.log l)) + ENNReal.ofReal (√(C₂ * Real.log l))) *
          ∑ n ∈ relevantBlocks β l, (∫⁻ x, ∫⁻ y in bandInterval β n,
            ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^
              (1 / 2 : ℝ) +
        ∑ n ∈ relevantBlocks β l, (defectBlock β l n).eSchattenNorm 1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    refine (eSchattenNorm_one_bandBlock_mul_one_sub_sub_le β l n).trans ?_
    exact add_le_add (mul_le_mul' (add_le_add (hM n) (hN n))
      (eSchattenNorm_two_boundaryBlock_sub_le hl0 n)) le_rfl
  have h2 : ∑ n ∈ relevantBlocks β l, (defectBlock β l n).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₄ * l) := by
    refine (sum_le_tsum _).trans ((tsum_eSchattenNorm_one_defectBlock_le hβ l).trans ?_)
    refine (hC₄ l hl1).trans_eq ?_
    rw [ENNReal.ofReal_mul C₄.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine h1.trans ((add_le_add (mul_le_mul' le_rfl (hC₃ l hl1)) h2).trans ?_)
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C₃) (Real.sqrt_nonneg l)))) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := sqrt_mul_log_mul_sqrt_le (abs_nonneg C₁) hl1
  have e2 := sqrt_mul_log_mul_sqrt_le hC₂0 hl1
  calc (√(|C₁| * Real.log l) + √(C₂ * Real.log l)) * (|C₃| * √l) + C₄ * l
    _ = (√(|C₁| * Real.log l) * √l + √(C₂ * Real.log l) * √l) * |C₃| + C₄ * l := by ring
    _ ≤ (√|C₁| * l + √C₂ * l) * |C₃| + C₄ * l := by gcongr
    _ = ((√|C₁| + √C₂) * |C₃| + C₄) * l := by ring

/-- The sum over the blocks outside of `[-l, l]` of the trace norms of `s_1 (B_n)` is of order
`l`. -/
theorem exists_forall_tsum_not_mem_relevantBlocks_eSchattenNorm_one_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, (if n ∈ relevantBlocks β l then 0 else
        (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1) ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_tsum_not_mem_relevantBlocks_lintegral_le hβ
  obtain ⟨C₂, hC₂⟩ := hΔ
  refine ⟨|C₁| + C₂, by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have h1 : ∀ n : ℤ, (if n ∈ relevantBlocks β l then 0 else
      (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1) ≤
      (if n ∈ relevantBlocks β l then 0 else
        ∫⁻ x, ∫⁻ y in bandInterval β n, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2) +
        (defectBlock β l n).eSchattenNorm 1 := fun n ↦ by
    split_ifs
    · exact zero_le
    · refine (eSchattenNorm_one_bandBlock_mul_one_sub_le β l n).trans (add_le_add ?_ le_rfl)
      rw [eSchattenNorm_two_sq_boundaryBlock β hl0]
      exact setLIntegral_le_lintegral _ _
  refine (tsum_le_tsum h1).trans ?_
  rw [tsum_add]
  have h2 : ∑' n : ℤ, (defectBlock β l n).eSchattenNorm 1 ≤ ENNReal.ofReal (C₂ * l) := by
    refine (tsum_eSchattenNorm_one_defectBlock_le hβ l).trans ((hC₂ l hl).trans_eq ?_)
    rw [ENNReal.ofReal_mul C₂.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine (add_le_add ((hC₁ l hl).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) hl0))) h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### Trace class properties -/

private theorem eNorm_le_one_of_nnNorm_le_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖₊ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

theorem eSchattenNorm_one_bandBlock_ne_top (hβ : 0 < β) (l : ℝ) (n : ℤ) :
    (bandBlock β l n).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_tsum_ne_top (tsum_eSchattenNorm_one_bandBlock_ne_top hβ l) n

theorem eSchattenNorm_one_bandBlock_mul_one_sub_le_two_mul (β l : ℝ) (n : ℤ) :
    (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1 ≤
      2 * (bandBlock β l n).eSchattenNorm 1 := by
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ 1).trans ?_
  rw [mul_comm]
  refine mul_le_mul' ?_ le_rfl
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (norm_one_sub_bandBlock_le β l n)).trans_eq
    (ENNReal.ofReal_ofNat 2)

/-- The trace norm of `s_J (B_n)` is at most the trace norm of `s_1 (B_n)`. -/
theorem eSchattenNorm_one_bandBlock_symm_le (β l : ℝ) (n : ℤ) {J : ℕ} (hJ : J ≠ 0) :
    ((bandBlock β l n * (1 - bandBlock β l n)) ^ J).eSchattenNorm 1 ≤
      (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1 :=
  (ContinuousLinearMap.eSchattenNorm_one_pow_le _ hJ).trans (mul_le_of_le_one_left'
    (pow_le_one₀ zero_le (eNorm_le_one_of_nnNorm_le_one (nnNorm_bandBlock_mul_one_sub_le β l n))))

/-- The trace norm of `a_J (B_n)` is at most the trace norm of `s_1 (B_n)`. -/
theorem eSchattenNorm_one_bandBlock_asymm_le (β l : ℝ) (n : ℤ) {J : ℕ} (hJ : J ≠ 0) :
    (bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J).eSchattenNorm 1 ≤
      (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1 := by
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans ?_
  refine (mul_le_of_le_one_left' ?_).trans (eSchattenNorm_one_bandBlock_symm_le β l n hJ)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (norm_bandBlock_le β l n)

theorem tsum_eSchattenNorm_one_bandBlock_mul_one_sub_ne_top (hβ : 0 < β) (l : ℝ) :
    ∑' n, (bandBlock β l n * (1 - bandBlock β l n)).eSchattenNorm 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_
    (tsum_le_tsum fun n ↦ eSchattenNorm_one_bandBlock_mul_one_sub_le_two_mul β l n)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by simp) (tsum_eSchattenNorm_one_bandBlock_ne_top hβ l)

theorem tsum_eSchattenNorm_one_bandBlock_symm_ne_top (hβ : 0 < β) (l : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    ∑' n, ((bandBlock β l n * (1 - bandBlock β l n)) ^ J).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_le_ne_top (tsum_eSchattenNorm_one_bandBlock_mul_one_sub_ne_top hβ l)
    (tsum_le_tsum fun n ↦ eSchattenNorm_one_bandBlock_symm_le β l n hJ)

theorem tsum_eSchattenNorm_one_bandBlock_asymm_ne_top (hβ : 0 < β) (l : ℝ) {J : ℕ}
    (hJ : J ≠ 0) :
    ∑' n, (bandBlock β l n *
      (bandBlock β l n * (1 - bandBlock β l n)) ^ J).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_le_ne_top (tsum_eSchattenNorm_one_bandBlock_mul_one_sub_ne_top hβ l)
    (tsum_le_tsum fun n ↦ eSchattenNorm_one_bandBlock_asymm_le β l n hJ)

theorem bandGaussSineBoundary_zero (β l : ℝ) :
    bandGaussSineBoundary β l 0 = gaussSineBoundary l 0 β := by
  simp [bandGaussSineBoundary]

/-! ### Lemma 4.2.7 -/

private theorem eNorm_card_relevantBlocks_sub_le (hβ : 0 < β) (hl : 0 ≤ l) :
    ‖((relevantBlocks β l).card : ℂ) - ((l / β : ℝ) : ℂ)‖ₑ ≤ 1 := by
  have e : ((relevantBlocks β l).card : ℂ) - ((l / β : ℝ) : ℂ) =
      ((((relevantBlocks β l).card : ℝ) - l / β : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_one.2 (abs_le.2 ⟨?_, ?_⟩)
  · linarith [le_card_relevantBlocks hl hβ]
  · linarith [card_relevantBlocks_le hl hβ]

/-- The last step in the proof of Lemma 4.2.7: the number of blocks inside `[-l, l]` is `l / β`
up to an error of at most `1`. -/
private theorem norm_sub_div_mul_le (hβ : 0 < β) (hl : 1 ≤ l) {t x : ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ‖t - ((relevantBlocks β l).card : ℂ) * x‖ₑ ≤
      ENNReal.ofReal (a * l) + ENNReal.ofReal (b * l))
    (hx : ‖x‖ₑ ≤ ENNReal.ofReal (c * Real.log l)) :
    ‖t - ((l / β : ℝ) : ℂ) * x‖ ≤ (a + b + c) * l := by
  have hl0 : 0 ≤ l := by linarith
  have hlog : Real.log l ≤ l := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log l := Real.log_nonneg hl
  have e : t - ((l / β : ℝ) : ℂ) * x = (t - ((relevantBlocks β l).card : ℂ) * x) +
      (((relevantBlocks β l).card : ℂ) - ((l / β : ℝ) : ℂ)) * x := by
    ring
  have h1 : ‖t - ((l / β : ℝ) : ℂ) * x‖ₑ ≤ ENNReal.ofReal ((a + b + c) * l) := by
    rw [e]
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_mul]
    refine (add_le_add h (mul_le_mul' (eNorm_card_relevantBlocks_sub_le hβ hl0) hx)).trans ?_
    rw [one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc hlog0)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left hlog hc]
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **Lemma 4.2.7, equation (4.49′) of the erratum**, for the set `βΓ` (see (4.182)), proved by
block comparison (an alternative to the printed proof, see
`EnhancedAreaLaws.exists_forall_norm_trace_symm_blockOperator_sub_le`): for every
`J ≥ 1` there is a constant `C` such that
`|tr s_J (B_l) - (l / β) tr X_l ^ J| ≤ C l` for all `l ≥ 2`, where
`X_l = 1_{[0,β]} S_l 1_{ℝ \ [0,β]} S_l 1_{[0,β]}`. -/
theorem exists_forall_norm_trace_symm_blockOperator_sub_le_of_blockComparison (hβ : 0 < β)
    (hΔ : TraceDefectBound) {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ‖((blockOperator β l * (1 - blockOperator β l)) ^ J).trace -
        ((l / β : ℝ) : ℂ) * ((gaussSineX l 0 β) ^ J).trace‖ ≤ C * l := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_sum_relevantBlocks_eSchattenNorm_one_sub_le hβ hΔ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_forall_tsum_not_mem_relevantBlocks_eSchattenNorm_one_le hβ hΔ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le hβ
  refine ⟨J * C₁ + C₂ + C₃, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hR := tsum_eSchattenNorm_one_bandBlock_symm_ne_top hβ l hJ
  have hX : ∀ n, ((bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₃ * Real.log l) := fun n ↦
    (eSchattenNorm_one_gaussSineX_pow_le hl0 _ _ hJ).trans (hC₃ l hl n)
  have key := ContinuousLinearMap.eNorm_trace_tsum_sub_card_mul_le hR (relevantBlocks β l)
    ((gaussSineX l 0 β) ^ J).trace
  rw [← blockOperator_mul_one_sub_pow hβ l hJ] at key
  have h1 : ∑ n ∈ relevantBlocks β l, ‖((bandBlock β l n * (1 - bandBlock β l n)) ^ J).trace -
      ((gaussSineX l 0 β) ^ J).trace‖ₑ ≤ ENNReal.ofReal (J * C₁ * l) := by
    have h : ∀ n ∈ relevantBlocks β l, ‖((bandBlock β l n * (1 - bandBlock β l n)) ^ J).trace -
        ((gaussSineX l 0 β) ^ J).trace‖ₑ ≤ J * (bandBlock β l n * (1 - bandBlock β l n) -
          bandGaussSineX β l n).eSchattenNorm 1 := fun n _ ↦ by
      rw [← trace_bandGaussSineX_pow hl hβ n hJ]
      exact (ContinuousLinearMap.eNorm_trace_sub_trace_le (ne_top_of_tsum_ne_top hR n)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hX n))).trans
          (eSchattenNorm_one_bandBlock_symm_sub_le hl0 n J)
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.mul_sum, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg J),
      ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl (hC₁ l hl)
  have h2 : ∑' n : ℤ, (if n ∈ relevantBlocks β l then 0 else
      ((bandBlock β l n * (1 - bandBlock β l n)) ^ J).eSchattenNorm 1) ≤
      ENNReal.ofReal (C₂ * l) := by
    refine (tsum_le_tsum fun n ↦ ?_).trans (hC₂ l hl1)
    split_ifs
    · exact le_rfl
    · exact eSchattenNorm_one_bandBlock_symm_le β l n hJ
  have h3 : ‖((gaussSineX l 0 β) ^ J).trace‖ₑ ≤ ENNReal.ofReal (C₃ * Real.log l) := by
    refine (ContinuousLinearMap.eNorm_trace_le _).trans ?_
    refine (eSchattenNorm_one_gaussSineX_pow_le hl0 _ _ hJ).trans ?_
    rw [← bandGaussSineBoundary_zero]
    exact hC₃ l hl 0
  exact norm_sub_div_mul_le hβ hl1 (by positivity) hC₂0 hC₃0
    (key.trans (add_le_add h1 h2)) h3

/-- The Hilbert-Schmidt norm of `X_n ^ J` is at most the Hilbert-Schmidt norm of
`1_{I_nᶜ} S_l 1_{I_n}`. -/
theorem eSchattenNorm_two_sq_bandGaussSineX_pow_le (hl : 0 < l) (n : ℤ) {J : ℕ} (hJ : J ≠ 0) :
    ((bandGaussSineX β l n) ^ J).eSchattenNorm 2 ^ 2 ≤
      (bandGaussSineBoundary β l n).eSchattenNorm 2 ^ 2 := by
  refine (ContinuousLinearMap.eSchattenNorm_two_sq_le_mul_eSchattenNorm_one _).trans ?_
  refine (mul_le_of_le_one_left' ?_).trans (eSchattenNorm_one_gaussSineX_pow_le hl _ _ hJ)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 ((norm_pow_le' _ (Nat.pos_of_ne_zero hJ)).trans
    (pow_le_one₀ (norm_nonneg _) (norm_gaussSineX_le hl _ _)))

/-- The trace norm of `a_J (B_n) - 1_{I_n} S_l 1_{I_n} X_n ^ J`. -/
theorem eSchattenNorm_one_bandBlock_asymm_sub_le (hl : 0 < l) (n : ℤ) (J : ℕ) :
    (bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J -
        bandGaussSineBlock β l n * (bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≤
      J * (bandBlock β l n * (1 - bandBlock β l n) - bandGaussSineX β l n).eSchattenNorm 1 +
        (bandBlock β l n - bandGaussSineBlock β l n).eSchattenNorm 2 *
          ((bandGaussSineX β l n) ^ J).eSchattenNorm 2 := by
  have e : bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J -
      bandGaussSineBlock β l n * (bandGaussSineX β l n) ^ J =
      bandBlock β l n * ((bandBlock β l n * (1 - bandBlock β l n)) ^ J -
        (bandGaussSineX β l n) ^ J) +
      (bandBlock β l n - bandGaussSineBlock β l n) * (bandGaussSineX β l n) ^ J := by
    rw [mul_sub (bandBlock β l n) ((bandBlock β l n * (1 - bandBlock β l n)) ^ J), sub_mul,
      sub_add_sub_cancel]
  rw [e]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans
    (add_le_add ?_ (ContinuousLinearMap.eSchattenNorm_one_comp_le _ _))
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
    ((mul_le_of_le_one_left' ?_).trans (eSchattenNorm_one_bandBlock_symm_sub_le hl n J))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (norm_bandBlock_le β l n)

/-- The sum over the blocks inside `[-l, l]` of
`‖1_{I_n} (T_l - S_l) 1_{I_n}‖₂ ‖X_n ^ J‖₂` is of order `l`. -/
theorem exists_forall_sum_relevantBlocks_eSchattenNorm_two_mul_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l → ∀ J : ℕ, J ≠ 0 →
      ∑ n ∈ relevantBlocks β l, (bandBlock β l n - bandGaussSineBlock β l n).eSchattenNorm 2 *
        ((bandGaussSineX β l n) ^ J).eSchattenNorm 2 ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le hβ
  obtain ⟨C₂, hC₂⟩ := exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_le hβ
  refine ⟨√C₁ * |C₂|, by positivity, fun l hl J hJ ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hX : ∀ n, ((bandGaussSineX β l n) ^ J).eSchattenNorm 2 ≤
      ENNReal.ofReal (√(C₁ * Real.log l)) := fun n ↦
    le_ofReal_sqrt_of_sq_le' (mul_nonneg hC₁0 (Real.log_nonneg hl1))
      ((eSchattenNorm_two_sq_bandGaussSineX_pow_le hl0 n hJ).trans (hC₁ l hl n))
  calc ∑ n ∈ relevantBlocks β l, (bandBlock β l n - bandGaussSineBlock β l n).eSchattenNorm 2 *
        ((bandGaussSineX β l n) ^ J).eSchattenNorm 2
    _ ≤ ∑ n ∈ relevantBlocks β l, (∫⁻ x, ∫⁻ y in bandInterval β n,
          ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^
            (1 / 2 : ℝ) * ENNReal.ofReal (√(C₁ * Real.log l)) :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul' (eSchattenNorm_two_bandBlock_sub_le hl0.le n) (hX n)
    _ ≤ ENNReal.ofReal (C₂ * √l) * ENNReal.ofReal (√(C₁ * Real.log l)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul' (hC₂ l hl1) le_rfl
    _ ≤ ENNReal.ofReal (|C₂| * √l) * ENNReal.ofReal (√(C₁ * Real.log l)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.sqrt_nonneg l))) le_rfl
    _ ≤ ENNReal.ofReal (√C₁ * |C₂| * l) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 := sqrt_mul_log_mul_sqrt_le hC₁0 hl1
      calc |C₂| * √l * √(C₁ * Real.log l) = |C₂| * (√(C₁ * Real.log l) * √l) := by ring
        _ ≤ |C₂| * (√C₁ * l) := by gcongr
        _ = √C₁ * |C₂| * l := by ring

theorem bandGaussSineBlock_zero (β l : ℝ) :
    bandGaussSineBlock β l 0 = gaussSineBlock l 0 β := by
  simp [bandGaussSineBlock]

/-- **Lemma 4.2.7, equation (4.50′) of the erratum**, for the set `βΓ` (see (4.183)), proved by
block comparison (an alternative to the printed proof, see
`EnhancedAreaLaws.exists_forall_norm_trace_asymm_blockOperator_sub_le`): for every
`J ≥ 1` there is a constant `C` such that
`|tr a_J (B_l) - (l / β) tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J)| ≤ C l` for all `l ≥ 2`. -/
theorem exists_forall_norm_trace_asymm_blockOperator_sub_le_of_blockComparison (hβ : 0 < β)
    (hΔ : TraceDefectBound) {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ‖(blockOperator β l * (blockOperator β l * (1 - blockOperator β l)) ^ J).trace -
        ((l / β : ℝ) : ℂ) * (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ ≤ C * l := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_sum_relevantBlocks_eSchattenNorm_one_sub_le hβ hΔ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_forall_tsum_not_mem_relevantBlocks_eSchattenNorm_one_le hβ hΔ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_eSchattenNorm_two_sq_bandGaussSineBoundary_le hβ
  obtain ⟨C₄, hC₄0, hC₄⟩ := exists_forall_sum_relevantBlocks_eSchattenNorm_two_mul_le hβ
  refine ⟨J * C₁ + C₄ + C₂ + C₃, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hR := tsum_eSchattenNorm_one_bandBlock_asymm_ne_top hβ l hJ
  have hX : ∀ n, ((bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₃ * Real.log l) := fun n ↦
    (eSchattenNorm_one_gaussSineX_pow_le hl0 _ _ hJ).trans (hC₃ l hl n)
  have hGX : ∀ n, (bandGaussSineBlock β l n * (bandGaussSineX β l n) ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₃ * Real.log l) := fun n ↦ by
    refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
      ((mul_le_of_le_one_left' ?_).trans (hX n))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (norm_gaussSineBlock_le hl0 _ _)
  have key := ContinuousLinearMap.eNorm_trace_tsum_sub_card_mul_le hR (relevantBlocks β l)
    (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace
  rw [← blockOperator_mul_pow hβ l hJ] at key
  have h1 : ∑ n ∈ relevantBlocks β l,
      ‖(bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J).trace -
        (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ₑ ≤
      ENNReal.ofReal ((J * C₁ + C₄) * l) := by
    have h : ∀ n ∈ relevantBlocks β l,
        ‖(bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J).trace -
          (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ₑ ≤
        J * (bandBlock β l n * (1 - bandBlock β l n) - bandGaussSineX β l n).eSchattenNorm 1 +
          (bandBlock β l n - bandGaussSineBlock β l n).eSchattenNorm 2 *
            ((bandGaussSineX β l n) ^ J).eSchattenNorm 2 := fun n _ ↦ by
      rw [← trace_bandGaussSineBlock_mul_pow hl hβ n hJ]
      exact (ContinuousLinearMap.eNorm_trace_sub_trace_le (ne_top_of_tsum_ne_top hR n)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGX n))).trans
          (eSchattenNorm_one_bandBlock_asymm_sub_le hl0 n J)
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
    exact add_le_add (mul_le_mul' le_rfl (hC₁ l hl)) (hC₄ l hl J hJ)
  have h2 : ∑' n : ℤ, (if n ∈ relevantBlocks β l then 0 else
      (bandBlock β l n * (bandBlock β l n * (1 - bandBlock β l n)) ^ J).eSchattenNorm 1) ≤
      ENNReal.ofReal (C₂ * l) := by
    refine (tsum_le_tsum fun n ↦ ?_).trans (hC₂ l hl1)
    split_ifs
    · exact le_rfl
    · exact eSchattenNorm_one_bandBlock_asymm_le β l n hJ
  have h3 : ‖(gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ₑ ≤
      ENNReal.ofReal (C₃ * Real.log l) := by
    refine (ContinuousLinearMap.eNorm_trace_le _).trans ?_
    have h := hGX 0
    rwa [bandGaussSineBlock_zero, bandGaussSineX, Int.cast_zero, mul_zero, zero_mul, zero_add,
      one_mul] at h
  exact norm_sub_div_mul_le hβ hl1 (by positivity) hC₂0 hC₃0
    (key.trans (add_le_add h1 h2)) h3

end EnhancedAreaLaws
