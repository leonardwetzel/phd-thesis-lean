/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockTraces

/-!
# Comparison of `X_l` with the sine-kernel operator (thesis, Lemma 4.2.11)

Let `I = [a, a + β]` be an interval (in the thesis `I = [0, 1]`), and let `S_l` and `K_l` be the
convolution operators on `L²(ℝ)` with the kernels `s_l (q) = k_l (q) * exp (-q ^ 2 / 4)` and
`k_l (q) = sin (l q) / (π q)`, see Definition 4.2.5 and Definition 4.2.9 of the thesis. Let
`X_l = (1_{Iᶜ} S_l 1_I)† (1_{Iᶜ} S_l 1_I)` be the operator of equation (4.48)
(`EnhancedAreaLaws.gaussSineX`), and let `C_l = 1_I K_l 1_I` be the truncated sine-kernel
operator (`EnhancedAreaLaws.sineBlock`). This file proves Lemma 4.2.11 of the thesis: for the
polynomials `s_J (λ) = (λ (1 - λ)) ^ J` and `a_J (λ) = λ s_J (λ)`,

* `‖X_l ^ J - s_J (C_l)‖₁ ≤ C` for all `l > 0`, which is estimate (4.77), and
* `‖1_I S_l 1_I X_l ^ J - a_J (C_l)‖₁ ≤ C √(log l)` for all `l ≥ 2` and `J ≥ 1`, which is
  estimate (4.78).

Here `‖·‖₁` is the trace norm. By these estimates, the asymptotics of the traces of `X_l ^ J` and
of `1_I S_l 1_I X_l ^ J` follow from the Widom formula for the operator `C_l`, see Lemma 4.2.8 of
the thesis.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_one_adjoint_indicatorCLM_comp_sineCutoff_comp_sub_le`,
  `EnhancedAreaLaws.eSchattenNorm_one_adjoint_indicatorCLM_comp_sub_comp_gaussSineCutoff_le`: the
  trace norms of the two terms of (4.86) are at most the integrals of the products of the `L²`
  norms of the rows of the kernels, see (4.87).
* `EnhancedAreaLaws.sineBlock_mul_one_sub`: the identity
  `s_1 (C_l) = (1_{Iᶜ} K_l 1_I)† (1_{Iᶜ} K_l 1_I)`, which is (4.88) for `J = 1`.
* `EnhancedAreaLaws.eSchattenNorm_one_sineBlock_mul_one_sub`: the trace norm of `s_1 (C_l)` is
  the integral of `k_l (x - y) ^ 2` over `x ∉ I` and `y ∈ I`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_gaussSineX_sub_le`: the estimate
  `‖X_l - s_1 (C_l)‖₁ ≤ C`, which is (4.77) for `J = 1`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le`: **estimate (4.77)**
  for the interval `[0, β]`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_two_sq_gaussSineBlock_sub_sineBlock_le`: estimate
  (4.91), `‖1_I S_l 1_I - 1_I K_l 1_I‖₂ ^ 2 ≤ C`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_two_sq_sineBlock_symm_le`: estimate (4.92),
  `‖s_J (C_l)‖₂ ^ 2 ≤ C log l`.
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_gaussSineBlock_mul_pow_sub_le`: **estimate
  (4.78)** for the interval `[0, β]`.

The versions `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le'` and
`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_gaussSineBlock_mul_pow_sub_le'` of (4.77) and
(4.78) are stated for the intervals `[a, a + β]`, with constants which do not depend on `a`.

## Implementation notes

* The operators `S_l` and `K_l` are not defined as operators on `L²(ℝ)`. Only their cut-offs
  `S_l 1_I` (`EnhancedAreaLaws.gaussSineCutoff`) and `K_l 1_I` (`EnhancedAreaLaws.sineCutoff`)
  are used, which are integral operators with square-integrable kernels.
* The thesis introduces the operators `Y_l` and `Z_l` of (4.79) and (4.80) and proves the three
  estimates (4.81), each of them first for `J = 1` and then for general `J` by a telescoping sum.
  Here the three estimates are combined for `J = 1`, and the telescoping sum is used only once.
  The complement of `I` is the disjoint union of the two neighbouring intervals
  `P = (a - β, a) ∪ (a + β, a + 2β)` and of `Q = ℝ \ (a - β, a + 2β)`. Hence
  `X_l = (1_P S_l 1_I)† (1_P S_l 1_I) + (1_Q S_l 1_I)† (1_Q S_l 1_I)`, and in the same way
  `s_1 (C_l) = (1_P K_l 1_I)† (1_P K_l 1_I) + (1_Q K_l 1_I)† (1_Q K_l 1_I)`, since `K_l` is a
  projection. The two terms with `Q` have bounded trace norms by (4.84). By (4.86), the
  difference of the two terms with `P` is
  `(1_P K_l 1_I)† (1_P (S_l - K_l) 1_I) + (1_P (S_l - K_l) 1_I)† (1_P S_l 1_I)`, and its trace
  norm is bounded by (4.87).
* For estimate (4.92) the thesis quotes the Widom formula (4.76), which is an asymptotic statement
  for `l → ∞`. Here the bound is derived for all `l ≥ 2` from
  `‖s_J (C_l)‖₂ ^ 2 ≤ ‖s_1 (C_l)‖₁ = ‖1_{Iᶜ} K_l 1_I‖₂ ^ 2` and from the estimate
  `EnhancedAreaLaws.exists_forall_lintegral_compl_Icc_sineKernel_sq_le` for the sine kernel.
* All constants depend only on `β` and `J`. Estimate (4.77) holds for every `l > 0`; the thesis
  states it for `l ≥ 2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProduct

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### Operator inequalities -/

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bound `‖x‖ ≤ 1` for the norm, as a bound for the extended norm. -/
private theorem eNorm_le_one_of_norm_le_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

/-- If `x ^ 2 ≤ c`, then `x ≤ √c`, for `x` in `ℝ≥0∞` and a nonnegative real number `c`. -/
private theorem le_ofReal_sqrt_of_sq_le {x : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : x ^ 2 ≤ ENNReal.ofReal c) : x ≤ ENNReal.ofReal (√c) := by
  have h2 : ENNReal.ofReal c = ENNReal.ofReal (√c) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]
  rw [h2] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

omit [CompleteSpace H] in
/-- For a contraction `Y` and `J ≥ 1`, the square of the Hilbert-Schmidt norm of `Y ^ J` is at
most the trace norm of `Y`. -/
private theorem eSchattenNorm_two_sq_pow_le {Y : H →L[ℂ] H} (hY : ‖Y‖ ≤ 1) {J : ℕ}
    (hJ : J ≠ 0) : (Y ^ J).eSchattenNorm 2 ^ 2 ≤ Y.eSchattenNorm 1 := by
  have hn : ‖Y‖ₑ ≤ 1 := eNorm_le_one_of_norm_le_one hY
  have hnJ : ‖Y ^ J‖ₑ ≤ 1 := eNorm_le_one_of_norm_le_one
    ((norm_pow_le' _ (Nat.pos_of_ne_zero hJ)).trans (pow_le_one₀ (norm_nonneg _) hY))
  calc (Y ^ J).eSchattenNorm 2 ^ 2
    _ ≤ ‖Y ^ J‖ₑ * (Y ^ J).eSchattenNorm 1 :=
      ContinuousLinearMap.eSchattenNorm_two_sq_le_mul_eSchattenNorm_one _
    _ ≤ 1 * (‖Y‖ₑ ^ (J - 1) * Y.eSchattenNorm 1) :=
      mul_le_mul' hnJ (ContinuousLinearMap.eSchattenNorm_one_pow_le _ hJ)
    _ ≤ 1 * (1 ^ (J - 1) * Y.eSchattenNorm 1) := by gcongr
    _ = Y.eSchattenNorm 1 := by rw [one_pow, one_mul, one_mul]

/-- The trace norm estimate behind (4.89) and (4.90): if `G` is a contraction, then
`‖G X ^ J - B Y ^ J‖₁ ≤ ‖X ^ J - Y ^ J‖₁ + ‖G - B‖₂ ‖Y ^ J‖₂`. -/
private theorem eSchattenNorm_one_mul_pow_sub_mul_pow_le {G B X Y : H →L[ℂ] H} (hG : ‖G‖ ≤ 1)
    (J : ℕ) :
    (G * X ^ J - B * Y ^ J).eSchattenNorm 1 ≤
      (X ^ J - Y ^ J).eSchattenNorm 1 + (G - B).eSchattenNorm 2 * (Y ^ J).eSchattenNorm 2 := by
  have hsplit : G * X ^ J - B * Y ^ J = G * (X ^ J - Y ^ J) + (G - B) * Y ^ J := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [hsplit]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans
    (add_le_add ?_ (ContinuousLinearMap.eSchattenNorm_one_comp_le _ _))
  exact (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
    (mul_le_of_le_one_left' (eNorm_le_one_of_norm_le_one hG))

end Operator

/-! ### Multiplication by indicator functions -/

/-- The identity `(1_S N)† (1_S N) = N† (1_S N)`. -/
private theorem adjoint_indicatorCLM_comp_comp_indicatorCLM_comp {S : Set ℝ}
    (hS : MeasurableSet S)
    (N : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L N)† ∘L (Lp.indicatorCLM ℂ 2 volume hS ∘L N) =
      N† ∘L (Lp.indicatorCLM ℂ 2 volume hS ∘L N) := by
  have h := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ
    hS).eq
  rw [ContinuousLinearMap.mul_def] at h
  rw [ContinuousLinearMap.adjoint_comp, Lp.adjoint_indicatorCLM, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc _ _ N, h]

/-- If `S` is the disjoint union of `P` and `Q`, then
`(1_S N)† (1_S N) = (1_P N)† (1_P N) + (1_Q N)† (1_Q N)`. -/
private theorem adjoint_indicatorCLM_comp_comp_eq_add {S P Q : Set ℝ} (hS : MeasurableSet S)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hSPQ : S = P ∪ Q) (hPQ : Disjoint P Q)
    (N : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L N)† ∘L (Lp.indicatorCLM ℂ 2 volume hS ∘L N) =
      (Lp.indicatorCLM ℂ 2 volume hP ∘L N)† ∘L (Lp.indicatorCLM ℂ 2 volume hP ∘L N) +
        (Lp.indicatorCLM ℂ 2 volume hQ ∘L N)† ∘L (Lp.indicatorCLM ℂ 2 volume hQ ∘L N) := by
  have h : (Lp.indicatorCLM ℂ 2 volume hS :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Lp.indicatorCLM ℂ 2 volume hP + Lp.indicatorCLM ℂ 2 volume hQ := by
    rw [← Lp.indicatorCLM_union ℂ hP hQ hPQ]
    exact Lp.indicatorCLM_congr ℂ _ _ hSPQ
  rw [adjoint_indicatorCLM_comp_comp_indicatorCLM_comp,
    adjoint_indicatorCLM_comp_comp_indicatorCLM_comp,
    adjoint_indicatorCLM_comp_comp_indicatorCLM_comp, h, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

/-- The trace norm of `(1_S A)† (1_S A) - (1_S K)† (1_S K)`, where `S` is the disjoint union of
`P` and `Q`: on `P` the difference is written as
`(1_P K)† (1_P (A - K)) + (1_P (A - K))† (1_P A)`, see (4.86), and on `Q` the trace norms of the
two terms are squares of Hilbert-Schmidt norms. -/
private theorem eSchattenNorm_one_adjoint_indicatorCLM_comp_sub_le {S P Q : Set ℝ}
    (hS : MeasurableSet S) (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hSPQ : S = P ∪ Q)
    (hPQ : Disjoint P Q)
    (A K : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    ((Lp.indicatorCLM ℂ 2 volume hS ∘L A)† ∘L (Lp.indicatorCLM ℂ 2 volume hS ∘L A) -
        (Lp.indicatorCLM ℂ 2 volume hS ∘L K)† ∘L
          (Lp.indicatorCLM ℂ 2 volume hS ∘L K)).eSchattenNorm 1 ≤
      ((Lp.indicatorCLM ℂ 2 volume hP ∘L K)† ∘L
          (Lp.indicatorCLM ℂ 2 volume hP ∘L (A - K))).eSchattenNorm 1 +
        ((Lp.indicatorCLM ℂ 2 volume hP ∘L (A - K))† ∘L
          (Lp.indicatorCLM ℂ 2 volume hP ∘L A)).eSchattenNorm 1 +
        ((Lp.indicatorCLM ℂ 2 volume hQ ∘L A).eSchattenNorm 2 ^ 2 +
          (Lp.indicatorCLM ℂ 2 volume hQ ∘L K).eSchattenNorm 2 ^ 2) := by
  have hsplit : (Lp.indicatorCLM ℂ 2 volume hS ∘L A)† ∘L (Lp.indicatorCLM ℂ 2 volume hS ∘L A) -
      (Lp.indicatorCLM ℂ 2 volume hS ∘L K)† ∘L (Lp.indicatorCLM ℂ 2 volume hS ∘L K) =
      ((Lp.indicatorCLM ℂ 2 volume hP ∘L K)† ∘L (Lp.indicatorCLM ℂ 2 volume hP ∘L (A - K)) +
        (Lp.indicatorCLM ℂ 2 volume hP ∘L (A - K))† ∘L (Lp.indicatorCLM ℂ 2 volume hP ∘L A)) +
      ((Lp.indicatorCLM ℂ 2 volume hQ ∘L A)† ∘L (Lp.indicatorCLM ℂ 2 volume hQ ∘L A) +
        -((Lp.indicatorCLM ℂ 2 volume hQ ∘L K)† ∘L (Lp.indicatorCLM ℂ 2 volume hQ ∘L K))) := by
    rw [adjoint_indicatorCLM_comp_comp_eq_add hS hP hQ hSPQ hPQ A,
      adjoint_indicatorCLM_comp_comp_eq_add hS hP hQ hSPQ hPQ K, ContinuousLinearMap.comp_sub,
      map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  rw [hsplit]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.eSchattenNorm_one_add_le _ _)
    ((ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans_eq ?_))
  rw [ContinuousLinearMap.eSchattenNorm_neg,
    ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self,
    ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

/-! ### The rows of the kernels on a set `P`: the first step of (4.87) -/

/-- The operator `S_l 1_I - K_l 1_I` for `I = [a, b]` is the integral operator whose kernel is
the difference of the two kernels, multiplied by `1_I` from the right. -/
private theorem gaussSineCutoff_sub_sineCutoff_eq (l a b : ℝ) :
    gaussSineCutoff l a b - sineCutoff l a b =
      integralOperator (((memLp_gaussSineCutoffKernel l a b).sub
          (memLp_sineCutoffKernel l a b)).toLp _) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) := by
  rw [MemLp.toLp_sub (memLp_gaussSineCutoffKernel l a b) (memLp_sineCutoffKernel l a b),
    integralOperator_sub, ContinuousLinearMap.sub_comp, ← gaussSineCutoff, ← sineCutoff,
    gaussSineCutoff_comp_indicatorCLM, sineCutoff_comp_indicatorCLM]

/-- The trace norm of `(1_P K_l 1_I)† (1_P (S_l - K_l) 1_I)` for `I = [a, b]` is at most the
integral over `z ∈ P` of the product of the `L²` norms on `I` of the rows `k_l (z - ·)` and
`s_l (z - ·) - k_l (z - ·)`. This is the first inequality of (4.87). -/
theorem eSchattenNorm_one_adjoint_indicatorCLM_comp_sineCutoff_comp_sub_le (l a b : ℝ)
    {P : Set ℝ} (hP : MeasurableSet P) :
    ((Lp.indicatorCLM ℂ 2 volume hP ∘L sineCutoff l a b)† ∘L
        (Lp.indicatorCLM ℂ 2 volume hP ∘L
          (gaussSineCutoff l a b - sineCutoff l a b))).eSchattenNorm 1 ≤
      ∫⁻ z in P, (∫⁻ x in Icc a b, ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ y in Icc a b, ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) -
          ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hK := (memLp_gaussSineCutoffKernel l a b).sub (memLp_sineCutoffKernel l a b)
  have key := eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le'
    (memLp_sineCutoffKernel l a b) hK hP (measurableSet_Icc : MeasurableSet (Icc a b))
    (measurableSet_Icc : MeasurableSet (Icc a b))
  rw [← gaussSineCutoff_sub_sineCutoff_eq l a b, ← sineCutoff, sineCutoff_comp_indicatorCLM]
    at key
  refine key.trans_eq (lintegral_congr fun z ↦ ?_)
  congr 2
  · exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [sineCutoffKernel_of_mem l hy]
  · exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [Pi.sub_apply, gaussSineCutoffKernel_of_mem l hy, sineCutoffKernel_of_mem l hy]

/-- The trace norm of `(1_P (S_l - K_l) 1_I)† (1_P S_l 1_I)` for `I = [a, b]` is at most the
integral over `z ∈ P` of the product of the `L²` norms on `I` of the rows
`s_l (z - ·) - k_l (z - ·)` and `s_l (z - ·)`. This is the analogue of the first inequality of
(4.87) for the second term in (4.86). -/
theorem eSchattenNorm_one_adjoint_indicatorCLM_comp_sub_comp_gaussSineCutoff_le (l a b : ℝ)
    {P : Set ℝ} (hP : MeasurableSet P) :
    ((Lp.indicatorCLM ℂ 2 volume hP ∘L (gaussSineCutoff l a b - sineCutoff l a b))† ∘L
        (Lp.indicatorCLM ℂ 2 volume hP ∘L gaussSineCutoff l a b)).eSchattenNorm 1 ≤
      ∫⁻ z in P, (∫⁻ y in Icc a b, ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) -
          ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in Icc a b, ‖((gaussSineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hK := (memLp_gaussSineCutoffKernel l a b).sub (memLp_sineCutoffKernel l a b)
  have key := eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le'
    hK (memLp_gaussSineCutoffKernel l a b) hP (measurableSet_Icc : MeasurableSet (Icc a b))
    (measurableSet_Icc : MeasurableSet (Icc a b))
  rw [← gaussSineCutoff_sub_sineCutoff_eq l a b, ← gaussSineCutoff,
    gaussSineCutoff_comp_indicatorCLM] at key
  refine key.trans_eq (lintegral_congr fun z ↦ ?_)
  congr 2
  · exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [Pi.sub_apply, gaussSineCutoffKernel_of_mem l hy, sineCutoffKernel_of_mem l hy]
  · exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [gaussSineCutoffKernel_of_mem l hy]

/-! ### The operator `s_1 (1_I K_l 1_I)` -/

/-- **Equation (4.88)** for `J = 1`: the identity
`s_1 (C) = C (1 - C) = (1_{Iᶜ} K_l 1_I)† (1_{Iᶜ} K_l 1_I)` for `C = 1_I K_l 1_I` and
`I = [a, b]`. -/
theorem sineBlock_mul_one_sub (hl : 0 < l) (a b : ℝ) :
    sineBlock l a b * (1 - sineBlock l a b) =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
          sineCutoff l a b)† ∘L
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
          sineCutoff l a b) := by
  rw [mul_sub, mul_one, ContinuousLinearMap.mul_def]
  exact sineBlock_sub_comp_self hl a b

/-- The operator `s_1 (C) = C (1 - C)` is a contraction for `C = 1_I K_l 1_I`. -/
theorem norm_sineBlock_mul_one_sub_le (hl : 0 < l) (a b : ℝ) :
    ‖sineBlock l a b * (1 - sineBlock l a b)‖ ≤ 1 :=
  (isPositive_sineBlock hl a b).norm_mul_one_sub_le (norm_sineBlock_le hl a b)

/-- The trace norm of `s_1 (C) = C (1 - C)` for `C = 1_I K_l 1_I` and `I = [a, b]` is the
integral of the squared sine kernel `k_l (x - y) ^ 2` over `x ∉ I` and `y ∈ I`. -/
theorem eSchattenNorm_one_sineBlock_mul_one_sub (hl : 0 < l) (a b : ℝ) :
    (sineBlock l a b * (1 - sineBlock l a b)).eSchattenNorm 1 =
      ∫⁻ x in (Icc a b)ᶜ, ∫⁻ y in Icc a b, ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 := by
  rw [sineBlock_mul_one_sub hl, ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self,
    eSchattenNorm_two_sq_indicatorCLM_comp_sineCutoff]

/-! ### Lemma 4.2.11, estimate (4.77) -/

/-- The complement of `[a, a + β]` is the union of the two neighbouring intervals of length `β`
and of the complement of `(a - β, a + 2β)`. -/
private theorem compl_Icc_eq_union (hβ : 0 < β) (a : ℝ) :
    (Icc a (a + β))ᶜ =
      (Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β)) ∪ (Ioo (a - β) (a + 2 * β))ᶜ := by
  ext x
  simp only [mem_compl_iff, mem_Icc, mem_union, mem_Ioo, not_and_or, not_le, not_lt]
  constructor
  · rintro (h | h)
    · rcases lt_or_ge (a - β) x with hx | hx
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inl hx)
    · rcases lt_or_ge x (a + 2 * β) with hx | hx
      · exact Or.inl (Or.inr ⟨h, hx⟩)
      · exact Or.inr (Or.inr hx)
  · rintro ((⟨-, h⟩ | ⟨h, -⟩) | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- The two neighbouring intervals of `[a, a + β]` are contained in `(a - β, a + 2β)`. -/
private theorem disjoint_neighbours_compl_Ioo (hβ : 0 < β) (a : ℝ) :
    Disjoint (Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β)) (Ioo (a - β) (a + 2 * β))ᶜ :=
  disjoint_compl_right_iff_subset.2
    (union_subset (Ioo_subset_Ioo_right (by linarith)) (Ioo_subset_Ioo_left (by linarith)))

/-- **Lemma 4.2.11, estimate (4.77) for `J = 1`**: the trace norm of `X_l - s_1 (1_I K_l 1_I)` is
bounded uniformly in `l > 0` and in the position of the interval `I = [a, a + β]`. The parts of
the two operators which belong to the neighbouring intervals `(a - β, a) ∪ (a + β, a + 2β)` are
compared by (4.86) and (4.87), and the remaining parts are bounded separately by (4.84). -/
theorem exists_forall_eSchattenNorm_one_gaussSineX_sub_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l → ∀ a : ℝ,
      (gaussSineX l a (a + β) -
        sineBlock l a (a + β) * (1 - sineBlock l a (a + β))).eSchattenNorm 1 ≤
          ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_lintegral_compl_Ioo_sineKernel_sq_le hβ
  obtain ⟨C₂, hC₂⟩ := exists_forall_lintegral_neighbours_row_mul_row_le hβ
  refine ⟨2 * |C₂| + 2 * |C₁|, by positivity, fun l hl a ↦ ?_⟩
  have hP : MeasurableSet (Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β)) :=
    measurableSet_Ioo.union measurableSet_Ioo
  have hQ : MeasurableSet (Ioo (a - β) (a + 2 * β))ᶜ := measurableSet_Ioo.compl
  rw [sineBlock_mul_one_sub hl, gaussSineX, gaussSineBoundary]
  refine (eSchattenNorm_one_adjoint_indicatorCLM_comp_sub_le _ hP hQ (compl_Icc_eq_union hβ a)
    (disjoint_neighbours_compl_Ioo hβ a) _ _).trans ?_
  -- the two terms of (4.86) and estimate (4.87)
  have h₁ := (eSchattenNorm_one_adjoint_indicatorCLM_comp_sineCutoff_comp_sub_le l a (a + β)
    hP).trans (hC₂ l a).1
  have h₂ := (eSchattenNorm_one_adjoint_indicatorCLM_comp_sub_comp_gaussSineCutoff_le l a (a + β)
    hP).trans (hC₂ l a).2
  -- estimate (4.84) for `S_l` and for `K_l`
  have h₃ := (eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff l a (a + β) hQ).trans_le
    (hC₁ l a).2
  have h₄ := (eSchattenNorm_two_sq_indicatorCLM_comp_sineCutoff l a (a + β) hQ).trans_le
    (hC₁ l a).1
  calc _ ≤ ENNReal.ofReal C₂ + ENNReal.ofReal C₂ + (ENNReal.ofReal C₁ + ENNReal.ofReal C₁) :=
        add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)
    _ ≤ ENNReal.ofReal |C₂| + ENNReal.ofReal |C₂| +
          (ENNReal.ofReal |C₁| + ENNReal.ofReal |C₁|) := by
        gcongr <;> exact le_abs_self _
    _ = ENNReal.ofReal (2 * |C₂| + 2 * |C₁|) := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Lemma 4.2.11, estimate (4.77)**, uniformly in the position of the interval: for every `J`
there is a constant `C` such that `‖X_l ^ J - s_J (1_I K_l 1_I)‖₁ ≤ C` for all `l > 0` and all
intervals `I = [a, a + β]`, where `s_J (λ) = (λ (1 - λ)) ^ J`. The case of a general `J` follows
from the case `J = 1` by a telescoping sum, see (4.85), since `X_l` and `s_1 (1_I K_l 1_I)` are
contractions. -/
theorem exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le' (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l → ∀ a : ℝ,
      ((gaussSineX l a (a + β)) ^ J -
        (sineBlock l a (a + β) * (1 - sineBlock l a (a + β))) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_gaussSineX_sub_le hβ
  refine ⟨J * C, by positivity, fun l hl a ↦ ?_⟩
  have h₁ : ‖gaussSineX l a (a + β)‖₊ ≤ 1 := norm_gaussSineX_le hl a (a + β)
  have h₂ : ‖sineBlock l a (a + β) * (1 - sineBlock l a (a + β))‖₊ ≤ 1 :=
    norm_sineBlock_mul_one_sub_le hl a (a + β)
  refine (ContinuousLinearMap.eSchattenNorm_one_pow_sub_pow_le h₁ h₂ J).trans ?_
  rw [ENNReal.coe_one, one_pow, mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg J),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hC l hl a) _

/-- **Lemma 4.2.11, estimate (4.77)**: for every `J` there is a constant `C` such that
`‖X_l ^ J - s_J (1_I K_l 1_I)‖₁ ≤ C` for all `l > 0`, where `I = [0, β]`,
`X_l = 1_I S_l 1_{ℝ \ I} S_l 1_I` is the operator of equation (4.48) and
`s_J (λ) = (λ (1 - λ)) ^ J`. In the thesis `β = 1`. -/
theorem exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, ∀ l : ℝ, 0 < l →
      ((gaussSineX l 0 β) ^ J -
        (sineBlock l 0 β * (1 - sineBlock l 0 β)) ^ J).eSchattenNorm 1 ≤ ENNReal.ofReal C := by
  obtain ⟨C, -, hC⟩ := exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le' hβ J
  refine ⟨C, fun l hl ↦ ?_⟩
  have h := hC l hl 0
  rwa [zero_add] at h

/-! ### Lemma 4.2.11, estimate (4.78) -/

/-- **Estimate (4.91)**: the Hilbert-Schmidt norm of `1_I S_l 1_I - 1_I K_l 1_I` is bounded
uniformly in `l` and in the position of the interval `I = [a, a + β]`. -/
theorem exists_forall_eSchattenNorm_two_sq_gaussSineBlock_sub_sineBlock_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l a : ℝ,
      (gaussSineBlock l a (a + β) - sineBlock l a (a + β)).eSchattenNorm 2 ^ 2 ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_Icc_sub_sq_le hβ
  refine ⟨|C|, abs_nonneg C, fun l a ↦ ?_⟩
  have e : gaussSineBlock l a (a + β) - sineBlock l a (a + β) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a (a + β))) ∘L
        (gaussSineCutoff l a (a + β) - sineCutoff l a (a + β)) :=
    (ContinuousLinearMap.comp_sub _ _ _).symm
  rw [e, eSchattenNorm_two_sq_indicatorCLM_comp_gaussSineCutoff_sub_sineCutoff]
  exact (hC l a).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))

/-- **Estimate (4.92)**: the square of the Hilbert-Schmidt norm of `s_J (1_I K_l 1_I)` is at most
a constant multiple of `log l`, for `J ≥ 1` and `l ≥ 2`, uniformly in the position of the
interval `I = [a, a + β]`. The thesis derives this bound from the Widom formula. Here it follows
from `‖s_J (C)‖₂ ^ 2 ≤ ‖s_1 (C)‖₁ = ‖1_{Iᶜ} K_l 1_I‖₂ ^ 2` and an estimate of the sine kernel. -/
theorem exists_forall_eSchattenNorm_two_sq_sineBlock_symm_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ℕ, J ≠ 0 → ∀ l : ℝ, 2 ≤ l → ∀ a : ℝ,
      ((sineBlock l a (a + β) * (1 - sineBlock l a (a + β))) ^ J).eSchattenNorm 2 ^ 2 ≤
        ENNReal.ofReal (C * Real.log l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_compl_Icc_sineKernel_sq_le hβ
  refine ⟨|C|, abs_nonneg C, fun J hJ l hl a ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
  refine (eSchattenNorm_two_sq_pow_le (norm_sineBlock_mul_one_sub_le hl0 a (a + β)) hJ).trans ?_
  rw [eSchattenNorm_one_sineBlock_mul_one_sub hl0]
  exact (hC l hl a).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hlog))

/-- **Lemma 4.2.11, estimate (4.78)**, uniformly in the position of the interval: for every
`J ≥ 1` there is a constant `C` such that
`‖1_I S_l 1_I X_l ^ J - a_J (1_I K_l 1_I)‖₁ ≤ C √(log l)` for all `l ≥ 2` and all intervals
`I = [a, a + β]`, where `a_J (λ) = λ (λ (1 - λ)) ^ J`. By (4.89), the difference is the sum of
`1_I S_l 1_I (X_l ^ J - s_J (1_I K_l 1_I))`, which is bounded in trace norm by (4.77), and of
`(1_I S_l 1_I - 1_I K_l 1_I) s_J (1_I K_l 1_I)`, which is estimated by (4.90), (4.91) and
(4.92). -/
theorem exists_forall_eSchattenNorm_one_gaussSineBlock_mul_pow_sub_le' (hβ : 0 < β) {J : ℕ}
    (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l → ∀ a : ℝ,
      (gaussSineBlock l a (a + β) * (gaussSineX l a (a + β)) ^ J -
        sineBlock l a (a + β) *
          (sineBlock l a (a + β) * (1 - sineBlock l a (a + β))) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * √(Real.log l)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le' hβ J
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_eSchattenNorm_two_sq_gaussSineBlock_sub_sineBlock_le hβ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_eSchattenNorm_two_sq_sineBlock_symm_le hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ / √(Real.log 2) + √(C₂ * C₃), by positivity, fun l hl a ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
  -- equations (4.89) and (4.90)
  refine (eSchattenNorm_one_mul_pow_sub_mul_pow_le (norm_gaussSineBlock_le hl0 a (a + β))
    J).trans ?_
  refine (add_le_add (hC₁ l hl0 a) (mul_le_mul' (le_ofReal_sqrt_of_sq_le hC₂0 (hC₂ l a))
    (le_ofReal_sqrt_of_sq_le (mul_nonneg hC₃0 hlog) (hC₃ J hJ l hl a)))).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add hC₁0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₁ : √C₂ * √(C₃ * Real.log l) = √(C₂ * C₃) * √(Real.log l) := by
    rw [Real.sqrt_mul hC₃0, Real.sqrt_mul hC₂0, mul_assoc]
  -- the constant is absorbed into the square root of the logarithm, since `log 2 ≤ log l`
  have e₂ : C₁ ≤ C₁ / √(Real.log 2) * √(Real.log l) := by
    have hs : 0 < √(Real.log 2) := Real.sqrt_pos.2 hlog2
    have hs' : √(Real.log 2) ≤ √(Real.log l) :=
      Real.sqrt_le_sqrt (Real.log_le_log zero_lt_two hl)
    calc C₁ = C₁ / √(Real.log 2) * √(Real.log 2) := by field_simp
      _ ≤ C₁ / √(Real.log 2) * √(Real.log l) := by gcongr
  rw [e₁, add_mul]
  exact add_le_add e₂ le_rfl

/-- **Lemma 4.2.11, estimate (4.78)**: for every `J ≥ 1` there is a constant `C` such that
`‖1_I S_l 1_I X_l ^ J - a_J (1_I K_l 1_I)‖₁ ≤ C √(log l)` for all `l ≥ 2`, where `I = [0, β]`,
`X_l = 1_I S_l 1_{ℝ \ I} S_l 1_I` is the operator of equation (4.48) and
`a_J (λ) = λ (λ (1 - λ)) ^ J`. In the thesis `β = 1`. -/
theorem exists_forall_eSchattenNorm_one_gaussSineBlock_mul_pow_sub_le {β : ℝ} (hβ : 0 < β)
    {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J -
        sineBlock l 0 β * (sineBlock l 0 β * (1 - sineBlock l 0 β)) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * √(Real.log l)) := by
  obtain ⟨C, -, hC⟩ := exists_forall_eSchattenNorm_one_gaussSineBlock_mul_pow_sub_le' hβ hJ
  refine ⟨C, fun l hl ↦ ?_⟩
  have h := hC l hl 0
  rwa [zero_add] at h

end EnhancedAreaLaws
