/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceClass
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Exponent
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.OrthogonalSum

/-!
# Sums, differences and powers of trace class operators

This file collects general facts on the trace norm `T.eSchattenNorm 1` and on the trace of
operators on Hilbert spaces: the triangle inequality for finite and countable sums, the
compatibility of the trace with series which converge absolutely in trace norm, an estimate for
the difference of two powers obtained by telescoping, and some inequalities which relate the
trace norm, the Hilbert-Schmidt norm and the operator norm. The last section computes products
and powers of sums of mutually annihilating families in a complete normed ring.

## Main statements

* `ContinuousLinearMap.eSchattenNorm_one_sum_le`, `ContinuousLinearMap.eSchattenNorm_one_tsum_le`:
  the triangle inequality for the trace norm, for finite and for countable sums.
* `ContinuousLinearMap.eSchattenNorm_one_le_tsum_of_hasSum`: the countable triangle inequality for
  a series which is only known to converge in the strong operator topology.
* `ContinuousLinearMap.hasSum_of_tsum_eSchattenNorm_one_ne_top`: a series with summable trace norms
  which converges in the strong operator topology converges in operator norm, to the same limit.
* `ContinuousLinearMap.hasSum_trace_tsum`, `ContinuousLinearMap.hasSum_trace_of_hasSum`: the trace
  of a series which converges absolutely in trace norm is the sum of the traces.
* `ContinuousLinearMap.trace_sub`, `ContinuousLinearMap.eNorm_trace_sub_trace_le`: the trace of a
  difference, and `‖tr S - tr T‖ ≤ ‖S - T‖₁`.
* `ContinuousLinearMap.eSchattenNorm_one_pow_sub_pow_le`:
  `‖X ^ J - Y ^ J‖₁ ≤ J * c ^ (J - 1) * ‖X - Y‖₁` if `‖X‖ ≤ c` and `‖Y‖ ≤ c`.
* `ContinuousLinearMap.eSchattenNorm_one_pow_le`: `‖X ^ J‖₁ ≤ ‖X‖ ^ (J - 1) * ‖X‖₁` for `J ≠ 0`.
* `ContinuousLinearMap.eSchattenNorm_two_sq_le_mul_eSchattenNorm_one`: `‖X‖₂ ^ 2 ≤ ‖X‖ * ‖X‖₁`.
* `ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_sub_adjoint_comp_le`:
  `‖M† M - N† N‖₁ ≤ (‖M‖₂ + ‖N‖₂) * ‖M - N‖₂`.
* `hasSum_mul_of_pairwise_mul_eq_zero`, `tsum_pow_of_pairwise_mul_eq_zero`: for an absolutely
  summable family `a` in a complete normed ring with `a i * a j = 0` for `i ≠ j`,
  `(∑' i, a i) ^ J = ∑' i, a i ^ J` for `J ≠ 0`, and similarly for the product of two sums.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-! ### Sums of trace class operators -/

omit [CompleteSpace E] [CompleteSpace F] in
/-- A family of operators with summable trace norms is absolutely summable in operator norm. -/
theorem summable_norm_of_tsum_eSchattenNorm_one_ne_top {R : ι → E →L[𝕜] F}
    (h : ∑' i, (R i).eSchattenNorm 1 ≠ ∞) : Summable fun i ↦ ‖R i‖ :=
  tsum_eNorm_ne_top_iff_summable_norm.mp
    (ne_top_of_le_ne_top h (tsum_le_tsum fun i ↦ (R i).eNorm_le_eSchattenNorm one_ne_zero))

omit [CompleteSpace E] in
/-- If a family of operators with summable trace norms sums to `T` in the strong operator
topology, then it sums to `T` in operator norm. -/
theorem hasSum_of_tsum_eSchattenNorm_one_ne_top {R : ι → E →L[𝕜] F} {T : E →L[𝕜] F}
    (h : ∑' i, (R i).eSchattenNorm 1 ≠ ∞) (hT : ∀ x, HasSum (fun i ↦ R i x) (T x)) :
    HasSum R T := by
  have hsum := (summable_norm_of_tsum_eSchattenNorm_one_ne_top h).of_norm.hasSum
  have hY : ∑' i, R i = T := by
    ext x
    exact ((ContinuousLinearMap.apply 𝕜 F x).hasSum hsum).unique (hT x)
  rwa [hY] at hsum

/-- The triangle inequality for the trace norm of a finite sum. -/
theorem eSchattenNorm_one_sum_le (s : Finset ι) (R : ι → E →L[𝕜] F) :
    (∑ i ∈ s, R i).eSchattenNorm 1 ≤ ∑ i ∈ s, (R i).eSchattenNorm 1 :=
  Finset.le_sum_of_subadditive (fun T : E →L[𝕜] F ↦ T.eSchattenNorm 1)
    (eSchattenNorm_zero_map 1).le eSchattenNorm_one_add_le s R

/-- The triangle inequality for the trace norm of a countable sum. The sum on the left-hand side
is taken in operator norm. No summability assumption is needed: if the family is not summable in
operator norm, then the right-hand side is infinite. -/
theorem eSchattenNorm_one_tsum_le [Countable ι] (R : ι → E →L[𝕜] F) :
    (∑' i, R i).eSchattenNorm 1 ≤ ∑' i, (R i).eSchattenNorm 1 := by
  obtain h | h := eq_or_ne (∑' i, (R i).eSchattenNorm 1) ∞
  · rw [h]
    exact le_top
  have hsum : Summable R := (summable_norm_of_tsum_eSchattenNorm_one_ne_top h).of_norm
  have hlim := eSchattenNorm_le_liminf (T := ∑' i, R i) (S := fun t : Finset ι ↦ ∑ i ∈ t, R i)
    hsum.hasSum 1
  refine hlim.trans ((liminf_le_liminf (.of_forall fun t ↦ ?_)).trans_eq (liminf_const _))
  exact (eSchattenNorm_one_sum_le t R).trans (sum_le_tsum t)

/-- The triangle inequality for the trace norm of a countable sum which converges to `T` in the
strong operator topology. -/
theorem eSchattenNorm_one_le_tsum_of_hasSum [Countable ι] {R : ι → E →L[𝕜] F} {T : E →L[𝕜] F}
    (hT : ∀ x, HasSum (fun i ↦ R i x) (T x)) :
    T.eSchattenNorm 1 ≤ ∑' i, (R i).eSchattenNorm 1 := by
  obtain h | h := eq_or_ne (∑' i, (R i).eSchattenNorm 1) ∞
  · rw [h]
    exact le_top
  rw [← (hasSum_of_tsum_eSchattenNorm_one_ne_top h hT).tsum_eq]
  exact eSchattenNorm_one_tsum_le R

/-! ### The trace of sums and differences -/

/-- The trace of a series which converges absolutely in trace norm is the sum of the traces. Here
`∑' i, R i` is the sum in operator norm. -/
theorem hasSum_trace_tsum [Countable ι] {R : ι → E →L[𝕜] E}
    (h : ∑' i, (R i).eSchattenNorm 1 ≠ ∞) :
    HasSum (fun i ↦ (R i).trace) (∑' i, R i).trace := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis 𝕜 E
  have hR : ∀ i, (R i).eSchattenNorm 1 ≠ ∞ := fun i ↦
    ne_top_of_le_ne_top h (le_tsum (fun i ↦ (R i).eSchattenNorm 1) i)
  have hS : (∑' i, R i).eSchattenNorm 1 ≠ ∞ :=
    ne_top_of_le_ne_top h (eSchattenNorm_one_tsum_le R)
  have hsum : HasSum R (∑' i, R i) :=
    (summable_norm_of_tsum_eSchattenNorm_one_ne_top h).of_norm.hasSum
  -- the matrix elements `⟪e k, R i (e k)⟫` form an absolutely summable family on `ι × w`
  let f : ι × w → 𝕜 := fun p ↦ ⟪e p.2, R p.1 (e p.2)⟫_𝕜
  have hf : Summable f := by
    refine .of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp ?_)
    have h' : ∑' p : ι × w, (‖f p‖₊ : ℝ≥0∞) = ∑' i, ∑' k, ‖⟪e k, R i (e k)⟫_𝕜‖ₑ := by
      rw [tsum_prod']
      simp [f, eNorm_eq_nnNorm]
    rw [h']
    exact ne_top_of_le_ne_top h (tsum_le_tsum fun i ↦
      (R i).tsum_eNorm_inner_apply_le e.orthonormal e.orthonormal)
  -- summing first over `k` gives the traces of the `R i`
  have h1 : HasSum (fun i ↦ (R i).trace) (∑' p, f p) :=
    hf.hasSum.prod_fiberwise fun i ↦ hasSum_trace (hR i) e
  -- summing first over `i` gives the matrix elements of the sum
  have h2 : HasSum (fun k ↦ ⟪e k, (∑' i, R i) (e k)⟫_𝕜) (∑' p, f p) := by
    have hf' : HasSum (f ∘ Prod.swap) (∑' p, f p) :=
      (Equiv.prodComm w ι).hasSum_iff.mpr hf.hasSum
    refine hf'.prod_fiberwise fun k ↦ ?_
    simpa using ((ContinuousLinearMap.apply 𝕜 E (e k)).hasSum hsum).mapL (innerSL 𝕜 (e k))
  rw [trace_eq_tsum hS e, h2.tsum_eq]
  exact h1

/-- The trace of a series with summable trace norms which converges to `T` in the strong operator
topology is the sum of the traces. -/
theorem hasSum_trace_of_hasSum [Countable ι] {R : ι → E →L[𝕜] E} {T : E →L[𝕜] E}
    (h : ∑' i, (R i).eSchattenNorm 1 ≠ ∞) (hT : ∀ x, HasSum (fun i ↦ R i x) (T x)) :
    HasSum (fun i ↦ (R i).trace) T.trace := by
  rw [← (hasSum_of_tsum_eSchattenNorm_one_ne_top h hT).tsum_eq]
  exact hasSum_trace_tsum h

/-- The trace of the difference of two trace class operators. -/
theorem trace_sub {S T : E →L[𝕜] E} (hS : S.eSchattenNorm 1 ≠ ∞) (hT : T.eSchattenNorm 1 ≠ ∞) :
    (S - T).trace = S.trace - T.trace := by
  rw [sub_eq_add_neg, trace_add hS (by rwa [eSchattenNorm_neg]), trace_neg, sub_eq_add_neg]

/-- The difference of the traces of two trace class operators is bounded by the trace norm of
their difference. -/
theorem eNorm_trace_sub_trace_le {S T : E →L[𝕜] E} (hS : S.eSchattenNorm 1 ≠ ∞)
    (hT : T.eSchattenNorm 1 ≠ ∞) : ‖S.trace - T.trace‖ₑ ≤ (S - T).eSchattenNorm 1 := by
  rw [← trace_sub hS hT]
  exact eNorm_trace_le _

/-! ### Powers -/

private theorem eSchattenNorm_one_pow_succ_sub_pow_succ_le {X Y : E →L[𝕜] E} {c : ℝ≥0}
    (hX : ‖X‖₊ ≤ c) (hY : ‖Y‖₊ ≤ c) (J : ℕ) :
    (X ^ (J + 1) - Y ^ (J + 1)).eSchattenNorm 1 ≤
      (J + 1) * (c : ℝ≥0∞) ^ J * (X - Y).eSchattenNorm 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hX' : ‖X‖ₑ ≤ c := by
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.mpr hX
    have hY' : ‖Y ^ (J + 1)‖ₑ ≤ (c : ℝ≥0∞) ^ (J + 1) := by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.mpr
        ((nnNorm_pow_le' Y J.succ_pos).trans (pow_le_pow_left' hY (J + 1)))
    have h : X ^ (J + 1 + 1) - Y ^ (J + 1 + 1) =
        X * (X ^ (J + 1) - Y ^ (J + 1)) + (X - Y) * Y ^ (J + 1) := by
      rw [pow_succ' X, pow_succ' Y, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [h]
    calc (X * (X ^ (J + 1) - Y ^ (J + 1)) + (X - Y) * Y ^ (J + 1)).eSchattenNorm 1
        ≤ (X * (X ^ (J + 1) - Y ^ (J + 1))).eSchattenNorm 1 +
          ((X - Y) * Y ^ (J + 1)).eSchattenNorm 1 := eSchattenNorm_one_add_le _ _
      _ ≤ ‖X‖ₑ * (X ^ (J + 1) - Y ^ (J + 1)).eSchattenNorm 1 +
          (X - Y).eSchattenNorm 1 * ‖Y ^ (J + 1)‖ₑ :=
          add_le_add (eSchattenNorm_comp_le_left _ _ 1) (eSchattenNorm_comp_le_right _ _ 1)
      _ ≤ c * ((J + 1) * (c : ℝ≥0∞) ^ J * (X - Y).eSchattenNorm 1) +
          (X - Y).eSchattenNorm 1 * (c : ℝ≥0∞) ^ (J + 1) := by
          gcongr
      _ = ((J + 1 : ℕ) + 1) * (c : ℝ≥0∞) ^ (J + 1) * (X - Y).eSchattenNorm 1 := by
          push_cast
          ring

/-- The trace norm of the difference of two powers: if `‖X‖ ≤ c` and `‖Y‖ ≤ c`, then
`‖X ^ J - Y ^ J‖₁ ≤ J * c ^ (J - 1) * ‖X - Y‖₁`. This follows from the telescoping identity
`X ^ J - Y ^ J = ∑ j < J, X ^ j * (X - Y) * Y ^ (J - 1 - j)`. -/
theorem eSchattenNorm_one_pow_sub_pow_le {X Y : E →L[𝕜] E} {c : ℝ≥0} (hX : ‖X‖₊ ≤ c)
    (hY : ‖Y‖₊ ≤ c) (J : ℕ) :
    (X ^ J - Y ^ J).eSchattenNorm 1 ≤ J * (c : ℝ≥0∞) ^ (J - 1) * (X - Y).eSchattenNorm 1 := by
  cases J with
  | zero => simp
  | succ n => simpa using eSchattenNorm_one_pow_succ_sub_pow_succ_le hX hY n

omit [CompleteSpace E] in
/-- The trace norm of a power: `‖X ^ J‖₁ ≤ ‖X‖ ^ (J - 1) * ‖X‖₁` for `J ≠ 0`. -/
theorem eSchattenNorm_one_pow_le (X : E →L[𝕜] E) {J : ℕ} (hJ : J ≠ 0) :
    (X ^ J).eSchattenNorm 1 ≤ ‖X‖ₑ ^ (J - 1) * X.eSchattenNorm 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  clear hJ
  rw [Nat.add_sub_cancel]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' X, pow_succ' ‖X‖ₑ, mul_assoc]
    exact (eSchattenNorm_comp_le_left X (X ^ (n + 1)) 1).trans (by gcongr)

/-! ### The Hilbert-Schmidt norm and the trace norm -/

omit [CompleteSpace E] [CompleteSpace F] in
/-- The square of the Hilbert-Schmidt norm is bounded by the product of the operator norm and the
trace norm: `‖X‖₂ ^ 2 ≤ ‖X‖ * ‖X‖₁`. -/
theorem eSchattenNorm_two_sq_le_mul_eSchattenNorm_one (X : E →L[𝕜] F) :
    X.eSchattenNorm 2 ^ 2 ≤ ‖X‖ₑ * X.eSchattenNorm 1 := by
  have h2 := eSchattenNorm_rpow (T := X) (p := 2) (by simp) (by simp)
  have h1 := eSchattenNorm_rpow (T := X) (p := 1) one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h2
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
  rw [h2, h1, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rw [sq]
  gcongr
  rw [eNorm_eq_nnNorm]
  exact ENNReal.coe_le_coe.mpr (X.approxNumber_le_nnNorm n)

/-- The trace norm of `M† M - N† N` is controlled by the Hilbert-Schmidt norm of `M - N`:
`‖M† M - N† N‖₁ ≤ (‖M‖₂ + ‖N‖₂) * ‖M - N‖₂`. -/
theorem eSchattenNorm_one_adjoint_comp_sub_adjoint_comp_le (M N : E →L[𝕜] F) :
    (M† ∘L M - N† ∘L N).eSchattenNorm 1 ≤
      (M.eSchattenNorm 2 + N.eSchattenNorm 2) * (M - N).eSchattenNorm 2 := by
  have h : M† ∘L M - N† ∘L N = M† ∘L (M - N) + (M - N)† ∘L N := by
    rw [map_sub, comp_sub, sub_comp, sub_add_sub_cancel]
  rw [h]
  calc (M† ∘L (M - N) + (M - N)† ∘L N).eSchattenNorm 1
      ≤ (M† ∘L (M - N)).eSchattenNorm 1 + ((M - N)† ∘L N).eSchattenNorm 1 :=
        eSchattenNorm_one_add_le _ _
    _ ≤ (M†).eSchattenNorm 2 * (M - N).eSchattenNorm 2 +
        ((M - N)†).eSchattenNorm 2 * N.eSchattenNorm 2 :=
        add_le_add (eSchattenNorm_one_comp_le _ _) (eSchattenNorm_one_comp_le _ _)
    _ = (M.eSchattenNorm 2 + N.eSchattenNorm 2) * (M - N).eSchattenNorm 2 := by
        rw [eSchattenNorm_adjoint, eSchattenNorm_adjoint]
        ring

end ContinuousLinearMap

/-! ### Mutually annihilating families in a complete normed ring -/

/-- If `a i * b j = 0` for `i ≠ j` and both families are absolutely summable, then
`(∑' i, a i) * ∑' i, b i = ∑' i, a i * b i`. -/
theorem hasSum_mul_of_pairwise_mul_eq_zero {A ι : Type*} [NormedRing A] [CompleteSpace A]
    {a b : ι → A} (ha : Summable fun i ↦ ‖a i‖) (hb : Summable fun i ↦ ‖b i‖)
    (h : ∀ i j, i ≠ j → a i * b j = 0) :
    HasSum (fun i ↦ a i * b i) ((∑' i, a i) * ∑' i, b i) := by
  have h1 : ∀ i, a i * ∑' j, b j = a i * b i := fun i ↦ by
    rw [← hb.of_norm.tsum_mul_left]
    exact tsum_eq_single i fun j hj ↦ h i j hj.symm
  simpa only [h1] using ha.of_norm.hasSum.mul_right (∑' j, b j)

/-- The pointwise product of two absolutely summable families in a normed ring is absolutely
summable. -/
theorem summable_norm_mul_of_summable_norm {A ι : Type*} [NormedRing A] {a b : ι → A}
    (ha : Summable fun i ↦ ‖a i‖) (hb : Summable fun i ↦ ‖b i‖) :
    Summable fun i ↦ ‖a i * b i‖ := by
  refine .of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) (ha.mul_right (∑' j, ‖b j‖))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (hb.le_tsum i fun j _ ↦ norm_nonneg _) (norm_nonneg _))

/-- The pointwise `J`-th power of an absolutely summable family in a normed ring is absolutely
summable for `J ≠ 0`. -/
theorem summable_norm_pow_of_summable_norm {A ι : Type*} [NormedRing A] {a : ι → A}
    (ha : Summable fun i ↦ ‖a i‖) {J : ℕ} (hJ : J ≠ 0) : Summable fun i ↦ ‖a i ^ J‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  clear hJ
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    simp_rw [pow_succ' _ (n + 1)]
    exact summable_norm_mul_of_summable_norm ha ih

/-- If `a i * a j = 0` for `i ≠ j` and the family `a` is absolutely summable, then
`(∑' i, a i) ^ J = ∑' i, a i ^ J` for `J ≠ 0`. -/
theorem tsum_pow_of_pairwise_mul_eq_zero {A ι : Type*} [NormedRing A] [CompleteSpace A]
    {a : ι → A} (ha : Summable fun i ↦ ‖a i‖) (h : ∀ i j, i ≠ j → a i * a j = 0) {J : ℕ}
    (hJ : J ≠ 0) : (∑' i, a i) ^ J = ∑' i, a i ^ J := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  clear hJ
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : ∀ i j, i ≠ j → a i * a j ^ (n + 1) = 0 := fun i j hij ↦ by
      rw [pow_succ', ← mul_assoc, h i j hij, zero_mul]
    rw [pow_succ', ih]
    simp_rw [pow_succ' _ (n + 1)]
    exact (hasSum_mul_of_pairwise_mul_eq_zero ha
      (summable_norm_pow_of_summable_norm ha (Nat.succ_ne_zero n)) h').tsum_eq.symm
