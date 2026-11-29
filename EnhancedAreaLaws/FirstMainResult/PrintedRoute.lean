/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.ClosingPrinted
public import EnhancedAreaLaws.FirstMainResult.FourierMultiplierOperators
public import EnhancedAreaLaws.FirstMainResult.KernelReplacementPrinted
public import EnhancedAreaLaws.FirstMainResult.OffDiagonalPrinted
public import EnhancedAreaLaws.FirstMainResult.PolynomialAsymptotics
public import EnhancedAreaLaws.FirstMainResult.PseudoDifferentialPrinted
public import EnhancedAreaLaws.FirstMainResult.SchattenBound

/-!
# Theorem 3.1.3 along the printed proofs (thesis, Sections 4.2 to 4.4)

The proof of Theorem 3.1.3 in `FirstMainResult/MainTheorem.lean` uses the proofs of
Theorem 4.2.1 and Theorem 4.3.1 for all dilated sets `βΓ`, which at several places take other
routes than the printed ones, and the shorter closing argument of `FirstMainResult/Closing.lean`
and `FirstMainResult/GeneralVersion.lean`.
This file proves Theorem 3.1.3 as printed (`EnhancedAreaLaws.SzegoAsymptoticsDimensionlessTrace`)
for the set `Γ` of the thesis (`β = 1`) from the same results of the literature, and goes
through the printed proofs wherever these are formalized:

* Theorem 4.2.1 for `Γ`: Lemma 4.2.2 as printed (`FirstMainResult/OffDiagonalPrinted.lean`), and
  Lemma 4.2.4 derived from it as in `FirstMainResult/BlockReduction.lean`; Lemma 4.2.7,
  Lemma 4.2.8 and Lemma 4.2.11 enter as in `FirstMainResult/PolynomialAsymptotics.lean`.
* Theorem 4.3.1 for `Γ`: Lemma 4.3.2 as printed (`FirstMainResult/KernelReplacementPrinted.lean`),
  Step (ii) along (4.141) and Lemma 2.2.4 (`FirstMainResult/FourierMultiplierOperators.lean`) and
  Lemma 4.3.3 as printed (`FirstMainResult/PseudoDifferentialPrinted.lean`), assembled as in
  `FirstMainResult/SchattenBound.lean`.
* Section 4.4: the closing argument as printed (`FirstMainResult/ClosingPrinted.lean`).

## Main statements

* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_asymm_sub_le_printedRoute`: Lemma 4.2.4 for
  `Γ`, derived from the printed proof of Lemma 4.2.2.
* `EnhancedAreaLaws.polynomialAsymptotics_one_printedRoute`: Theorem 4.2.1 for `Γ`.
* `exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le_printedRoute` (in the
  namespace `EnhancedAreaLaws.SobolevSchattenBoundOp`): the estimate (4.147) for `Γ`.
* `exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le_printedRoute` (in the
  namespace `EnhancedAreaLaws`): the estimate (4.93) for `Γ`.
* `EnhancedAreaLaws.schattenBound_one_printedRoute`: Theorem 4.3.1 for `Γ`.
* `EnhancedAreaLaws.szegoAsymptoticsDimensionlessTrace_printedRoute`: Theorem 3.1.3 as printed,
  with the same hypotheses as `EnhancedAreaLaws.szegoAsymptoticsDimensionlessTrace`.

## Implementation notes

* The proof of Lemma 4.2.4 uses the bound (4.45), `‖s_J (B_l)‖₂ ^ 2 ≤ C l log l`, in the form
  `EnhancedAreaLaws.exists_forall_eSchattenNorm_two_sq_blockOperator_symm_le`, which is derived
  from Hilbert-Schmidt bounds of the kernel and not from Lemma 4.2.7 and Lemma 4.2.8 as in the
  thesis.
* Lemma 4.2.7 and the bound (4.45) take the bound `‖T_l - T_l²‖₁ ≤ C l` of Lemma 1 of the erratum
  as a hypothesis; it is supplied by `EnhancedAreaLaws.traceDefectBound`, as in the printed proof
  of Lemma 4.2.2. That theorem computes `tr (T_l - T_l²)` from the kernel and does not use the
  area-law bound of Leschke, Sobolev and Spitzer, on which the proof in the erratum rests.
* Lemma 4.3.2 enters in the form (4.96') of the erratum, an explicit bound for all `l ≥ 1`. It is
  stated for the set `Γ = bandSet`, the rest of the proof of Theorem 4.3.1 for the set
  `dilate 1 bandSet`, which is the same set.
* Lemma 4.3.3 as printed is derived from the operator form `SobolevSchattenBoundOp` of the theorem
  of Sobolev, which follows from the hypothesis `SobolevSchattenBound` by
  `EnhancedAreaLaws.sobolevSchattenBound_iff_sobolevSchattenBoundOp`. The sums (A.3) and (A.4)
  over the blocks in (4.147) are those of `FirstMainResult/SchattenBound.lean`.
* As in `FirstMainResult/SchattenBound.lean`, the `q`-triangle inequality for two operators is
  used with the constant `2`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EnhancedAreaLaws

/-! ### Theorem 4.2.1 for `Γ` -/

private theorem norm_le_of_eNorm_le_ofReal {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖z‖ₑ ≤ ENNReal.ofReal c) : ‖z‖ ≤ c := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h

private theorem eNorm_le_one_of_norm_le_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

private theorem le_ofReal_sqrt_of_sq_le {a : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : a ^ 2 ≤ ENNReal.ofReal c) : a ≤ ENNReal.ofReal (√c) := by
  have h2 : ENNReal.ofReal c = ENNReal.ofReal (√c) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]
  rw [h2] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- **Lemma 4.2.2** for the traces, for the set `Γ`, from the printed proof of Lemma 4.2.2
(`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_bandCut_symm_sub_le`):
`|tr s_J (A_l) - tr s_J (B_l)| ≤ C l` for `l ≥ 1`. -/
theorem exists_forall_norm_trace_symm_bandCut_sub_le_printedRoute {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ‖((bandCut 1 l * (1 - bandCut 1 l)) ^ J).trace -
        ((blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).trace‖ ≤ C * l := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_bandCut_symm_sub_le J
  refine ⟨C, hC0, fun l hl ↦ norm_le_of_eNorm_le_ofReal (by positivity) ?_⟩
  exact (ContinuousLinearMap.eNorm_trace_sub_trace_le
    (ContinuousLinearMap.eSchattenNorm_one_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_bandCut_ne_top 1 l) hJ)
    (ContinuousLinearMap.eSchattenNorm_one_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_blockOperator_ne_top one_pos l) hJ)).trans (hC l hl)

/-- **Lemma 4.2.4** for the set `Γ`, derived from the printed proof of Lemma 4.2.2
(`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_bandCut_symm_sub_le`) by the decomposition
(4.42), the estimate (4.43) and the bounds (4.44) and (4.45): for every `J ≥ 1` there is a
constant `C` such that `‖a_J (A_l) - a_J (B_l)‖₁ ≤ C l √(log l)` for all `l ≥ 2`, where
`a_J (λ) = λ (λ (1 - λ)) ^ J`. The bound (4.45) is
`EnhancedAreaLaws.exists_forall_eSchattenNorm_two_sq_blockOperator_symm_le`. -/
theorem exists_forall_eSchattenNorm_one_asymm_sub_le_printedRoute {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      (bandCut 1 l * (bandCut 1 l * (1 - bandCut 1 l)) ^ J -
        blockOperator 1 l * (blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * (l * √(Real.log l))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_eSchattenNorm_one_bandCut_symm_sub_le J
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_eSchattenNorm_two_sq_bandCut_sub_blockOperator_le one_pos
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_forall_eSchattenNorm_two_sq_blockOperator_symm_le one_pos traceDefectBound
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ / √(Real.log 2) + √(C₂ * C₃), by positivity, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  set A := bandCut 1 l with hA
  set B := blockOperator 1 l with hB
  -- equation (4.42)
  have hsplit : A * (A * (1 - A)) ^ J - B * (B * (1 - B)) ^ J =
      A * ((A * (1 - A)) ^ J - (B * (1 - B)) ^ J) + (A - B) * (B * (1 - B)) ^ J := by
    noncomm_ring
  rw [hsplit]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans ?_
  have h1 : (A * ((A * (1 - A)) ^ J - (B * (1 - B)) ^ J)).eSchattenNorm 1 ≤
      ENNReal.ofReal (C₁ * l) :=
    (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
      ((mul_le_mul' (eNorm_le_one_of_norm_le_one (norm_bandCut_le 1 l)) (hC₁ l hl1)).trans_eq
        (one_mul _))
  have h2 : ((A - B) * (B * (1 - B)) ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (√(C₂ * l)) * ENNReal.ofReal (√(C₃ * (l * Real.log l))) :=
    (ContinuousLinearMap.eSchattenNorm_one_comp_le _ _).trans
      (mul_le_mul' (le_ofReal_sqrt_of_sq_le (by positivity) (hC₂ l hl0))
        (le_ofReal_sqrt_of_sq_le (by positivity) (hC₃ J hJ l hl)))
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : √(C₂ * l) * √(C₃ * (l * Real.log l)) = √(C₂ * C₃) * (l * √(Real.log l)) := by
    rw [Real.sqrt_mul hC₂0, Real.sqrt_mul hC₃0, Real.sqrt_mul hl0, Real.sqrt_mul hC₂0]
    calc √C₂ * √l * (√C₃ * (√l * √(Real.log l)))
      _ = √C₂ * √C₃ * (√l * √l * √(Real.log l)) := by ring
      _ = √C₂ * √C₃ * (l * √(Real.log l)) := by rw [Real.mul_self_sqrt hl0]
  have e2 : C₁ * l ≤ C₁ / √(Real.log 2) * (l * √(Real.log l)) := by
    have hs : 0 < √(Real.log 2) := Real.sqrt_pos.2 hlog2
    have hs' : √(Real.log 2) ≤ √(Real.log l) :=
      Real.sqrt_le_sqrt (Real.log_le_log zero_lt_two hl)
    calc C₁ * l = C₁ / √(Real.log 2) * (l * √(Real.log 2)) := by field_simp
      _ ≤ C₁ / √(Real.log 2) * (l * √(Real.log l)) := by gcongr
  rw [e1, add_mul]
  exact add_le_add e2 le_rfl

/-- **Lemma 4.2.4** for the traces, for the set `Γ`, derived from the printed proof of
Lemma 4.2.2 (`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_asymm_sub_le_printedRoute`):
`|tr a_J (A_l) - tr a_J (B_l)| ≤ C l √(log l)` for `l ≥ 2`. -/
theorem exists_forall_norm_trace_asymm_bandCut_sub_le_printedRoute {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ‖(bandCut 1 l * (bandCut 1 l * (1 - bandCut 1 l)) ^ J).trace -
        (blockOperator 1 l * (blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).trace‖ ≤
          C * (l * √(Real.log l)) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_asymm_sub_le_printedRoute hJ
  refine ⟨C, hC0, fun l hl ↦ norm_le_of_eNorm_le_ofReal (by positivity) ?_⟩
  exact (ContinuousLinearMap.eNorm_trace_sub_trace_le
    (ContinuousLinearMap.eSchattenNorm_one_mul_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_bandCut_ne_top 1 l) J)
    (ContinuousLinearMap.eSchattenNorm_one_mul_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_blockOperator_ne_top one_pos l) J)).trans (hC l hl)

/-- The eigenvalue sum of `s_J` for `A_l = 1_Γ T_l 1_Γ` is `l` times the eigenvalue sum of `s_J`
for the sine-kernel operator `1_{[0,1]} K_l 1_{[0,1]}`, up to an error of order `l`. This combines
Lemma 4.2.2 as printed (`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_bandCut_symm_sub_le`),
Lemma 4.2.7 (`EnhancedAreaLaws.exists_forall_norm_trace_symm_blockOperator_sub_le`) and
Lemma 4.2.11 (`EnhancedAreaLaws.exists_forall_norm_trace_gaussSineX_pow_sub_le`). -/
theorem exists_forall_abs_eigenvalueSum_symm_sub_le_printedRoute {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      |(bandCut 1 l).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t) -
        l * (sincOperator l).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t)| ≤ C * l := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_norm_trace_symm_bandCut_sub_le_printedRoute hJ
  obtain ⟨C₂, hC₂⟩ :=
    exists_forall_norm_trace_symm_blockOperator_sub_le one_pos traceDefectBound hJ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_norm_trace_gaussSineX_pow_sub_le one_pos hJ
  refine ⟨C₁ + C₂ + C₃, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have h1 := hC₁ l (by linarith)
  rw [trace_bandCut_symm 1 l hJ] at h1
  have h2 := hC₂ l hl
  rw [div_one l] at h2
  have h3 := hC₃ l hl
  rw [one_mul l] at h3
  set a := (bandCut 1 l).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t)
  set σ := (sincOperator l).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t)
  set tB := ((blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).trace
  set x := ((gaussSineX l 0 1) ^ J).trace
  have e : ((a - l * σ : ℝ) : ℂ) =
      ((a : ℂ) - tB) + (tB - (l : ℂ) * x) + (l : ℂ) * (x - (σ : ℂ)) := by
    push_cast
    ring
  have h4 : ‖(l : ℂ) * (x - (σ : ℂ))‖ ≤ l * C₃ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    exact mul_le_mul_of_nonneg_left h3 hl0
  calc |a - l * σ| = ‖((a - l * σ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(a : ℂ) - tB‖ + ‖tB - (l : ℂ) * x‖ + ‖(l : ℂ) * (x - (σ : ℂ))‖ := by
      rw [e]
      exact norm_add₃_le
    _ ≤ C₁ * l + C₂ * l + l * C₃ := add_le_add (add_le_add h1 h2) h4
    _ = (C₁ + C₂ + C₃) * l := by ring

/-- The eigenvalue sum of `a_J` for `A_l = 1_Γ T_l 1_Γ` is `l` times the eigenvalue sum of `a_J`
for the sine-kernel operator `1_{[0,1]} K_l 1_{[0,1]}`, up to an error of order `l √(log l)`. This
combines Lemma 4.2.4, derived from the printed proof of Lemma 4.2.2
(`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_asymm_sub_le_printedRoute`), Lemma 4.2.7
(`EnhancedAreaLaws.exists_forall_norm_trace_asymm_blockOperator_sub_le`) and Lemma 4.2.11
(`EnhancedAreaLaws.exists_forall_norm_trace_gaussSineBlock_mul_pow_sub_le`). -/
theorem exists_forall_abs_eigenvalueSum_asymm_sub_le_printedRoute {J : ℕ} (hJ : J ≠ 0) :
    ∃ C₁ C₂ : ℝ, ∀ l : ℝ, 2 ≤ l →
      |(bandCut 1 l).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t) -
        l * (sincOperator l).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t)| ≤
          C₁ * (l * √(Real.log l)) + C₂ * l := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_norm_trace_asymm_bandCut_sub_le_printedRoute hJ
  obtain ⟨C₂, hC₂⟩ :=
    exists_forall_norm_trace_asymm_blockOperator_sub_le one_pos traceDefectBound hJ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_norm_trace_gaussSineBlock_mul_pow_sub_le one_pos hJ
  refine ⟨C₁ + C₃, C₂, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have h1 := hC₁ l hl
  rw [trace_bandCut_asymm 1 l J] at h1
  have h2 := hC₂ l hl
  rw [div_one l] at h2
  have h3 := hC₃ l hl
  rw [one_mul l] at h3
  set a := (bandCut 1 l).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t)
  set σ := (sincOperator l).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t)
  set tB := (blockOperator 1 l * (blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).trace
  set x := (gaussSineBlock l 0 1 * (gaussSineX l 0 1) ^ J).trace
  have e : ((a - l * σ : ℝ) : ℂ) =
      ((a : ℂ) - tB) + (tB - (l : ℂ) * x) + (l : ℂ) * (x - (σ : ℂ)) := by
    push_cast
    ring
  have h4 : ‖(l : ℂ) * (x - (σ : ℂ))‖ ≤ l * (C₃ * √(Real.log l)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    exact mul_le_mul_of_nonneg_left h3 hl0
  calc |a - l * σ| = ‖((a - l * σ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(a : ℂ) - tB‖ + ‖tB - (l : ℂ) * x‖ + ‖(l : ℂ) * (x - (σ : ℂ))‖ := by
      rw [e]
      exact norm_add₃_le
    _ ≤ C₁ * (l * √(Real.log l)) + C₂ * l + l * (C₃ * √(Real.log l)) :=
      add_le_add (add_le_add h1 h2) h4
    _ = (C₁ + C₃) * (l * √(Real.log l)) + C₂ * l := by ring

/-- **Theorem 4.2.1** for the set `Γ`, given the Widom formula of Landau and Widom, with
Lemma 4.2.2 as printed (`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_bandCut_symm_sub_le`)
and Lemma 4.2.4 derived from it
(`EnhancedAreaLaws.exists_forall_eSchattenNorm_one_asymm_sub_le_printedRoute`), together with
Lemma 4.2.7 and Lemma 4.2.8, the latter through its two ingredients Lemma 4.2.11 and the Widom
formula for `1_{[0,1]} K_l 1_{[0,1]}`: for `p = s_J` and `p = a_J`, `J ≥ 1`,
`tr p(1_Γ T_l 1_Γ) = I(p) l log l + o(l log l)` as `l → ∞`. -/
theorem polynomialAsymptotics_one_printedRoute (hLW : LandauWidomAsymptotics) :
    PolynomialAsymptotics 1 := by
  intro J hJ
  constructor
  · obtain ⟨C, hC⟩ := exists_forall_abs_eigenvalueSum_symm_sub_le_printedRoute hJ
    refine isLittleO_sub_mul_log_of_abs_sub_le (C₁ := 0) (C₂ := C) ?_
      (hLW.isLittleO_eigenvalueSum_eval one_pos (eval_symmPoly_zero hJ) (eval_symmPoly_one hJ))
    filter_upwards [eventually_ge_atTop 2] with l hl
    rw [zero_mul, zero_add, div_one l, one_mul l]
    exact hC l hl
  · obtain ⟨C₁, C₂, hC⟩ := exists_forall_abs_eigenvalueSum_asymm_sub_le_printedRoute hJ
    refine isLittleO_sub_mul_log_of_abs_sub_le (C₁ := C₁) (C₂ := C₂) ?_
      (hLW.isLittleO_eigenvalueSum_eval one_pos (eval_asymmPoly_zero J) (eval_asymmPoly_one hJ))
    filter_upwards [eventually_ge_atTop 2] with l hl
    rw [div_one l, one_mul l]
    exact hC l hl

/-! ### Theorem 4.3.1 for `Γ` -/

/-- For `β = 1`, the dilated set `βΓ` is the set `Γ` itself. -/
private theorem dilate_one_bandSet : dilate 1 bandSet = bandSet := by
  ext x
  simp [dilate]

/-- Lemma 4.3.2 as printed, in the form (4.96') of the erratum, for the set `dilate 1 bandSet`,
which is the set `Γ`. -/
private theorem exists_forall_eSchattenNorm_dilate_one_sub_leftGaussOperator_le
    (h : BirmanSolomyakSingularValueBound) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ σ < 1 ∧ ∀ l : ℝ, 1 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1) ∘L
          (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * (l ^ σ * Real.log (1 + l) ^ (q / 2))) := by
  obtain ⟨C, σ, hC0, hσ0, hσ1, hC⟩ :=
    h.exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le_rpow hq hq1
  have e₁ : (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1) :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet :=
    Lp.indicatorCLM_congr_set ℂ _ _ (.of_eq dilate_one_bandSet)
  have e₂ : (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Lp.indicatorCLM ℂ 2 volume measurableSet_bandSet.compl :=
    Lp.indicatorCLM_congr_set ℂ _ _ (.of_eq (by rw [dilate_one_bandSet]))
  refine ⟨C, σ, hC0, hσ0, hσ1, fun l hl ↦ ?_⟩
  rw [e₁, e₂]
  exact hC l hl

namespace SobolevSchattenBoundOp

/-- **Step (iii)** of the proof of Theorem 4.3.1 for the set `Γ`, estimate (4.147), with
Lemma 4.3.3 as printed
(`SobolevSchattenBoundOp.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le`) for
the blocks `I_n = [2n, 2n + 1]` and with the sums (A.3) and (A.4): the sum over `n` of
`‖1_{I_n} T_l'' 1_{I_nᶜ}‖_q ^ q` is at most `C l log l` for `l ≥ 2`. -/
theorem exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le_printedRoute
    (h : SobolevSchattenBoundOp) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
          leftSineOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨C₀, hC₀⟩ := h.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le hq hq1
  choose C hC using fun k : ℕ ↦
    exists_forall_tsum_iSup_iteratedDeriv_smoothedIndicator_rpow_le one_pos hq k
  simp only [mul_one] at hC
  set N : ℕ := ⌈1 / q⌉₊ + 2 with hN
  refine ⟨|C₀| * ∑ k ∈ Finset.range N, |C k|, fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  set G : ℕ → ℤ → ℝ≥0∞ := fun k n ↦ ⨆ w ∈ Icc (2 * (n : ℝ) - 1 / 2) (2 * n + 3 / 2),
    ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ with hG
  -- Lemma 4.3.3 for the block `I_n`
  have hblock : ∀ n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
      leftSineOperator l ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n).compl).eSchattenNorm
        (ENNReal.ofReal q) ^ q ≤
      ENNReal.ofReal (|C₀| * Real.log l) * ∑ k ∈ Finset.range N, G k n ^ q := by
    intro n
    have hI : bandInterval 1 n = Icc (2 * (n : ℝ)) (2 * n + 1) := by
      rw [bandInterval, mul_one, mul_one]
    rw [Lp.indicatorCLM_congr_set ℂ (measurableSet_bandInterval 1 n) measurableSet_Icc
        (.of_eq hI),
      Lp.indicatorCLM_congr_set ℂ (measurableSet_bandInterval 1 n).compl
        (measurableSet_Icc : MeasurableSet (Icc (2 * (n : ℝ)) (2 * n + 1))).compl
        (.of_eq (by rw [hI]))]
    refine (hC₀ l (2 * n) hl).trans ?_
    gcongr
    · exact le_abs_self _
    · rw [← ENNReal.le_rpow_inv_iff hq]
      refine iSup₂_le fun k hk ↦ ?_
      rw [ENNReal.le_rpow_inv_iff hq]
      exact Finset.single_le_sum (f := fun k ↦ G k n ^ q) (fun _ _ ↦ zero_le) hk
  calc ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
        leftSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q
      ≤ ∑' n : ℤ, ENNReal.ofReal (|C₀| * Real.log l) * ∑ k ∈ Finset.range N, G k n ^ q :=
        tsum_le_tsum hblock
    _ = ENNReal.ofReal (|C₀| * Real.log l) * ∑ k ∈ Finset.range N, ∑' n : ℤ, G k n ^ q := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun k _ ↦ CompleteLattice.summable]
    _ ≤ ENNReal.ofReal (|C₀| * Real.log l) *
          ∑ k ∈ Finset.range N, ENNReal.ofReal (|C k| * l) := by
        gcongr with k hk
        refine (hC k l hl1).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact le_abs_self _
    _ = ENNReal.ofReal (|C₀| * (∑ k ∈ Finset.range N, |C k|) * (l * Real.log l)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity,
          ← ENNReal.ofReal_mul (by positivity), ← Finset.sum_mul]
        congr 1
        ring

end SobolevSchattenBoundOp

/-- The estimate (4.93) for the operator `1_Γ T_l 1_{Γᶜ}` of the thesis (with `Γ` written as
`dilate 1 bandSet`) and all `l ≥ 2`, given the three results from the literature, along the
printed route: Step (i) with Lemma 4.3.2 as printed
(`exists_forall_eSchattenNorm_bandSet_sub_leftGaussOperator_le_rpow` in the namespace
`EnhancedAreaLaws.BirmanSolomyakSingularValueBound`), Step (ii) along (4.141) and Lemma 2.2.4
(`exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_mul` in the namespace
`EnhancedAreaLaws.BirmanSolomyakLatticeBound`), and Step (iii) with Lemma 4.3.3 as printed
(`exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le_printedRoute` in the
namespace `EnhancedAreaLaws.SobolevSchattenBoundOp`). -/
theorem exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le_printedRoute
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1) ∘L
          momentumBoxOperator one_pos l ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨Ca, σ, hCa0, -, hσ1, hCa⟩ :=
    exists_forall_eSchattenNorm_dilate_one_sub_leftGaussOperator_le hBS hq hq1
  obtain ⟨Cb, hCb⟩ := hBSL.exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_mul hq
    (by linarith : q < 2)
  have hSobOp := sobolevSchattenBound_iff_sobolevSchattenBoundOp.1 hSob
  obtain ⟨Cc, hCc⟩ :=
    hSobOp.exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le_printedRoute
      hq hq1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * (2 * Ca) + 4 * (|Cb| / Real.log 2) + 4 * |Cc|, by positivity, fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hlogl : Real.log 2 ≤ Real.log l := Real.log_le_log zero_lt_two hl
  have hlog0 : 0 < Real.log l := lt_of_lt_of_le hlog2 hlogl
  have hX : 0 ≤ l * Real.log l := by positivity
  have hp₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hp₁ : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  set P : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1) with hP
  set Q : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl with hQ
  -- the decomposition `T_l = (T_l - T_l') + (T_l' - T_l'') + T_l''`
  have hdec : P ∘L momentumBoxOperator one_pos l ∘L Q =
      P ∘L (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L Q +
        (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q +
          P ∘L leftSineOperator l ∘L Q) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  -- real estimates
  have e1 : l ^ σ * Real.log (1 + l) ^ (q / 2) ≤ 2 * (l * Real.log l) := by
    have h3 : l ^ σ ≤ l :=
      calc l ^ σ ≤ l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1 hσ1.le
        _ = l := Real.rpow_one l
    have h4 : 1 ≤ Real.log (1 + l) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (by linarith : (3 : ℝ) ≤ 1 + l)
    have h5 : Real.log (1 + l) ≤ 2 * Real.log l := by
      have h : 1 + l ≤ l ^ 2 := by nlinarith
      calc Real.log (1 + l) ≤ Real.log (l ^ 2) := Real.log_le_log (by linarith) h
        _ = 2 * Real.log l := by
          rw [Real.log_pow]
          norm_num
    have h6 : Real.log (1 + l) ^ (q / 2) ≤ Real.log (1 + l) :=
      calc Real.log (1 + l) ^ (q / 2) ≤ Real.log (1 + l) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h4 (by linarith)
        _ = Real.log (1 + l) := Real.rpow_one _
    calc l ^ σ * Real.log (1 + l) ^ (q / 2) ≤ l * (2 * Real.log l) :=
          mul_le_mul h3 (h6.trans h5) (Real.rpow_nonneg (by linarith) _) hl0.le
      _ = 2 * (l * Real.log l) := by ring
  have e2 : l ≤ l * Real.log l / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogl hl0.le
  -- Lemma 4.3.2
  have ha : (P ∘L (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L Q).eSchattenNorm
      (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (2 * Ca * (l * Real.log l)) := by
    refine (hCa l hl1).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Ca * (l ^ σ * Real.log (1 + l) ^ (q / 2)) ≤ Ca * (2 * (l * Real.log l)) :=
          mul_le_mul_of_nonneg_left e1 hCa0
      _ = 2 * Ca * (l * Real.log l) := by ring
  -- Step (ii)
  have hb : (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q).eSchattenNorm
      (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (|Cb| / Real.log 2 * (l * Real.log l)) := by
    refine (ENNReal.rpow_le_rpow
      (Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le _ _ _ _) hq.le).trans
      ((hCb l hl1).trans (ENNReal.ofReal_le_ofReal ?_))
    calc Cb * l ≤ |Cb| * l := mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le
      _ ≤ |Cb| * (l * Real.log l / Real.log 2) := mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      _ = |Cb| / Real.log 2 * (l * Real.log l) := by ring
  -- Step (iii)
  have hc : (P ∘L leftSineOperator l ∘L Q).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
      ENNReal.ofReal (|Cc| * (l * Real.log l)) := by
    refine (eSchattenNorm_rpow_indicatorCLM_comp_comp_indicatorCLM_compl_le one_pos hq
      (by linarith) _).trans ((hCc l hl).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
  have h1 := ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul
    (P ∘L (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L Q)
    (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q + P ∘L leftSineOperator l ∘L Q)
    hp₀ hp₁
  have h2 := ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul
    (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q) (P ∘L leftSineOperator l ∘L Q)
    hp₀ hp₁
  rw [ENNReal.toReal_ofReal hq.le] at h1 h2
  rw [hdec]
  refine h1.trans ?_
  refine (mul_le_mul' le_rfl (add_le_add ha (h2.trans
    (mul_le_mul' le_rfl (add_le_add hb hc))))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- **Theorem 4.3.1** for the set `Γ` of the thesis, given the estimates of Birman and Solomyak
(Lemma 2.2.3 and the estimate (2.63) behind Lemma 2.2.4) and the theorem of Sobolev, along the
printed route: Lemma 4.3.2 as printed, Step (ii) along (4.141) and Lemma 2.2.4, and Lemma 4.3.3 as
printed, see `exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le_printedRoute`.
For `0 < q < 1` there is a constant `C` with `‖1_{Γᶜ} T_l 1_Γ‖_q ^ q ≤ C l log l` for all
`l ≥ 2`. -/
theorem schattenBound_one_printedRoute (hBS : BirmanSolomyakSingularValueBound)
    (hBSL : BirmanSolomyakLatticeBound) (hSob : SobolevSchattenBound) : SchattenBound 1 := by
  intro q hq hq1
  obtain ⟨C, hC0, hC⟩ :=
    exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le_printedRoute hBS hBSL
      hSob hq hq1.le
  refine ⟨C.toNNReal, fun l hl ↦ ?_⟩
  rw [bandBoundaryOperator_eq_momentumCut, ← adjoint_momentumCut,
    ContinuousLinearMap.eSchattenNorm_adjoint]
  have h := hC l hl
  rw [ENNReal.ofReal_mul hC0] at h
  exact h

/-! ### Theorem 3.1.3 -/

/-- **Theorem 3.1.3** as printed, given the results from the literature, along the printed proofs:
Theorem 4.2.1 for `Γ` with Lemma 4.2.2 as printed (`polynomialAsymptotics_one_printedRoute`),
Theorem 4.3.1 for `Γ` with Lemma 4.3.2, Step (ii) and Lemma 4.3.3 as printed
(`schattenBound_one_printedRoute`), and the closing argument of Section 4.4 as printed
(`szegoAsymptoticsDimensionlessTrace_of_polynomialAsymptotics`). For
`Γ = ⋃ n, [2n, 2n + 1]`, `B = 1` and every test function `h` with `h 1 = 0`, the operator
`h(1_{[-l,l]²} P_Γ 1_{[-l,l]²})` of the functional calculus is trace class for every `l`, and its
trace satisfies `tr h(1_{[-l,l]²} P_Γ 1_{[-l,l]²}) = I(h) l log l + o(l log l)` as `l → ∞`. -/
theorem szegoAsymptoticsDimensionlessTrace_printedRoute (hLW : LandauWidomAsymptotics)
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) (hLSS : LowestLandauLevelAreaLawBound) :
    SzegoAsymptoticsDimensionlessTrace :=
  szegoAsymptoticsDimensionlessTrace_of_polynomialAsymptotics
    (polynomialAsymptotics_one_printedRoute hLW) (schattenBound_one_printedRoute hBS hBSL hSob)
    hLSS

end EnhancedAreaLaws
