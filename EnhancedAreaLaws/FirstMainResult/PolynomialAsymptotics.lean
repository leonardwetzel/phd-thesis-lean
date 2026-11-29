/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockChainSums
public import EnhancedAreaLaws.FirstMainResult.Compactness
public import EnhancedAreaLaws.FirstMainResult.KeyTheorems
public import EnhancedAreaLaws.FirstMainResult.SineKernelComparison
public import EnhancedAreaLaws.FirstMainResult.TraceDefect
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumPow

/-!
# Asymptotics for polynomial test functions (thesis, Lemma 4.2.8 and Theorem 4.2.1)

This file completes the proof of Theorem 4.2.1 of the thesis for the sets `βΓ`, `β > 0`: for the
polynomials `p = s_J` and `p = a_J`, `J ≥ 1`,
`tr p(1_{βΓ} T_l 1_{βΓ}) = (I(p) / β) l log l + o(l log l)` as `l → ∞`.
The only input from the literature is the one-dimensional Widom formula of Landau and Widom
(`EnhancedAreaLaws.LandauWidomAsymptotics`).

The proof combines, as in the thesis,
* Lemma 4.2.2 and Lemma 4.2.4 (`FirstMainResult/BlockReduction.lean`): the operator
  `A_l = 1_{βΓ} T_l 1_{βΓ}` can be replaced by its block-diagonal part `B_l`;
* Lemma 4.2.7 (`FirstMainResult/BlockChainSums.lean`): `tr s_J (B_l) = (l / β) tr X_l ^ J + O(l)`
  and `tr a_J (B_l) = (l / β) tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J) + O(l)`;
* Lemma 4.2.11 (`FirstMainResult/SineKernelComparison.lean`): `X_l ^ J` and
  `1_{[0,β]} S_l 1_{[0,β]} X_l ^ J` are close in trace norm to `s_J` and `a_J` of the truncated
  sine-kernel operator `1_{[0,β]} K_l 1_{[0,β]}`;
* the Widom formula for `1_{[0,β]} K_l 1_{[0,β]}`, which is unitarily equivalent to
  `1_{[0,1]} K_{βl} 1_{[0,1]}` (`FirstMainResult/SineKernelScaling.lean`).

## Main statements

* `EnhancedAreaLaws.LandauWidomAsymptotics.isLittleO_trace_gaussSineX_pow`,
  `EnhancedAreaLaws.LandauWidomAsymptotics.isLittleO_trace_gaussSineBlock_mul_pow`: Lemma 4.2.8,
  equations (4.71) and (4.72).
* `EnhancedAreaLaws.LandauWidomAsymptotics.polynomialAsymptotics`: Theorem 4.2.1 for `βΓ`.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal InnerProduct

namespace EnhancedAreaLaws

/-- The square root is negligible against the identity at infinity. -/
theorem isLittleO_sqrt_id_atTop : (fun x : ℝ ↦ √x) =o[atTop] fun x : ℝ ↦ x := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop (1 / c ^ 2), eventually_gt_atTop 0] with x hx hx0
  have hs : 0 < √x := Real.sqrt_pos.2 hx0
  have h1 : 1 / c ≤ √x := by
    rw [← Real.sqrt_sq (one_div_pos.2 hc).le, one_div_pow]
    exact Real.sqrt_le_sqrt hx
  rw [Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hx0.le]
  calc √x = √x * 1 := (mul_one _).symm
    _ ≤ √x * (c * √x) := by
      gcongr
      rw [div_le_iff₀ hc] at h1
      linarith
    _ = c * x := by
      rw [mul_comm c, ← mul_assoc, Real.mul_self_sqrt hx0.le, mul_comm]

/-! ### Traces of polynomials of the sine-kernel operator -/

variable {β l : ℝ}

/-- The operator `1_{[0,β]} K_l 1_{[0,β]}` has the same eigenvalue sums as the operator
`1_{[0,1]} K_{βl} 1_{[0,1]}`. -/
theorem eigenvalueSum_sineBlock {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (hβ : 0 < β)
    (l : ℝ) (h : ℝ → M) :
    (sineBlock l 0 β).eigenvalueSum h = (sincOperator (β * l)).eigenvalueSum h := by
  rw [sineBlock_eq_integralOperator, eigenvalueSum_integralOperator_indicator_sineKernel hβ l,
    sub_zero]

theorem trace_sineBlock_symm (hβ : 0 < β) (hl : 0 < l) {J : ℕ} (hJ : J ≠ 0) :
    ((sineBlock l 0 β * (1 - sineBlock l 0 β)) ^ J).trace =
      (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (symmPoly J).eval t : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.trace_mul_one_sub_pow (isSelfAdjoint_sineBlock hl 0 β)
    (eSchattenNorm_one_sineBlock_ne_top hl 0 β) hJ, eigenvalueSum_sineBlock hβ]
  simp only [eval_symmPoly]
  rfl

theorem trace_sineBlock_asymm (hβ : 0 < β) (hl : 0 < l) (J : ℕ) :
    (sineBlock l 0 β * (sineBlock l 0 β * (1 - sineBlock l 0 β)) ^ J).trace =
      (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (asymmPoly J).eval t : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.trace_mul_mul_one_sub_pow (isSelfAdjoint_sineBlock hl 0 β)
    (eSchattenNorm_one_sineBlock_ne_top hl 0 β) J, eigenvalueSum_sineBlock hβ]
  simp only [eval_asymmPoly]
  rfl

/-! ### Traces of polynomials of `A_l` and `B_l` -/

theorem eSchattenNorm_one_bandCut_ne_top (β l : ℝ) : (bandCut β l).eSchattenNorm 1 ≠ ∞ :=
  eSchattenNorm_one_bandOperator_ne_top one_pos _ l

theorem eSchattenNorm_one_blockOperator_ne_top (hβ : 0 < β) (l : ℝ) :
    (blockOperator β l).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_le_ne_top (tsum_eSchattenNorm_one_bandBlock_ne_top hβ l)
    (ContinuousLinearMap.eSchattenNorm_one_tsum_le _)

theorem trace_bandCut_symm (β l : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    ((bandCut β l * (1 - bandCut β l)) ^ J).trace =
      (((bandCut β l).eigenvalueSum fun t : ℝ ↦ (symmPoly J).eval t : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.trace_mul_one_sub_pow (isPositive_bandCut β l).isSelfAdjoint
    (eSchattenNorm_one_bandCut_ne_top β l) hJ]
  simp only [eval_symmPoly]
  rfl

theorem trace_bandCut_asymm (β l : ℝ) (J : ℕ) :
    (bandCut β l * (bandCut β l * (1 - bandCut β l)) ^ J).trace =
      (((bandCut β l).eigenvalueSum fun t : ℝ ↦ (asymmPoly J).eval t : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.trace_mul_mul_one_sub_pow (isPositive_bandCut β l).isSelfAdjoint
    (eSchattenNorm_one_bandCut_ne_top β l) J]
  simp only [eval_asymmPoly]
  rfl

private theorem norm_le_of_eNorm_le_ofReal {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖z‖ₑ ≤ ENNReal.ofReal c) : ‖z‖ ≤ c := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h

/-- **Lemma 4.2.2** for the traces: `|tr s_J (A_l) - tr s_J (B_l)| ≤ C l`. -/
theorem exists_forall_norm_trace_symm_bandCut_sub_le (hβ : 0 < β) (hΔ : TraceDefectBound)
    {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ‖((bandCut β l * (1 - bandCut β l)) ^ J).trace -
        ((blockOperator β l * (1 - blockOperator β l)) ^ J).trace‖ ≤ C * l := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_symm_sub_le hβ hΔ J
  refine ⟨C, hC0, fun l hl ↦ norm_le_of_eNorm_le_ofReal (by positivity) ?_⟩
  exact (ContinuousLinearMap.eNorm_trace_sub_trace_le
    (ContinuousLinearMap.eSchattenNorm_one_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_bandCut_ne_top β l) hJ)
    (ContinuousLinearMap.eSchattenNorm_one_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_blockOperator_ne_top hβ l) hJ)).trans (hC l hl)

/-- **Lemma 4.2.4** for the traces: `|tr a_J (A_l) - tr a_J (B_l)| ≤ C l √(log l)`. -/
theorem exists_forall_norm_trace_asymm_bandCut_sub_le (hβ : 0 < β) (hΔ : TraceDefectBound)
    {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ‖(bandCut β l * (bandCut β l * (1 - bandCut β l)) ^ J).trace -
        (blockOperator β l * (blockOperator β l * (1 - blockOperator β l)) ^ J).trace‖ ≤
          C * (l * √(Real.log l)) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_one_asymm_sub_le hβ hΔ hJ
  refine ⟨C, hC0, fun l hl ↦ norm_le_of_eNorm_le_ofReal (by positivity) ?_⟩
  exact (ContinuousLinearMap.eNorm_trace_sub_trace_le
    (ContinuousLinearMap.eSchattenNorm_one_mul_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_bandCut_ne_top β l) J)
    (ContinuousLinearMap.eSchattenNorm_one_mul_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_blockOperator_ne_top hβ l) J)).trans (hC l hl)

/-! ### Lemma 4.2.8 -/

/-- **Lemma 4.2.11** for the traces: `|tr X_l ^ J - tr s_J (1_{[0,β]} K_l 1_{[0,β]})| ≤ C`. -/
theorem exists_forall_norm_trace_gaussSineX_pow_sub_le (hβ : 0 < β) {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ‖((gaussSineX l 0 β) ^ J).trace -
        (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (symmPoly J).eval t : ℝ) : ℂ)‖ ≤
          C := by
  obtain ⟨C, hC⟩ := exists_forall_eSchattenNorm_one_gaussSineX_pow_sub_le hβ J
  refine ⟨|C|, abs_nonneg C, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  rw [← trace_sineBlock_symm hβ hl0 hJ]
  refine norm_le_of_eNorm_le_ofReal (abs_nonneg C) ?_
  exact (ContinuousLinearMap.eNorm_trace_sub_trace_le
    (eSchattenNorm_one_gaussSineX_pow_ne_top hl0 0 β hJ)
    (ContinuousLinearMap.eSchattenNorm_one_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_sineBlock_ne_top hl0 0 β) hJ)).trans
        ((hC l hl0).trans (ENNReal.ofReal_le_ofReal (le_abs_self C)))

/-- **Lemma 4.2.11** for the traces:
`|tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J) - tr a_J (1_{[0,β]} K_l 1_{[0,β]})| ≤ C √(log l)`. -/
theorem exists_forall_norm_trace_gaussSineBlock_mul_pow_sub_le (hβ : 0 < β) {J : ℕ}
    (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ‖(gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace -
        (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (asymmPoly J).eval t : ℝ) : ℂ)‖ ≤
          C * √(Real.log l) := by
  obtain ⟨C, hC⟩ := exists_forall_eSchattenNorm_one_gaussSineBlock_mul_pow_sub_le hβ hJ
  refine ⟨|C|, abs_nonneg C, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  rw [← trace_sineBlock_asymm hβ hl0 J]
  refine norm_le_of_eNorm_le_ofReal (by positivity) ?_
  exact (ContinuousLinearMap.eNorm_trace_sub_trace_le
    (eSchattenNorm_one_gaussSineBlock_mul_pow_ne_top hl0 0 β hJ)
    (ContinuousLinearMap.eSchattenNorm_one_mul_mul_one_sub_pow_ne_top
      (eSchattenNorm_one_sineBlock_ne_top hl0 0 β) J)).trans
        ((hC l hl).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))))

theorem eval_symmPoly_zero {J : ℕ} (hJ : J ≠ 0) : (symmPoly J).eval 0 = 0 := by
  simp [hJ]

theorem eval_symmPoly_one {J : ℕ} (hJ : J ≠ 0) : (symmPoly J).eval 1 = 0 := by
  simp [hJ]

theorem eval_asymmPoly_zero (J : ℕ) : (asymmPoly J).eval 0 = 0 := by
  simp

theorem eval_asymmPoly_one {J : ℕ} (hJ : J ≠ 0) : (asymmPoly J).eval 1 = 0 := by
  simp [hJ]

/-- **Lemma 4.2.8, equation (4.71)**, for the interval `[0, β]` (see (4.185)): given the Widom
formula, `tr X_l ^ J = I(s_J) log l + o(log l)` as `l → ∞`. -/
theorem LandauWidomAsymptotics.isLittleO_trace_gaussSineX_pow (h : LandauWidomAsymptotics)
    (hβ : 0 < β) {J : ℕ} (hJ : J ≠ 0) :
    (fun l : ℝ ↦ ((gaussSineX l 0 β) ^ J).trace -
      (((asymptoticCoeff fun t ↦ (((symmPoly J).eval t : ℝ) : ℂ)).re * Real.log l : ℝ) : ℂ))
        =o[atTop] fun l : ℝ ↦ Real.log l := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_trace_gaussSineX_pow_sub_le hβ hJ
  have h1 : (fun l : ℝ ↦ ((gaussSineX l 0 β) ^ J).trace -
      (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (symmPoly J).eval t : ℝ) : ℂ))
        =o[atTop] fun l : ℝ ↦ Real.log l := by
    have hO : (fun l : ℝ ↦ ((gaussSineX l 0 β) ^ J).trace -
        (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (symmPoly J).eval t : ℝ) : ℂ))
          =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop 2] with l hl
      rw [norm_one, mul_one]
      exact hC l hl
    exact hO.trans_isLittleO (Real.isLittleO_const_log_atTop (c := 1))
  have h2 := Complex.isLittleO_ofReal_left.2
    (h.isLittleO_eigenvalueSum_eval hβ (eval_symmPoly_zero hJ) (eval_symmPoly_one hJ))
  refine (h1.add h2).congr_left fun l ↦ ?_
  push_cast
  ring

/-- **Lemma 4.2.8, equation (4.72)**, for the interval `[0, β]` (see (4.186)): given the Widom
formula, `tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J) = I(a_J) log l + o(log l)` as `l → ∞`. -/
theorem LandauWidomAsymptotics.isLittleO_trace_gaussSineBlock_mul_pow
    (h : LandauWidomAsymptotics) (hβ : 0 < β) {J : ℕ} (hJ : J ≠ 0) :
    (fun l : ℝ ↦ (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace -
      (((asymptoticCoeff fun t ↦ (((asymmPoly J).eval t : ℝ) : ℂ)).re * Real.log l : ℝ) : ℂ))
        =o[atTop] fun l : ℝ ↦ Real.log l := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_trace_gaussSineBlock_mul_pow_sub_le hβ hJ
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h1 : (fun l : ℝ ↦ (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace -
      (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (asymmPoly J).eval t : ℝ) : ℂ))
        =o[atTop] fun l : ℝ ↦ Real.log l := by
    have hO : (fun l : ℝ ↦ (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace -
        (((sincOperator (β * l)).eigenvalueSum fun t : ℝ ↦ (asymmPoly J).eval t : ℝ) : ℂ))
          =O[atTop] fun l : ℝ ↦ √(Real.log l) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop 2] with l hl
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hC l hl
    exact hO.trans_isLittleO (isLittleO_sqrt_id_atTop.comp_tendsto hlog)
  have h2 := Complex.isLittleO_ofReal_left.2
    (h.isLittleO_eigenvalueSum_eval hβ (eval_asymmPoly_zero J) (eval_asymmPoly_one hJ))
  refine (h1.add h2).congr_left fun l ↦ ?_
  push_cast
  ring

/-! ### Theorem 4.2.1 -/

/-- The eigenvalue sum of `s_J` for `A_l = 1_{βΓ} T_l 1_{βΓ}` is `l / β` times the eigenvalue sum
of `s_J` for the sine-kernel operator `1_{[0,1]} K_{βl} 1_{[0,1]}`, up to an error of order `l`.
This combines Lemma 4.2.2, Lemma 4.2.7 and Lemma 4.2.11. -/
theorem exists_forall_abs_eigenvalueSum_symm_sub_le (hβ : 0 < β) (hΔ : TraceDefectBound)
    {J : ℕ} (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      |(bandCut β l).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t) -
        l / β * (sincOperator (β * l)).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t)| ≤
          C * l := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_norm_trace_symm_bandCut_sub_le hβ hΔ hJ
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_trace_symm_blockOperator_sub_le hβ hΔ hJ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_norm_trace_gaussSineX_pow_sub_le hβ hJ
  refine ⟨C₁ + C₂ + C₃ / β, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have h1 := hC₁ l (by linarith)
  rw [trace_bandCut_symm β l hJ] at h1
  have h2 := hC₂ l hl
  have h3 := hC₃ l hl
  set a := (bandCut β l).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t)
  set σ := (sincOperator (β * l)).eigenvalueSum (fun t : ℝ ↦ (symmPoly J).eval t)
  set tB := ((blockOperator β l * (1 - blockOperator β l)) ^ J).trace
  set x := ((gaussSineX l 0 β) ^ J).trace
  have e : ((a - l / β * σ : ℝ) : ℂ) =
      ((a : ℂ) - tB) + (tB - ((l / β : ℝ) : ℂ) * x) + ((l / β : ℝ) : ℂ) * (x - (σ : ℂ)) := by
    push_cast
    ring
  have h4 : ‖((l / β : ℝ) : ℂ) * (x - (σ : ℂ))‖ ≤ l / β * C₃ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc |a - l / β * σ| = ‖((a - l / β * σ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(a : ℂ) - tB‖ + ‖tB - ((l / β : ℝ) : ℂ) * x‖ +
        ‖((l / β : ℝ) : ℂ) * (x - (σ : ℂ))‖ := by
      rw [e]
      exact norm_add₃_le
    _ ≤ C₁ * l + C₂ * l + l / β * C₃ := add_le_add (add_le_add h1 h2) h4
    _ = (C₁ + C₂ + C₃ / β) * l := by ring

/-- The eigenvalue sum of `a_J` for `A_l = 1_{βΓ} T_l 1_{βΓ}` is `l / β` times the eigenvalue sum
of `a_J` for the sine-kernel operator `1_{[0,1]} K_{βl} 1_{[0,1]}`, up to an error of order
`l √(log l)`. This combines Lemma 4.2.4, Lemma 4.2.7 and Lemma 4.2.11. -/
theorem exists_forall_abs_eigenvalueSum_asymm_sub_le (hβ : 0 < β) (hΔ : TraceDefectBound)
    {J : ℕ} (hJ : J ≠ 0) :
    ∃ C₁ C₂ : ℝ, ∀ l : ℝ, 2 ≤ l →
      |(bandCut β l).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t) -
        l / β * (sincOperator (β * l)).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t)| ≤
          C₁ * (l * √(Real.log l)) + C₂ * l := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_norm_trace_asymm_bandCut_sub_le hβ hΔ hJ
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_trace_asymm_blockOperator_sub_le hβ hΔ hJ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_norm_trace_gaussSineBlock_mul_pow_sub_le hβ hJ
  refine ⟨C₁ + C₃ / β, C₂, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have h1 := hC₁ l hl
  rw [trace_bandCut_asymm β l J] at h1
  have h2 := hC₂ l hl
  have h3 := hC₃ l hl
  set a := (bandCut β l).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t)
  set σ := (sincOperator (β * l)).eigenvalueSum (fun t : ℝ ↦ (asymmPoly J).eval t)
  set tB := (blockOperator β l * (blockOperator β l * (1 - blockOperator β l)) ^ J).trace
  set x := (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace
  have e : ((a - l / β * σ : ℝ) : ℂ) =
      ((a : ℂ) - tB) + (tB - ((l / β : ℝ) : ℂ) * x) + ((l / β : ℝ) : ℂ) * (x - (σ : ℂ)) := by
    push_cast
    ring
  have h4 : ‖((l / β : ℝ) : ℂ) * (x - (σ : ℂ))‖ ≤ l / β * (C₃ * √(Real.log l)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc |a - l / β * σ| = ‖((a - l / β * σ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(a : ℂ) - tB‖ + ‖tB - ((l / β : ℝ) : ℂ) * x‖ +
        ‖((l / β : ℝ) : ℂ) * (x - (σ : ℂ))‖ := by
      rw [e]
      exact norm_add₃_le
    _ ≤ C₁ * (l * √(Real.log l)) + C₂ * l + l / β * (C₃ * √(Real.log l)) :=
      add_le_add (add_le_add h1 h2) h4
    _ = (C₁ + C₃ / β) * (l * √(Real.log l)) + C₂ * l := by ring

/-- The asymptotic bookkeeping at the end of the proof of Theorem 4.2.1: if `a l` is
`l / β * σ l` up to `O(l √(log l))` and `σ l = I log l + o(log l)`, then
`a l = (I / β) l log l + o(l log l)`. -/
theorem isLittleO_sub_mul_log_of_abs_sub_le {a σ : ℝ → ℝ} {I β C₁ C₂ : ℝ}
    (h1 : ∀ᶠ l in atTop, |a l - l / β * σ l| ≤ C₁ * (l * √(Real.log l)) + C₂ * l)
    (h2 : (fun l ↦ σ l - I * Real.log l) =o[atTop] fun l ↦ Real.log l) :
    (fun l ↦ a l - I * (l * Real.log l / β)) =o[atTop] fun l ↦ l * Real.log l := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hid : (fun l : ℝ ↦ l) =O[atTop] fun l : ℝ ↦ l := isBigO_refl _ _
  have s1 : (fun l : ℝ ↦ l * √(Real.log l)) =o[atTop] fun l ↦ l * Real.log l :=
    hid.mul_isLittleO (isLittleO_sqrt_id_atTop.comp_tendsto hlog)
  have s2 : (fun l : ℝ ↦ l) =o[atTop] fun l ↦ l * Real.log l := by
    have h := hid.mul_isLittleO (Real.isLittleO_const_log_atTop (c := 1))
    simpa using h
  have s3 : (fun l : ℝ ↦ C₁ * (l * √(Real.log l)) + C₂ * l) =o[atTop]
      fun l ↦ l * Real.log l := (s1.const_mul_left C₁).add (s2.const_mul_left C₂)
  have t1 : (fun l ↦ a l - l / β * σ l) =o[atTop] fun l ↦ l * Real.log l := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) s3
    filter_upwards [h1] with l hl
    rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs]
    exact hl.trans (le_abs_self _)
  have t2 : (fun l ↦ l / β * (σ l - I * Real.log l)) =o[atTop] fun l ↦ l * Real.log l := by
    have hdiv : (fun l : ℝ ↦ l / β) =O[atTop] fun l : ℝ ↦ l := by
      simpa [div_eq_mul_inv, mul_comm] using isBigO_const_mul_self β⁻¹ (fun l : ℝ ↦ l) atTop
    exact hdiv.mul_isLittleO h2
  refine (t1.add t2).congr_left fun l ↦ ?_
  ring

/-- **Theorem 4.2.1** for the set `βΓ`, given the Widom formula of Landau and Widom and the bound
`‖T_l - T_l²‖₁ ≤ C l` of Lemma 1 of the erratum: for `p = s_J` and `p = a_J`, `J ≥ 1`,
`tr p(1_{βΓ} T_l 1_{βΓ}) = (I(p) / β) l log l + o(l log l)` as `l → ∞`. -/
theorem polynomialAsymptotics_of_landauWidom (hLW : LandauWidomAsymptotics)
    (hΔ : TraceDefectBound) (hβ : 0 < β) : PolynomialAsymptotics β := by
  intro J hJ
  constructor
  · obtain ⟨C, hC⟩ := exists_forall_abs_eigenvalueSum_symm_sub_le hβ hΔ hJ
    refine isLittleO_sub_mul_log_of_abs_sub_le (C₁ := 0) (C₂ := C) ?_
      (hLW.isLittleO_eigenvalueSum_eval hβ (eval_symmPoly_zero hJ) (eval_symmPoly_one hJ))
    filter_upwards [eventually_ge_atTop 2] with l hl
    rw [zero_mul, zero_add]
    exact hC l hl
  · obtain ⟨C₁, C₂, hC⟩ := exists_forall_abs_eigenvalueSum_asymm_sub_le hβ hΔ hJ
    refine isLittleO_sub_mul_log_of_abs_sub_le (C₁ := C₁) (C₂ := C₂) ?_
      (hLW.isLittleO_eigenvalueSum_eval hβ (eval_asymmPoly_zero J) (eval_asymmPoly_one hJ))
    filter_upwards [eventually_ge_atTop 2] with l hl
    exact hC l hl

/-- **Theorem 4.2.1** for the set `βΓ`, given the Widom formula of Landau and Widom: for
`p = s_J` and `p = a_J`, `J ≥ 1`,
`tr p(1_{βΓ} T_l 1_{βΓ}) = (I(p) / β) l log l + o(l log l)` as `l → ∞`. The bound
`‖T_l - T_l²‖₁ ≤ C l` of the erratum is proved in `EnhancedAreaLaws.traceDefectBound`. -/
theorem LandauWidomAsymptotics.polynomialAsymptotics (hLW : LandauWidomAsymptotics) (hβ : 0 < β) :
    PolynomialAsymptotics β :=
  polynomialAsymptotics_of_landauWidom hLW traceDefectBound hβ

end EnhancedAreaLaws
