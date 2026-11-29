/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Polynomials
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum

/-!
# From the polynomials `s_J`, `a_J` to all polynomials (thesis, Section 4.4, Step (i))

If the asymptotics `tr p(A_l) = I(p) N(l) + o(N(l))` holds for the polynomials `p = s_J` and
`p = a_J`, `J ≥ 1`, then it holds for every polynomial `p` with `p(0) = p(1) = 0`, by linearity,
because the polynomials `s_J` and `a_J` span the space of these polynomials.

## Main statements

* `EnhancedAreaLaws.asymptoticCoeff_symmPoly_one_mul`: `I(s₁ q) = π⁻² ∫₀¹ q` for a polynomial `q`.
* `ContinuousLinearMap.summable_finrank_eigenspace_smul_of_abs_le`: a function dominated by
  `t (1 - t)` on `[0, 1]` has a convergent eigenvalue sum, if `t (1 - t)` has one.
* `EnhancedAreaLaws.isLittleO_eigenvalueSum_polynomial`: Step (i) of Section 4.4.
-/

public section

open Polynomial Filter Asymptotics MeasureTheory Set Module End
open scoped Real ENNReal

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →L[𝕜] E}

/-- If all eigenvalues of `A` lie in `[0, 1]` and the eigenvalue sum of `t (1 - t)` is finite,
then every real function which is dominated by a multiple of `t (1 - t)` on `[0, 1]` has a
convergent eigenvalue sum. -/
theorem summable_finrank_eigenspace_smul_of_abs_le
    (hA : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → μ ∈ Icc (0 : ℝ) 1)
    (hs : A.eigenvalueSum (fun t ↦ ENNReal.ofReal (t * (1 - t))) ≠ ∞) {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C * (t * (1 - t))) :
    Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ := by
  have h1 := ENNReal.summable_toReal hs
  refine Summable.of_norm_bounded (h1.mul_left C) fun μ ↦ ?_
  by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
  · have hmem := hA μ hμ
    have h0 : 0 ≤ μ * (1 - μ) := mul_nonneg hmem.1 (sub_nonneg.mpr hmem.2)
    rw [ENNReal.toReal_nsmul, ENNReal.toReal_ofReal h0, nsmul_eq_mul, nsmul_eq_mul, norm_mul,
      Real.norm_natCast, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg μ hmem) (Nat.cast_nonneg _)
  · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]

theorem eigenvalueSum_add_of_summable {g₁ g₂ : ℝ → ℝ}
    (h₁ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₁ μ)
    (h₂ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₂ μ) :
    A.eigenvalueSum (fun t ↦ g₁ t + g₂ t) = A.eigenvalueSum g₁ + A.eigenvalueSum g₂ := by
  simp only [eigenvalueSum, smul_add]
  exact h₁.tsum_add h₂

theorem eigenvalueSum_const_mul_real (A : E →L[𝕜] E) (c : ℝ) (g : ℝ → ℝ) :
    A.eigenvalueSum (fun t ↦ c * g t) = c * A.eigenvalueSum g := by
  simp only [eigenvalueSum, nsmul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun μ ↦ mul_left_comm _ _ _

end ContinuousLinearMap

namespace EnhancedAreaLaws

/-- The value of the functional `I` on a polynomial of the form `s₁ q`: `I(s₁ q) = π⁻² ∫₀¹ q`. -/
theorem asymptoticCoeff_symmPoly_one_mul (q : ℝ[X]) :
    asymptoticCoeff (fun t ↦ (((symmPoly 1 * q).eval t : ℝ) : ℂ)) =
      ((π ^ 2 : ℝ) : ℂ)⁻¹ * ((∫ t in (0 : ℝ)..1, q.eval t : ℝ) : ℂ) := by
  rw [asymptoticCoeff, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton 1)
  filter_upwards [h0, h1] with t ht0 ht1 _
  have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
  have h3 : (1 - t : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast ht1.symm
  simp only [eval_mul, eval_symmPoly, pow_one, sub_self, mul_zero, zero_mul, Complex.ofReal_zero,
    sub_zero]
  push_cast
  field_simp

theorem re_asymptoticCoeff_symmPoly_one_mul (q : ℝ[X]) :
    (asymptoticCoeff fun t ↦ (((symmPoly 1 * q).eval t : ℝ) : ℂ)).re =
      (π ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, q.eval t := by
  rw [asymptoticCoeff_symmPoly_one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- A polynomial of the form `s₁ q` is dominated by a multiple of `t (1 - t)` on `[0, 1]`. -/
theorem exists_forall_abs_eval_symmPoly_one_mul_le (q : ℝ[X]) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |(symmPoly 1 * q).eval t| ≤ C * (t * (1 - t)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (q.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨C, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  rw [eval_mul, eval_symmPoly, pow_one, abs_mul, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC t ht) h0

/-- **Section 4.4, Step (i)**: if the asymptotics `tr p(A_l) = I(p) N(l) + o(N(l))` holds for the
polynomials `s_J` and `a_J`, `J ≥ 1`, then it holds for every polynomial `p` which vanishes at `0`
and at `1`. -/
theorem isLittleO_eigenvalueSum_polynomial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}
    (hA : ∀ (l μ : ℝ), HasEigenvalue (A l : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1)
    (hs : ∀ l, (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal (t * (1 - t))) ≠ ∞)
    (hsymm : ∀ J : ℕ, J ≠ 0 → (fun l ↦ (A l).eigenvalueSum (fun t ↦ (symmPoly J).eval t) -
      (asymptoticCoeff fun t ↦ (((symmPoly J).eval t : ℝ) : ℂ)).re * N l) =o[atTop] N)
    (hasymm : ∀ J : ℕ, J ≠ 0 → (fun l ↦ (A l).eigenvalueSum (fun t ↦ (asymmPoly J).eval t) -
      (asymptoticCoeff fun t ↦ (((asymmPoly J).eval t : ℝ) : ℂ)).re * N l) =o[atTop] N)
    {p : ℝ[X]} (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) :
    (fun l ↦ (A l).eigenvalueSum (fun t ↦ p.eval t) -
      (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * N l) =o[atTop] N := by
  obtain ⟨q, rfl⟩ := exists_eq_symmPoly_one_mul hp₀ hp₁
  have hsum : ∀ (q : ℝ[X]) (l : ℝ), Summable fun μ : ℝ ↦
      finrank ℂ (eigenspace (A l : End ℂ E) (μ : ℂ)) • (symmPoly 1 * q).eval μ := fun q l ↦ by
    obtain ⟨C, hC⟩ := exists_forall_abs_eval_symmPoly_one_mul_le q
    exact ContinuousLinearMap.summable_finrank_eigenspace_smul_of_abs_le (hA l) (hs l) hC
  have key : ∀ q : ℝ[X], (fun l ↦ (A l).eigenvalueSum (fun t ↦ (symmPoly 1 * q).eval t) -
      (π ^ 2)⁻¹ * (∫ t in (0 : ℝ)..1, q.eval t) * N l) =o[atTop] N := by
    intro q
    have hq : q ∈ Submodule.span ℝ (Set.range symmAsymmSequence) := by
      rw [span_range_symmAsymmSequence]
      exact Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨n, rfl⟩ := hq
      rw [← re_asymptoticCoeff_symmPoly_one_mul, symmPoly_one_mul_symmAsymmSequence]
      split_ifs
      · exact hsymm _ (Nat.succ_ne_zero _)
      · exact hasymm _ (Nat.succ_ne_zero _)
    | zero => simp [ContinuousLinearMap.eigenvalueSum]
    | add q₁ q₂ _ _ h₁ h₂ =>
      refine (h₁.add h₂).congr_left fun l ↦ ?_
      have h3 : (fun t ↦ (symmPoly 1 * (q₁ + q₂)).eval t) =
          fun t ↦ (symmPoly 1 * q₁).eval t + (symmPoly 1 * q₂).eval t := by
        ext t
        simp [mul_add]
      rw [h3, ContinuousLinearMap.eigenvalueSum_add_of_summable (hsum q₁ l) (hsum q₂ l)]
      simp only [eval_add]
      rw [intervalIntegral.integral_add (q₁.continuous.intervalIntegrable _ _)
        (q₂.continuous.intervalIntegrable _ _)]
      ring
    | smul c q _ h =>
      refine (h.const_mul_left c).congr_left fun l ↦ ?_
      have h3 : (fun t ↦ (symmPoly 1 * (c • q)).eval t) =
          fun t ↦ c * (symmPoly 1 * q).eval t := by
        ext t
        simp
      rw [h3, ContinuousLinearMap.eigenvalueSum_const_mul_real]
      simp only [eval_smul, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      ring
  simpa only [re_asymptoticCoeff_symmPoly_one_mul] using key q

end EnhancedAreaLaws
