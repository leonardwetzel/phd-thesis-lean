/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Approximation
public import EnhancedAreaLaws.FirstMainResult.Compactness
public import EnhancedAreaLaws.FirstMainResult.KeyTheorems
public import EnhancedAreaLaws.FirstMainResult.PolynomialStep
public import EnhancedAreaLaws.FirstMainResult.ProjectionDefect
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumReal

/-!
# Closing the asymptotics (thesis, Section 4.4)

This file deduces the asymptotics `tr h(1_Λ P_{βΓ} 1_Λ) = (I(h) / β) l log l + o(l log l)` for all
test functions `h` with `h 1 = 0` from three inputs, which enter as hypotheses:

* Theorem 4.2.1, the asymptotics for the polynomials `s_J` and `a_J`
  (`EnhancedAreaLaws.PolynomialAsymptotics`);
* Theorem 4.3.1, the Schatten quasi-norm bound for `1_Γ T_l 1_{Γᶜ}`
  (`EnhancedAreaLaws.SchattenBound`);
* the area-law bound of Leschke, Sobolev and Spitzer, which the erratum uses to control
  `T_l - T_l²` (`EnhancedAreaLaws.LowestLandauLevelAreaLawBound`).

The proof combines the reduction to `L²(ℝ)` (Lemma 4.1.1), Step (i) of Section 4.4 (linearity in
the polynomial), the abstract approximation argument (Steps (ii)-(iv)), and the corrected
estimates (E20) and (E21) of the erratum.

## Main statements

* `EnhancedAreaLaws.exists_forall_eigenvalueSum_bandOperator_rpow_le`: equation (E21),
  `∑ (μ (1 - μ)) ^ r ≤ C₁ l log l + C₂ l` over the eigenvalues `μ` of `A_l = 1_Γ T_l 1_Γ`.
* `EnhancedAreaLaws.isLittleO_eigenvalueSum_boxOperator`: Theorem 3.1.3 for the set `βΓ`, given the
  three inputs.
-/

public section

open MeasureTheory Set Filter Asymptotics Module End Polynomial
open scoped ENNReal NNReal Real

namespace EnhancedAreaLaws

/-- **Equation (E21) of the erratum**, given Theorem 4.3.1 and the area-law bound of Leschke,
Sobolev and Spitzer: the sum of `(μ (1 - μ)) ^ r` over the eigenvalues `μ` of `A_l = 1_Γ T_l 1_Γ`
is at most `C₁ l log l + C₂ l`, for `0 < r < 1/2` and `l ≥ 2`. -/
theorem exists_forall_eigenvalueSum_bandOperator_rpow_le {β : ℝ} (hS : SchattenBound β)
    (hLSS : LowestLandauLevelAreaLawBound) {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) :
    ∃ C₁ C₂ : ℝ≥0, ∀ l : ℝ, 2 ≤ l →
      (bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l).eigenvalueSum
          (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≤
        C₁ * ENNReal.ofReal (l * Real.log l) + C₂ * ENNReal.ofReal l := by
  obtain ⟨C₁, hC₁⟩ := hS (2 * r) (by positivity) (by linarith)
  obtain ⟨C₂, hC₂⟩ := hLSS.exists_forall_eSchattenNorm_sub_le hr
  refine ⟨C₁, C₂, fun l hl ↦ ?_⟩
  rw [eigenvalueSum_bandOperator_rpow' one_pos _ l hr]
  refine (eSchattenNorm_bandOperator_sub_rpow_le one_pos _ l hr (by linarith)).trans ?_
  exact add_le_add (hC₁ l hl) (hC₂ l (by linarith))

/-- **Theorem 3.1.3 for the set `βΓ`**, given Theorem 4.2.1, Theorem 4.3.1 and the area-law bound
of Leschke, Sobolev and Spitzer: for every test function `h` with `h 1 = 0`,
`tr h(1_Λ P_{βΓ} 1_Λ) = (I(h) / β) l log l + o(l log l)` as `l → ∞`, where `Λ = [-l, l]²`, and the
eigenvalue sum converges for `l ≥ 2`. -/
theorem isLittleO_eigenvalueSum_boxOperator {β : ℝ} (hβ : 0 < β) (hpoly : PolynomialAsymptotics β)
    (hS : SchattenBound β) (hLSS : LowestLandauLevelAreaLawBound) {h : ℝ → ℂ}
    (hh : IsTestFunction h) (h1 : h 1 = 0) :
    (∀ l : ℝ, 2 ≤ l → EigenvalueSummable
      (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l) h) ∧
    (fun l : ℝ ↦ (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
        l).eigenvalueSum h - asymptoticCoeff h / β * (l * Real.log l)) =o[atTop]
      fun l : ℝ ↦ l * Real.log l := by
  have hΓ := measurableSet_dilate β measurableSet_bandSet
  -- the family of operators, frozen for `l ≤ 2`
  set A : ℝ → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    fun l ↦ bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet) (max l 2)
    with hA_def
  set N : ℝ → ℝ := fun l ↦ l * Real.log l / β with hN_def
  have hAl : ∀ l : ℝ, 2 ≤ l →
      A l = bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l :=
    fun l hl ↦ by rw [hA_def]; simp only [max_eq_left hl]
  have hA : ∀ (l μ : ℝ), HasEigenvalue
      (A l : End ℂ (Lp ℂ 2 (volume : Measure ℝ))) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1 :=
    fun l μ hμ ↦ eigenvalue_bandOperator_mem_Icc one_pos _ _ hμ
  have hN : ∀ᶠ l in atTop, 0 < N l := by
    filter_upwards [eventually_gt_atTop 1] with l hl
    exact div_pos (mul_pos (by linarith) (Real.log_pos hl)) hβ
  have hfin : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ l,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≠ ∞ := by
    intro r hr hr2 l
    obtain ⟨C₁, C₂, hC⟩ := exists_forall_eigenvalueSum_bandOperator_rpow_le hS hLSS hr hr2
    refine ne_top_of_le_ne_top ?_ (hC (max l 2) (le_max_right _ _))
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hbound : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∃ C : ℝ, ∀ᶠ l in atTop,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≤
        ENNReal.ofReal (C * N l) := by
    intro r hr hr2
    obtain ⟨C₁, C₂, hC⟩ := exists_forall_eigenvalueSum_bandOperator_rpow_le hS hLSS hr hr2
    refine ⟨(C₁ + C₂) * β, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with l hl
    have hlog : 1 ≤ Real.log l := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hl
    have hl0 : 0 ≤ l := by linarith
    have hle : l ≤ l * Real.log l := le_mul_of_one_le_right hl0 hlog
    rw [hAl l (by linarith)]
    refine (hC l (by linarith)).trans ?_
    have h3 : (C₁ + C₂ : ℝ) * β * N l = (C₁ + C₂) * (l * Real.log l) := by
      rw [hN_def]
      field_simp
    rw [h3, ← ENNReal.ofReal_coe_nnreal (p := C₁), ← ENNReal.ofReal_coe_nnreal (p := C₂),
      ← ENNReal.ofReal_mul C₁.coe_nonneg, ← ENNReal.ofReal_mul C₂.coe_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [C₂.coe_nonneg, C₁.coe_nonneg]
  have hs : ∀ l, (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal (t * (1 - t))) ≠ ∞ := by
    intro l
    refine ne_top_of_le_ne_top (hfin (1 / 4) (by norm_num) (by norm_num) l)
      (ContinuousLinearMap.eigenvalueSum_mono fun μ hμ ↦ ENNReal.ofReal_le_ofReal ?_)
    have hmem := hA l μ hμ
    have h0 : 0 ≤ μ * (1 - μ) := mul_nonneg hmem.1 (sub_nonneg.mpr hmem.2)
    have h1' : μ * (1 - μ) ≤ 1 := by nlinarith [hmem.1, hmem.2]
    calc μ * (1 - μ) = (μ * (1 - μ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (μ * (1 - μ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' h0 h1' (by norm_num) (by norm_num)
  have hconv : ∀ {f : ℝ → ℝ} {g : ℝ → ℝ}, (∀ l : ℝ, 2 ≤ l → f l = g l) →
      (f =o[atTop] fun l : ℝ ↦ l * Real.log l) → g =o[atTop] N := by
    intro f g hfg hf
    have h2 : N = fun l : ℝ ↦ β⁻¹ * (l * Real.log l) := by
      ext l
      rw [hN_def]
      ring
    rw [h2]
    refine (hf.const_mul_right (inv_ne_zero hβ.ne')).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with l hl using hfg l hl
  have hpoly' : ∀ p : Polynomial ℝ, p.eval 0 = 0 → p.eval 1 = 0 →
      (fun l ↦ (A l).eigenvalueSum (fun t ↦ p.eval t) -
        (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * N l) =o[atTop] N := by
    intro p hp₀ hp₁
    refine isLittleO_eigenvalueSum_polynomial hA hs (fun J hJ ↦ ?_) (fun J hJ ↦ ?_) hp₀ hp₁
    · exact hconv (fun l hl ↦ by rw [hAl l hl]) (hpoly J hJ).1
    · exact hconv (fun l hl ↦ by rw [hAl l hl]) (hpoly J hJ).2
  obtain ⟨hsumm, hO⟩ := isLittleO_eigenvalueSum_sub_of_polynomial hA hN hfin hbound hpoly' hh h1
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · have h2 := hsumm l
    rw [hAl l hl, EigenvalueSummable, ← adjoint_boxIntertwiner_comp] at h2
    rw [EigenvalueSummable, ← boxIntertwiner_comp_adjoint]
    exact (ContinuousLinearMap.summable_finrank_eigenspace_smul_comp_comm _ _ hh.map_zero).mp h2
  · have h2 : N = fun l : ℝ ↦ β⁻¹ * (l * Real.log l) := by
      ext l
      rw [hN_def]
      ring
    have h3 := hO
    rw [h2, isLittleO_const_mul_right_iff (inv_ne_zero hβ.ne')] at h3
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with l hl
    rw [hAl l hl, eigenvalueSum_boxOperator one_pos _ l hh.map_zero]
    push_cast
    ring

end EnhancedAreaLaws
