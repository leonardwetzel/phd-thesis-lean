/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Horn
public import EnhancedAreaLaws.ForMathlib.Analysis.MeanInequalities.LogMajorization

/-!
# Hölder's inequality for Schatten quasi-norms

For operators `S` and `T` between complex Hilbert spaces and exponents `p, p₁, p₂ ∈ (0, ∞]` with
`1 / p = 1 / p₁ + 1 / p₂`, `‖S ∘ T‖_p ≤ ‖S‖_{p₁} * ‖T‖_{p₂}`. The proof combines Horn's inequality
`∏_{k<n} a_k(S ∘ T) ≤ ∏_{k<n} a_k(S) a_k(T)` (`ContinuousLinearMap.prod_approxNumber_comp_le`) with
Weyl's majorant theorem (`ENNReal.tsum_rpow_le_tsum_rpow_of_prod_le_prod`), which gives
`∑ a_k(S ∘ T) ^ p ≤ ∑ (a_k(S) a_k(T)) ^ p`, and with Hölder's inequality for sums.

## Main statements

* `ContinuousLinearMap.tsum_approxNumber_comp_rpow_le_tsum_mul`:
  `∑ a_k(S ∘ T) ^ p ≤ ∑ (a_k(S) a_k(T)) ^ p` for a compact operator `T`.
* `ContinuousLinearMap.eSchattenNorm_comp_le_mul`: Hölder's inequality.
-/

public section

open scoped NNReal ENNReal

namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Horn's inequality and Weyl's majorant theorem: for a compact operator `T` and `p > 0`,
`∑ a_k(S ∘ T) ^ p ≤ ∑ (a_k(S) a_k(T)) ^ p`. -/
theorem tsum_approxNumber_comp_rpow_le_tsum_mul (S : F →L[ℂ] G) (T : E →L[ℂ] F)
    (hT : IsCompactOperator T) {p : ℝ} (hp : 0 < p) :
    ∑' k, ((S ∘L T).approxNumber k : ℝ≥0∞) ^ p ≤
      ∑' k, ((S.approxNumber k * T.approxNumber k : ℝ≥0) : ℝ≥0∞) ^ p :=
  ENNReal.tsum_rpow_le_tsum_rpow_of_prod_le_prod (S ∘L T).antitone_approxNumber
    (prod_approxNumber_comp_le S T hT) hp

/-- **Hölder's inequality** for Schatten quasi-norms: if `1 / p = 1 / p₁ + 1 / p₂` with `p ≠ 0`,
then `‖S ∘ T‖_p ≤ ‖S‖_{p₁} * ‖T‖_{p₂}`, for operators between complex Hilbert spaces. -/
theorem eSchattenNorm_comp_le_mul (S : F →L[ℂ] G) (T : E →L[ℂ] F) {p p₁ p₂ : ℝ≥0∞}
    (hp₀ : p ≠ 0) (h : p⁻¹ = p₁⁻¹ + p₂⁻¹) :
    (S ∘L T).eSchattenNorm p ≤ S.eSchattenNorm p₁ * T.eSchattenNorm p₂ := by
  have hp₁₀ : p₁ ≠ 0 := by
    rintro rfl
    rw [ENNReal.inv_zero, top_add] at h
    exact hp₀ (ENNReal.inv_eq_top.1 h)
  have hp₂₀ : p₂ ≠ 0 := by
    rintro rfl
    rw [ENNReal.inv_zero, add_top] at h
    exact hp₀ (ENNReal.inv_eq_top.1 h)
  by_cases h₁ : p₁ = ∞
  · subst h₁
    rw [ENNReal.inv_top, zero_add, inv_inj] at h
    subst h
    rw [eSchattenNorm_exponent_top]
    exact eSchattenNorm_comp_le_left S T _
  by_cases h₂ : p₂ = ∞
  · subst h₂
    rw [ENNReal.inv_top, add_zero, inv_inj] at h
    subst h
    rw [eSchattenNorm_exponent_top]
    exact eSchattenNorm_comp_le_right S T _
  have hp : p ≠ ∞ := by
    intro hp
    rw [hp, ENNReal.inv_top, eq_comm, add_eq_zero] at h
    exact h₁ (ENNReal.inv_eq_zero.1 h.1)
  by_cases hT : T.eSchattenNorm p₂ = ∞
  · by_cases hS : S.eSchattenNorm p₁ = 0
    · have hS0 : S = 0 := by
        have h0 := (eNorm_le_eSchattenNorm S hp₁₀).trans_eq hS
        simpa using h0
      subst hS0
      simp [eSchattenNorm_zero_map]
    · rw [hT, ENNReal.mul_top hS]
      exact le_top
  have hTc : IsCompactOperator T := isCompactOperator_of_eSchattenNorm_ne_top hp₂₀ h₂ hT
  set r := p.toReal with hr_def
  set r₁ := p₁.toReal with hr₁_def
  set r₂ := p₂.toReal with hr₂_def
  have hr : 0 < r := ENNReal.toReal_pos hp₀ hp
  have hr₁ : 0 < r₁ := ENNReal.toReal_pos hp₁₀ h₁
  have hr₂ : 0 < r₂ := ENNReal.toReal_pos hp₂₀ h₂
  have hrel : r⁻¹ = r₁⁻¹ + r₂⁻¹ := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp₁₀)
      (ENNReal.inv_ne_top.2 hp₂₀), ENNReal.toReal_inv, ENNReal.toReal_inv] at this
  have hpq : (r₁ / r).HolderConjugate (r₂ / r) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hr]
      have h1 : r₁⁻¹ < r⁻¹ := by
        rw [hrel]
        linarith [inv_pos.mpr hr₂]
      exact (inv_lt_inv₀ hr₁ hr).mp h1
    · rw [inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hrel,
        mul_inv_cancel₀ hr.ne']
  have e₁ : ∀ x : ℝ≥0∞, (x ^ r) ^ (r₁ / r) = x ^ r₁ := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne']
  have e₂ : ∀ x : ℝ≥0∞, (x ^ r) ^ (r₂ / r) = x ^ r₂ := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne']
  have hH := ENNReal.inner_le_Lp_mul_Lq_tsum (fun n ↦ (S.approxNumber n : ℝ≥0∞) ^ r)
    (fun n ↦ (T.approxNumber n : ℝ≥0∞) ^ r) hpq
  simp only [e₁, e₂, one_div, inv_div] at hH
  have key : (S ∘L T).eSchattenNorm p ^ r ≤ (S.eSchattenNorm p₁ * T.eSchattenNorm p₂) ^ r := by
    rw [eSchattenNorm_rpow hp₀ hp, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      eSchattenNorm_eq hp₁₀ h₁, eSchattenNorm_eq hp₂₀ h₂, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, one_div_mul_eq_div, one_div_mul_eq_div]
    refine (tsum_approxNumber_comp_rpow_le_tsum_mul S T hTc hr).trans (le_of_eq_of_le ?_ hH)
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  exact (ENNReal.rpow_le_rpow_iff hr).1 key

end ContinuousLinearMap
