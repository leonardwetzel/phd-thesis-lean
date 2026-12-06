/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Defs
public import EnhancedAreaLaws.ForMathlib.Analysis.MeanInequalities

/-!
# Hölder's inequality for Schatten quasi-norms, up to a constant

For operators `S` and `T` and exponents `0 < p, p₁, p₂ < ∞` with `1 / p = 1 / p₁ + 1 / p₂`,
Hölder's inequality for Schatten quasi-norms states `‖S ∘ T‖_p ≤ ‖S‖_{p₁} * ‖T‖_{p₂}`. In this file
we prove the weaker inequality `‖S ∘ T‖_p ^ p ≤ 2 * ‖S‖_{p₁} ^ p * ‖T‖_{p₂} ^ p`, which follows
directly from Ky Fan's inequality for approximation numbers and holds for operators between
arbitrary normed spaces.

The following cases of Hölder's inequality with constant `1` are available elsewhere:

* `ContinuousLinearMap.eSchattenNorm_comp_le_left` and
  `ContinuousLinearMap.eSchattenNorm_comp_le_right`: the case where one exponent is `∞`;
* `ContinuousLinearMap.eSchattenNorm_one_comp_le`: the case `p = 1`, `p₁ = p₂ = 2`.

## Main statements

* `ContinuousLinearMap.tsum_approxNumber_comp_rpow_le`: Hölder's inequality up to the factor `2`.

Hölder's inequality with constant `1` for all exponents, for operators between complex Hilbert
spaces, is `ContinuousLinearMap.eSchattenNorm_comp_le_mul` in `HolderGeneral.lean`; its proof uses
Horn's inequality.
-/

public section

open scoped NNReal ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Hölder's inequality** for the sums of powers of approximation numbers, up to the factor `2`:
if `1 / p = 1 / p₁ + 1 / p₂`, then
`∑ a_n(S ∘ T) ^ p ≤ 2 * (∑ a_n(S) ^ p₁) ^ (p / p₁) * (∑ a_n(T) ^ p₂) ^ (p / p₂)`. -/
theorem tsum_approxNumber_comp_rpow_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) {p p₁ p₂ : ℝ}
    (hp : 0 < p) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (h : p⁻¹ = p₁⁻¹ + p₂⁻¹) :
    ∑' n, ((S ∘L T).approxNumber n : ℝ≥0∞) ^ p ≤
      2 * ((∑' n, (S.approxNumber n : ℝ≥0∞) ^ p₁) ^ (p / p₁) *
        (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p₂) ^ (p / p₂)) := by
  have h2 : ∀ n, (S ∘L T).approxNumber (2 * n) ≤ S.approxNumber n * T.approxNumber n :=
    fun n ↦ by
      rw [two_mul]
      exact approxNumber_comp_le S T n n
  have hpq : (p₁ / p).HolderConjugate (p₂ / p) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hp]
      have h1 : p₁⁻¹ < p⁻¹ := by
        rw [h]
        linarith [inv_pos.mpr hp₂]
      exact (inv_lt_inv₀ hp₁ hp).mp h1
    · rw [inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← h,
        mul_inv_cancel₀ hp.ne']
  have e₁ : ∀ x : ℝ≥0∞, (x ^ p) ^ (p₁ / p) = x ^ p₁ := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
  have e₂ : ∀ x : ℝ≥0∞, (x ^ p) ^ (p₂ / p) = x ^ p₂ := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
  have hH := ENNReal.inner_le_Lp_mul_Lq_tsum (fun n ↦ (S.approxNumber n : ℝ≥0∞) ^ p)
    (fun n ↦ (T.approxNumber n : ℝ≥0∞) ^ p) hpq
  simp only [e₁, e₂, one_div, inv_div] at hH
  have hterm : ∀ n, ((S ∘L T).approxNumber (2 * n) : ℝ≥0∞) ^ p ≤
      (S.approxNumber n : ℝ≥0∞) ^ p * (T.approxNumber n : ℝ≥0∞) ^ p := fun n ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    gcongr
    exact_mod_cast h2 n
  calc ∑' n, ((S ∘L T).approxNumber n : ℝ≥0∞) ^ p
      = ∑' n, ((S ∘L T).approxNumber (2 * n) : ℝ≥0∞) ^ p +
          ∑' n, ((S ∘L T).approxNumber (2 * n + 1) : ℝ≥0∞) ^ p :=
        (tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable).symm
    _ ≤ ∑' n, (S.approxNumber n : ℝ≥0∞) ^ p * (T.approxNumber n : ℝ≥0∞) ^ p +
          ∑' n, (S.approxNumber n : ℝ≥0∞) ^ p * (T.approxNumber n : ℝ≥0∞) ^ p := by
        refine add_le_add (tsum_le_tsum hterm) (tsum_le_tsum fun n ↦ le_trans ?_ (hterm n))
        gcongr
        exact_mod_cast (S ∘L T).antitone_approxNumber (Nat.le_succ _)
    _ = 2 * ∑' n, (S.approxNumber n : ℝ≥0∞) ^ p * (T.approxNumber n : ℝ≥0∞) ^ p :=
        (two_mul _).symm
    _ ≤ 2 * ((∑' n, (S.approxNumber n : ℝ≥0∞) ^ p₁) ^ (p / p₁) *
          (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p₂) ^ (p / p₂)) := by
        gcongr

end ContinuousLinearMap
