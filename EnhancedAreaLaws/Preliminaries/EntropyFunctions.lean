/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.ForMathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Entropy functions (thesis, Section 2.3)

This file defines the entropy functions `h_γ` of equation (2.65) of the thesis and proves their
pointwise properties.

## Main definitions

* `EnhancedAreaLaws.entropyFun γ x`: the entropy function `h_γ (x)`. For `γ = 1` this is the von
  Neumann entropy function `h₁ (x) = -x log x - (1 - x) log (1 - x)`, which is mathlib's
  `Real.binEntropy`, and for `γ ≠ 1` it is the `γ`-Rényi entropy function
  `h_γ (x) = (1 - γ)⁻¹ log (x ^ γ + (1 - x) ^ γ)`.

## Main statements

* `entropyFun_nonneg`, `entropyFun_le_log_two`: `h_γ` maps `[0, 1]` into `[0, log 2]`.
* `continuousOn_entropyFun`: `h_γ` is continuous on `[0, 1]`.
* `two_mul_le_entropyFun_two`, `entropyFun_two_le_four_mul_log_two_mul`,
  `four_mul_log_two_mul_le_entropyFun_one`, `entropyFun_one_le_four_mul_sqrt`: the chain of
  inequalities (2.72), `2 x (1 - x) ≤ h₂ (x) ≤ 4 log 2 x (1 - x) ≤ h₁ (x) ≤ 4 √(x (1 - x))`.
* `entropyFun_le_of_lt_one`, `entropyFun_le_of_one_lt`, `exists_entropyFun_le_mul_rpow`: the
  Hölder-type bound `h_γ (x) ≤ C (x (1 - x)) ^ min γ 1` for `γ ≠ 1`, which corrects (3.6).
* `tendsto_entropyFun_nhdsNE_one`: `h_γ (x) → h₁ (x)` as `γ → 1`.

## Implementation notes

The thesis considers `h_γ` for `γ > 0` on `[0, 1]`. Here `entropyFun γ x` is defined for all real
`γ` and `x`, and each statement carries only the hypotheses that it needs. The convention
`0 log 0 = 0` of the thesis holds automatically, because `Real.log 0 = 0`.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace EnhancedAreaLaws

variable {γ x : ℝ}

/-! ### Definition and basic properties -/

/-- The entropy functions `h_γ` of equation (2.65) of the thesis: the von Neumann entropy function
(binary entropy) for `γ = 1` and the `γ`-Rényi entropy function otherwise. -/
noncomputable def entropyFun (γ x : ℝ) : ℝ :=
  if γ = 1 then binEntropy x else (1 - γ)⁻¹ * log (x ^ γ + (1 - x) ^ γ)

@[simp]
lemma entropyFun_one (x : ℝ) : entropyFun 1 x = binEntropy x :=
  ite_eq_left rfl

lemma entropyFun_of_ne_one (hγ : γ ≠ 1) (x : ℝ) :
    entropyFun γ x = (1 - γ)⁻¹ * log (x ^ γ + (1 - x) ^ γ) :=
  ite_eq_right hγ

/-- A form of `entropyFun_of_ne_one` whose denominator is positive for `γ > 1`. -/
lemma entropyFun_eq_neg_log_div (hγ : γ ≠ 1) (x : ℝ) :
    entropyFun γ x = -log (x ^ γ + (1 - x) ^ γ) / (γ - 1) := by
  rw [entropyFun_of_ne_one hγ, ← neg_sub γ 1, inv_neg, neg_mul, neg_div, div_eq_inv_mul]

/-- The von Neumann entropy function `h₁` in the form of (2.65). -/
lemma entropyFun_one_eq (x : ℝ) : entropyFun 1 x = -x * log x - (1 - x) * log (1 - x) := by
  rw [entropyFun_one, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

/-- The 2-Rényi entropy function is `h₂ (x) = -log (x ^ 2 + (1 - x) ^ 2)`. -/
lemma entropyFun_two (x : ℝ) : entropyFun 2 x = -log (x ^ 2 + (1 - x) ^ 2) := by
  rw [entropyFun_of_ne_one (by norm_num), rpow_two, rpow_two]
  norm_num

/-- The entropy functions are symmetric about `1 / 2`. -/
@[simp]
lemma entropyFun_one_sub (γ x : ℝ) : entropyFun γ (1 - x) = entropyFun γ x := by
  simp [entropyFun, add_comm]

/-- The entropy functions vanish at `0`. -/
lemma entropyFun_zero_right (hγ : γ ≠ 0) : entropyFun γ 0 = 0 := by
  obtain rfl | hγ₁ := eq_or_ne γ 1
  · simp
  · simp [entropyFun_of_ne_one hγ₁, zero_rpow hγ]

/-- The entropy functions vanish at `1`. -/
lemma entropyFun_one_right (hγ : γ ≠ 0) : entropyFun γ 1 = 0 := by
  simpa using (entropyFun_one_sub γ 0).trans (entropyFun_zero_right hγ)

/-! ### Range and continuity -/

private lemma rpow_add_rpow_pos (γ : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 < x ^ γ + (1 - x) ^ γ := by
  obtain rfl | hx₀ := hx₀.eq_or_lt
  · exact add_pos_of_nonneg_of_pos (rpow_nonneg le_rfl γ) (by simp)
  · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos hx₀ γ) (rpow_nonneg (sub_nonneg.2 hx₁) γ)

private lemma one_le_rpow_add_rpow (hγ : γ ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    1 ≤ x ^ γ + (1 - x) ^ γ := by
  linarith [self_le_rpow_of_le_one hx₀ hx₁ hγ,
    self_le_rpow_of_le_one (sub_nonneg.2 hx₁) (sub_le_self 1 hx₀) hγ]

private lemma rpow_add_rpow_le_one (hγ : 1 ≤ γ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ γ + (1 - x) ^ γ ≤ 1 := by
  linarith [rpow_le_self_of_le_one hx₀ hx₁ hγ,
    rpow_le_self_of_le_one (sub_nonneg.2 hx₁) (sub_le_self 1 hx₀) hγ]

private lemma two_rpow_one_sub (γ : ℝ) : (2 : ℝ) ^ (1 - γ) = 2 * 2⁻¹ ^ γ := by
  rw [rpow_sub two_pos, rpow_one, inv_rpow two_pos.le, div_eq_mul_inv]

/-- Jensen's inequality for the concave function `t ↦ t ^ γ`, `0 ≤ γ ≤ 1`. -/
private lemma rpow_add_rpow_le_two_rpow (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ γ + (1 - x) ^ γ ≤ 2 ^ (1 - γ) := by
  have h := (concaveOn_rpow hγ₀ hγ₁).2 (mem_Ici.2 hx₀) (mem_Ici.2 (sub_nonneg.2 hx₁))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show 2⁻¹ * x + 2⁻¹ * (1 - x) = 2⁻¹ by ring] at h
  rw [two_rpow_one_sub]
  linarith

/-- Jensen's inequality for the convex function `t ↦ t ^ γ`, `1 ≤ γ`. -/
private lemma two_rpow_le_rpow_add_rpow (hγ : 1 ≤ γ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    2 ^ (1 - γ) ≤ x ^ γ + (1 - x) ^ γ := by
  have h := (convexOn_rpow hγ).2 (mem_Ici.2 hx₀) (mem_Ici.2 (sub_nonneg.2 hx₁))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show 2⁻¹ * x + 2⁻¹ * (1 - x) = 2⁻¹ by ring] at h
  rw [two_rpow_one_sub]
  linarith

/-- The entropy functions take the value `log 2` at `1 / 2`. -/
@[simp]
lemma entropyFun_two_inv (γ : ℝ) : entropyFun γ 2⁻¹ = log 2 := by
  obtain rfl | hγ := eq_or_ne γ 1
  · simp
  · rw [entropyFun_of_ne_one hγ, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← two_mul,
      ← two_rpow_one_sub, log_rpow two_pos, inv_mul_cancel_left₀ (sub_ne_zero.2 hγ.symm)]

/-- The entropy functions are nonnegative on `[0, 1]`. -/
lemma entropyFun_nonneg (γ : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : 0 ≤ entropyFun γ x := by
  obtain hγ | rfl | hγ := lt_trichotomy γ 1
  · rw [entropyFun_of_ne_one hγ.ne]
    exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hγ.le))
      (log_nonneg (one_le_rpow_add_rpow hγ.le hx₀ hx₁))
  · rw [entropyFun_one]
    exact binEntropy_nonneg hx₀ hx₁
  · rw [entropyFun_eq_neg_log_div hγ.ne']
    exact div_nonneg (neg_nonneg.2 <| log_nonpos (rpow_add_rpow_pos γ hx₀ hx₁).le <|
      rpow_add_rpow_le_one hγ.le hx₀ hx₁) (sub_nonneg.2 hγ.le)

/-- The entropy functions are bounded by `log 2` on `[0, 1]`. By `entropyFun_two_inv` the bound is
attained at `1 / 2`. -/
lemma entropyFun_le_log_two (hγ : 0 ≤ γ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    entropyFun γ x ≤ log 2 := by
  obtain hγ₁ | rfl | hγ₁ := lt_trichotomy γ 1
  · rw [entropyFun_of_ne_one hγ₁.ne, inv_mul_le_iff₀ (sub_pos.2 hγ₁), ← log_rpow two_pos]
    exact log_le_log (rpow_add_rpow_pos γ hx₀ hx₁) (rpow_add_rpow_le_two_rpow hγ hγ₁.le hx₀ hx₁)
  · exact (entropyFun_one x).trans_le binEntropy_le_log_two
  · have h := log_le_log (rpow_pos_of_pos two_pos _) (two_rpow_le_rpow_add_rpow hγ₁.le hx₀ hx₁)
    rw [log_rpow two_pos] at h
    rw [entropyFun_eq_neg_log_div hγ₁.ne', div_le_iff₀ (sub_pos.2 hγ₁)]
    linarith

/-- The entropy functions are continuous on `[0, 1]`. -/
lemma continuousOn_entropyFun (hγ : 0 ≤ γ) : ContinuousOn (entropyFun γ) (Icc 0 1) := by
  obtain rfl | hγ₁ := eq_or_ne γ 1
  · exact binEntropy_continuous.continuousOn.congr fun x _ ↦ entropyFun_one x
  · refine ContinuousOn.congr ?_ fun x _ ↦ entropyFun_of_ne_one hγ₁ x
    refine continuousOn_const.mul (ContinuousOn.log ?_ fun x hx ↦
      (rpow_add_rpow_pos γ hx.1 hx.2).ne')
    fun_prop (disch := assumption)

/-! ### The chain of inequalities (2.72) -/

/-- First inequality of (2.72) in explicit form: `2 x (1 - x) ≤ -log (x ^ 2 + (1 - x) ^ 2)`.

The thesis proves this on `[0, 1]` by a monotonicity argument. Here it follows for *all* real `x`
from `log t ≤ t - 1`, because `x ^ 2 + (1 - x) ^ 2 - 1 = -2 x (1 - x)`. -/
theorem two_mul_mul_one_sub_le_neg_log (x : ℝ) :
    2 * x * (1 - x) ≤ -log (x ^ 2 + (1 - x) ^ 2) := by
  have hpos : 0 < x ^ 2 + (1 - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - 1)]
  have h := log_le_sub_one_of_pos hpos
  linarith

/-- First inequality of (2.72): `2 x (1 - x) ≤ h₂ (x)`. It holds for all real `x`. -/
theorem two_mul_le_entropyFun_two (x : ℝ) : 2 * (x * (1 - x)) ≤ entropyFun 2 x := by
  rw [entropyFun_two, ← mul_assoc]
  exact two_mul_mul_one_sub_le_neg_log x

/-- Second inequality of (2.72): `h₂ (x) ≤ 4 log 2 x (1 - x)` for `x ∈ [0, 1]`.

With `μ = x (1 - x) ∈ [0, 1 / 4]` this reads `-log (1 - 2 μ) ≤ 4 log 2 μ`, which follows from the
concavity of the logarithm because `1 - 2 μ = (1 - 4 μ) * 1 + 4 μ * (1 / 2)`. -/
theorem entropyFun_two_le_four_mul_log_two_mul (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    entropyFun 2 x ≤ 4 * log 2 * (x * (1 - x)) := by
  have hx₁' : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 one_pos)
    (mem_Ioi.2 (by norm_num : (0 : ℝ) < 2⁻¹))
    (by nlinarith [sq_nonneg (1 - 2 * x)] : 0 ≤ 1 - 4 * (x * (1 - x)))
    (by positivity : 0 ≤ 4 * (x * (1 - x))) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, log_one, mul_zero, zero_add, log_inv,
    mul_one] at h
  rw [entropyFun_two,
    show x ^ 2 + (1 - x) ^ 2 = 1 - 4 * (x * (1 - x)) + 4 * (x * (1 - x)) * 2⁻¹ by ring]
  linarith

/-- Third inequality of (2.72): `4 log 2 x (1 - x) ≤ h₁ (x)` for `x ∈ [0, 1]`. This is Topsøe's
lower bound `Real.four_mul_log_two_mul_le_binEntropy`. -/
theorem four_mul_log_two_mul_le_entropyFun_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    4 * log 2 * (x * (1 - x)) ≤ entropyFun 1 x :=
  (four_mul_log_two_mul_le_binEntropy hx₀ hx₁).trans_eq (entropyFun_one x).symm

/-- Fourth inequality of (2.72): `h₁ (x) ≤ 4 √(x (1 - x))`. It holds for all real `x`, and the
constant `4` can be improved to `2 log 2`, see `Real.binEntropy_le_two_mul_log_two_mul_sqrt`. -/
theorem entropyFun_one_le_four_mul_sqrt (x : ℝ) : entropyFun 1 x ≤ 4 * √(x * (1 - x)) :=
  (entropyFun_one x).trans_le (binEntropy_le_four_mul_sqrt x)

/-! ### Hölder-type bounds at the endpoints -/

/-- For `γ < 1` the entropy function `h_γ` is bounded by a multiple of `(x (1 - x)) ^ γ`. -/
theorem entropyFun_le_of_lt_one (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    entropyFun γ x ≤ (1 - γ)⁻¹ * (x * (1 - x)) ^ γ := by
  have hx₁' : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  have h₁ : x ^ γ ≤ 1 := rpow_le_one hx₀ hx₁ hγ₀
  have h₂ : (1 - x) ^ γ ≤ 1 := rpow_le_one hx₁' (sub_le_self 1 hx₀) hγ₀
  have h₃ := log_le_sub_one_of_pos (rpow_add_rpow_pos γ hx₀ hx₁)
  rw [entropyFun_of_ne_one hγ₁.ne, mul_rpow hx₀ hx₁']
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sub_nonneg.2 hγ₁.le))
  linarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)]

/-- For `γ > 1` the entropy function `h_γ` is bounded by a multiple of `x (1 - x)`. -/
theorem entropyFun_le_of_one_lt (hγ : 1 < γ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    entropyFun γ x ≤ 2 ^ γ * γ / (γ - 1) * (x * (1 - x)) := by
  have hx₁' : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  set s := x ^ γ + (1 - x) ^ γ
  have hs₀ : 0 < s := rpow_add_rpow_pos γ hx₀ hx₁
  have hs₁ : s ≤ 1 := rpow_add_rpow_le_one hγ.le hx₀ hx₁
  have hs₂ : s⁻¹ ≤ 2 ^ γ / 2 := by
    have := inv_anti₀ (rpow_pos_of_pos two_pos _) (two_rpow_le_rpow_add_rpow hγ.le hx₀ hx₁)
    rwa [← rpow_neg two_pos.le, neg_sub, rpow_sub_one two_ne_zero] at this
  -- Bernoulli's inequality at both endpoints
  have h₁ : 1 - s ≤ γ * x := by
    have := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) hγ.le
    rw [← sub_eq_add_neg] at this
    linarith [rpow_nonneg hx₀ γ]
  have h₂ : 1 - s ≤ γ * (1 - x) := by
    have := one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith) hγ.le
    rw [add_sub_cancel] at this
    linarith [rpow_nonneg hx₁' γ]
  have h₃ : 1 - s ≤ 2 * γ * (x * (1 - x)) := by
    linarith [mul_le_mul_of_nonneg_right h₁ hx₁', mul_le_mul_of_nonneg_right h₂ hx₀]
  have h₄ : -log s ≤ s⁻¹ * (1 - s) := by
    linarith [one_sub_inv_le_log_of_pos hs₀, inv_mul_cancel₀ hs₀.ne']
  calc entropyFun γ x = -log s / (γ - 1) := entropyFun_eq_neg_log_div hγ.ne' x
    _ ≤ 2 ^ γ / 2 * (2 * γ * (x * (1 - x))) / (γ - 1) :=
      div_le_div_of_nonneg_right
        (h₄.trans <| mul_le_mul hs₂ h₃ (sub_nonneg.2 hs₁) (by positivity)) (sub_nonneg.2 hγ.le)
    _ = 2 ^ γ * γ / (γ - 1) * (x * (1 - x)) := by ring

/-- **Hölder-type bound at the endpoints**: for `γ ≠ 1` the entropy function `h_γ` is bounded by a
multiple of `(x (1 - x)) ^ min γ 1` on `[0, 1]`. In particular, for `γ > 0` it is Hölder continuous
at the endpoints `0` and `1`.

This corrects (3.6) of the thesis, which states the bound with the exponent `γ` for all `γ ≠ 1`.
That fails for `γ > 1`: for example `2 x (1 - x) ≤ h₂ (x)` by `two_mul_le_entropyFun_two`, so
`h₂ (x)` is not bounded by a multiple of `(x (1 - x)) ^ 2` near the endpoints. -/
theorem exists_entropyFun_le_mul_rpow (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≠ 1) :
    ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, entropyFun γ x ≤ C * (x * (1 - x)) ^ min γ 1 := by
  obtain hγ | hγ := hγ₁.lt_or_gt
  · refine ⟨(1 - γ)⁻¹, fun x hx ↦ ?_⟩
    rw [min_eq_left hγ.le]
    exact entropyFun_le_of_lt_one hγ₀ hγ hx.1 hx.2
  · refine ⟨2 ^ γ * γ / (γ - 1), fun x hx ↦ ?_⟩
    rw [min_eq_right hγ.le, rpow_one]
    exact entropyFun_le_of_one_lt hγ hx.1 hx.2

/-! ### The limit `γ → 1` -/

/-- The Rényi entropy functions converge pointwise on `[0, 1]` to the von Neumann entropy function
as `γ → 1`, as remarked after (2.65). -/
theorem tendsto_entropyFun_nhdsNE_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Tendsto (fun γ ↦ entropyFun γ x) (𝓝[≠] 1) (𝓝 (binEntropy x)) := by
  have hne : ∀ᶠ γ : ℝ in 𝓝[≠] 1, γ ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  obtain rfl | hx₀ := hx₀.eq_or_lt
  · rw [binEntropy_zero]
    exact tendsto_const_nhds.congr' (hne.mono fun γ hγ ↦ (entropyFun_zero_right hγ).symm)
  obtain rfl | hx₁ := hx₁.eq_or_lt
  · rw [binEntropy_one]
    exact tendsto_const_nhds.congr' (hne.mono fun γ hγ ↦ (entropyFun_one_right hγ).symm)
  -- For `0 < x < 1` the claim is the derivative of `γ ↦ log (x ^ γ + (1 - x) ^ γ)` at `γ = 1`.
  have hF : HasDerivAt (fun γ : ℝ ↦ log (x ^ γ + (1 - x) ^ γ)) (-binEntropy x) 1 := by
    convert ((hasStrictDerivAt_const_rpow hx₀ 1).hasDerivAt.fun_add
      (hasStrictDerivAt_const_rpow (sub_pos.2 hx₁) 1).hasDerivAt).log (by simp) using 1
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, rpow_one, rpow_one]
    ring
  have h := (hasDerivAt_iff_tendsto_slope.1 hF).neg
  rw [neg_neg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  simp only [slope_def_field, rpow_one, add_sub_cancel, log_one, sub_zero]
  rw [entropyFun_eq_neg_log_div hγ, neg_div]

/-- For `x ∈ [0, 1]` the map `γ ↦ h_γ (x)` is continuous at `γ = 1`. -/
theorem continuousAt_entropyFun_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ContinuousAt (fun γ ↦ entropyFun γ x) 1 :=
  continuousWithinAt_compl_self.1 <| by
    simpa [ContinuousWithinAt] using tendsto_entropyFun_nhdsNE_one hx₀ hx₁

end EnhancedAreaLaws
