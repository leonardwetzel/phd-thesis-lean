/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.MainResults.TestFunctions

/-!
# Reduction to test functions vanishing at `1` (thesis, equation (4.173))

For a test function `h`, the function `h̃ t = h t - t * h 1` is again a test function, it vanishes
at `1`, and `I(h̃) = I(h)`. This reduces the first main result to test functions which vanish at
`1`, see equations (4.173) and (4.174) of the thesis.

## Main statements

* `EnhancedAreaLaws.IsTestFunction.sub_mul_apply_one`: `h̃` is a test function.
* `EnhancedAreaLaws.asymptoticCoeff_sub_mul_apply_one`: `I(h̃) = I(h)`.
-/

public section

open Set Filter Topology Asymptotics

namespace EnhancedAreaLaws

/-- Near `0` from the right, `t` is dominated by `t ^ q` for every `q ≤ 1`. -/
theorem isBigO_id_rpow_nhdsGT_zero {q : ℝ} (hq : q ≤ 1) :
    (fun t : ℝ ↦ (t : ℂ)) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ q := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le q)]
  calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ q := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hq

/-- Near `0` from the right, `t ^ q` is dominated by `t ^ q'` for `q' ≤ q`. -/
theorem isBigO_rpow_rpow_nhdsGT_zero {q q' : ℝ} (h : q' ≤ q) :
    (fun t : ℝ ↦ t ^ q) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ q' := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le q),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le q')]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

/-- Near `1` from the left, `(1 - t) ^ q` is dominated by `(1 - t) ^ q'` for `q' ≤ q`. -/
theorem isBigO_one_sub_rpow_rpow_nhdsLT_one {q q' : ℝ} (h : q' ≤ q) :
    (fun t : ℝ ↦ (1 - t) ^ q) =O[𝓝[<] 1] fun t : ℝ ↦ (1 - t) ^ q' := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  have h0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1 : 1 - t ≤ 1 := by linarith [ht.1]
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le q),
    Real.norm_of_nonneg (Real.rpow_nonneg h0.le q')]
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1 h

/-- For a test function `h`, the function `h̃ t = h t - t * h 1` of equation (4.173) is a test
function. -/
theorem IsTestFunction.sub_mul_apply_one {h : ℝ → ℂ} (hh : IsTestFunction h) :
    IsTestFunction fun t ↦ h t - t * h 1 := by
  have hc : Continuous fun t : ℝ ↦ (t : ℂ) * h 1 := by fun_prop
  obtain ⟨s, hs⟩ := hh.exists_finset_continuousOn
  obtain ⟨q₀, hq₀, hO₀⟩ := hh.isBigO_zero
  obtain ⟨q₁, hq₁, hO₁⟩ := hh.isBigO_one
  refine ⟨by simp [hh.map_zero], ⟨s, hs.sub hc.continuousOn⟩, fun t ht ↦ ?_, fun t ht ↦ ?_,
    ⟨min q₀ 1, lt_min hq₀ one_pos, ?_⟩, ⟨min q₁ 1, lt_min hq₁ one_pos, ?_⟩⟩
  · obtain ⟨c, hc'⟩ := hh.exists_tendsto_left t ht
    exact ⟨_, hc'.sub ((hc.tendsto t).mono_left nhdsWithin_le_nhds)⟩
  · obtain ⟨c, hc'⟩ := hh.exists_tendsto_right t ht
    exact ⟨_, hc'.sub ((hc.tendsto t).mono_left nhdsWithin_le_nhds)⟩
  · have h2 : (fun t : ℝ ↦ (t : ℂ) * h 1) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ min q₀ 1 :=
      ((isBigO_id_rpow_nhdsGT_zero (min_le_right _ _)).const_mul_left (h 1)).congr_left
        fun t ↦ mul_comm _ _
    exact (hO₀.trans (isBigO_rpow_rpow_nhdsGT_zero (min_le_left _ _))).sub h2
  · have h1 : (fun t : ℝ ↦ h t - t * h 1 - (h 1 - ((1 : ℝ) : ℂ) * h 1)) =
        fun t : ℝ ↦ (h t - h 1) + ((1 - t : ℝ) : ℂ) * h 1 := by
      ext t
      push_cast
      ring
    rw [h1]
    refine (hO₁.trans (isBigO_one_sub_rpow_rpow_nhdsLT_one (min_le_left _ _))).add ?_
    refine IsBigO.of_bound ‖h 1‖ ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    have h0 : 0 < 1 - t := sub_pos.mpr ht.2
    have h2 : 1 - t ≤ 1 := by linarith [ht.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), mul_comm]
    gcongr
    calc 1 - t = (1 - t) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - t) ^ min q₁ 1 := Real.rpow_le_rpow_of_exponent_ge h0 h2 (min_le_right _ _)

theorem sub_mul_apply_one_apply_one (h : ℝ → ℂ) : (fun t : ℝ ↦ h t - t * h 1) 1 = 0 := by
  simp

/-- The functional `I` does not change under `h ↦ h̃`, `h̃ t = h t - t * h 1`. -/
theorem asymptoticCoeff_sub_mul_apply_one (h : ℝ → ℂ) :
    asymptoticCoeff (fun t ↦ h t - t * h 1) = asymptoticCoeff h := by
  simp [asymptoticCoeff]

end EnhancedAreaLaws
