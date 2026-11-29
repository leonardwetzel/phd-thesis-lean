/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Test functions and the asymptotic coefficient (thesis, Section 3.1)

This file formalizes the space `ℍ` of admissible test functions of equation (3.1) and the
functional `I` of equation (3.2), which gives the coefficient of the leading term in the
Szegő-type asymptotics of Theorem 3.1.1.

## Main definitions

* `EnhancedAreaLaws.IsTestFunction h`: the function `h` belongs to the space `ℍ` of (3.1), i.e. it
  is piecewise continuous on `[0, 1]`, vanishes at `0`, and is Hölder continuous at `0` and at `1`.
* `EnhancedAreaLaws.asymptoticCoeff h`: the number
  `I(h) = π⁻² ∫ t in 0..1, (h t - t * h 1) / (t * (1 - t))` of (3.2).

## Main statements

* `EnhancedAreaLaws.asymptoticCoeff_mul_one_sub`: `I(h) = π⁻²` for `h t = t * (1 - t)`.

## Implementation notes

The test functions of the thesis are defined on `[0, 1]`. Here they are functions `ℝ → ℂ`, and
only their restriction to `[0, 1]` matters. Piecewise continuity is expressed by continuity off a
finite set together with the existence of one-sided limits at all points.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace EnhancedAreaLaws

/-- The space `ℍ` of admissible test functions, equation (3.1) of the thesis: functions on `[0, 1]`
which are piecewise continuous, vanish at `0`, and are Hölder continuous at the endpoints `0` and
`1`. -/
structure IsTestFunction (h : ℝ → ℂ) : Prop where
  /-- A test function vanishes at `0`. -/
  map_zero : h 0 = 0
  /-- A test function is continuous on `[0, 1]` up to finitely many points. -/
  exists_finset_continuousOn : ∃ s : Finset ℝ, ContinuousOn h (Icc 0 1 \ s)
  /-- A test function has left limits on `(0, 1]`. -/
  exists_tendsto_left : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ c, Tendsto h (𝓝[<] t) (𝓝 c)
  /-- A test function has right limits on `[0, 1)`. -/
  exists_tendsto_right : ∀ t ∈ Ico (0 : ℝ) 1, ∃ c, Tendsto h (𝓝[>] t) (𝓝 c)
  /-- A test function is Hölder continuous at `0`. -/
  isBigO_zero : ∃ q : ℝ, 0 < q ∧ h =O[𝓝[>] 0] fun t ↦ t ^ q
  /-- A test function is Hölder continuous at `1`. -/
  isBigO_one : ∃ q : ℝ, 0 < q ∧ (fun t ↦ h t - h 1) =O[𝓝[<] 1] fun t ↦ (1 - t) ^ q

/-- The functional `I(h) = π⁻² ∫ t in 0..1, (h t - t * h 1) / (t * (1 - t))` of equation (3.2),
which determines the leading coefficient of the Szegő-type asymptotics. -/
noncomputable def asymptoticCoeff (h : ℝ → ℂ) : ℂ :=
  ((π ^ 2 : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..1, (h t - t * h 1) / (t * (1 - t))

/-- For the test function `s₁ t = t * (1 - t)` one has `I(s₁) = π⁻²`, see equation (4.155). -/
theorem asymptoticCoeff_mul_one_sub :
    asymptoticCoeff (fun t ↦ t * (1 - t)) = ((π ^ 2 : ℝ) : ℂ)⁻¹ := by
  have h : ∫ t in (0 : ℝ)..1,
      ((t : ℂ) * (1 - t) - t * (((1 : ℝ) : ℂ) * (1 - ((1 : ℝ) : ℂ)))) / (t * (1 - t)) =
      ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    have h1 : ∀ᵐ t : ℝ, t ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton 1)
    filter_upwards [h0, h1] with t ht0 ht1 _
    have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    have h3 : (1 - t : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast ht1.symm
    simp only [Complex.ofReal_one, sub_self, mul_zero, sub_zero]
    exact div_self (mul_ne_zero h2 h3)
  rw [asymptoticCoeff, h]
  simp

end EnhancedAreaLaws
