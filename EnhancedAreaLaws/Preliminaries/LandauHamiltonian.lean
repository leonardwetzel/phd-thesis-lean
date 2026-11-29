/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.Preliminaries.LandauLevel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Landau Hamiltonian in Landau gauge (thesis, Sections 2.1.1–2.1.3)

The Landau Hamiltonian is the magnetic Schrödinger operator `H = (-i ∇ - A)²` on `L²(ℝ²)`, where
the vector potential `A : ℝ² → ℝ²` satisfies `curl A = ∂₁ A₂ - ∂₂ A₁ = B` for a constant `B`. The
thesis considers `H` as a self-adjoint operator. Mathlib does not have the spectral theory of
unbounded operators, so in this file we only consider the differential expression of `H` in
Landau gauge, equation (2.12) of the thesis, acting on functions through classical partial
derivatives. We show that the functions `ψ_k` of equation (2.22) satisfy the eigenvalue equation
`H ψ_k = B ψ_k` pointwise. We also record the symmetric gauge and the Landau gauge.

## Main definitions

* `EnhancedAreaLaws.curl`: the scalar curl `∂₁ A₂ - ∂₂ A₁` of a planar vector field, equation (2.2).
* `EnhancedAreaLaws.symmetricGauge`, `EnhancedAreaLaws.landauGauge`: the vector potentials `A_s` and
  `A_L` of equations (2.7) and (2.8).
* `EnhancedAreaLaws.gaugeFunction`: the function `φ` of equation (2.9).
* `EnhancedAreaLaws.landauGaugeOp`: the differential expression
  `H u = -∂₁² u + (-i ∂₂ - B x₁)² u` of equation (2.12).

## Main statements

* `EnhancedAreaLaws.curl_symmetricGauge`, `EnhancedAreaLaws.curl_landauGauge`: both gauges have
  curl `B`.
* `EnhancedAreaLaws.hasFDerivAt_gaugeFunction`: `A_L - A_s` is the gradient of `φ`.
* `EnhancedAreaLaws.hasDerivAt_landauWave_fst`, `EnhancedAreaLaws.hasDerivAt_landauWave_snd`:
  the partial derivatives `∂₁ ψ_k = -B (x₁ - k / B) ψ_k` and `∂₂ ψ_k = i k ψ_k`.
* `EnhancedAreaLaws.landauGaugeOp_landauWave`: the eigenvalue equation `H ψ_k = B ψ_k`.

## Implementation notes

* The plane is `ℝ × ℝ`. Partial derivatives are derivatives of the functions `s ↦ u (s, x.2)` and
  `s ↦ u (x.1, s)` of one real variable. As usual in mathlib, the derivative of a function which
  is not differentiable is `0`, so `curl` and `landauGaugeOp` are only meaningful for
  sufficiently differentiable functions.
* Equation (2.7) of the thesis is printed as `A_s (x) = (B / 2) (x₂, -x₁)`. This vector field has
  curl `-B`, and its difference to `A_L` is not a gradient. We use `A_s (x) = (B / 2) (-x₂, x₁)`,
  which has curl `B` and satisfies `A_L - A_s = ∇ φ` for the function `φ` of equation (2.9).
* The eigenvalue equation `landauGaugeOp_landauWave` holds for all real `B`. For `B = 0` both
  sides vanish, since `landauWave 0 k = 0`.
-/

@[expose] public section

open Real
open Complex (I)
open scoped Complex

namespace EnhancedAreaLaws

/-! ### Vector potentials and gauges -/

/-- The scalar curl `∂₁ A₂ - ∂₂ A₁` of a planar vector field `A`, see equation (2.2) of the thesis,
in terms of classical partial derivatives. -/
noncomputable def curl (A : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ (A (s, x.2)).2) x.1 - deriv (fun s ↦ (A (x.1, s)).1) x.2

/-- The symmetric gauge `A_s (x) = (B / 2) (-x₂, x₁)`, see equation (2.7) of the thesis. The thesis
prints the opposite sign, which gives a vector field with curl `-B`. -/
noncomputable def symmetricGauge (B : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(B / 2) * x.2, B / 2 * x.1)

/-- The Landau gauge `A_L (x) = (0, B x₁)` of equation (2.8). -/
noncomputable def landauGauge (B : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (0, B * x.1)

/-- The gauge function `φ (x) = (B / 2) x₁ x₂` of equation (2.9), whose gradient is the difference
of the Landau gauge and the symmetric gauge. -/
noncomputable def gaugeFunction (B : ℝ) (x : ℝ × ℝ) : ℝ :=
  B / 2 * x.1 * x.2

/-- The symmetric gauge satisfies equation (2.2): its curl is `B`. -/
@[simp]
theorem curl_symmetricGauge (B : ℝ) (x : ℝ × ℝ) : curl (symmetricGauge B) x = B := by
  simp [curl, symmetricGauge]

/-- The Landau gauge satisfies equation (2.2): its curl is `B`. -/
@[simp]
theorem curl_landauGauge (B : ℝ) (x : ℝ × ℝ) : curl (landauGauge B) x = B := by
  simp [curl, landauGauge]

theorem landauGauge_sub_symmetricGauge (B : ℝ) (x : ℝ × ℝ) :
    landauGauge B x - symmetricGauge B x = (B / 2 * x.2, B / 2 * x.1) := by
  rw [landauGauge, symmetricGauge, Prod.mk_sub_mk]
  congr 1 <;> ring

/-- The difference `A_L - A_s` of the Landau gauge and the symmetric gauge is the gradient of the
gauge function `φ`: the derivative of `φ` at `x` is the linear form
`v ↦ (A_L x - A_s x).1 * v.1 + (A_L x - A_s x).2 * v.2`. -/
theorem hasFDerivAt_gaugeFunction (B : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (gaugeFunction B)
      ((landauGauge B x - symmetricGauge B x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (landauGauge B x - symmetricGauge B x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h : HasFDerivAt (gaugeFunction B) ((B / 2 * x.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
      x.2 • (B / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hasFDerivAt_fst.const_mul (B / 2)).mul hasFDerivAt_snd
  rw [smul_smul, mul_comm x.2, add_comm] at h
  rw [landauGauge_sub_symmetricGauge]
  exact h

/-! ### The Landau Hamiltonian in Landau gauge -/

/-- The differential expression of the Landau Hamiltonian in Landau gauge, equation (2.12):
`H u = -∂₁² u + (-i ∂₂ - B x₁)² u`, in terms of classical partial derivatives. The definition uses
the expanded form `H u = -∂₁² u - ∂₂² u + 2 i B x₁ ∂₂ u + (B x₁)² u`. -/
noncomputable def landauGaugeOp (B : ℝ) (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  -iteratedDeriv 2 (fun s ↦ u (s, x.2)) x.1 - iteratedDeriv 2 (fun s ↦ u (x.1, s)) x.2 +
    2 * I * B * x.1 * deriv (fun s ↦ u (x.1, s)) x.2 + (B * x.1) ^ 2 * u x

/-- The differential expression `landauGaugeOp` in terms of iterated first derivatives. -/
theorem landauGaugeOp_eq_deriv (B : ℝ) (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    landauGaugeOp B u x =
      -deriv (deriv fun s ↦ u (s, x.2)) x.1 - deriv (deriv fun s ↦ u (x.1, s)) x.2 +
        2 * I * B * x.1 * deriv (fun s ↦ u (x.1, s)) x.2 + (B * x.1) ^ 2 * u x := by
  simp only [landauGaugeOp, iteratedDeriv_succ, iteratedDeriv_zero]

/-! ### The eigenvalue equation for the functions `ψ_k` -/

/-- The derivative of `ψ_k` with respect to the first coordinate: `∂₁ ψ_k = -B (x₁ - k / B) ψ_k`. -/
theorem hasDerivAt_landauWave_fst (B k t y : ℝ) :
    HasDerivAt (fun s ↦ landauWave B k (s, y)) (-(B * (t - k / B)) * landauWave B k (t, y)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ rexp (-(B / 2) * (s - k / B) ^ 2))
      (rexp (-(B / 2) * (t - k / B) ^ 2) * (-(B / 2) * (2 * (t - k / B)))) t := by
    simpa using ((((hasDerivAt_id t).sub_const (k / B)).pow 2).const_mul (-(B / 2))).exp
  have h2 := h1.ofReal_comp.const_mul
    ((((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (I * (k * y)))
  convert h2 using 1
  · simp only [landauWave]
  · simp only [landauWave]
    push_cast
    ring

/-- The derivative of `ψ_k` with respect to the second coordinate: `∂₂ ψ_k = i k ψ_k`. -/
theorem hasDerivAt_landauWave_snd (B k t y : ℝ) :
    HasDerivAt (fun s ↦ landauWave B k (t, s)) (I * k * landauWave B k (t, y)) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ cexp (I * (k * s))) (cexp (I * (k * y)) * (I * k)) y := by
    simpa using ((((hasDerivAt_id y).ofReal_comp).const_mul (k : ℂ)).const_mul I).cexp
  have h2 := (h1.const_mul
    (((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) : ℝ) : ℂ)).mul_const
    ((rexp (-(B / 2) * (t - k / B) ^ 2) : ℝ) : ℂ)
  convert h2 using 1
  · simp only [landauWave]
  · simp only [landauWave]
    ring

theorem deriv_landauWave_fst (B k t y : ℝ) :
    deriv (fun s ↦ landauWave B k (s, y)) t = -(B * (t - k / B)) * landauWave B k (t, y) :=
  (hasDerivAt_landauWave_fst B k t y).deriv

theorem deriv_landauWave_snd (B k t y : ℝ) :
    deriv (fun s ↦ landauWave B k (t, s)) y = I * k * landauWave B k (t, y) :=
  (hasDerivAt_landauWave_snd B k t y).deriv

/-- The second derivative of `ψ_k` with respect to the first coordinate:
`∂₁² ψ_k = (B² (x₁ - k / B)² - B) ψ_k`. -/
theorem iteratedDeriv_two_landauWave_fst (B k t y : ℝ) :
    iteratedDeriv 2 (fun s ↦ landauWave B k (s, y)) t =
      (B ^ 2 * (t - k / B) ^ 2 - B) * landauWave B k (t, y) := by
  have h : HasDerivAt (fun s : ℝ ↦ -((B : ℂ) * (s - k / B))) (-((B : ℂ) * 1)) t :=
    (((hasDerivAt_id t).ofReal_comp.sub_const ((k : ℂ) / B)).const_mul (B : ℂ)).neg
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ deriv_landauWave_fst B k s y,
    (h.fun_mul (hasDerivAt_landauWave_fst B k t y)).deriv]
  ring

/-- The second derivative of `ψ_k` with respect to the second coordinate: `∂₂² ψ_k = -k² ψ_k`. -/
theorem iteratedDeriv_two_landauWave_snd (B k t y : ℝ) :
    iteratedDeriv 2 (fun s ↦ landauWave B k (t, s)) y = -(k ^ 2) * landauWave B k (t, y) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ deriv_landauWave_snd B k t s,
    ((hasDerivAt_landauWave_snd B k t y).const_mul (I * k)).deriv]
  linear_combination (k ^ 2 * landauWave B k (t, y)) * Complex.I_sq

private lemma landauWave_zero (k : ℝ) (x : ℝ × ℝ) : landauWave 0 k x = 0 := by
  simp [landauWave]

/-- The functions `ψ_k` of equation (2.22) are eigenfunctions of the Landau Hamiltonian in Landau
gauge for the eigenvalue `B`: they satisfy `H ψ_k = B ψ_k` pointwise. -/
@[simp]
theorem landauGaugeOp_landauWave (B k : ℝ) (x : ℝ × ℝ) :
    landauGaugeOp B (landauWave B k) x = B * landauWave B k x := by
  rw [landauGaugeOp, iteratedDeriv_two_landauWave_fst, iteratedDeriv_two_landauWave_snd,
    deriv_landauWave_snd, Prod.mk.eta]
  rcases eq_or_ne B 0 with rfl | hB
  · simp [landauWave_zero]
  · have h : (B : ℂ) ^ 2 * ((x.1 : ℂ) - k / B) ^ 2 = (B * x.1 - k) ^ 2 := by
      have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB
      field_simp
    linear_combination (-(landauWave B k x)) * h +
      (2 * B * x.1 * k * landauWave B k x) * Complex.I_sq

end EnhancedAreaLaws
