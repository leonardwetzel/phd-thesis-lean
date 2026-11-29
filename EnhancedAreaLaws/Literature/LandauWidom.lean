/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.MainResults.TestFunctions

/-!
# The one-dimensional Widom formula of Landau and Widom (thesis, Section 4.2.3)

The proof of the first main result of the thesis uses the asymptotic formula of Landau and Widom
for the truncated sine-kernel operator `1_{[0,1]} K_l 1_{[0,1]}`, where `K_l` is the convolution
operator on `L²(ℝ)` with kernel `sin (l x) / (π x)`: for every polynomial `p` with
`p 0 = p 1 = 0`, `tr p(1_{[0,1]} K_l 1_{[0,1]}) = I(p) log l + o(log l)` as `l → ∞`, see equation
(4.76) of the thesis.

This file contains this formula as a proposition. It is *not* proved here, and it is not assumed
as an axiom: a result which depends on it takes it as a hypothesis.

## Main definitions

* `EnhancedAreaLaws.sincKernel l`: the integral kernel of `1_{[0,1]} K_l 1_{[0,1]}`.
* `EnhancedAreaLaws.sincOperator l`: the operator `1_{[0,1]} K_l 1_{[0,1]}` on `L²(ℝ)`.
* `EnhancedAreaLaws.LandauWidomAsymptotics`: the statement of equation (4.76).

## Main statements

* `EnhancedAreaLaws.memLp_sincKernel`: the kernel is square-integrable.

## Implementation notes

The trace `tr p(A)` is expressed as the eigenvalue sum `A.eigenvalueSum fun t ↦ p.eval t`, as in
the statements of the main results.

## References

* H. Landau and H. Widom, *Eigenvalue distribution of time and frequency limiting*,
  J. Math. Anal. Appl. 77 (1980), proof of Theorem 1.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Real

namespace EnhancedAreaLaws

/-- The integral kernel `(x, y) ↦ 1_{[0,1]}(x) * sin (l (x - y)) / (π (x - y)) * 1_{[0,1]}(y)` of
the operator `1_{[0,1]} K_l 1_{[0,1]}`, see Definition 4.2.9 of the thesis. Its value on the
diagonal is `l / π`. -/
noncomputable def sincKernel (l : ℝ) : ℝ × ℝ → ℂ :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator fun p ↦
    ((l / π * Real.sinc (l * (p.1 - p.2)) : ℝ) : ℂ)

theorem norm_sincKernel_le (l : ℝ) (p : ℝ × ℝ) :
    ‖sincKernel l p‖ ≤ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ |l| / π) p := by
  rw [sincKernel]
  by_cases hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hp, indicator_of_mem hp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_div, abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, norm_zero]

/-- The kernel of `1_{[0,1]} K_l 1_{[0,1]}` is square-integrable. -/
theorem memLp_sincKernel (l : ℝ) : MemLp (sincKernel l) 2 (volume.prod volume) := by
  have hs : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hc : Continuous fun p : ℝ × ℝ ↦ ((l / π * Real.sinc (l * (p.1 - p.2)) : ℝ) : ℂ) := by
    have := Real.continuous_sinc
    fun_prop
  have hfin : (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≠ ∞ := by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact (memLp_indicator_const 2 hs.nullMeasurableSet (|l| / π) (Or.inr hfin)).mono'
    (hc.aestronglyMeasurable.indicator hs) (.of_forall (norm_sincKernel_le l))

/-- The operator `1_{[0,1]} K_l 1_{[0,1]}` on `L²(ℝ)`, where `K_l` is the convolution operator with
the kernel `sin (l x) / (π x)`, see Definition 4.2.9 of the thesis. -/
noncomputable def sincOperator (l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  integralOperator ((memLp_sincKernel l).toLp (sincKernel l))

/-- **The one-dimensional Widom formula** (statement), due to Landau and Widom, see equation
(4.76) of the thesis: for every polynomial `p` with `p 0 = p 1 = 0`,
`tr p(1_{[0,1]} K_l 1_{[0,1]}) = I(p) log l + o(log l)` as `l → ∞`. -/
def LandauWidomAsymptotics : Prop :=
  ∀ p : Polynomial ℂ, p.eval 0 = 0 → p.eval 1 = 0 →
    (fun l : ℝ ↦ (sincOperator l).eigenvalueSum (fun t : ℝ ↦ p.eval (t : ℂ)) -
      asymptoticCoeff (fun t : ℝ ↦ p.eval (t : ℂ)) * Real.log l) =o[atTop]
      fun l : ℝ ↦ Real.log l

end EnhancedAreaLaws
