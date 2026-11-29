/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.CutoffKernel
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp

/-!
# The integral kernel of `T_L` (thesis, Lemma 4.1.1, equation (4.4))

The operator `T_L = V† 1_{[-L,L]²} V` on `L²(ℝ)` is an integral operator. For `B = 1` its kernel
is `t_L(k, k') = exp (-(k - k')² / 4) * sin (L (k - k')) / (π (k - k')) * f_L((k + k') / 2)`,
equation (4.4) of the thesis; for general `B` it is `momentumKernel B L`.

## Main statements

* `EnhancedAreaLaws.memLp_momentumKernel`: the kernel is square-integrable.
* `EnhancedAreaLaws.momentumBoxOperator_eq_integralOperator`: `T_L` is the integral operator with
  kernel `momentumKernel B L`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator`: the
  Hilbert-Schmidt norm of `1_S T_L 1_{S'}` is the `L²` norm of the kernel on `S × S'`, see
  equations (4.23) and (5.5).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

variable {B L : ℝ}

/-- The composition kernel of `(1_Λ V)† (1_Λ V)` is `momentumKernel B L`. -/
theorem compKernel_adjointKernel_boxCutoffKernel_ae_eq (hB : 0 < B) (hL : 0 ≤ L) :
    Lp.compKernel (Lp.adjointKernel ((memLp_boxCutoffKernel hB L).toLp (boxCutoffKernel B L)))
        ((memLp_boxCutoffKernel hB L).toLp (boxCutoffKernel B L)) =ᵐ[volume.prod volume]
      momentumKernel B L := by
  filter_upwards [Lp.coeFn_compKernel_adjointKernel_toLp (memLp_boxCutoffKernel hB L)
    (memLp_boxCutoffKernel hB L)] with p hp
  rw [hp, integral_conj_boxCutoffKernel_mul hB hL]

/-- The kernel (4.4) of `T_L` is square-integrable. -/
theorem memLp_momentumKernel (hB : 0 < B) (hL : 0 ≤ L) :
    MemLp (momentumKernel B L) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (Lp.memLp _).ae_eq (compKernel_adjointKernel_boxCutoffKernel_ae_eq hB hL)

/-- **Lemma 4.1.1, equation (4.4)**: the operator `T_L = V† 1_{[-L,L]²} V` is the integral
operator with kernel `momentumKernel B L`. -/
theorem momentumBoxOperator_eq_integralOperator (hB : 0 < B) (hL : 0 ≤ L) :
    momentumBoxOperator hB L =
      integralOperator ((memLp_momentumKernel hB hL).toLp (momentumKernel B L)) := by
  rw [← adjoint_boxCutoff_comp, boxCutoff_eq_integralOperator,
    adjoint_integralOperator_comp_integralOperator]
  congr 1
  ext1
  exact (compKernel_adjointKernel_boxCutoffKernel_ae_eq hB hL).trans
    (memLp_momentumKernel hB hL).coeFn_toLp.symm

/-- The Hilbert-Schmidt norm of `1_S T_L 1_{S'}` is the `L²` norm of the kernel of `T_L` on
`S × S'`, see equations (4.23) and (5.5) of the thesis. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_momentumBoxOperator (hB : 0 < B) (hL : 0 ≤ L)
    {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L momentumBoxOperator hB L ∘L
        Lp.indicatorCLM ℂ 2 volume hS').eSchattenNorm 2 ^ 2 =
      ∫⁻ x in S, ∫⁻ y in S', ‖momentumKernel B L (x, y)‖ₑ ^ 2 := by
  rw [momentumBoxOperator_eq_integralOperator hB hL]
  exact eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM' hS hS'
    (memLp_momentumKernel hB hL)

end EnhancedAreaLaws
