/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum
public import EnhancedAreaLaws.Preliminaries.EntropyFunctions

/-!
# Entropies of operators (thesis, Section 2.3)

For an operator `Q` with `0 ≤ Q ≤ 1` on a Hilbert space and `γ > 0`, the thesis considers the
quantity `tr h_γ(Q)`, where `h_γ` is the entropy function of equation (2.65). For
`Q = 1_Λ P 1_Λ`, with `P` a projection, this is the entanglement entropy `S_γ(P, Λ)` of
Definition 2.3.1.

Here `tr h_γ(Q)` is defined as the sum of `h_γ` over the eigenvalues of `Q`, counted with
multiplicity (`ContinuousLinearMap.eigenvalueSum`), with values in `ℝ≥0∞`. For a compact operator
`Q` this is the trace of the operator `h_γ(Q)` defined by the functional calculus; since
`h_γ (0) = 0`, the (possibly infinite-dimensional) kernel of `Q` does not contribute.

## Main definitions

* `EnhancedAreaLaws.operatorEntropy γ Q`: the entropy `tr h_γ(Q)`, as an element of `ℝ≥0∞`.

## Main statements

Lemma 2.3.3 of the thesis, the chain of inequalities (2.71)
`2 tr Q(1 - Q) ≤ S₂ ≤ 4 log 2 tr Q(1 - Q) ≤ S₁ ≤ 4 tr √(Q(1 - Q))`:

* `two_mul_eigenvalueSum_le_operatorEntropy_two`
* `operatorEntropy_two_le`
* `le_operatorEntropy_one`
* `operatorEntropy_one_le`
-/

@[expose] public section

open scoped ENNReal
open Real ContinuousLinearMap

namespace EnhancedAreaLaws

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The entropy `tr h_γ(Q)` of an operator `Q`: the sum of the entropy function `h_γ` over the
eigenvalues of `Q`, counted with multiplicity. For `γ = 1` this is the von Neumann entropy and for
`γ ≠ 1` the `γ`-Rényi entropy. -/
noncomputable def operatorEntropy (γ : ℝ) (Q : E →L[𝕜] E) : ℝ≥0∞ :=
  Q.eigenvalueSum fun x ↦ ENNReal.ofReal (entropyFun γ x)

/-- The first inequality of (2.71): `2 tr Q(1 - Q) ≤ S₂`. -/
theorem two_mul_eigenvalueSum_le_operatorEntropy_two (Q : E →L[𝕜] E) :
    2 * Q.eigenvalueSum (fun x ↦ ENNReal.ofReal (x * (1 - x))) ≤ operatorEntropy 2 Q := by
  rw [← eigenvalueSum_const_mul]
  refine eigenvalueSum_mono fun μ _ ↦ ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (two_mul_le_entropyFun_two μ)

/-- The second inequality of (2.71): `S₂ ≤ 4 log 2 tr Q(1 - Q)` for `0 ≤ Q ≤ 1`. -/
theorem operatorEntropy_two_le {Q : E →L[𝕜] E} (hQ : Q.IsPositive) (hQ' : (1 - Q).IsPositive) :
    operatorEntropy 2 Q ≤
      ENNReal.ofReal (4 * log 2) * Q.eigenvalueSum (fun x ↦ ENNReal.ofReal (x * (1 - x))) := by
  rw [← eigenvalueSum_const_mul]
  refine eigenvalueSum_mono fun μ hμ ↦ ?_
  obtain ⟨hμ₀, hμ₁⟩ := hQ.eigenvalue_mem_Icc hQ' hμ
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (entropyFun_two_le_four_mul_log_two_mul hμ₀ hμ₁)

/-- The third inequality of (2.71): `4 log 2 tr Q(1 - Q) ≤ S₁` for `0 ≤ Q ≤ 1`. -/
theorem le_operatorEntropy_one {Q : E →L[𝕜] E} (hQ : Q.IsPositive) (hQ' : (1 - Q).IsPositive) :
    ENNReal.ofReal (4 * log 2) * Q.eigenvalueSum (fun x ↦ ENNReal.ofReal (x * (1 - x))) ≤
      operatorEntropy 1 Q := by
  rw [← eigenvalueSum_const_mul]
  refine eigenvalueSum_mono fun μ hμ ↦ ?_
  obtain ⟨hμ₀, hμ₁⟩ := hQ.eigenvalue_mem_Icc hQ' hμ
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (four_mul_log_two_mul_le_entropyFun_one hμ₀ hμ₁)

/-- The fourth inequality of (2.71): `S₁ ≤ 4 tr √(Q(1 - Q))`. -/
theorem operatorEntropy_one_le (Q : E →L[𝕜] E) :
    operatorEntropy 1 Q ≤ 4 * Q.eigenvalueSum (fun x ↦ ENNReal.ofReal √(x * (1 - x))) := by
  rw [← eigenvalueSum_const_mul]
  refine eigenvalueSum_mono fun μ _ ↦ ?_
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (entropyFun_one_le_four_mul_sqrt μ)

/-- The von Neumann entropy dominates the 2-Rényi entropy for `0 ≤ Q ≤ 1`. -/
theorem operatorEntropy_two_le_operatorEntropy_one {Q : E →L[𝕜] E} (hQ : Q.IsPositive)
    (hQ' : (1 - Q).IsPositive) : operatorEntropy 2 Q ≤ operatorEntropy 1 Q :=
  (operatorEntropy_two_le hQ hQ').trans (le_operatorEntropy_one hQ hQ')

end EnhancedAreaLaws
