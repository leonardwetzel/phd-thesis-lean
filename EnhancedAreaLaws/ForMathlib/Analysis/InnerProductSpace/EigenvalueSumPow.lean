/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceClass

/-!
# The traces of `(A (1 - A)) ^ J` and `A (A (1 - A)) ^ J`

Let `A` be a self-adjoint trace class operator on a Hilbert space. We express the traces of the
operators `(A (1 - A)) ^ J`, `J ≥ 1`, and `A (A (1 - A)) ^ J`, `J ≥ 0`, as sums over the
eigenvalues `μ` of `A`, counted with multiplicity:
`tr (A (1 - A)) ^ J = ∑ (μ (1 - μ)) ^ J` and `tr A (A (1 - A)) ^ J = ∑ μ (μ (1 - μ)) ^ J`.
Products and powers of operators are taken in the ring `E →L[𝕜] E`, i.e. the product is the
composition and `1` is the identity. The sums over the eigenvalues are
`ContinuousLinearMap.eigenvalueSum`, for real-valued functions.

Every polynomial `p` with `p 0 = 0` is a linear combination of the polynomials
`(t (1 - t)) ^ J`, `J ≥ 1`, and `t (t (1 - t)) ^ J`, `J ≥ 0`. In this way the trace of `p(A)` is
reduced to the traces which are computed here.

## Main statements

* `ContinuousLinearMap.eigenvalueSum_coe`: the eigenvalue sum of a real-valued function `g`,
  considered as a `𝕜`-valued function, is the eigenvalue sum of `g`, considered as an element of
  `𝕜`. No summability is required.
* `ContinuousLinearMap.trace_eq_coe_eigenvalueSum_of_apply_eq`: if a trace class operator `B` acts
  on the eigenvectors of a compact self-adjoint operator `A` as a real-valued function `g` of the
  eigenvalue, where `g 0 = 0`, then the trace of `B` is the eigenvalue sum of `g`.
* `ContinuousLinearMap.eSchattenNorm_one_mul_one_sub_pow_ne_top`,
  `ContinuousLinearMap.eSchattenNorm_one_mul_mul_one_sub_pow_ne_top`: if `A` is trace class, then
  so are `(A (1 - A)) ^ J` for `J ≠ 0` and `A (A (1 - A)) ^ J`.
* `ContinuousLinearMap.trace_mul_one_sub_pow`: `tr (A (1 - A)) ^ J = ∑ (μ (1 - μ)) ^ J` for
  `J ≠ 0`.
* `ContinuousLinearMap.trace_mul_mul_one_sub_pow`: `tr A (A (1 - A)) ^ J = ∑ μ (μ (1 - μ)) ^ J`.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →L[𝕜] E}

/-- The eigenvalue sum of a real-valued function, considered as a `𝕜`-valued function. -/
theorem eigenvalueSum_coe (A : E →L[𝕜] E) (g : ℝ → ℝ) :
    A.eigenvalueSum (fun t ↦ ((g t : ℝ) : 𝕜)) = ((A.eigenvalueSum g : ℝ) : 𝕜) := by
  simp only [eigenvalueSum, RCLike.ofReal_tsum]
  exact tsum_congr fun μ ↦ by simp

/-- The operator `A (1 - A)` multiplies an eigenvector of `A` with eigenvalue `μ` by
`μ (1 - μ)`. -/
private theorem mul_one_sub_apply {x : E} {μ : 𝕜} (hx : A x = μ • x) :
    (A * (1 - A)) x = (μ * (1 - μ)) • x := by
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub, hx, map_smul, hx, smul_smul,
    ← sub_smul, mul_one_sub]

/-- The operator `(A (1 - A)) ^ J` multiplies an eigenvector of `A` with eigenvalue `μ` by
`(μ (1 - μ)) ^ J`. -/
private theorem mul_one_sub_pow_apply {x : E} {μ : 𝕜} (hx : A x = μ • x) (J : ℕ) :
    ((A * (1 - A)) ^ J) x = (μ * (1 - μ)) ^ J • x := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_one_sub_apply hx, map_smul, ih, smul_smul, pow_succ']

/-- If `A` is a trace class operator, then so is `A (A (1 - A)) ^ J`. -/
theorem eSchattenNorm_one_mul_mul_one_sub_pow_ne_top (h1 : A.eSchattenNorm 1 ≠ ∞) (J : ℕ) :
    (A * (A * (1 - A)) ^ J).eSchattenNorm 1 ≠ ∞ :=
  ((eSchattenNorm_comp_le_right A _ 1).trans_lt (ENNReal.mul_lt_top h1.lt_top eNorm_lt_top)).ne

/-- If `A` is a trace class operator, then so is `(A (1 - A)) ^ J` for `J ≠ 0`. -/
theorem eSchattenNorm_one_mul_one_sub_pow_ne_top (h1 : A.eSchattenNorm 1 ≠ ∞) {J : ℕ}
    (hJ : J ≠ 0) : ((A * (1 - A)) ^ J).eSchattenNorm 1 ≠ ∞ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  -- `(A (1 - A)) ^ (n + 1) = A ((1 - A) (A (1 - A)) ^ n)`, and the trace class is an ideal.
  rw [pow_succ', mul_assoc]
  exact ((eSchattenNorm_comp_le_right A _ 1).trans_lt
    (ENNReal.mul_lt_top h1.lt_top eNorm_lt_top)).ne

variable [CompleteSpace E]

/-- A version of `ContinuousLinearMap.trace_eq_eigenvalueSum_of_apply_eq` for a real-valued
function: if `B` is a trace class operator which acts on the eigenvectors of a compact self-adjoint
operator `A` as a real-valued function `g` of the eigenvalue, where `g 0 = 0`, then the trace of
`B` is the sum of `g μ` over the eigenvalues `μ` of `A`, counted with multiplicity. -/
theorem trace_eq_coe_eigenvalueSum_of_apply_eq (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {B : E →L[𝕜] E} {g : ℝ → ℝ} (hg : g 0 = 0)
    (hB : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → B x = ((g μ : ℝ) : 𝕜) • x)
    (hB1 : B.eSchattenNorm 1 ≠ ∞) : B.trace = ((A.eigenvalueSum g : ℝ) : 𝕜) := by
  rw [← eigenvalueSum_coe]
  exact trace_eq_eigenvalueSum_of_apply_eq hA hc (g := fun t ↦ ((g t : ℝ) : 𝕜)) (by simp [hg]) hB
    hB1

/-- `tr (A (1 - A)) ^ J = ∑ (μ (1 - μ)) ^ J` for a self-adjoint trace class operator `A` and
`J ≠ 0`, where the sum is over the eigenvalues `μ` of `A`, counted with multiplicity. -/
theorem trace_mul_one_sub_pow (hA : IsSelfAdjoint A) (h1 : A.eSchattenNorm 1 ≠ ∞) {J : ℕ}
    (hJ : J ≠ 0) :
    ((A * (1 - A)) ^ J).trace = ((A.eigenvalueSum fun t : ℝ ↦ (t * (1 - t)) ^ J : ℝ) : 𝕜) := by
  refine trace_eq_coe_eigenvalueSum_of_apply_eq hA
    (isCompactOperator_of_eSchattenNorm_ne_top one_ne_zero ENNReal.one_ne_top h1) (by simp [hJ])
    (fun x μ hx ↦ ?_) (eSchattenNorm_one_mul_one_sub_pow_ne_top h1 hJ)
  rw [mul_one_sub_pow_apply hx, RCLike.ofReal_pow, RCLike.ofReal_mul, RCLike.ofReal_sub,
    RCLike.ofReal_one]

/-- `tr A (A (1 - A)) ^ J = ∑ μ (μ (1 - μ)) ^ J` for a self-adjoint trace class operator `A`,
where the sum is over the eigenvalues `μ` of `A`, counted with multiplicity. -/
theorem trace_mul_mul_one_sub_pow (hA : IsSelfAdjoint A) (h1 : A.eSchattenNorm 1 ≠ ∞) (J : ℕ) :
    (A * (A * (1 - A)) ^ J).trace =
      ((A.eigenvalueSum fun t : ℝ ↦ t * (t * (1 - t)) ^ J : ℝ) : 𝕜) := by
  refine trace_eq_coe_eigenvalueSum_of_apply_eq hA
    (isCompactOperator_of_eSchattenNorm_ne_top one_ne_zero ENNReal.one_ne_top h1) (by simp)
    (fun x μ hx ↦ ?_) (eSchattenNorm_one_mul_mul_one_sub_pow_ne_top h1 J)
  rw [mul_apply_eq_comp, mul_one_sub_pow_apply hx, map_smul, hx, smul_smul, mul_comm _ (μ : 𝕜),
    RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_one]

end ContinuousLinearMap
