/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.SchmidtBasis

/-!
# Schatten-von Neumann (quasi-)norms

For a continuous linear map `T` and `p ∈ (0, ∞)`, the *Schatten `p`-norm* of `T` is the `ℓᵖ`-norm
of its sequence of approximation numbers (singular values),
`‖T‖_p = (∑ n, (a_n T) ^ p) ^ (1 / p)`, as an element of `ℝ≥0∞`. It is a norm for `1 ≤ p` and a
quasi-norm for `p < 1`. For `p = ∞` it is the operator norm. The operators with finite Schatten
`p`-norm form the Schatten-von Neumann class `𝔖_p`; `𝔖₁` is the trace class and `𝔖₂` the
Hilbert-Schmidt class.

## Main definitions

* `ContinuousLinearMap.eSchattenNorm T p`: the Schatten `p`-(quasi-)norm of `T`, in `ℝ≥0∞`.

## Main statements

* `ContinuousLinearMap.eSchattenNorm_comp_le_left`,
  `ContinuousLinearMap.eSchattenNorm_comp_le_right`: the ideal property
  `‖S ∘ T‖_p ≤ ‖S‖ * ‖T‖_p` and `‖S ∘ T‖_p ≤ ‖S‖_p * ‖T‖`.
* `ContinuousLinearMap.eSchattenNorm_adjoint`: `‖T†‖_p = ‖T‖_p`.
* `ContinuousLinearMap.IsSchmidtBasis.eSchattenNorm_rpow`: for a compact operator `T` with Schmidt
  basis `b`, `‖T‖_p ^ p = ∑ i, ‖T (b i)‖ ^ p`.
* `ContinuousLinearMap.isCompactOperator_of_eSchattenNorm_ne_top`: operators with finite Schatten
  norm are compact.
* `ContinuousLinearMap.tsum_approxNumber_add_rpow_le`: a quasi-triangle inequality with constant
  `2`, valid for all exponents.

## Implementation notes

The definition follows `MeasureTheory.eLpNorm`: the exponent is a term of `ℝ≥0∞`, the value is a
term of `ℝ≥0∞`, and the junk value for `p = 0` is `0`.

The Schatten norm is defined via approximation numbers and therefore makes sense for operators
between arbitrary normed spaces. On Hilbert spaces it coincides with the usual definition through
the eigenvalues of `|T|`, see `ContinuousLinearMap.IsSchmidtBasis.eSchattenNorm_rpow`.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology

namespace ContinuousLinearMap

section NormedSpace

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The Schatten `p`-(quasi-)norm of a continuous linear map `T`, as an element of `ℝ≥0∞`: the
`ℓᵖ`-norm of the sequence of approximation numbers of `T`. For `p = ∞` it is the operator norm,
and for `p = 0` it is `0`. -/
noncomputable def eSchattenNorm (T : E →L[𝕜] F) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 then 0 else if p = ∞ then ‖T‖ₑ
  else (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal)

variable {T : E →L[𝕜] F} {p : ℝ≥0∞}

@[simp]
theorem eSchattenNorm_exponent_zero (T : E →L[𝕜] F) : T.eSchattenNorm 0 = 0 := by
  simp [eSchattenNorm]

@[simp]
theorem eSchattenNorm_exponent_top (T : E →L[𝕜] F) : T.eSchattenNorm ∞ = ‖T‖ₑ := by
  simp [eSchattenNorm]

theorem eSchattenNorm_eq (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    T.eSchattenNorm p = (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  simp [eSchattenNorm, hp₀, hp]

/-- The `p`-th power of the Schatten `p`-norm is the sum of the `p`-th powers of the approximation
numbers. -/
theorem eSchattenNorm_rpow (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    T.eSchattenNorm p ^ p.toReal = ∑' n, (T.approxNumber n : ℝ≥0∞) ^ p.toReal := by
  have h : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eSchattenNorm_eq hp₀ hp, ← ENNReal.rpow_mul, one_div_mul_cancel h.ne', ENNReal.rpow_one]

theorem eSchattenNorm_ne_top_iff (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    T.eSchattenNorm p ≠ ∞ ↔ ∑' n, (T.approxNumber n : ℝ≥0∞) ^ p.toReal ≠ ∞ := by
  have h : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [← eSchattenNorm_rpow hp₀ hp, ne_eq, ne_eq, ENNReal.rpow_eq_top_iff_of_pos h]

/-- A monotonicity principle: a pointwise bound on approximation numbers yields a bound on Schatten
norms. -/
theorem eSchattenNorm_le_mul_of_approxNumber_le {E' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {S : E' →L[𝕜] G} {c : ℝ≥0}
    (h : ∀ n, S.approxNumber n ≤ c * T.approxNumber n) (p : ℝ≥0∞) :
    S.eSchattenNorm p ≤ c * T.eSchattenNorm p := by
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  obtain rfl | hp := eq_or_ne p ∞
  · simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.mpr (h 0)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eSchattenNorm_eq hp₀ hp, eSchattenNorm_eq hp₀ hp]
  calc (∑' n, (S.approxNumber n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal)
      ≤ (∑' n, ((c : ℝ≥0∞) * T.approxNumber n) ^ p.toReal) ^ (1 / p.toReal) := by
        gcongr with n
        exact_mod_cast h n
    _ = c * (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one]

/-- The ideal property of Schatten norms (composition on the left). -/
theorem eSchattenNorm_comp_le_left (S : F →L[𝕜] G) (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (S ∘L T).eSchattenNorm p ≤ ‖S‖ₑ * T.eSchattenNorm p := by
  simpa [eNorm_eq_nnNorm] using
    eSchattenNorm_le_mul_of_approxNumber_le (approxNumber_comp_le_left S T) p

/-- The ideal property of Schatten norms (composition on the right). -/
theorem eSchattenNorm_comp_le_right (S : F →L[𝕜] G) (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (S ∘L T).eSchattenNorm p ≤ S.eSchattenNorm p * ‖T‖ₑ := by
  rw [mul_comm]
  simpa [eNorm_eq_nnNorm] using eSchattenNorm_le_mul_of_approxNumber_le (T := S) (S := S ∘L T)
    (fun n ↦ by rw [mul_comm]; exact approxNumber_comp_le_right S T n) p

@[simp]
theorem eSchattenNorm_zero_map (p : ℝ≥0∞) : (0 : E →L[𝕜] F).eSchattenNorm p = 0 := by
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  obtain rfl | hp := eq_or_ne p ∞
  · simp
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eSchattenNorm_eq hp₀ hp]
  simp only [approxNumber_zero_map, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hpos, tsum_zero]
  exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)

@[simp]
theorem eSchattenNorm_neg (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (-T).eSchattenNorm p = T.eSchattenNorm p := by
  simp [eSchattenNorm]

theorem eSchattenNorm_smul (c : 𝕜) (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (c • T).eSchattenNorm p = ‖c‖ₑ * T.eSchattenNorm p := by
  refine le_antisymm ?_ ?_
  · simpa [eNorm_eq_nnNorm] using eSchattenNorm_le_mul_of_approxNumber_le (T := T) (S := c • T)
      (fun n ↦ (approxNumber_smul c T n).le) p
  · obtain rfl | hc := eq_or_ne c 0
    · simp
    have h := eSchattenNorm_le_mul_of_approxNumber_le (T := c • T) (S := T) (c := ‖c‖₊⁻¹)
      (fun n ↦ by rw [approxNumber_smul, inv_mul_cancel_left₀ (by simpa using hc)]) p
    calc ‖c‖ₑ * T.eSchattenNorm p ≤ ‖c‖ₑ * ((‖c‖₊⁻¹ : ℝ≥0) * (c • T).eSchattenNorm p) := by gcongr
      _ = (c • T).eSchattenNorm p := by
        rw [← mul_assoc, eNorm_eq_nnNorm, ← ENNReal.coe_mul,
          mul_inv_cancel₀ (by simpa using hc), ENNReal.coe_one, one_mul]

/-- The operator norm is dominated by every Schatten norm. -/
theorem eNorm_le_eSchattenNorm (T : E →L[𝕜] F) (hp₀ : p ≠ 0) : ‖T‖ₑ ≤ T.eSchattenNorm p := by
  obtain rfl | hp := eq_or_ne p ∞
  · simp
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eSchattenNorm_eq hp₀ hp]
  calc ‖T‖ₑ = ((T.approxNumber 0 : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one, approxNumber_zero,
          eNorm_eq_nnNorm]
    _ ≤ (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
        gcongr
        exact le_tsum (fun n ↦ (T.approxNumber n : ℝ≥0∞) ^ p.toReal) 0

/-- If the Schatten `p`-norm of `T` is finite for some `p < ∞`, then the approximation numbers of
`T` tend to zero. -/
theorem tendsto_approxNumber_of_eSchattenNorm_ne_top (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (h : T.eSchattenNorm p ≠ ∞) : Tendsto T.approxNumber atTop (𝓝 0) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top ((eSchattenNorm_ne_top_iff hp₀ hp).mp h)
  refine tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩
  have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) ^ p.toReal :=
    ENNReal.rpow_pos (by exact_mod_cast hε) ENNReal.coe_ne_top
  filter_upwards [h1.eventually (gt_mem_nhds hε')] with n hn
  exact_mod_cast (ENNReal.rpow_lt_rpow_iff hpos).mp hn

/-- A quasi-triangle inequality for the sums of powers of approximation numbers, with constant
`2`. It holds for all exponents `p > 0`, but is not sharp. -/
theorem tsum_approxNumber_add_rpow_le (S T : E →L[𝕜] F) {r : ℝ} (hr : 0 ≤ r) :
    ∑' n, ((S + T).approxNumber n : ℝ≥0∞) ^ r ≤
      2 * ∑' n, ((S.approxNumber n : ℝ≥0∞) + T.approxNumber n) ^ r := by
  have h : ∀ n, (S + T).approxNumber (2 * n) ≤ S.approxNumber n + T.approxNumber n := fun n ↦ by
    rw [two_mul]
    exact approxNumber_add_le S T n n
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable, two_mul]
  gcongr with n n
  · exact_mod_cast h n
  · exact_mod_cast ((S + T).antitone_approxNumber (Nat.le_succ _)).trans (h n)

end NormedSpace

section Hilbert

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {p : ℝ≥0∞}

/-- The adjoint has the same Schatten norms. -/
@[simp]
theorem eSchattenNorm_adjoint (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (T†).eSchattenNorm p = T.eSchattenNorm p := by
  simp [eSchattenNorm]

omit [CompleteSpace E] in
/-- Operators with finite Schatten `p`-norm, `p < ∞`, are compact. -/
theorem isCompactOperator_of_eSchattenNorm_ne_top (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (h : T.eSchattenNorm p ≠ ∞) : IsCompactOperator T :=
  isCompactOperator_of_tendsto_approxNumber (tendsto_approxNumber_of_eSchattenNorm_ne_top hp₀ hp h)

/-- For a compact operator `T` with Schmidt basis `b`, the `p`-th power of the Schatten `p`-norm of
`T` is the sum of the `p`-th powers of the norms `‖T (b i)‖`. -/
theorem IsSchmidtBasis.eSchattenNorm_rpow {b : HilbertBasis ι 𝕜 E} (hb : T.IsSchmidtBasis b)
    (hT : IsCompactOperator T) (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    T.eSchattenNorm p ^ p.toReal = ∑' i, ‖T (b i)‖ₑ ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [ContinuousLinearMap.eSchattenNorm_rpow hp₀ hp]
  exact hb.tsum_comp_approxNumber hT (f := fun x ↦ (x : ℝ≥0∞) ^ p.toReal)
    (by simp [ENNReal.zero_rpow_of_pos hpos])

end Hilbert

end ContinuousLinearMap
