/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Defs

/-!
# Singular values and Schatten norms of `T† ∘L T`

The singular values of `T† ∘L T` are the squares of the singular values of `T`. Consequently
`‖T† ∘L T‖_p = ‖T‖_{2p} ^ 2` for all Schatten norms. For example, the trace norm of `T† ∘L T` is
the square of the Hilbert-Schmidt norm of `T`.

## Main statements

* `IsCompactOperator.adjoint`: the adjoint of a compact operator is compact.
* `ContinuousLinearMap.isCompactOperator_adjoint_comp_self_iff`: `T† ∘L T` is compact if and only
  if `T` is compact.
* `ContinuousLinearMap.approxNumber_adjoint_comp_self`: for compact `T`,
  `(T† ∘L T).approxNumber n = T.approxNumber n ^ 2`.
* `ContinuousLinearMap.eSchattenNorm_adjoint_comp_self`:
  `(T† ∘L T).eSchattenNorm p = T.eSchattenNorm (2 * p) ^ 2`.
* `ContinuousLinearMap.eSchattenNorm_self_comp_adjoint`:
  `(T ∘L T†).eSchattenNorm p = T.eSchattenNorm (2 * p) ^ 2`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}

theorem IsSchmidtBasis.nnNorm_adjoint_comp_self_apply (hb : T.IsSchmidtBasis b) (i : ι) :
    ‖(T† ∘L T) (b i)‖₊ = ‖T (b i)‖₊ ^ 2 := by
  rw [hb.adjoint_comp_self_apply, nnNorm_smul, ← NNReal.coe_inj]
  simp [b.orthonormal.1 i]

/-- A Schmidt basis for `T` is a Schmidt basis for `T† ∘L T`. -/
theorem IsSchmidtBasis.adjoint_comp_self (hb : T.IsSchmidtBasis b) :
    (T† ∘L T).IsSchmidtBasis b := fun i j hij ↦ by
  change ⟪(T† ∘L T) (b i), (T† ∘L T) (b j)⟫_𝕜 = 0
  rw [hb.adjoint_comp_self_apply, hb.adjoint_comp_self_apply, inner_smul_left, inner_smul_right,
    b.orthonormal.2 hij, mul_zero, mul_zero]

/-- The adjoint of a compact operator between Hilbert spaces is compact (Schauder's theorem). -/
theorem _root_.IsCompactOperator.adjoint (hT : IsCompactOperator T) : IsCompactOperator (T†) :=
  isCompactOperator_of_tendsto_approxNumber
    ((funext (approxNumber_adjoint T)) ▸ hT.tendsto_approxNumber)

/-- `T† ∘L T` is compact if and only if `T` is compact. -/
theorem isCompactOperator_adjoint_comp_self_iff :
    IsCompactOperator (T† ∘L T) ↔ IsCompactOperator T := by
  refine ⟨fun hS ↦ ?_, fun hT ↦ hT.clm_comp (T†)⟩
  obtain ⟨w, b, hb⟩ := exists_isSchmidtBasis_of_isCompactOperator_adjoint_comp_self hS
  refine isCompactOperator_of_tendsto_approxNumber ?_
  refine tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩
  set t : ℝ≥0 := ε / 2 with ht_def
  have ht : 0 < t := half_pos hε
  have hfin : {i | t < ‖T (b i)‖₊}.Finite := by
    refine (hb.adjoint_comp_self.finite_setOf_lt_nnNorm_apply hS (pow_pos ht 2)).subset ?_
    intro i hi
    change t ^ 2 < ‖(T† ∘L T) (b i)‖₊
    rw [hb.nnNorm_adjoint_comp_self_apply]
    gcongr
    exact hi
  have hle : T.approxNumber hfin.toFinset.card ≤ t :=
    hb.approxNumber_card_le fun i hi ↦ by simpa using hi
  exact eventually_atTop.mpr ⟨hfin.toFinset.card, fun n hn ↦
    ((T.antitone_approxNumber hn).trans hle).trans_lt (NNReal.half_lt_self hε.ne')⟩

/-- The singular values of `T† ∘L T` are the squares of the singular values of `T`. -/
theorem IsSchmidtBasis.approxNumber_adjoint_comp_self (hb : T.IsSchmidtBasis b) (n : ℕ) :
    (T† ∘L T).approxNumber n = T.approxNumber n ^ 2 := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [hb.adjoint_comp_self.lt_approxNumber_iff, ← NNReal.sqrt_lt_sqrt, NNReal.sqrt_sq,
    hb.lt_approxNumber_iff]
  have h : {i | t < ‖(T† ∘L T) (b i)‖₊} = {i | NNReal.sqrt t < ‖T (b i)‖₊} := by
    ext i
    change t < ‖(T† ∘L T) (b i)‖₊ ↔ NNReal.sqrt t < ‖T (b i)‖₊
    rw [hb.nnNorm_adjoint_comp_self_apply, ← NNReal.sqrt_lt_sqrt, NNReal.sqrt_sq]
  rw [h]

/-- For a compact operator `T`, the singular values of `T† ∘L T` are the squares of the singular
values of `T`. -/
theorem approxNumber_adjoint_comp_self (hT : IsCompactOperator T) (n : ℕ) :
    (T† ∘L T).approxNumber n = T.approxNumber n ^ 2 := by
  obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
  exact hb.approxNumber_adjoint_comp_self n

omit [CompleteSpace E] in
/-- A non-compact operator has infinite Schatten `p`-norm for `0 < p < ∞`. -/
theorem eSchattenNorm_eq_top_of_not_isCompactOperator {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hT : ¬IsCompactOperator T) : T.eSchattenNorm p = ∞ := by
  by_contra h
  exact hT (isCompactOperator_of_eSchattenNorm_ne_top hp₀ hp h)

/-- The Schatten `p`-norm of `T† ∘L T` is the square of the Schatten `2 p`-norm of `T`. -/
theorem eSchattenNorm_adjoint_comp_self (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (T† ∘L T).eSchattenNorm p = T.eSchattenNorm (2 * p) ^ 2 := by
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  obtain rfl | hp := eq_or_ne p ∞
  · have h : ‖T† ∘L T‖₊ = ‖T‖₊ ^ 2 := by
      rw [← NNReal.coe_inj]
      simpa [sq] using T.norm_adjoint_comp_self
    simp [eNorm_eq_nnNorm, h]
  have h2p₀ : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp₀
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  by_cases hT : IsCompactOperator T
  · have h : (T† ∘L T).eSchattenNorm p ^ p.toReal = (T.eSchattenNorm (2 * p) ^ 2) ^ p.toReal := by
      rw [eSchattenNorm_rpow hp₀ hp, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (2 : ℝ) * p.toReal = (2 * p).toReal by simp, eSchattenNorm_rpow h2p₀ h2p]
      refine tsum_congr fun n ↦ ?_
      rw [approxNumber_adjoint_comp_self hT, ENNReal.coe_pow, ← ENNReal.rpow_two,
        ← ENNReal.rpow_mul]
      simp
    exact (ENNReal.rpow_left_injective hpos.ne') h
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp
      (mt isCompactOperator_adjoint_comp_self_iff.mp hT),
      eSchattenNorm_eq_top_of_not_isCompactOperator h2p₀ h2p hT]
    simp

/-- The Schatten `p`-norm of `T ∘L T†` is the square of the Schatten `2 p`-norm of `T`. -/
theorem eSchattenNorm_self_comp_adjoint (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (T ∘L T†).eSchattenNorm p = T.eSchattenNorm (2 * p) ^ 2 := by
  simpa using (T†).eSchattenNorm_adjoint_comp_self p

/-- The trace norm of `T† ∘L T` is the square of the Hilbert-Schmidt norm of `T`. -/
theorem eSchattenNorm_one_adjoint_comp_self (T : E →L[𝕜] F) :
    (T† ∘L T).eSchattenNorm 1 = T.eSchattenNorm 2 ^ 2 := by
  simpa using T.eSchattenNorm_adjoint_comp_self 1

end ContinuousLinearMap
