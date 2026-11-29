/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceClass

/-!
# A characterization of trace class operators

An operator `T` between Hilbert spaces is trace class if and only if
`∑ k, ‖⟪φ k, T (ψ k)⟫‖ < ∞` for all orthonormal families `φ` and `ψ`.

## Main statements

* `ContinuousLinearMap.exists_orthonormal_tsum_eNorm_inner_apply_eq_top`: for a non-compact
  operator `T` there are orthonormal sequences `φ` and `ψ` with `∑ n, ‖⟪φ n, T (ψ n)⟫‖ = ∞`.
* `ContinuousLinearMap.eSchattenNorm_one_ne_top_iff`: the characterization of trace class
  operators.
* `ContinuousLinearMap.eSchattenNorm_one_le_of_forall_orthonormal`: a bound on
  `∑ k, ‖⟪φ k, T (ψ k)⟫‖` which is uniform in the orthonormal families `φ` and `ψ` is a bound on
  the trace norm of `T`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology

namespace ContinuousLinearMap

universe u v

variable {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- If the approximation numbers of `T` are bounded below by `δ`, then `T` is bounded below by `δ`
on some unit vector orthogonal to any given finite set of vectors. -/
private theorem exists_norm_eq_one_le_nnNorm_apply {T : E →L[𝕜] F} {δ : ℝ≥0}
    (hδ : ∀ n, δ < T.approxNumber n) (s : Finset E) :
    ∃ x : E, ‖x‖ = 1 ∧ (∀ v ∈ s, ⟪v, x⟫_𝕜 = 0) ∧ δ ≤ ‖T x‖₊ := by
  by_contra! H
  refine (hδ s.card).not_ge (approxNumber_card_le_of_forall_inner_eq_zero (fun v : E ↦ v)
    fun x hx ↦ ?_)
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have hu : ‖((‖x‖ : 𝕜)⁻¹) • x‖ = 1 := norm_smul_inv_norm hx0
  have h1 := (H _ hu fun v hv ↦ by rw [inner_smul_right, hx v hv, mul_zero]).le
  have hx' : ‖x‖₊ ≠ 0 := by simpa using hx0
  rw [map_smul, nnNorm_smul] at h1
  have h2 : ‖((‖x‖ : 𝕜)⁻¹)‖₊ = ‖x‖₊⁻¹ := by
    rw [← NNReal.coe_inj]
    simp
  rw [h2, inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hx')] at h1
  rwa [mul_comm]

/-- For a non-compact operator `T` between Hilbert spaces there are orthonormal sequences `φ` and
`ψ` such that `∑ n, ‖⟪φ n, T (ψ n)⟫‖ = ∞`. -/
theorem exists_orthonormal_tsum_eNorm_inner_apply_eq_top {T : E →L[𝕜] F}
    (hT : ¬IsCompactOperator T) :
    ∃ (φ : ℕ → F) (ψ : ℕ → E), Orthonormal 𝕜 φ ∧ Orthonormal 𝕜 ψ ∧
      ∑' n, ‖⟪φ n, T (ψ n)⟫_𝕜‖ₑ = ∞ := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, δ < T.approxNumber n := by
    by_contra! H
    refine hT (isCompactOperator_of_tendsto_approxNumber
      (tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩))
    obtain ⟨N, hN⟩ := H (ε / 2) (half_pos hε)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦
      ((T.antitone_approxNumber hn).trans hN).trans_lt (NNReal.half_lt_self hε.ne')⟩
  choose pick hpick1 hpick2 hpick3 using exists_norm_eq_one_le_nnNorm_apply hδ
  let S : ℕ → Finset E := fun n ↦
    Nat.rec ∅ (fun _ s ↦ s ∪ {pick s, (T† ∘L T) (pick s)}) n
  have hS : ∀ n, S (n + 1) = S n ∪ {pick (S n), (T† ∘L T) (pick (S n))} := fun n ↦ rfl
  have hmono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    rw [hS]
    exact Finset.subset_union_left
  have hmem : ∀ k n, k < n → pick (S k) ∈ S n ∧ (T† ∘L T) (pick (S k)) ∈ S n := fun k n hkn ↦ by
    have h : S (k + 1) ⊆ S n := hmono (Nat.succ_le_of_lt hkn)
    constructor <;> refine h ?_ <;> rw [hS] <;> simp
  have hψ_lt : ∀ k n, k < n → ⟪pick (S k), pick (S n)⟫_𝕜 = 0 := fun k n hkn ↦
    hpick2 (S n) _ (hmem k n hkn).1
  have hTψ_lt : ∀ k n, k < n → ⟪T (pick (S k)), T (pick (S n))⟫_𝕜 = 0 := fun k n hkn ↦ by
    have h := hpick2 (S n) _ (hmem k n hkn).2
    rwa [coe_comp, Function.comp_apply, adjoint_inner_left] at h
  have hψ : Orthonormal 𝕜 fun n ↦ pick (S n) := ⟨fun n ↦ hpick1 _, fun k n hkn ↦ by
    rcases lt_or_gt_of_ne hkn with h | h
    · exact hψ_lt k n h
    · change ⟪pick (S k), pick (S n)⟫_𝕜 = 0
      rw [← inner_conj_symm, hψ_lt n k h, map_zero]⟩
  have hTψ : ∀ k n, k ≠ n → ⟪T (pick (S k)), T (pick (S n))⟫_𝕜 = 0 := fun k n hkn ↦ by
    rcases lt_or_gt_of_ne hkn with h | h
    · exact hTψ_lt k n h
    · rw [← inner_conj_symm, hTψ_lt n k h, map_zero]
  have hne : ∀ n, ‖T (pick (S n))‖ ≠ 0 := fun n h ↦ by
    have h1 := hpick3 (S n)
    rw [← NNReal.coe_le_coe, coe_nnNorm, h] at h1
    exact hδ0.not_ge (by exact_mod_cast h1)
  refine ⟨fun n ↦ ((‖T (pick (S n))‖ : 𝕜)⁻¹) • T (pick (S n)), fun n ↦ pick (S n),
    ⟨fun n ↦ ?_, fun k n hkn ↦ ?_⟩, hψ, ?_⟩
  · simp [norm_smul, hne n]
  · change ⟪((‖T (pick (S k))‖ : 𝕜)⁻¹) • T (pick (S k)),
      ((‖T (pick (S n))‖ : 𝕜)⁻¹) • T (pick (S n))⟫_𝕜 = 0
    rw [inner_smul_left, inner_smul_right, hTψ k n hkn]
    simp
  · have h : ∀ n, ‖⟪((‖T (pick (S n))‖ : 𝕜)⁻¹) • T (pick (S n)), T (pick (S n))⟫_𝕜‖ₑ =
        ‖T (pick (S n))‖ₑ := fun n ↦ by
      have hne' : (‖T (pick (S n))‖ : 𝕜) ≠ 0 := by simpa using hne n
      have h1 : ⟪((‖T (pick (S n))‖ : 𝕜)⁻¹) • T (pick (S n)), T (pick (S n))⟫_𝕜 =
          (‖T (pick (S n))‖ : 𝕜) := by
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, RCLike.conj_ofReal]
        field_simp
      rw [h1, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      simp
    simp_rw [h]
    refine top_unique ?_
    calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, (δ : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by simpa using hδ0.ne')).symm
      _ ≤ ∑' n, ‖T (pick (S n))‖ₑ := tsum_le_tsum fun n ↦ by
          rw [eNorm_eq_nnNorm]
          exact ENNReal.coe_le_coe.mpr (hpick3 (S n))

/-- An operator `T` between Hilbert spaces is trace class if and only if
`∑ k, ‖⟪φ k, T (ψ k)⟫‖ < ∞` for all orthonormal families `φ` and `ψ`. -/
theorem eSchattenNorm_one_ne_top_iff (T : E →L[𝕜] F) :
    T.eSchattenNorm 1 ≠ ∞ ↔ ∀ (κ : Type u) (φ : κ → F) (ψ : κ → E), Orthonormal 𝕜 φ →
      Orthonormal 𝕜 ψ → ∑' k, ‖⟪φ k, T (ψ k)⟫_𝕜‖ₑ ≠ ∞ := by
  refine ⟨fun h κ φ ψ hφ hψ ↦ ne_top_of_le_ne_top h (T.tsum_eNorm_inner_apply_le hφ hψ),
    fun h ↦ ?_⟩
  by_cases hT : IsCompactOperator T
  · obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
    obtain ⟨φ, hφ, hφ'⟩ := hb.exists_orthonormal_tsum_eNorm_inner_apply_eq hT
    rw [← hφ']
    exact h _ φ (fun i ↦ b i) hφ (b.orthonormal.comp _ Subtype.val_injective)
  · obtain ⟨φ, ψ, hφ, hψ, hsum⟩ := exists_orthonormal_tsum_eNorm_inner_apply_eq_top hT
    refine absurd ?_ (h (ULift.{u} ℕ) (fun n ↦ φ n.down) (fun n ↦ ψ n.down)
      (hφ.comp _ ULift.down_injective) (hψ.comp _ ULift.down_injective))
    rw [← hsum]
    exact Equiv.ulift.tsum_eq fun n ↦ ‖⟪φ n, T (ψ n)⟫_𝕜‖ₑ

/-- If `∑ k, ‖⟪φ k, T (ψ k)⟫‖ ≤ c` for all orthonormal families `φ` and `ψ`, then the trace norm
of `T` is at most `c`. Together with `ContinuousLinearMap.tsum_eNorm_inner_apply_le` this expresses
the trace norm as a supremum over pairs of orthonormal families. -/
theorem eSchattenNorm_one_le_of_forall_orthonormal (T : E →L[𝕜] F) {c : ℝ≥0∞}
    (h : ∀ (κ : Type u) (φ : κ → F) (ψ : κ → E), Orthonormal 𝕜 φ → Orthonormal 𝕜 ψ →
      ∑' k, ‖⟪φ k, T (ψ k)⟫_𝕜‖ₑ ≤ c) : T.eSchattenNorm 1 ≤ c := by
  by_cases hT : IsCompactOperator T
  · obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
    obtain ⟨φ, hφ, hφ'⟩ := hb.exists_orthonormal_tsum_eNorm_inner_apply_eq hT
    rw [← hφ']
    exact h _ φ (fun i ↦ b i) hφ (b.orthonormal.comp _ Subtype.val_injective)
  · obtain ⟨φ, ψ, hφ, hψ, hsum⟩ := exists_orthonormal_tsum_eNorm_inner_apply_eq_top hT
    have h' := h (ULift.{u} ℕ) (fun n ↦ φ n.down) (fun n ↦ ψ n.down)
      (hφ.comp _ ULift.down_injective) (hψ.comp _ ULift.down_injective)
    have hsum' : ∑' k : ULift.{u} ℕ, ‖⟪φ k.down, T (ψ k.down)⟫_𝕜‖ₑ = ∞ :=
      (Equiv.ulift.tsum_eq fun n ↦ ‖⟪φ n, T (ψ n)⟫_𝕜‖ₑ).trans hsum
    rw [hsum', top_le_iff] at h'
    rw [h']
    exact le_top

end ContinuousLinearMap
