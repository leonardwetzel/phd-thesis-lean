/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.Normed.Operator.ApproxNumber

/-!
# Approximation numbers of operators between Hilbert spaces

For operators between Hilbert spaces the approximation numbers
`ContinuousLinearMap.approxNumber` are the singular values. This file contains the facts about
them which use the Hilbert space structure but no spectral theory.

## Main statements

* `ContinuousLinearMap.approxNumber_adjoint`: `T†` and `T` have the same approximation numbers.
* `IsCompactOperator.tendsto_approxNumber`: the approximation numbers of a compact operator between
  Hilbert spaces tend to zero.
* `ContinuousLinearMap.tendsto_approxNumber_iff_isCompactOperator`: an operator between Hilbert
  spaces is compact if and only if its approximation numbers tend to zero.
-/

public section

open scoped NNReal InnerProductSpace InnerProduct
open Filter Topology Module

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The adjoint of an operator of rank at most `n` has rank at most `n`. -/
theorem rank_adjoint_le_natCast {n : ℕ} {R : E →L[𝕜] F} (hR : (R : E →ₗ[𝕜] F).rank ≤ n) :
    ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E).rank ≤ n := by
  have := LinearMap.finiteDimensional_range_of_rank_le_natCast hR
  set K : Submodule 𝕜 E := (LinearMap.ker (R : E →ₗ[𝕜] F))ᗮ with hK
  let g : K →ₗ[𝕜] LinearMap.range (R : E →ₗ[𝕜] F) := (R : E →ₗ[𝕜] F).rangeRestrict.domRestrict K
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx0 : (x : E) ∈ LinearMap.ker (R : E →ₗ[𝕜] F) := congrArg Subtype.val hx
    have : (x : E) ∈ (LinearMap.ker (R : E →ₗ[𝕜] F)) ⊓ K := ⟨hx0, x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot] at this
    exact Subtype.ext ((Submodule.mem_bot 𝕜).mp this)
  have hKfin : FiniteDimensional 𝕜 K := .of_injective g hg
  have h1 : finrank 𝕜 K ≤ n := (LinearMap.finrank_le_finrank_of_injective hg).trans
    (LinearMap.finrank_range_le_of_rank_le_natCast hR)
  have h2 : LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E) ≤ K := by
    rintro _ ⟨y, rfl⟩
    rw [hK, Submodule.mem_orthogonal]
    intro x hx
    have hx0 : R x = 0 := hx
    simp [adjoint_inner_right, hx0]
  have := Submodule.finiteDimensional_of_le h2
  exact LinearMap.rank_le_natCast_of_finrank_range_le ((Submodule.finrank_mono h2).trans h1)

private theorem approxNumber_adjoint_le (T : E →L[𝕜] F) (n : ℕ) :
    (T†).approxNumber n ≤ T.approxNumber n := by
  refine le_approxNumber fun R hR ↦ ?_
  calc (T†).approxNumber n ≤ ‖T† - R†‖₊ := approxNumber_le_nnNorm_sub (rank_adjoint_le_natCast hR)
    _ = ‖T - R‖₊ := by rw [← map_sub, LinearIsometryEquiv.nnNorm_map]

/-- The adjoint of an operator between Hilbert spaces has the same approximation numbers. -/
@[simp]
theorem approxNumber_adjoint (T : E →L[𝕜] F) (n : ℕ) : (T†).approxNumber n = T.approxNumber n :=
  le_antisymm (approxNumber_adjoint_le T n) (by simpa using approxNumber_adjoint_le (T†) n)

omit [CompleteSpace E] [CompleteSpace F] in
/-- If `T` is bounded by `c` on the orthogonal complement of finitely many vectors `b i`, `i ∈ J`,
then the `#J`-th approximation number of `T` is at most `c`. -/
theorem approxNumber_card_le_of_forall_inner_eq_zero {ι : Type*} (b : ι → E) {T : E →L[𝕜] F}
    {J : Finset ι} {c : ℝ≥0}
    (h : ∀ x : E, (∀ i ∈ J, ⟪b i, x⟫_𝕜 = 0) → ‖T x‖₊ ≤ c * ‖x‖₊) : T.approxNumber J.card ≤ c := by
  classical
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (J.image b : Set E)
  have hW : FiniteDimensional 𝕜 W := FiniteDimensional.span_finset 𝕜 _
  have hrankP : ((W.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E).rank ≤ J.card := by
    have hrange : LinearMap.range ((W.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤ W := by
      rintro _ ⟨y, rfl⟩
      exact Submodule.starProjection_apply_mem W y
    calc ((W.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E).rank
        ≤ Module.rank 𝕜 W := Submodule.rank_mono hrange
      _ ≤ (J.image b).card := rank_span_finset_le _
      _ ≤ J.card := by exact_mod_cast Finset.card_image_le
  have hrank : ((T ∘L W.starProjection : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ J.card :=
    LinearMap.rank_comp_le_natCast_of_right hrankP _
  refine (approxNumber_le_nnNorm_sub hrank).trans (opNNNorm_le_bound _ c fun x ↦ ?_)
  set y := x - W.starProjection x with hy
  have hyW : y ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have h0 : ∀ i ∈ J, ⟪b i, y⟫_𝕜 = 0 := fun i hi ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hi))) hyW
  have h2 : ‖y‖ ≤ ‖x‖ := by
    rw [hy, Submodule.starProjection_minimal]
    simpa using ciInf_le (f := fun w : W ↦ ‖x - w‖) ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩ 0
  calc ‖(T - T ∘L W.starProjection) x‖₊ = ‖T y‖₊ := by simp [hy]
    _ ≤ c * ‖y‖₊ := h y h0
    _ ≤ c * ‖x‖₊ := by gcongr; exact_mod_cast h2

end ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The approximation numbers of a compact operator between Hilbert spaces tend to zero: compact
operators are norm limits of finite rank operators. -/
theorem IsCompactOperator.tendsto_approxNumber {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    Tendsto T.approxNumber atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩
  suffices h : ∃ N, T.approxNumber N < ε by
    obtain ⟨N, hN⟩ := h
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ (T.antitone_approxNumber hn).trans_lt hN⟩
  set δ : ℝ := ε / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hT.isCompact_closure_image_closedBall 1
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact hK hδ
  let W : Submodule 𝕜 F := Submodule.span 𝕜 t
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 ht
  have hrange : LinearMap.range ((W.starProjection : F →L[𝕜] F) : F →ₗ[𝕜] F) ≤ W := by
    rintro _ ⟨y, rfl⟩
    exact Submodule.starProjection_apply_mem W y
  have := Submodule.finiteDimensional_of_le hrange
  have hrank : ((W.starProjection ∘L T : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ finrank 𝕜 W :=
    LinearMap.rank_comp_le_natCast_of_left _
      (LinearMap.rank_le_natCast_of_finrank_range_le (Submodule.finrank_mono hrange))
  have hbound : ‖T - W.starProjection ∘L T‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le fun x hx ↦ ?_
    have hTx : T x ∈ closure (T '' Metric.closedBall 0 1) :=
      subset_closure ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hTx)
    calc ‖(T - W.starProjection ∘L T) x‖ = ‖T x - W.starProjection (T x)‖ := by simp
      _ = ⨅ w : W, ‖T x - w‖ := Submodule.starProjection_minimal _
      _ ≤ ‖T x - (⟨y, Submodule.subset_span hy⟩ : W)‖ :=
        ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩ _
      _ ≤ δ := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hxy).le
  refine ⟨finrank 𝕜 W, (ContinuousLinearMap.approxNumber_le_nnNorm_sub hrank).trans_lt ?_⟩
  rw [← NNReal.coe_lt_coe, coe_nnNorm]
  exact hbound.trans_lt (by rw [hδ_def]; exact half_lt_self (by positivity))

omit [CompleteSpace E] in
/-- An operator between Hilbert spaces is compact if and only if its approximation numbers tend to
zero. -/
theorem ContinuousLinearMap.tendsto_approxNumber_iff_isCompactOperator {T : E →L[𝕜] F} :
    Tendsto T.approxNumber atTop (𝓝 0) ↔ IsCompactOperator T :=
  ⟨isCompactOperator_of_tendsto_approxNumber, IsCompactOperator.tendsto_approxNumber⟩
