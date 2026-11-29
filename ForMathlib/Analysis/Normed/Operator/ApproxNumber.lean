/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Approximation numbers of continuous linear maps

For a continuous linear map `T : E →L[𝕜] F` between normed spaces, the `n`-th
*approximation number* is the distance from `T` to the operators of rank at most `n`:
`a_n(T) = inf {‖T - R‖ | rank R ≤ n}`.

For operators between Hilbert spaces, `a_n(T)` is the `(n + 1)`-st singular value of `T`, counted
with multiplicity (see `ForMathlib.Analysis.InnerProductSpace.SingularValue`). The
definition via approximation makes sense for every bounded operator between normed spaces, and the
basic inequalities for singular values (Ky Fan's inequalities for sums and products, the ideal
property) are immediate from it.

## Main definitions

* `ContinuousLinearMap.approxNumber T n`: the `n`-th approximation number of `T`, as a term of
  `ℝ≥0`. It is zero-indexed: `T.approxNumber 0 = ‖T‖₊`.

## Main statements

* `ContinuousLinearMap.approxNumber_zero`: `T.approxNumber 0 = ‖T‖₊`.
* `ContinuousLinearMap.antitone_approxNumber`: the approximation numbers are antitone in `n`.
* `ContinuousLinearMap.approxNumber_add_le`:
  `(S + T).approxNumber (m + n) ≤ S.approxNumber m + T.approxNumber n`.
* `ContinuousLinearMap.approxNumber_comp_le`:
  `(S ∘L T).approxNumber (m + n) ≤ S.approxNumber m * T.approxNumber n`.
* `ContinuousLinearMap.approxNumber_comp_le_left`, `ContinuousLinearMap.approxNumber_comp_le_right`:
  the ideal property `a_n(S ∘ T) ≤ ‖S‖ * a_n(T)` and `a_n(S ∘ T) ≤ a_n(S) * ‖T‖`.
* `ContinuousLinearMap.isCompactOperator_of_tendsto_approxNumber`: an operator into a complete
  space whose approximation numbers tend to zero is compact.

## Implementation notes

The approximation numbers take values in `ℝ≥0` and are indexed by `ℕ` starting at zero, in line with
`LinearMap.singularValues` for maps between finite-dimensional inner product spaces.

## References

* A. Pietsch, *Eigenvalues and s-numbers*, Cambridge University Press, 1987.

## Tags

approximation number, singular value, s-number
-/

@[expose] public section

open scoped NNReal
open Filter Topology

namespace LinearMap

variable {K V V' V'' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']

/-- A version of `LinearMap.lift_rank_comp_le_right` for natural number bounds, which avoids
universe lifts. -/
theorem rank_comp_le_natCast_of_right {n : ℕ} {g : V →ₗ[K] V'} (hg : g.rank ≤ n)
    (f : V' →ₗ[K] V'') : (f ∘ₗ g).rank ≤ n := by
  have h := lift_rank_comp_le_right g f
  rw [← Cardinal.lift_le, Cardinal.lift_natCast] at hg ⊢
  exact h.trans hg

/-- A version of `LinearMap.rank_comp_le_left` for natural number bounds. -/
theorem rank_comp_le_natCast_of_left {n : ℕ} (g : V →ₗ[K] V') {f : V' →ₗ[K] V''}
    (hf : f.rank ≤ n) : (f ∘ₗ g).rank ≤ n :=
  (rank_comp_le_left g f).trans hf

theorem rank_add_le_natCast {m n : ℕ} {f g : V →ₗ[K] V'} (hf : f.rank ≤ m) (hg : g.rank ≤ n) :
    (f + g).rank ≤ (m + n : ℕ) := by
  grw [rank_add_le, hf, hg, Nat.cast_add]

theorem rank_smul_le (c : K) (f : V →ₗ[K] V') : (c • f).rank ≤ f.rank := by
  refine Submodule.rank_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨c • x, by simp⟩

@[simp]
theorem rank_neg (f : V →ₗ[K] V') : (-f).rank = f.rank := by
  rw [rank, range_neg]

theorem rank_le_zero_iff {f : V →ₗ[K] V'} : f.rank ≤ 0 ↔ f = 0 := by
  rw [nonpos_iff_eq_zero, rank, Submodule.rank_eq_zero, range_eq_bot]

theorem finiteDimensional_range_of_rank_le_natCast {n : ℕ} {f : V →ₗ[K] V'} (hf : f.rank ≤ n) :
    FiniteDimensional K (range f) :=
  Module.rank_lt_aleph0_iff.mp (hf.trans_lt (Cardinal.natCast_lt_aleph0))

theorem finrank_range_le_of_rank_le_natCast {n : ℕ} {f : V →ₗ[K] V'} (hf : f.rank ≤ n) :
    Module.finrank K (range f) ≤ n :=
  Module.finrank_le_of_rank_le hf

theorem rank_le_natCast_of_finrank_range_le {n : ℕ} {f : V →ₗ[K] V'}
    [FiniteDimensional K (range f)] (hf : Module.finrank K (range f) ≤ n) : f.rank ≤ n := by
  rw [rank, ← Module.finrank_eq_rank]
  exact_mod_cast hf

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The `n`-th approximation number of a continuous linear map `T`: the infimum of the distances
`‖T - R‖₊` from `T` to the continuous linear maps `R` of rank at most `n`. For operators between
Hilbert spaces this is the `(n + 1)`-st singular value of `T`. -/
noncomputable def approxNumber (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  ⨅ R : {R : E →L[𝕜] F // (R : E →ₗ[𝕜] F).rank ≤ n}, ‖T - R‖₊

variable {T : E →L[𝕜] F} {n : ℕ}

instance (n : ℕ) : Nonempty {R : E →L[𝕜] F // (R : E →ₗ[𝕜] F).rank ≤ n} :=
  ⟨⟨0, by simp⟩⟩

theorem approxNumber_le_nnNorm_sub {R : E →L[𝕜] F} (hR : (R : E →ₗ[𝕜] F).rank ≤ n) :
    T.approxNumber n ≤ ‖T - R‖₊ :=
  ciInf_le (OrderBot.bddBelow _) (⟨R, hR⟩ : {R : E →L[𝕜] F // (R : E →ₗ[𝕜] F).rank ≤ n})

theorem le_approxNumber {c : ℝ≥0}
    (h : ∀ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ n → c ≤ ‖T - R‖₊) : c ≤ T.approxNumber n :=
  le_ciInf fun R ↦ h R.val R.property

/-- The infimum in the definition of the approximation numbers is approximately attained. -/
theorem exists_rank_le_nnNorm_sub_lt {c : ℝ≥0} (h : T.approxNumber n < c) :
    ∃ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ n ∧ ‖T - R‖₊ < c := by
  obtain ⟨R, hR⟩ := exists_lt_of_ciInf_lt h
  exact ⟨R.val, R.property, hR⟩

theorem approxNumber_le_nnNorm (T : E →L[𝕜] F) (n : ℕ) : T.approxNumber n ≤ ‖T‖₊ := by
  simpa using approxNumber_le_nnNorm_sub (T := T) (R := 0) (n := n) (by simp)

@[simp]
theorem approxNumber_zero (T : E →L[𝕜] F) : T.approxNumber 0 = ‖T‖₊ := by
  refine le_antisymm (T.approxNumber_le_nnNorm 0) (le_approxNumber fun R hR ↦ ?_)
  obtain rfl : R = 0 := coe_injective (LinearMap.rank_le_zero_iff.mp (by simpa using hR))
  simp

theorem antitone_approxNumber (T : E →L[𝕜] F) : Antitone T.approxNumber := fun _ _ hmn ↦
  le_approxNumber fun _ hR ↦ approxNumber_le_nnNorm_sub (hR.trans (by exact_mod_cast hmn))

theorem approxNumber_eq_zero_of_rank_le (h : (T : E →ₗ[𝕜] F).rank ≤ n) : T.approxNumber n = 0 := by
  simpa using approxNumber_le_nnNorm_sub (T := T) h

@[simp]
theorem approxNumber_zero_map (n : ℕ) : (0 : E →L[𝕜] F).approxNumber n = 0 :=
  approxNumber_eq_zero_of_rank_le (by simp)

/-- **Ky Fan's inequality** for the approximation numbers of a sum. -/
theorem approxNumber_add_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).approxNumber (m + n) ≤ S.approxNumber m + T.approxNumber n := by
  refine NNReal.le_iInf_add_iInf fun R₁ R₂ ↦ ?_
  calc (S + T).approxNumber (m + n) ≤ ‖S + T - (R₁.val + R₂.val)‖₊ :=
        approxNumber_le_nnNorm_sub (LinearMap.rank_add_le_natCast R₁.property R₂.property)
    _ = ‖(S - R₁.val) + (T - R₂.val)‖₊ := by congr 1; abel
    _ ≤ ‖S - R₁.val‖₊ + ‖T - R₂.val‖₊ := nnNorm_add_le _ _

/-- **Ky Fan's inequality** for the approximation numbers of a composition. -/
theorem approxNumber_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) (m n : ℕ) :
    (S ∘L T).approxNumber (m + n) ≤ S.approxNumber m * T.approxNumber n := by
  refine NNReal.le_iInf_mul fun R₁ ↦ NNReal.le_mul_iInf fun R₂ ↦ ?_
  have hrank :
      ((R₁.val ∘L T + (S - R₁.val) ∘L R₂.val : E →L[𝕜] G) : E →ₗ[𝕜] G).rank ≤ (m + n : ℕ) :=
    LinearMap.rank_add_le_natCast (LinearMap.rank_comp_le_natCast_of_left _ R₁.property)
      (LinearMap.rank_comp_le_natCast_of_right R₂.property _)
  calc (S ∘L T).approxNumber (m + n)
      ≤ ‖S ∘L T - (R₁.val ∘L T + (S - R₁.val) ∘L R₂.val)‖₊ := approxNumber_le_nnNorm_sub hrank
    _ = ‖(S - R₁.val) ∘L (T - R₂.val)‖₊ := by
        congr 1
        simp only [sub_comp, comp_sub]
        abel
    _ ≤ ‖S - R₁.val‖₊ * ‖T - R₂.val‖₊ := opNNNorm_comp_le _ _

/-- The ideal property of approximation numbers (composition on the left). -/
theorem approxNumber_comp_le_left (S : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (S ∘L T).approxNumber n ≤ ‖S‖₊ * T.approxNumber n := by
  simpa using approxNumber_comp_le S T 0 n

/-- The ideal property of approximation numbers (composition on the right). -/
theorem approxNumber_comp_le_right (S : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (S ∘L T).approxNumber n ≤ S.approxNumber n * ‖T‖₊ := by
  simpa using approxNumber_comp_le S T n 0

theorem approxNumber_le_add_nnNorm_sub (S T : E →L[𝕜] F) (n : ℕ) :
    S.approxNumber n ≤ T.approxNumber n + ‖S - T‖₊ := by
  simpa using approxNumber_add_le T (S - T) n 0

@[simp]
theorem approxNumber_neg (T : E →L[𝕜] F) (n : ℕ) : (-T).approxNumber n = T.approxNumber n := by
  suffices h : ∀ T : E →L[𝕜] F, (-T).approxNumber n ≤ T.approxNumber n from
    le_antisymm (h T) (by simpa using h (-T))
  refine fun T ↦ le_approxNumber fun R hR ↦ ?_
  have h : ((-R : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ n := by simpa using hR
  calc (-T).approxNumber n ≤ ‖-T - -R‖₊ := approxNumber_le_nnNorm_sub h
    _ = ‖T - R‖₊ := by rw [neg_sub_neg, ← nnNorm_neg, neg_sub]

theorem approxNumber_smul_le (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).approxNumber n ≤ ‖c‖₊ * T.approxNumber n := by
  refine NNReal.le_mul_iInf fun R ↦ ?_
  have h : ((c • R.val : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ n :=
    (LinearMap.rank_smul_le c _).trans R.property
  simpa [← smul_sub, nnNorm_smul] using approxNumber_le_nnNorm_sub (T := c • T) h

theorem approxNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).approxNumber n = ‖c‖₊ * T.approxNumber n := by
  refine le_antisymm (approxNumber_smul_le c T n) ?_
  obtain rfl | hc := eq_or_ne c 0
  · simp
  · calc ‖c‖₊ * T.approxNumber n = ‖c‖₊ * (c⁻¹ • c • T).approxNumber n := by
          rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).approxNumber n) := by
          gcongr
          exact approxNumber_smul_le ..
      _ = (c • T).approxNumber n := by
          rw [nnNorm_inv, mul_inv_cancel_left₀ (by simpa using hc)]

/-- The approximation numbers are `1`-Lipschitz with respect to the operator norm. -/
theorem lipschitzWith_approxNumber (n : ℕ) :
    LipschitzWith 1 fun T : E →L[𝕜] F ↦ T.approxNumber n := by
  refine LipschitzWith.of_dist_le_mul fun S T ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, NNReal.dist_eq, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact_mod_cast approxNumber_le_add_nnNorm_sub S T n
  · rw [sub_le_iff_le_add', ← norm_neg, neg_sub]
    exact_mod_cast approxNumber_le_add_nnNorm_sub T S n

theorem continuous_approxNumber (n : ℕ) : Continuous fun T : E →L[𝕜] F ↦ T.approxNumber n :=
  (lipschitzWith_approxNumber n).continuous

section Compact

/-- A continuous linear map with finite-dimensional range is a compact operator. -/
theorem isCompactOperator_of_finiteDimensional_range {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (R : E →L[𝕜] F)
    [FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F))] : IsCompactOperator R := by
  have h : IsCompactOperator (_root_.id : LinearMap.range (R : E →ₗ[𝕜] F) → _) :=
    isCompactOperator_id_iff_finiteDimensional.mpr ‹_›
  exact (h.comp_clm R.rangeRestrict).clm_comp (Submodule.subtypeL _)

/-- A continuous linear map into a complete space whose approximation numbers tend to zero is a
compact operator. -/
theorem isCompactOperator_of_tendsto_approxNumber {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {T : E →L[𝕜] F}
    (h : Tendsto T.approxNumber atTop (𝓝 0)) : IsCompactOperator T := by
  have key : ∀ n : ℕ, ∃ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ n ∧
      ‖T - R‖₊ < T.approxNumber n + 1 / (n + 1) :=
    fun n ↦ exists_rank_le_nnNorm_sub_lt (lt_add_of_pos_right _ (by positivity))
  choose R hR hRT using key
  refine isCompactOperator_of_tendsto (F := R) (l := atTop) ?_ (.of_forall fun n ↦ ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ ↦ ((T.approxNumber n + 1 / (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.mpr
        (h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    rw [← norm_neg, neg_sub]
    exact_mod_cast (hRT n).le
  · have := LinearMap.finiteDimensional_range_of_rank_le_natCast (hR n)
    exact isCompactOperator_of_finiteDimensional_range (R n)

end Compact

end ContinuousLinearMap
