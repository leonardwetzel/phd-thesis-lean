/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.ApproxNumber
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Spectrum
public import EnhancedAreaLaws.ForMathlib.Topology.Algebra.InfiniteSum.LevelSets

/-!
# Schmidt bases and the min-max principle

Let `T : E →L[𝕜] F` be a continuous linear map between Hilbert spaces. A Hilbert basis `b` of `E`
is a *Schmidt basis* for `T` if the vectors `T (b i)` are pairwise orthogonal; equivalently, `b`
consists of eigenvectors of `T† ∘L T`. In this case `T x = ∑ i, ⟪b i, x⟫ • T (b i)` is the
*Schmidt decomposition* (or singular value decomposition) of `T`, and the numbers `‖T (b i)‖` are
the singular values of `T`, counted with multiplicity but in no particular order.

The main result of this file is the *min-max principle* in a form which does not require sorting:
the approximation numbers `T.approxNumber n` (which form an antitone sequence) and the family
`‖T (b i)‖₊` have the same number of terms above every threshold. Consequently, sums of functions
of the singular values may be computed in any Schmidt basis.

## Main definitions

* `ContinuousLinearMap.IsSchmidtBasis T b`: the Hilbert basis `b` is a Schmidt basis for `T`.

## Main statements

* `ContinuousLinearMap.IsSchmidtBasis.hasSum_norm_apply_sq`:
  `‖T x‖ ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 * ‖⟪b i, x⟫‖ ^ 2`.
* `ContinuousLinearMap.IsSchmidtBasis.lt_approxNumber_iff`: the min-max principle,
  `t < T.approxNumber n ↔ n < #{i | t < ‖T (b i)‖₊}`.
* `ContinuousLinearMap.IsSchmidtBasis.tsum_comp_approxNumber`: for a compact operator `T` and
  `f 0 = 0`, `∑' n, f (T.approxNumber n) = ∑' i, f ‖T (b i)‖₊`.
* `IsCompactOperator.exists_isSchmidtBasis`: every compact operator has a Schmidt basis.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology Module

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A Hilbert basis `b` of `E` is a *Schmidt basis* for `T : E →L[𝕜] F` if `T` maps it to a
pairwise orthogonal family. Equivalently, `b` consists of eigenvectors of `T† ∘L T`, see
`ContinuousLinearMap.IsSchmidtBasis.adjoint_comp_self_apply`. -/
def IsSchmidtBasis (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) : Prop :=
  Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0

namespace IsSchmidtBasis

variable {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}

/-- A Schmidt basis for `T` consists of eigenvectors of `T† ∘L T`. -/
theorem adjoint_comp_self_apply (hb : T.IsSchmidtBasis b) (i : ι) :
    (T† ∘L T) (b i) = ((‖T (b i)‖ ^ 2 : ℝ) : 𝕜) • b i := by
  refine b.ext_inner fun j ↦ ?_
  rw [coe_comp, Function.comp_apply, adjoint_inner_right, inner_smul_right]
  obtain rfl | hij := eq_or_ne j i
  · rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    push_cast
    ring
  · rw [hb hij, b.orthonormal.2 hij, mul_zero]

/-- The key identity for a Schmidt basis: `‖T x‖ ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 * ‖⟪b i, x⟫‖ ^ 2`. -/
theorem hasSum_norm_apply_sq (hb : T.IsSchmidtBasis b) (x : E) :
    HasSum (fun i ↦ ‖T (b i)‖ ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖T x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x ((T† ∘L T) x)
  have h1 : ∀ i, ⟪x, b i⟫_𝕜 * ⟪b i, (T† ∘L T) x⟫_𝕜 =
      ((‖T (b i)‖ ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    intro i
    have h2 : ⟪b i, (T† ∘L T) x⟫_𝕜 = ⟪(T† ∘L T) (b i), x⟫_𝕜 := by
      simp only [coe_comp, Function.comp_apply, adjoint_inner_right, adjoint_inner_left]
    rw [h2, hb.adjoint_comp_self_apply, inner_smul_left, RCLike.conj_ofReal, mul_left_comm,
      ← inner_conj_symm x (b i), RCLike.conj_mul]
    push_cast
    ring
  have h3 : ⟪x, (T† ∘L T) x⟫_𝕜 = ((‖T x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [coe_comp, Function.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast
    ring
  simp only [h1, h3] at h
  simpa using RCLike.reCLM.hasSum h

/-- If `T` is bounded by `c` on those elements of a Schmidt basis which have a non-zero coefficient
in `x`, then `‖T x‖ ≤ c * ‖x‖`. -/
theorem nnNorm_apply_le_mul_nnNorm (hb : T.IsSchmidtBasis b) {x : E} {c : ℝ≥0}
    (h : ∀ i, ⟪b i, x⟫_𝕜 ≠ 0 → ‖T (b i)‖₊ ≤ c) : ‖T x‖₊ ≤ c * ‖x‖₊ := by
  have hle : ‖T x‖ ^ 2 ≤ (c : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    refine hasSum_le (fun i ↦ ?_) (hb.hasSum_norm_apply_sq x)
      ((b.hasSum_norm_inner_sq x).mul_left _)
    by_cases hi : ⟪b i, x⟫_𝕜 = 0
    · simp [hi]
    · gcongr
      exact_mod_cast h i hi
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
  rw [← mul_pow] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

/-- If `T` is bounded below by `c` on those elements of a Schmidt basis which have a non-zero
coefficient in `x`, then `c * ‖x‖ ≤ ‖T x‖`. -/
theorem mul_nnNorm_le_nnNorm_apply (hb : T.IsSchmidtBasis b) {x : E} {c : ℝ≥0}
    (h : ∀ i, ⟪b i, x⟫_𝕜 ≠ 0 → c ≤ ‖T (b i)‖₊) : c * ‖x‖₊ ≤ ‖T x‖₊ := by
  have hle : (c : ℝ) ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    refine hasSum_le (fun i ↦ ?_) ((b.hasSum_norm_inner_sq x).mul_left _)
      (hb.hasSum_norm_apply_sq x)
    by_cases hi : ⟪b i, x⟫_𝕜 = 0
    · simp [hi]
    · gcongr
      exact_mod_cast h i hi
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
  rw [← mul_pow] at hle
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hle

/-- The upper bound in the min-max principle: if all but the elements indexed by a finite set `J`
of a Schmidt basis are mapped to vectors of norm at most `c`, then the `#J`-th approximation number
of `T` is at most `c`. -/
theorem approxNumber_card_le (hb : T.IsSchmidtBasis b) {J : Finset ι} {c : ℝ≥0}
    (hJ : ∀ i ∉ J, ‖T (b i)‖₊ ≤ c) : T.approxNumber J.card ≤ c :=
  approxNumber_card_le_of_forall_inner_eq_zero b fun _ hx ↦
    hb.nnNorm_apply_le_mul_nnNorm fun i hi ↦ hJ i fun hiJ ↦ hi (hx i hiJ)

/-- The lower bound in the min-max principle: if more than `n` elements of a Schmidt basis are
mapped to vectors of norm at least `c`, then the `n`-th approximation number of `T` is at least
`c`. -/
theorem le_approxNumber_of_lt_card (hb : T.IsSchmidtBasis b) {J : Finset ι} {c : ℝ≥0}
    (hJ : ∀ i ∈ J, c ≤ ‖T (b i)‖₊) {n : ℕ} (hn : n < J.card) : c ≤ T.approxNumber n := by
  classical
  refine le_approxNumber fun R hR ↦ ?_
  have := LinearMap.finiteDimensional_range_of_rank_le_natCast hR
  -- a non-trivial linear relation between the vectors `R (b i)`, `i ∈ J`
  let v : J → LinearMap.range (R : E →ₗ[𝕜] F) := fun i ↦ ⟨R (b i), LinearMap.mem_range_self _ _⟩
  have hv : ¬LinearIndependent 𝕜 v := fun h ↦ by
    have hcard := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at hcard
    exact absurd (hcard.trans (LinearMap.finrank_range_le_of_rank_le_natCast hR)) (not_le.mpr hn)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hv
  let g' : ι → 𝕜 := fun i ↦ if h : i ∈ J then g ⟨i, h⟩ else 0
  set x : E := ∑ i ∈ J, g' i • b i with hx
  have hRx : R x = 0 := by
    have h := congrArg Subtype.val hg
    rw [hx, map_sum, ← Finset.sum_coe_sort]
    simpa [v, g'] using h
  have hinner : ∀ i ∈ J, ⟪b i, x⟫_𝕜 = g' i := fun i hi ↦ b.orthonormal.inner_right_sum g' hi
  have hinner' : ∀ i ∉ J, ⟪b i, x⟫_𝕜 = 0 := fun i hi ↦ by
    rw [hx, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_smul_right, b.orthonormal.2 (by rintro rfl; exact hi hj), mul_zero]
  have hx0 : x ≠ 0 := fun h ↦ hi₀ <| by
    have := hinner i₀ i₀.property
    simpa [h, g'] using this.symm
  have h1 : c * ‖x‖₊ ≤ ‖T x‖₊ :=
    hb.mul_nnNorm_le_nnNorm_apply fun i hi ↦ hJ i (by_contra fun hiJ ↦ hi (hinner' i hiJ))
  have h2 : ‖T x‖₊ ≤ ‖T - R‖₊ * ‖x‖₊ := by
    simpa [hRx] using (T - R).le_opNNNorm x
  exact le_of_mul_le_mul_right (h1.trans h2) (by simpa using hx0)

private theorem encard_setOf_natCast_lt (k : ℕ∞) : {n : ℕ | (n : ℕ∞) < k}.encard = k := by
  induction k with
  | top => simp [Set.encard_univ]
  | coe m =>
    have : {n : ℕ | (n : ℕ∞) < m} = (Finset.range m : Set ℕ) := by
      ext n
      simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- The **min-max principle** for the approximation numbers of an operator `T` with a Schmidt
basis `b`: the `n`-th approximation number exceeds `t` if and only if more than `n` of the numbers
`‖T (b i)‖₊` exceed `t`. In other words, `(T.approxNumber n)` is the antitone rearrangement of the
family `(‖T (b i)‖₊)`. -/
theorem lt_approxNumber_iff (hb : T.IsSchmidtBasis b) {t : ℝ≥0} {n : ℕ} :
    t < T.approxNumber n ↔ (n : ℕ∞) < {i | t < ‖T (b i)‖₊}.encard := by
  constructor
  · intro h
    by_contra! hle
    have hfin : {i | t < ‖T (b i)‖₊}.Finite := Set.finite_of_encard_le_coe hle
    have hcard : hfin.toFinset.card ≤ n := by
      rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
      exact hle
    have hle' : T.approxNumber hfin.toFinset.card ≤ t :=
      hb.approxNumber_card_le fun i hi ↦ by simpa using hi
    exact (h.trans_le ((T.antitone_approxNumber hcard).trans hle')).false
  · intro h
    obtain ⟨s, hs, hscard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
    have hsfin : s.Finite := Set.finite_of_encard_eq_coe (k := n + 1) (by simpa using hscard)
    have hJcard : hsfin.toFinset.card = n + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← hsfin.encard_eq_coe_toFinset_card]
      simpa using hscard
    have hJne : hsfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : t < hsfin.toFinset.inf' hJne fun i ↦ ‖T (b i)‖₊ :=
      (Finset.lt_inf'_iff _).mpr fun i hi ↦ hs (hsfin.mem_toFinset.mp hi)
    exact hlt.trans_le
      (hb.le_approxNumber_of_lt_card (fun i hi ↦ Finset.inf'_le _ hi) (by omega))

/-- The approximation numbers of `T` and the norms of the images of a Schmidt basis have the same
number of terms above every threshold. -/
theorem encard_setOf_lt_approxNumber (hb : T.IsSchmidtBasis b) (t : ℝ≥0) :
    {n | t < T.approxNumber n}.encard = {i | t < ‖T (b i)‖₊}.encard := by
  simp_rw [hb.lt_approxNumber_iff]
  exact encard_setOf_natCast_lt _

/-- For a compact operator `T` with Schmidt basis `b`, only finitely many of the numbers
`‖T (b i)‖₊` exceed a given positive threshold. -/
theorem finite_setOf_lt_nnNorm_apply (hb : T.IsSchmidtBasis b) (hT : IsCompactOperator T)
    {t : ℝ≥0} (ht : 0 < t) : {i | t < ‖T (b i)‖₊}.Finite := by
  have h := hT.tendsto_approxNumber.eventually (gt_mem_nhds ht)
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  rw [← Set.encard_lt_top_iff, ← hb.encard_setOf_lt_approxNumber, Set.encard_lt_top_iff]
  exact h.subset fun n hn ↦ not_lt.mpr (le_of_lt hn)

/-- Sums of functions of the singular values of a compact operator can be computed in any Schmidt
basis. -/
theorem tsum_comp_approxNumber (hb : T.IsSchmidtBasis b) (hT : IsCompactOperator T)
    {f : ℝ≥0 → ℝ≥0∞} (hf : f 0 = 0) :
    ∑' n, f (T.approxNumber n) = ∑' i, f ‖T (b i)‖₊ := by
  refine ENNReal.tsum_comp_eq_of_encard_setOf_lt_eq (fun t ht ↦ ?_)
    (fun t _ ↦ hb.encard_setOf_lt_approxNumber t) hf
  rw [← Set.encard_lt_top_iff, hb.encard_setOf_lt_approxNumber, Set.encard_lt_top_iff]
  exact hb.finite_setOf_lt_nnNorm_apply hT ht

end IsSchmidtBasis

end ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An operator `T` between Hilbert spaces such that `T† ∘L T` is compact has a Schmidt basis. -/
theorem ContinuousLinearMap.exists_isSchmidtBasis_of_isCompactOperator_adjoint_comp_self
    {T : E →L[𝕜] F} (hS : IsCompactOperator (T† ∘L T)) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E), T.IsSchmidtBasis b := by
  have hS' : ((T† ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric := fun x y ↦ by
    simp [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨w, b, hb, hw⟩ := ContinuousLinearMap.exists_hilbertBasis_eigenvectors hS hS'
  refine ⟨w, b, fun i j hij ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := hw (b i) (by rw [hb]; exact i.property)
  have h : ⟪T (b i), T (b j)⟫_𝕜 = ⟪(T† ∘L T) (b i), b j⟫_𝕜 := by
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [h, hμ, inner_smul_left, b.orthonormal.2 hij, mul_zero]

/-- Every compact operator between Hilbert spaces has a Schmidt basis. -/
theorem IsCompactOperator.exists_isSchmidtBasis {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E), T.IsSchmidtBasis b :=
  ContinuousLinearMap.exists_isSchmidtBasis_of_isCompactOperator_adjoint_comp_self
    (hT.clm_comp (T†))
