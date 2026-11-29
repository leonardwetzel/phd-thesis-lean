/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum

/-!
# The eigenvalue sequence of a positive compact operator and singular values

For a positive compact operator `S` on a complex Hilbert space, Section 2.2.1 of the thesis
denotes by `(λ_j(S))_{j=1,…,N}` the non-increasing sequence of the positive eigenvalues of `S`,
counted with multiplicity and continued by zeros if `N < ∞`, and defines the singular values of a
compact operator `T` by `s_j(T) := λ_j(|T|)` with `|T| = (T† T)^{1/2}`, equation (2.39).

This file defines these objects literally and shows that the singular values coincide with the
approximation numbers `ContinuousLinearMap.approxNumber`, in terms of which the Schatten norms
`ContinuousLinearMap.eSchattenNorm` are defined. Hence all results about approximation numbers and
Schatten norms apply to the singular values of the thesis.

As for `LinearMap.singularValues`, the sequences are indexed from `0`: `S.eigenvalueSeq j` is
`λ_{j+1}(S)` and `T.singularValue j` is `s_{j+1}(T)` of the thesis.

## Main definitions

* `ContinuousLinearMap.eigenvalueCount S t`: the number of eigenvalues of `S` larger than `t`,
  counted with multiplicity, as an element of `ℕ∞`.
* `ContinuousLinearMap.eigenvalueSeq S j`: the `j`-th term of the non-increasing sequence of the
  positive eigenvalues of `S`, counted with multiplicity and continued by zeros. It is the
  infimum of the thresholds `t ≥ 0` such that at most `j` eigenvalues of `S` exceed `t`.
* `ContinuousLinearMap.singularValue T j`: the `j`-th singular value of `T`, defined as
  `T.abs.eigenvalueSeq j`.

## Main statements

* `ContinuousLinearMap.antitone_eigenvalueSeq`, `ContinuousLinearMap.eigenvalueSeq_nonneg`: the
  eigenvalue sequence of every operator is non-increasing and nonnegative.
* `ContinuousLinearMap.tendsto_eigenvalueSeq_zero`: the eigenvalue sequence of a positive compact
  operator tends to zero.
* `ContinuousLinearMap.hasEigenvalue_eigenvalueSeq`, `ContinuousLinearMap.exists_eigenvalueSeq_eq`:
  its positive terms are eigenvalues, and every positive eigenvalue occurs in it.
* `ContinuousLinearMap.card_setOf_eigenvalueSeq_eq`: every positive eigenvalue occurs in the
  sequence exactly as often as its multiplicity.
* `ContinuousLinearMap.tsum_comp_eigenvalueSeq`: for `f 0 = 0`,
  `∑' j, f (S.eigenvalueSeq j) = S.eigenvalueSum f`.
* `ContinuousLinearMap.singularValue_eq_approxNumber`: for a compact operator `T`, the singular
  values are the approximation numbers.
* `ContinuousLinearMap.singularValue_eq_sqrt_eigenvalueSeq`: `s_j(T) = √(λ_j(T† ∘L T))`, the
  second expression in (2.39).
* `ContinuousLinearMap.eSchattenNorm_eq_tsum_singularValue`: `‖T‖_p = (∑' j, s_j(T) ^ p) ^ (1 / p)`,
  equation (2.43) of the thesis.
* `ContinuousLinearMap.eigenvalueSeq_self_comp_adjoint_eq`: the non-zero eigenvalues of `T ∘L T†`
  and `T† ∘L T` coincide, counted with multiplicity.
* `ContinuousLinearMap.exists_orthonormal_hasSum_singularValue`: the singular value decomposition,
  equation (2.40) of the thesis.

## Implementation notes

The eigenvalue count is the sum of `Cardinal.toENat` of the dimensions of the eigenspaces for the
real eigenvalues larger than `t`, so that an eigenvalue of infinite multiplicity counts as `⊤`.

The comparison with the approximation numbers uses a Schmidt basis `b` of `T`: it consists of
eigenvectors of `|T|`, with `|T| (b i) = ‖T (b i)‖ • b i`, so that the number of eigenvalues of
`|T|` above a threshold can be counted in the basis and compared with the approximation numbers by
the min-max principle `ContinuousLinearMap.IsSchmidtBasis.lt_approxNumber_iff`. Apart from
`|T| ∘L |T| = T† ∘L T`, no functional calculus is needed.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology Module End

namespace ContinuousLinearMap

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

section Defs

/-- The number of eigenvalues of `S` which are larger than `t`, counted with multiplicity
(possibly infinite): the sum of the dimensions of the eigenspaces of `S` for the real eigenvalues
`μ > t`. -/
noncomputable def eigenvalueCount (S : E →L[ℂ] E) (t : ℝ) : ℕ∞ :=
  ∑' μ : Set.Ioi t, (Module.rank ℂ (eigenspace (S : End ℂ E) ((μ : ℝ) : ℂ))).toENat

/-- `λ_{j+1}(S)` of the thesis, (2.39): the `j`-th term (from `0`) of the non-increasing sequence of
the positive eigenvalues of `S` counted with multiplicity, continued by zeros. It is defined as the
infimum of the thresholds `t ≥ 0` such that at most `j` eigenvalues of `S` exceed `t`. The index
starts at `0`, as for `LinearMap.singularValues`. -/
noncomputable def eigenvalueSeq (S : E →L[ℂ] E) (j : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ S.eigenvalueCount t ≤ j}

variable (S : E →L[ℂ] E)

/-- An operator has no eigenvalues larger than its norm. -/
theorem eigenvalueCount_eq_zero_of_norm_le {t : ℝ} (ht : ‖S‖ ≤ t) : S.eigenvalueCount t = 0 := by
  have h : ∀ μ : Set.Ioi t, eigenspace (S : End ℂ E) ((μ : ℝ) : ℂ) = ⊥ := by
    intro μ
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    have hx' : S x = ((μ : ℝ) : ℂ) • x := mem_eigenspace_iff.mp hx
    have hμ : ‖S‖ < μ := ht.trans_lt μ.property
    have h1 : (μ : ℝ) * ‖x‖ ≤ ‖S‖ * ‖x‖ := by
      calc (μ : ℝ) * ‖x‖ = ‖S x‖ := by
            rw [hx', norm_smul, Complex.norm_of_nonneg ((norm_nonneg _).trans hμ.le)]
        _ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
    by_contra hx0
    exact absurd h1 (not_le.mpr (mul_lt_mul_of_pos_right hμ (norm_pos_iff.mpr hx0)))
  simp [eigenvalueCount, h]

/-- The terms of the eigenvalue sequence are nonnegative. -/
theorem eigenvalueSeq_nonneg (j : ℕ) : 0 ≤ S.eigenvalueSeq j :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

private theorem norm_mem_setOf_eigenvalueCount_le (j : ℕ) :
    ‖S‖ ∈ {t : ℝ | 0 ≤ t ∧ S.eigenvalueCount t ≤ j} :=
  ⟨norm_nonneg S, by rw [S.eigenvalueCount_eq_zero_of_norm_le le_rfl]; exact zero_le⟩

/-- The terms of the eigenvalue sequence are bounded by the operator norm. -/
theorem eigenvalueSeq_le_norm (j : ℕ) : S.eigenvalueSeq j ≤ ‖S‖ :=
  csInf_le ⟨0, fun _ ht ↦ ht.1⟩ (S.norm_mem_setOf_eigenvalueCount_le j)

/-- The eigenvalue sequence is non-increasing. -/
theorem antitone_eigenvalueSeq : Antitone S.eigenvalueSeq := fun j _ hjk ↦
  csInf_le_csInf ⟨0, fun _ ht ↦ ht.1⟩ ⟨‖S‖, S.norm_mem_setOf_eigenvalueCount_le j⟩
    fun _ ht ↦ ⟨ht.1, ht.2.trans (by exact_mod_cast hjk)⟩

end Defs

section Eigenbasis

variable [CompleteSpace E] {S : E →L[ℂ] E} {b : HilbertBasis ι ℂ E} {l : ι → ℝ}

private theorem eigenspace_eq_span_of_finite (hS : IsSelfAdjoint S)
    (hb : ∀ i, S (b i) = (l i : ℂ) • b i) {μ : ℝ} (hfin : {i | l i = μ}.Finite) :
    eigenspace (S : End ℂ E) (μ : ℂ) = Submodule.span ℂ (b '' {i | l i = μ}) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hx' : S x = (μ : ℂ) • x := mem_eigenspace_iff.mp hx
    have h0 : ∀ i, l i ≠ μ → ⟪b i, x⟫_ℂ = 0 := by
      intro i hi
      have h1 : ⟪S (b i), x⟫_ℂ = ⟪b i, S x⟫_ℂ := hS.isSymmetric (b i) x
      rw [hb i, hx', inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
      have h2 : ((l i : ℂ) - μ) * ⟪b i, x⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hi
      · exact h
    have hx_eq : x = ∑ i ∈ hfin.toFinset, ⟪b i, x⟫_ℂ • b i := by
      refine b.ext_inner fun j ↦ ?_
      by_cases hj : j ∈ hfin.toFinset
      · rw [b.orthonormal.inner_right_sum _ hj]
      · rw [h0 j (by simpa using hj), inner_sum]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        rw [inner_smul_right, b.orthonormal.2 (by rintro rfl; exact hj hi), mul_zero]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hfin.mem_toFinset.mp hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    have hi' : l i = μ := hi
    rw [SetLike.mem_coe, mem_eigenspace_iff, ← hi']
    exact hb i

private theorem finrank_eigenspace_eq_ncard_of_finite (hS : IsSelfAdjoint S)
    (hb : ∀ i, S (b i) = (l i : ℂ) • b i) {μ : ℝ} (hfin : {i | l i = μ}.Finite) :
    finrank ℂ (eigenspace (S : End ℂ E) (μ : ℂ)) = {i | l i = μ}.ncard := by
  have hli : LinearIndependent ℂ (fun i : {i | l i = μ} ↦ b i) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have : Fintype {i | l i = μ} := hfin.fintype
  rw [eigenspace_eq_span_of_finite hS hb hfin, Set.image_eq_range, finrank_span_eq_card hli,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- If `b` is a Hilbert basis of eigenvectors of a self-adjoint operator `S` with eigenvalues
`l i`, then the multiplicity of every real number `μ` as an eigenvalue of `S` is the number of
indices `i` with `l i = μ`. -/
theorem toENat_rank_eigenspace_eq_encard (hS : IsSelfAdjoint S)
    (hb : ∀ i, S (b i) = (l i : ℂ) • b i) (μ : ℝ) :
    (Module.rank ℂ (eigenspace (S : End ℂ E) (μ : ℂ))).toENat = {i | l i = μ}.encard := by
  by_cases hfin : {i | l i = μ}.Finite
  · have : FiniteDimensional ℂ (eigenspace (S : End ℂ E) (μ : ℂ)) := by
      rw [eigenspace_eq_span_of_finite hS hb hfin]
      exact FiniteDimensional.span_of_finite ℂ (hfin.image b)
    rw [← Module.finrank_eq_rank, Cardinal.toENat_nat,
      finrank_eigenspace_eq_ncard_of_finite hS hb hfin, hfin.cast_ncard_eq]
  · rw [Set.Infinite.encard_eq hfin, Cardinal.toENat_eq_top]
    by_contra h
    have : FiniteDimensional ℂ (eigenspace (S : End ℂ E) (μ : ℂ)) :=
      Module.rank_lt_aleph0_iff.mp (not_le.mp h)
    have hmem : ∀ i : {i | l i = μ}, b i ∈ eigenspace (S : End ℂ E) (μ : ℂ) := fun i ↦ by
      have hi : l i = μ := i.property
      rw [mem_eigenspace_iff]
      exact (hb i).trans (by rw [hi])
    have hli : LinearIndependent ℂ (fun i : {i | l i = μ} ↦
        (⟨b i, hmem i⟩ : eigenspace (S : End ℂ E) (μ : ℂ))) :=
      LinearIndependent.of_comp (eigenspace (S : End ℂ E) (μ : ℂ)).subtype
        (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
    exact hfin (Set.finite_coe_iff.mp hli.finite)

private theorem toENNReal_tsum {α : Type*} (f : α → ℕ∞) :
    ((∑' x, f x : ℕ∞) : ℝ≥0∞) = ∑' x, (f x : ℝ≥0∞) :=
  ENat.isClosedEmbedding_toENNReal.map_tsum f (g := ENat.toENNRealRingHom)

/-- Counting the elements of a preimage along the fibers. -/
private theorem tsum_encard_setOf_eq {α β : Type*} (f : α → β) (s : Set β) :
    ∑' y : s, {x | f x = y}.encard = (f ⁻¹' s).encard := by
  refine ENat.toENNReal_inj.mp ?_
  rw [toENNReal_tsum]
  calc ∑' y : s, (({x | f x = (y : β)}.encard : ℕ∞) : ℝ≥0∞)
      = ∑' y, ((f ⁻¹' {y}).encard : ℝ≥0∞) * s.indicator 1 y := by
        rw [tsum_subtype s (fun y ↦ (({x | f x = y}.encard : ℕ∞) : ℝ≥0∞))]
        refine tsum_congr fun y ↦ ?_
        by_cases hy : y ∈ s
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
          rfl
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    _ = ∑' x, s.indicator 1 (f x) := (ENNReal.tsum_comp_eq_tsum_encard_mul f _).symm
    _ = ∑' x : f ⁻¹' s, 1 := by
        rw [tsum_subtype (f ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞))]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : f x ∈ s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx)]
          rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by exact hx)]
    _ = (f ⁻¹' s).encard := ENNReal.tsum_set_one _

/-- If `b` is a Hilbert basis of eigenvectors of a self-adjoint operator `S` with eigenvalues
`l i`, then the number of eigenvalues of `S` larger than `t`, counted with multiplicity, is the
number of indices `i` with `t < l i`. -/
theorem eigenvalueCount_eq_encard (hS : IsSelfAdjoint S) (hb : ∀ i, S (b i) = (l i : ℂ) • b i)
    (t : ℝ) : S.eigenvalueCount t = {i | t < l i}.encard := by
  simp_rw [eigenvalueCount, toENat_rank_eigenspace_eq_encard hS hb]
  exact tsum_encard_setOf_eq l (Set.Ioi t)

end Eigenbasis

section SchmidtBasis

variable [CompleteSpace E] [CompleteSpace F] {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}
  {S : E →L[ℂ] E}

/-- Let `b` be a Schmidt basis for `T` and let `S` be a self-adjoint operator with
`S (b i) = ‖T (b i)‖ • b i` (for example `S = |T|`). Then for `t ≥ 0`, at most `j` eigenvalues of
`S` exceed `t` if and only if the `j`-th approximation number of `T` is at most `t`. -/
theorem IsSchmidtBasis.eigenvalueCount_le_iff (hb : T.IsSchmidtBasis b) (hS : IsSelfAdjoint S)
    (hSb : ∀ i, S (b i) = (‖T (b i)‖ : ℂ) • b i) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} :
    S.eigenvalueCount t ≤ j ↔ (T.approxNumber j : ℝ) ≤ t := by
  have hset : {i | t < ‖T (b i)‖} = {i | t.toNNReal < ‖T (b i)‖₊} := by
    ext i
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht,
      coe_nnNorm]
  rw [eigenvalueCount_eq_encard hS hSb t, hset, ← not_lt, ← hb.lt_approxNumber_iff, not_lt,
    ← NNReal.coe_le_coe, Real.coe_toNNReal _ ht]

/-- Let `b` be a Schmidt basis for `T` and let `S` be a self-adjoint operator with
`S (b i) = ‖T (b i)‖ • b i` (for example `S = |T|`). Then the eigenvalue sequence of `S` is the
sequence of approximation numbers of `T`. -/
theorem IsSchmidtBasis.eigenvalueSeq_eq_approxNumber (hb : T.IsSchmidtBasis b)
    (hS : IsSelfAdjoint S) (hSb : ∀ i, S (b i) = (‖T (b i)‖ : ℂ) • b i) (j : ℕ) :
    S.eigenvalueSeq j = T.approxNumber j := by
  have h : {t : ℝ | 0 ≤ t ∧ S.eigenvalueCount t ≤ j} = Set.Ici (T.approxNumber j : ℝ) := by
    ext t
    refine ⟨fun ht ↦ (hb.eigenvalueCount_le_iff hS hSb ht.1).mp ht.2, fun ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (NNReal.coe_nonneg _).trans ht
    exact ⟨ht0, (hb.eigenvalueCount_le_iff hS hSb ht0).mpr ht⟩
  rw [eigenvalueSeq, h, csInf_Ici]

/-- For a compact operator `T` with a Schmidt basis, only finitely many approximation numbers
exceed a given positive threshold. -/
private theorem IsSchmidtBasis.finite_setOf_lt_approxNumber (hb : T.IsSchmidtBasis b)
    (hT : IsCompactOperator T) {t : ℝ≥0} (ht : 0 < t) : {n | t < T.approxNumber n}.Finite := by
  rw [← Set.encard_lt_top_iff, hb.encard_setOf_lt_approxNumber, Set.encard_lt_top_iff]
  exact hb.finite_setOf_lt_nnNorm_apply hT ht

end SchmidtBasis

section PositiveCompact

variable [CompleteSpace E] {S : E →L[ℂ] E}

/-- A positive compact operator `S` has a Hilbert basis `b` of eigenvectors, the eigenvalue of
`b i` being `‖S (b i)‖`. -/
private theorem exists_hilbertBasis_eigenvectors_of_isPositive (hS : S.IsPositive)
    (hc : IsCompactOperator S) :
    ∃ (w : Set E) (b : HilbertBasis w ℂ E), S.IsSchmidtBasis b ∧
      (∀ i, S (b i) = (‖S (b i)‖ : ℂ) • b i) ∧ ∀ ν : ℝ, ν ≠ 0 → {i | ‖S (b i)‖ = ν}.Finite := by
  obtain ⟨w, b, l, hb, hfin⟩ := exists_hilbertBasis_real_eigenvalues hS.isSelfAdjoint hc
  have hb' : ∀ i, S (b i) = (l i : ℂ) • b i := hb
  have hl : ∀ i, 0 ≤ l i := fun i ↦ by
    have h := hS.re_inner_nonneg_right (b i)
    rw [hb' i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
    simpa using h
  have hnorm : ∀ i, ‖S (b i)‖ = l i := fun i ↦ by
    rw [hb' i, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_of_nonneg (hl i)]
  refine ⟨w, b, fun i j hij ↦ ?_, fun i ↦ by rw [hnorm i]; exact hb' i, fun ν hν ↦ ?_⟩
  · change ⟪S (b i), S (b j)⟫_ℂ = 0
    rw [hb' i, hb' j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  · simp_rw [hnorm]
    exact hfin ν hν

/-- The eigenvalue sequence of a positive compact operator is its sequence of approximation
numbers. -/
theorem eigenvalueSeq_eq_approxNumber (hS : S.IsPositive) (hc : IsCompactOperator S) (j : ℕ) :
    S.eigenvalueSeq j = S.approxNumber j := by
  obtain ⟨w, b, hb, hSb, -⟩ := exists_hilbertBasis_eigenvectors_of_isPositive hS hc
  exact hb.eigenvalueSeq_eq_approxNumber hS.isSelfAdjoint hSb j

/-- For a positive compact operator `S` and `t ≥ 0`, the `j`-th term of the eigenvalue sequence
exceeds `t` if and only if more than `j` eigenvalues of `S` (counted with multiplicity) exceed
`t`. -/
theorem lt_eigenvalueSeq_iff (hS : S.IsPositive) (hc : IsCompactOperator S) {t : ℝ} (ht : 0 ≤ t)
    {j : ℕ} : t < S.eigenvalueSeq j ↔ (j : ℕ∞) < S.eigenvalueCount t := by
  obtain ⟨w, b, hb, hSb, -⟩ := exists_hilbertBasis_eigenvectors_of_isPositive hS hc
  rw [← not_le, ← not_le, hb.eigenvalueCount_le_iff hS.isSelfAdjoint hSb ht,
    hb.eigenvalueSeq_eq_approxNumber hS.isSelfAdjoint hSb]

/-- For a positive compact operator `S`, the `j`-th term of the eigenvalue sequence is positive
if and only if `S` has more than `j` positive eigenvalues (counted with multiplicity). -/
theorem eigenvalueSeq_pos_iff (hS : S.IsPositive) (hc : IsCompactOperator S) {j : ℕ} :
    0 < S.eigenvalueSeq j ↔ (j : ℕ∞) < S.eigenvalueCount 0 :=
  lt_eigenvalueSeq_iff hS hc le_rfl

/-- The eigenvalue sequence of a positive compact operator tends to zero. -/
theorem tendsto_eigenvalueSeq_zero (hS : S.IsPositive) (hc : IsCompactOperator S) :
    Tendsto S.eigenvalueSeq atTop (𝓝 0) := by
  have h : S.eigenvalueSeq = fun j ↦ (S.approxNumber j : ℝ) :=
    funext (eigenvalueSeq_eq_approxNumber hS hc)
  rw [h]
  simpa using NNReal.tendsto_coe.mpr hc.tendsto_approxNumber

/-- Every positive eigenvalue `μ` of a positive compact operator `S` occurs in the eigenvalue
sequence exactly as often as its multiplicity. -/
theorem encard_setOf_eigenvalueSeq_eq (hS : S.IsPositive) (hc : IsCompactOperator S) {μ : ℝ}
    (hμ : 0 < μ) : {j | S.eigenvalueSeq j = μ}.encard =
      (Module.rank ℂ (eigenspace (S : End ℂ E) (μ : ℂ))).toENat := by
  obtain ⟨w, b, hb, hSb, -⟩ := exists_hilbertBasis_eigenvectors_of_isPositive hS hc
  rw [toENat_rank_eigenspace_eq_encard hS.isSelfAdjoint hSb μ]
  have h1 : {j | S.eigenvalueSeq j = μ} = S.approxNumber ⁻¹' {μ.toNNReal} := by
    ext j
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      eigenvalueSeq_eq_approxNumber hS hc j, ← NNReal.coe_inj, Real.coe_toNNReal _ hμ.le]
  have h2 : {i | ‖S (b i)‖ = μ} = (fun i ↦ ‖S (b i)‖₊) ⁻¹' {μ.toNNReal} := by
    ext i
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← NNReal.coe_inj,
      Real.coe_toNNReal _ hμ.le, coe_nnNorm]
  rw [h1, h2]
  exact ENNReal.encard_preimage_singleton_eq_of_encard_setOf_lt_eq
    (fun t ht ↦ hb.finite_setOf_lt_approxNumber hc ht)
    (fun t _ ↦ hb.encard_setOf_lt_approxNumber t) (Real.toNNReal_pos.mpr hμ).ne'

/-- The multiplicity of every positive eigenvalue `μ` of a positive compact operator `S` is the
number of times it occurs in the eigenvalue sequence. -/
theorem card_setOf_eigenvalueSeq_eq (hS : S.IsPositive) (hc : IsCompactOperator S) {μ : ℝ}
    (hμ : 0 < μ) :
    Nat.card {j | S.eigenvalueSeq j = μ} = finrank ℂ (eigenspace (S : End ℂ E) (μ : ℂ)) := by
  rw [Nat.card_coe_set_eq, Set.ncard_def, encard_setOf_eigenvalueSeq_eq hS hc hμ,
    Cardinal.toNat_toENat]
  rfl

/-- The positive terms of the eigenvalue sequence of a positive compact operator are
eigenvalues. -/
theorem hasEigenvalue_eigenvalueSeq (hS : S.IsPositive) (hc : IsCompactOperator S) {j : ℕ}
    (hj : 0 < S.eigenvalueSeq j) : HasEigenvalue (S : End ℂ E) (S.eigenvalueSeq j : ℂ) := by
  have hne : {k | S.eigenvalueSeq k = S.eigenvalueSeq j}.encard ≠ 0 :=
    Set.encard_ne_zero.mpr ⟨j, rfl⟩
  rw [encard_setOf_eigenvalueSeq_eq hS hc hj, Ne, Cardinal.toENat_eq_zero,
    Submodule.rank_eq_zero] at hne
  exact hasEigenvalue_iff.mpr hne

/-- Every positive eigenvalue of a positive compact operator occurs in the eigenvalue
sequence. -/
theorem exists_eigenvalueSeq_eq (hS : S.IsPositive) (hc : IsCompactOperator S) {μ : ℝ}
    (hμ : 0 < μ) (h : HasEigenvalue (S : End ℂ E) (μ : ℂ)) : ∃ j, S.eigenvalueSeq j = μ := by
  have hne : (Module.rank ℂ (eigenspace (S : End ℂ E) (μ : ℂ))).toENat ≠ 0 := by
    rw [Ne, Cardinal.toENat_eq_zero, Submodule.rank_eq_zero]
    exact hasEigenvalue_iff.mp h
  rw [← encard_setOf_eigenvalueSeq_eq hS hc hμ, Set.encard_ne_zero] at hne
  exact hne

/-- Sums of functions of the eigenvalues of a positive compact operator, counted with
multiplicity, can be computed along the eigenvalue sequence. -/
theorem tsum_comp_eigenvalueSeq (hS : S.IsPositive) (hc : IsCompactOperator S)
    {f : ℝ → ℝ≥0∞} (hf : f 0 = 0) : ∑' j, f (S.eigenvalueSeq j) = S.eigenvalueSum f := by
  obtain ⟨w, b, hb, hSb, hfin⟩ := exists_hilbertBasis_eigenvectors_of_isPositive hS hc
  rw [eigenvalueSum_eq_tsum hS.isSelfAdjoint hSb hfin hf]
  simp_rw [eigenvalueSeq_eq_approxNumber hS hc]
  exact hb.tsum_comp_approxNumber hc (f := fun x : ℝ≥0 ↦ f x) hf

end PositiveCompact

/-- If `R` is a positive operator and `R (R x) = s ^ 2 • x` with `s ≥ 0`, then `R x = s • x`. -/
theorem IsPositive.apply_eq_smul_of_apply_apply_eq {R : E →L[ℂ] E} (hR : R.IsPositive) {x : E}
    {s : ℝ} (hs : 0 ≤ s) (h : R (R x) = ((s ^ 2 : ℝ) : ℂ) • x) : R x = (s : ℂ) • x := by
  obtain rfl | hs := hs.eq_or_lt
  · have h0 : R (R x) = 0 := by simpa using h
    have h1 : ⟪R x, R x⟫_ℂ = 0 := by rw [hR.inner_left_eq_inner_right, h0, inner_zero_right]
    simpa using h1
  · set y := R x - (s : ℂ) • x with hy
    have hRy : R y = -((s : ℂ) • y) := by
      rw [hy, map_sub, map_smul, h, smul_sub, smul_smul, neg_sub]
      push_cast
      ring_nf
    have h2 : RCLike.re ⟪y, R y⟫_ℂ = -(s * ‖y‖ ^ 2) := by
      rw [hRy, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    have h3 := hR.re_inner_nonneg_right y
    have hy0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    have hy1 : y = 0 := by simpa using hy0
    rwa [hy, sub_eq_zero] at hy1

section SingularValue

variable [CompleteSpace E] [CompleteSpace F] {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}

/-- A Schmidt basis for `T` consists of eigenvectors of `|T|`, with eigenvalues `‖T (b i)‖`. -/
theorem IsSchmidtBasis.abs_apply (hb : T.IsSchmidtBasis b) (i : ι) :
    T.abs (b i) = (‖T (b i)‖ : ℂ) • b i := by
  refine (isPositive_abs T).apply_eq_smul_of_apply_apply_eq (norm_nonneg _) ?_
  rw [← comp_apply, abs_comp_abs]
  exact hb.adjoint_comp_self_apply i

/-- The singular values `s_{j+1}(T) = λ_{j+1}(|T|)` of the thesis, (2.39). The index starts at `0`,
as for `LinearMap.singularValues`: `T.singularValue j` is the `(j + 1)`-st largest singular value
of `T`, counted with multiplicity. -/
noncomputable def singularValue (T : E →L[ℂ] F) (j : ℕ) : ℝ := T.abs.eigenvalueSeq j

/-- The singular values are nonnegative. -/
theorem singularValue_nonneg (T : E →L[ℂ] F) (j : ℕ) : 0 ≤ T.singularValue j :=
  T.abs.eigenvalueSeq_nonneg j

/-- The sequence of singular values is non-increasing. -/
theorem antitone_singularValue (T : E →L[ℂ] F) : Antitone T.singularValue :=
  T.abs.antitone_eigenvalueSeq

/-- The singular values of a positive operator are the terms of its eigenvalue sequence. -/
theorem IsPositive.singularValue_eq {S : E →L[ℂ] E} (hS : S.IsPositive) (j : ℕ) :
    S.singularValue j = S.eigenvalueSeq j := by
  rw [singularValue, hS.abs_eq_self]

/-- For an operator with a Schmidt basis, the singular values are the approximation numbers. -/
theorem IsSchmidtBasis.singularValue_eq_approxNumber (hb : T.IsSchmidtBasis b) (j : ℕ) :
    T.singularValue j = T.approxNumber j :=
  hb.eigenvalueSeq_eq_approxNumber (isSelfAdjoint_abs T) hb.abs_apply j

/-- The singular values of a compact operator are its approximation numbers. -/
theorem singularValue_eq_approxNumber (hT : IsCompactOperator T) (j : ℕ) :
    T.singularValue j = T.approxNumber j := by
  obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
  exact hb.singularValue_eq_approxNumber j

/-- The singular values of a compact operator tend to zero. -/
theorem tendsto_singularValue_zero (hT : IsCompactOperator T) :
    Tendsto T.singularValue atTop (𝓝 0) := by
  have h : T.singularValue = fun j ↦ (T.approxNumber j : ℝ) :=
    funext (singularValue_eq_approxNumber hT)
  rw [h]
  simpa using NNReal.tendsto_coe.mpr hT.tendsto_approxNumber

/-- The `p`-th power of the Schatten `p`-norm of a compact operator is the sum of the `p`-th powers
of its singular values, see (2.43) of the thesis. -/
theorem eSchattenNorm_rpow_eq_tsum_singularValue (hT : IsCompactOperator T) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    T.eSchattenNorm p ^ p.toReal = ∑' j, ENNReal.ofReal (T.singularValue j) ^ p.toReal := by
  rw [eSchattenNorm_rpow hp₀ hp]
  simp_rw [singularValue_eq_approxNumber hT, ENNReal.ofReal_coe_nnreal]

/-- The Schatten `p`-norm of a compact operator is the `ℓᵖ`-norm of its sequence of singular
values, (2.43) of the thesis. -/
theorem eSchattenNorm_eq_tsum_singularValue (hT : IsCompactOperator T) {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) : T.eSchattenNorm p =
      (∑' j, ENNReal.ofReal (T.singularValue j) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eSchattenNorm_eq hp₀ hp]
  simp_rw [singularValue_eq_approxNumber hT, ENNReal.ofReal_coe_nnreal]

/-- A compact operator and its adjoint have the same singular values. -/
theorem singularValue_adjoint (hT : IsCompactOperator T) (j : ℕ) :
    (T†).singularValue j = T.singularValue j := by
  rw [singularValue_eq_approxNumber hT.adjoint, singularValue_eq_approxNumber hT,
    approxNumber_adjoint]

/-- The eigenvalue sequence of `T† ∘L T` is the sequence of squares of the singular values of the
compact operator `T`. -/
theorem eigenvalueSeq_adjoint_comp_self (hT : IsCompactOperator T) (j : ℕ) :
    (T† ∘L T).eigenvalueSeq j = T.singularValue j ^ 2 := by
  rw [eigenvalueSeq_eq_approxNumber (isPositive_adjoint_comp_self T) (hT.clm_comp _),
    approxNumber_adjoint_comp_self hT, singularValue_eq_approxNumber hT, NNReal.coe_pow]

/-- The singular values of a compact operator `T` are the square roots of the terms of the
eigenvalue sequence of `T† ∘L T`, the second expression in (2.39) of the thesis. -/
theorem singularValue_eq_sqrt_eigenvalueSeq (hT : IsCompactOperator T) (j : ℕ) :
    T.singularValue j = √((T† ∘L T).eigenvalueSeq j) := by
  rw [eigenvalueSeq_adjoint_comp_self hT, Real.sqrt_sq (T.singularValue_nonneg j)]

/-- The eigenvalue sequence of `T ∘L T†` is the sequence of squares of the singular values of the
compact operator `T`. -/
theorem eigenvalueSeq_self_comp_adjoint (hT : IsCompactOperator T) (j : ℕ) :
    (T ∘L T†).eigenvalueSeq j = T.singularValue j ^ 2 := by
  have h := eigenvalueSeq_adjoint_comp_self hT.adjoint j
  rwa [adjoint_adjoint, singularValue_adjoint hT] at h

/-- For a compact operator `T`, the non-zero eigenvalues of `T ∘L T†` and `T† ∘L T` coincide,
counted with multiplicity. -/
theorem eigenvalueSeq_self_comp_adjoint_eq (hT : IsCompactOperator T) (j : ℕ) :
    (T ∘L T†).eigenvalueSeq j = (T† ∘L T).eigenvalueSeq j := by
  rw [eigenvalueSeq_self_comp_adjoint hT, eigenvalueSeq_adjoint_comp_self hT]

/-- For a compact operator `T`, every positive number has the same multiplicity as an eigenvalue of
`T ∘L T†` and of `T† ∘L T`. -/
theorem finrank_eigenspace_self_comp_adjoint (hT : IsCompactOperator T) {μ : ℝ} (hμ : 0 < μ) :
    finrank ℂ (eigenspace ((T ∘L T† : F →L[ℂ] F) : End ℂ F) (μ : ℂ)) =
      finrank ℂ (eigenspace ((T† ∘L T : E →L[ℂ] E) : End ℂ E) (μ : ℂ)) := by
  rw [← card_setOf_eigenvalueSeq_eq (isPositive_self_comp_adjoint T) (hT.comp_clm _) hμ,
    ← card_setOf_eigenvalueSeq_eq (isPositive_adjoint_comp_self T) (hT.clm_comp _) hμ]
  simp_rw [eigenvalueSeq_self_comp_adjoint_eq hT]

end SingularValue

section SingularValueDecomposition

/-- Two families of nonnegative reals with the same finite number of values above every positive
threshold are rearrangements of each other on their supports. -/
private theorem exists_equiv_of_encard_setOf_lt_eq {α β : Type*} {a : α → ℝ≥0} {c : β → ℝ≥0}
    (hfin : ∀ t, 0 < t → {x | t < a x}.Finite)
    (h : ∀ t, 0 < t → {x | t < a x}.encard = {y | t < c y}.encard) :
    ∃ e : {x // 0 < a x} ≃ {y // 0 < c y}, ∀ x, c (e x) = a x := by
  have hfin' : ∀ t, 0 < t → {y | t < c y}.Finite := fun t ht ↦ by
    rw [← Set.encard_lt_top_iff, ← h t ht, Set.encard_lt_top_iff]
    exact hfin t ht
  have key : ∀ v : ℝ≥0, Nonempty ({x : {x // 0 < a x} // a x.val = v} ≃
      {y : {y // 0 < c y} // c y.val = v}) := by
    intro v
    obtain rfl | hv := eq_or_ne v 0
    · have : IsEmpty {x : {x // 0 < a x} // a x.val = 0} :=
        ⟨fun x ↦ x.val.property.ne' x.property⟩
      have : IsEmpty {y : {y // 0 < c y} // c y.val = 0} :=
        ⟨fun y ↦ y.val.property.ne' y.property⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    have hv' : 0 < v := pos_iff_ne_zero.mpr hv
    let ea : {x : {x // 0 < a x} // a x.val = v} ≃ {x // a x = v} :=
      Equiv.subtypeSubtypeEquivSubtype fun {x} (hx : a x = v) ↦ hx ▸ hv'
    let ec : {y : {y // 0 < c y} // c y.val = v} ≃ {y // c y = v} :=
      Equiv.subtypeSubtypeEquivSubtype fun {y} (hy : c y = v) ↦ hy ▸ hv'
    have hfa : (a ⁻¹' {v}).Finite := (hfin (v / 2) (half_pos hv')).subset fun x hx ↦ by
      have hx' : a x = v := hx
      change v / 2 < a x
      rw [hx']
      exact NNReal.half_lt_self hv
    have hfc : (c ⁻¹' {v}).Finite := (hfin' (v / 2) (half_pos hv')).subset fun y hy ↦ by
      have hy' : c y = v := hy
      change v / 2 < c y
      rw [hy']
      exact NNReal.half_lt_self hv
    have : Finite {x // a x = v} := hfa.to_subtype
    have : Finite {y // c y = v} := hfc.to_subtype
    have hcard : Nat.card {x // a x = v} = Nat.card {y // c y = v} := by
      change Nat.card (a ⁻¹' {v}) = Nat.card (c ⁻¹' {v})
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_def, Set.ncard_def,
        ENNReal.encard_preimage_singleton_eq_of_encard_setOf_lt_eq hfin h hv]
    obtain ⟨e⟩ := Finite.card_eq.mp hcard
    exact ⟨(ea.trans e).trans ec.symm⟩
  exact ⟨Equiv.ofFiberEquiv (f := fun x : {x // 0 < a x} ↦ a x.val)
    (g := fun y : {y // 0 < c y} ↦ c y.val) fun v ↦ (key v).some,
    Equiv.ofFiberEquiv_map (f := fun x : {x // 0 < a x} ↦ a x.val)
      (g := fun y : {y // 0 < c y} ↦ c y.val) _⟩

variable [CompleteSpace E] [CompleteSpace F] {T : E →L[ℂ] F}

/-- The singular value decomposition of a compact operator `T`, (2.40) of the thesis: there are
orthonormal families `φ` in `E` and `ψ` in `F`, indexed by the indices `j` of the positive singular
values, such that `T x = ∑ j, s_j(T) ⟪φ j, x⟫ ψ j` for all `x`. -/
theorem exists_orthonormal_hasSum_singularValue (hT : IsCompactOperator T) :
    ∃ (φ : {j : ℕ // 0 < T.singularValue j} → E) (ψ : {j : ℕ // 0 < T.singularValue j} → F),
      Orthonormal ℂ φ ∧ Orthonormal ℂ ψ ∧
        ∀ x, HasSum (fun j : {j : ℕ // 0 < T.singularValue j} ↦
          ((T.singularValue j : ℂ) * ⟪φ j, x⟫_ℂ) • ψ j) (T x) := by
  obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
  obtain ⟨e, he⟩ := exists_equiv_of_encard_setOf_lt_eq (c := fun i ↦ ‖T (b i)‖₊)
    (fun t ht ↦ hb.finite_setOf_lt_approxNumber hT ht)
    (fun t _ ↦ hb.encard_setOf_lt_approxNumber t)
  let e' : {j : ℕ // 0 < T.singularValue j} ≃ {i // 0 < ‖T (b i)‖₊} :=
    (Equiv.subtypeEquivRight fun j ↦ by
      rw [singularValue_eq_approxNumber hT, NNReal.coe_pos]).trans e
  have he' : ∀ j, ‖T (b (e' j))‖ = T.singularValue j := fun j ↦ by
    rw [singularValue_eq_approxNumber hT, ← coe_nnNorm]
    exact congrArg NNReal.toReal (he _)
  have hne : ∀ j : {j : ℕ // 0 < T.singularValue j}, (T.singularValue j : ℂ) ≠ 0 :=
    fun j ↦ by exact_mod_cast j.property.ne'
  refine ⟨fun j ↦ b (e' j), fun j ↦ (T.singularValue j : ℂ)⁻¹ • T (b (e' j)),
    b.orthonormal.comp _ (Subtype.val_injective.comp e'.injective), ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩,
    fun x ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_of_nonneg (T.singularValue_nonneg j), he',
      inv_mul_cancel₀ j.property.ne']
  · have hjk' : (e' j : w) ≠ e' k := fun h ↦ hjk (e'.injective (Subtype.ext h))
    dsimp only
    rw [inner_smul_left, inner_smul_right, hb hjk', mul_zero, mul_zero]
  · have h1 : HasSum (fun i ↦ ⟪b i, x⟫_ℂ • T (b i)) (T x) := by
      simpa [b.repr_apply_apply] using T.hasSum (b.hasSum_repr x)
    have h2 : HasSum (fun i : {i // 0 < ‖T (b i)‖₊} ↦ ⟪b i, x⟫_ℂ • T (b i)) (T x) := by
      refine (hasSum_subtype_iff_of_support_subset (s := {i | 0 < ‖T (b i)‖₊}) ?_).mpr h1
      intro i hi
      by_contra hi'
      have h0 : T (b i) = 0 := by simpa using hi'
      exact hi (by simp [h0])
    convert e'.hasSum_iff.mpr h2 using 1
    ext j
    simp only [Function.comp_apply]
    rw [smul_smul, mul_comm (T.singularValue j : ℂ), mul_assoc, mul_inv_cancel₀ (hne j), mul_one]

end SingularValueDecomposition

end ContinuousLinearMap
