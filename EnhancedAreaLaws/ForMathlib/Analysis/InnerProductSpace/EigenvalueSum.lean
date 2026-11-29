/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceClass

/-!
# Sums over the eigenvalues of an operator

For a continuous linear operator `A` on an inner product space and a function `h : ℝ → M`, we
define `A.eigenvalueSum h` as the sum of `h` over the real eigenvalues of `A`, counted with
multiplicity. For a compact self-adjoint operator `A` and `h 0 = 0` this is the trace of the
operator `h(A)` defined by the functional calculus, and it makes sense for arbitrary (for example
discontinuous) functions `h`, without reference to a functional calculus.

## Main definitions

* `ContinuousLinearMap.eigenvalueSum A h`: the sum `∑ μ, dim (ker (A - μ)) • h μ` over the real
  eigenvalues `μ` of `A`.

## Main statements

* `ContinuousLinearMap.eigenvalueSum_mono`: monotonicity in `h` for `ℝ≥0∞`-valued functions; only
  the values of `h` at the eigenvalues of `A` matter.
* `ContinuousLinearMap.IsPositive.eigenvalue_mem_Icc`: the eigenvalues of an operator `A` with
  `0 ≤ A ≤ 1` lie in `[0, 1]`.
* `ContinuousLinearMap.eigenvalueSum_eq_tsum`: if `b` is a Hilbert basis of eigenvectors of a
  self-adjoint operator `A` with eigenvalues `l i`, each non-zero eigenvalue occurring finitely
  often, then `A.eigenvalueSum h = ∑' i, h (l i)` for `h 0 = 0`.
* `ContinuousLinearMap.exists_hilbertBasis_real_eigenvalues`: a compact self-adjoint operator has a
  Hilbert basis of eigenvectors with real eigenvalues of finite multiplicity (except possibly `0`).
* `ContinuousLinearMap.eSchattenNorm_rpow_eq_eigenvalueSum_of_apply_eq`: if `B` acts on the
  eigenvectors of a compact self-adjoint operator `A` as a function `g` of the eigenvalue (for
  example `B = g(A)` for a polynomial `g`), then `‖B‖_p ^ p` is the sum of `|g μ| ^ p` over the
  eigenvalues `μ` of `A`.
* `ContinuousLinearMap.trace_eq_eigenvalueSum_of_apply_eq`: in the same situation, the trace of
  `B` is the sum of `g μ` over the eigenvalues `μ` of `A`.
* `ContinuousLinearMap.eSchattenNorm_rpow_eq_eigenvalueSum`: for a compact self-adjoint operator
  `A`, `‖A‖_p ^ p` is the sum of `|μ| ^ p` over the eigenvalues `μ` of `A`.

## Implementation notes

Eigenvalues of infinite multiplicity do not contribute to `A.eigenvalueSum h`, since
`Module.finrank` of an infinite-dimensional space is zero. For a compact operator only the
eigenvalue `0` can have infinite multiplicity.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Module End

namespace ContinuousLinearMap

variable {𝕜 E ι M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The sum of a function `h` over the real eigenvalues of the operator `A`, counted with
multiplicity. Eigenvalues of infinite multiplicity do not contribute. For a compact self-adjoint
operator `A` and `h 0 = 0`, this is the trace of `h(A)`. -/
noncomputable def eigenvalueSum [AddCommMonoid M] [TopologicalSpace M] (A : E →L[𝕜] E)
    (h : ℝ → M) : M :=
  ∑' μ : ℝ, finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • h μ

section Basic

variable {A : E →L[𝕜] E}

theorem finrank_eigenspace_eq_zero_of_not_hasEigenvalue {μ : 𝕜}
    (hμ : ¬HasEigenvalue (A : End 𝕜 E) μ) : finrank 𝕜 (eigenspace (A : End 𝕜 E) μ) = 0 := by
  rw [hasEigenvalue_iff, not_not] at hμ
  rw [hμ, finrank_bot]

@[simp]
theorem eigenvalueSum_zero_fun [AddCommMonoid M] [TopologicalSpace M] (A : E →L[𝕜] E) :
    A.eigenvalueSum (0 : ℝ → M) = 0 := by
  simp [eigenvalueSum]

/-- Monotonicity of the eigenvalue sum: only the values of the functions at the eigenvalues of `A`
matter. -/
theorem eigenvalueSum_mono {h₁ h₂ : ℝ → ℝ≥0∞}
    (H : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → h₁ μ ≤ h₂ μ) :
    A.eigenvalueSum h₁ ≤ A.eigenvalueSum h₂ := by
  refine tsum_le_tsum fun μ ↦ ?_
  by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
  · exact nsmul_le_nsmul_right (H μ hμ) _
  · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]

/-- The eigenvalue sum only depends on the values of the function at the eigenvalues of `A`. -/
theorem eigenvalueSum_congr [AddCommMonoid M] [TopologicalSpace M] {h₁ h₂ : ℝ → M}
    (H : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → h₁ μ = h₂ μ) :
    A.eigenvalueSum h₁ = A.eigenvalueSum h₂ := by
  refine tsum_congr fun μ ↦ ?_
  by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
  · rw [H μ hμ]
  · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]

theorem eigenvalueSum_add (A : E →L[𝕜] E) (h₁ h₂ : ℝ → ℝ≥0∞) :
    A.eigenvalueSum (h₁ + h₂) = A.eigenvalueSum h₁ + A.eigenvalueSum h₂ := by
  simp [eigenvalueSum, tsum_add]

theorem eigenvalueSum_const_mul (A : E →L[𝕜] E) (c : ℝ≥0∞) (h : ℝ → ℝ≥0∞) :
    A.eigenvalueSum (fun x ↦ c * h x) = c * A.eigenvalueSum h := by
  simp only [eigenvalueSum, nsmul_eq_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun μ ↦ mul_left_comm _ _ _

end Basic

section Positive

variable {A : E →L[𝕜] E}

/-- The eigenvalues of an operator `A` with `0 ≤ A ≤ 1` lie in `[0, 1]`. -/
theorem IsPositive.eigenvalue_mem_Icc (hA : A.IsPositive) (hA' : (1 - A).IsPositive) {μ : ℝ}
    (hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)) : μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right, ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hμ' : HasEigenvalue ((1 - A : E →L[𝕜] E) : End 𝕜 E) (((1 - μ : ℝ) : 𝕜)) := by
    refine hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv.2⟩
    have h : A v = (μ : 𝕜) • v := hv.apply_eq_smul
    rw [mem_eigenspace_iff]
    change (1 - A) v = ((1 - μ : ℝ) : 𝕜) • v
    simp [h, sub_smul]
  linarith [eigenvalue_nonneg_of_nonneg hμ' hA'.re_inner_nonneg_right]

end Positive

section HilbertBasis

variable [CompleteSpace E] {A : E →L[𝕜] E} {b : HilbertBasis ι 𝕜 E} {l : ι → ℝ}

private theorem eigenspace_eq_span (hA : IsSelfAdjoint A) (hb : ∀ i, A (b i) = (l i : 𝕜) • b i)
    {μ : ℝ} (hfin : {i | l i = μ}.Finite) :
    eigenspace (A : End 𝕜 E) (μ : 𝕜) = Submodule.span 𝕜 (b '' {i | l i = μ}) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hx' : A x = (μ : 𝕜) • x := mem_eigenspace_iff.mp hx
    have h0 : ∀ i, l i ≠ μ → ⟪b i, x⟫_𝕜 = 0 := by
      intro i hi
      have h1 : ⟪A (b i), x⟫_𝕜 = ⟪b i, A x⟫_𝕜 := hA.isSymmetric (b i) x
      rw [hb i, hx', inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
      have h2 : ((l i : 𝕜) - μ) * ⟪b i, x⟫_𝕜 = 0 := by rw [sub_mul, h1, sub_self]
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hi
      · exact h
    have hx_eq : x = ∑ i ∈ hfin.toFinset, ⟪b i, x⟫_𝕜 • b i := by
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

private theorem finrank_eigenspace_eq_ncard (hA : IsSelfAdjoint A)
    (hb : ∀ i, A (b i) = (l i : 𝕜) • b i) {μ : ℝ} (hfin : {i | l i = μ}.Finite) :
    finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) = {i | l i = μ}.ncard := by
  have hli : LinearIndependent 𝕜 (fun i : {i | l i = μ} ↦ b i) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have : Fintype {i | l i = μ} := hfin.fintype
  rw [eigenspace_eq_span hA hb hfin, Set.image_eq_range, finrank_span_eq_card hli,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- If `b` is a Hilbert basis of eigenvectors of a self-adjoint operator `A` with eigenvalues
`l i`, and each non-zero eigenvalue occurs only finitely often, then the eigenvalue sum of a
function `h` with `h 0 = 0` is `∑' i, h (l i)`. -/
theorem eigenvalueSum_eq_tsum (hA : IsSelfAdjoint A) (hb : ∀ i, A (b i) = (l i : 𝕜) • b i)
    (hfin : ∀ μ : ℝ, μ ≠ 0 → {i | l i = μ}.Finite) {h : ℝ → ℝ≥0∞} (h0 : h 0 = 0) :
    A.eigenvalueSum h = ∑' i, h (l i) := by
  rw [ENNReal.tsum_comp_eq_tsum_encard_mul l h]
  refine tsum_congr fun μ ↦ ?_
  obtain rfl | hμ := eq_or_ne μ 0
  · simp [h0]
  · have h1 : l ⁻¹' {μ} = {i | l i = μ} := rfl
    rw [finrank_eigenspace_eq_ncard hA hb (hfin μ hμ), nsmul_eq_mul, h1,
      ← (hfin μ hμ).cast_ncard_eq]
    rfl

/-- A version of `ContinuousLinearMap.eigenvalueSum_eq_tsum` for functions with values in a
complete normed space, which requires summability. -/
theorem eigenvalueSum_eq_tsum_of_summable {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (hA : IsSelfAdjoint A) (hb : ∀ i, A (b i) = (l i : 𝕜) • b i)
    (hfin : ∀ μ : ℝ, μ ≠ 0 → {i | l i = μ}.Finite) {h : ℝ → V} (h0 : h 0 = 0)
    (hsum : Summable fun i ↦ h (l i)) : A.eigenvalueSum h = ∑' i, h (l i) := by
  have hsum' : Summable fun c : Σ μ : ℝ, {i // l i = μ} ↦ h (l (Equiv.sigmaFiberEquiv l c)) :=
    (Equiv.sigmaFiberEquiv l).summable_iff.mpr hsum
  rw [← (Equiv.sigmaFiberEquiv l).tsum_eq fun i ↦ h (l i),
    hsum'.tsum_sigma' fun μ ↦ hsum'.sigma_factor μ]
  refine tsum_congr fun μ ↦ ?_
  have hconst : ∀ i : {i // l i = μ}, h (l ((Equiv.sigmaFiberEquiv l) ⟨μ, i⟩)) = h μ :=
    fun i ↦ congrArg h i.property
  simp_rw [hconst]
  obtain rfl | hμ := eq_or_ne μ 0
  · simp [h0]
  · have : Fintype {i // l i = μ} := (hfin μ hμ).fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, finrank_eigenspace_eq_ncard hA hb
      (hfin μ hμ), ← Nat.card_eq_fintype_card]
    rfl

end HilbertBasis

section SchmidtBasis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [CompleteSpace E] {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}

/-- An operator with a Schmidt basis `b` such that only finitely many of the numbers `‖T (b i)‖`
exceed any given positive threshold is compact. -/
theorem IsSchmidtBasis.isCompactOperator_of_finite_setOf_lt (hb : T.IsSchmidtBasis b)
    (h : ∀ t : ℝ≥0, 0 < t → {i | t < ‖T (b i)‖₊}.Finite) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto_approxNumber
    (tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩)
  have hfin := h (ε / 2) (half_pos hε)
  have hle : T.approxNumber hfin.toFinset.card ≤ ε / 2 :=
    hb.approxNumber_card_le fun i hi ↦ by simpa using hi
  exact Filter.eventually_atTop.mpr ⟨hfin.toFinset.card, fun n hn ↦
    ((T.antitone_approxNumber hn).trans hle).trans_lt (NNReal.half_lt_self hε.ne')⟩

/-- A version of `ContinuousLinearMap.IsSchmidtBasis.eSchattenNorm_rpow` which does not assume that
the operator is compact. -/
theorem IsSchmidtBasis.eSchattenNorm_rpow' (hb : T.IsSchmidtBasis b) {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) : T.eSchattenNorm p ^ p.toReal = ∑' i, ‖T (b i)‖ₑ ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  by_cases hT : IsCompactOperator T
  · exact hb.eSchattenNorm_rpow hT hp₀ hp
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp hT, ENNReal.top_rpow_of_pos hpos]
    by_contra hne
    refine hT (hb.isCompactOperator_of_finite_setOf_lt fun t ht ↦ ?_)
    have hfin := ENNReal.finite_const_le_of_tsum_ne_top (Ne.symm hne)
      (ε := (t : ℝ≥0∞) ^ p.toReal) (ENNReal.rpow_pos (by exact_mod_cast ht) ENNReal.coe_ne_top).ne'
    refine hfin.subset fun i hi ↦ ?_
    have hi' : t < ‖T (b i)‖₊ := hi
    change (t : ℝ≥0∞) ^ p.toReal ≤ ‖T (b i)‖ₑ ^ p.toReal
    rw [eNorm_eq_nnNorm]
    gcongr

end SchmidtBasis

section Compact

variable [CompleteSpace E] {A : E →L[𝕜] E}

/-- A compact self-adjoint operator has a Hilbert basis of eigenvectors with real eigenvalues, and
every non-zero eigenvalue occurs only finitely often. -/
theorem exists_hilbertBasis_real_eigenvalues (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E) (l : w → ℝ),
      (∀ i, A (b i) = (l i : 𝕜) • b i) ∧ ∀ ν : ℝ, ν ≠ 0 → {i | l i = ν}.Finite := by
  obtain ⟨w, b, hbw, hw⟩ := exists_hilbertBasis_eigenvectors hc hA.isSymmetric
  choose! μ hμ using hw
  have hmem : ∀ i : w, b i ∈ w := fun i ↦ by rw [hbw]; exact i.property
  have hne : ∀ i : w, b i ≠ 0 := fun i ↦ b.orthonormal.ne_zero i
  have hreal : ∀ i : w, ((RCLike.re (μ (b i)) : ℝ) : 𝕜) = μ (b i) := fun i ↦ by
    have h := hA.isSymmetric.conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (hμ _ (hmem i)), hne i⟩)
    exact (RCLike.conj_eq_iff_re.mp h)
  have hb : ∀ i, A (b i) = ((RCLike.re (μ (b i)) : ℝ) : 𝕜) • b i := fun i ↦ by
    rw [hreal]
    exact hμ _ (hmem i)
  have hS : A.IsSchmidtBasis b := fun i j hij ↦ by
    change ⟪A (b i), A (b j)⟫_𝕜 = 0
    rw [hb i, hb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm : ∀ i, ‖A (b i)‖₊ = ‖RCLike.re (μ (b i))‖₊ := fun i ↦ by
    rw [hb i, nnNorm_smul, ← NNReal.coe_inj]
    simp [b.orthonormal.1 i]
  refine ⟨w, b, fun i ↦ RCLike.re (μ (b i)), hb, fun ν hν ↦ ?_⟩
  refine (hS.finite_setOf_lt_nnNorm_apply hc (t := ‖ν‖₊ / 2)
    (half_pos (by simpa using hν))).subset fun i hi ↦ ?_
  have hi' : RCLike.re (μ (b i)) = ν := hi
  change ‖ν‖₊ / 2 < ‖A (b i)‖₊
  rw [hnorm, hi']
  exact NNReal.half_lt_self (by simpa using hν)

/-- If `B` acts on the eigenvectors of a compact self-adjoint operator `A` as a function `g` of the
eigenvalue (for example `B = g(A)` for a polynomial `g` without constant term), then the `p`-th
power of the Schatten `p`-norm of `B` is the sum of `|g μ| ^ p` over the eigenvalues `μ` of `A`. -/
theorem eSchattenNorm_rpow_eq_eigenvalueSum_of_apply_eq (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) {B : E →L[𝕜] E} {g : ℝ → 𝕜} (hg : g 0 = 0)
    (hB : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → B x = g μ • x) {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) : B.eSchattenNorm p ^ p.toReal = A.eigenvalueSum fun x ↦ ‖g x‖ₑ ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  obtain ⟨w, b, l, hb, hfin⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  have hBb : ∀ i, B (b i) = g (l i) • b i := fun i ↦ hB _ _ (hb i)
  have hS : B.IsSchmidtBasis b := fun i j hij ↦ by
    change ⟪B (b i), B (b j)⟫_𝕜 = 0
    rw [hBb i, hBb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm : ∀ i, ‖B (b i)‖ₑ = ‖g (l i)‖ₑ := fun i ↦ by
    rw [hBb i, eNorm_smul, ← ofReal_norm (b i), b.orthonormal.1 i]
    simp
  rw [hS.eSchattenNorm_rpow' hp₀ hp, eigenvalueSum_eq_tsum hA hb hfin
    (by simp [hg, ENNReal.zero_rpow_of_pos hpos])]
  exact tsum_congr fun i ↦ by rw [hnorm]

/-- If `B` is a trace class operator which acts on the eigenvectors of a compact self-adjoint
operator `A` as a function `g` of the eigenvalue (for example `B = g(A)` for a polynomial `g`
without constant term), then the trace of `B` is the sum of `g μ` over the eigenvalues `μ` of
`A`. -/
theorem trace_eq_eigenvalueSum_of_apply_eq (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {B : E →L[𝕜] E} {g : ℝ → 𝕜} (hg : g 0 = 0)
    (hB : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → B x = g μ • x) (hB1 : B.eSchattenNorm 1 ≠ ∞) :
    B.trace = A.eigenvalueSum g := by
  obtain ⟨w, b, l, hb, hfin⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  have hBb : ∀ i, ⟪b i, B (b i)⟫_𝕜 = g (l i) := fun i ↦ by
    rw [hB _ _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hsum : Summable fun i ↦ g (l i) := by
    simpa only [hBb] using summable_inner_apply hB1 b
  rw [trace_eq_tsum hB1 b, eigenvalueSum_eq_tsum_of_summable hA hb hfin hg hsum]
  exact tsum_congr hBb

/-- For a compact self-adjoint operator `A`, the `p`-th power of the Schatten `p`-norm is the sum
of `|μ| ^ p` over the eigenvalues `μ` of `A`, counted with multiplicity. -/
theorem eSchattenNorm_rpow_eq_eigenvalueSum (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    A.eSchattenNorm p ^ p.toReal = A.eigenvalueSum fun x ↦ ‖x‖ₑ ^ p.toReal := by
  have h := eSchattenNorm_rpow_eq_eigenvalueSum_of_apply_eq hA hc (B := A)
    (g := fun x ↦ (x : 𝕜)) (by simp) (fun x μ hx ↦ hx) hp₀ hp
  rw [h]
  refine eigenvalueSum_congr fun μ _ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_ofReal, Real.norm_eq_abs]

end Compact

end ContinuousLinearMap
