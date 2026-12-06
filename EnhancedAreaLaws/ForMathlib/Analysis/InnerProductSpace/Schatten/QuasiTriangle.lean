/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.McCarthy
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Positive

/-!
# The `p`-triangle inequality for positive operators

For `0 < p ≤ 1` the Schatten `p`-quasi-norm satisfies the `p`-triangle inequality
`‖A + B‖_p ^ p ≤ ‖A‖_p ^ p + ‖B‖_p ^ p`. In this file we prove this for positive operators, in the
form `‖S† ∘L S + T† ∘L T‖_p ^ p ≤ ‖S† ∘L S‖_p ^ p + ‖T† ∘L T‖_p ^ p` for operators `S` and `T`
with a common domain. This is a special case of Rotfel'd's trace inequality
`tr f(A + B) ≤ tr f(A) + tr f(B)` for concave functions `f` with `f 0 = 0`.

The proof combines McCarthy's inequality with the fact that `S† ∘L S + T† ∘L T = Y† ∘L Y`, where
`Y x = (S x, T x)` maps into the `L²` product of the codomains.

## Main definitions

* `HilbertBasis.prod`: the Hilbert basis of an `L²` product built from Hilbert bases of the
  factors.
* `ContinuousLinearMap.prodL2 S T`: the operator `x ↦ (S x, T x)` into the `L²` product.

## Main statements

* `ContinuousLinearMap.eSchattenNorm_rpow_adjoint_comp_self_add_le`: the `p`-triangle inequality
  for `S† ∘L S + T† ∘L T`.
* `ContinuousLinearMap.IsPositive.eSchattenNorm_rpow_add_le`: the `p`-triangle inequality for
  positive operators on a complex Hilbert space.
* `ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul`: for arbitrary operators between normed
  spaces, the `p`-triangle inequality holds up to a factor `2`.

The `p`-triangle inequality for arbitrary operators between complex Hilbert spaces is
`ContinuousLinearMap.eSchattenNorm_rpow_add_le` in `QuasiTriangleGeneral.lean`; its proof reduces it
to the positive case proved here.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct

variable {𝕜 E F₁ F₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

/-- The Hilbert basis of the `L²` product of two Hilbert spaces built from Hilbert bases of the
factors. -/
noncomputable def HilbertBasis.prod (b₁ : HilbertBasis ι₁ 𝕜 F₁) (b₂ : HilbertBasis ι₂ 𝕜 F₂) :
    HilbertBasis (ι₁ ⊕ ι₂) 𝕜 (WithLp 2 (F₁ × F₂)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := Sum.elim (fun i ↦ WithLp.toLp 2 (b₁ i, 0)) (fun j ↦ WithLp.toLp 2 (0, b₂ j)))
    (by
      refine ⟨?_, ?_⟩
      · rintro (i | j)
        · simpa [WithLp.prod_norm_eq_of_L2] using b₁.orthonormal.1 i
        · simpa [WithLp.prod_norm_eq_of_L2] using b₂.orthonormal.1 j
      · rintro (i | j) (i' | j') h
        · simpa using b₁.orthonormal.2 (fun h' ↦ h (congrArg Sum.inl h'))
        · simp
        · simp
        · simpa using b₂.orthonormal.2 (fun h' ↦ h (congrArg Sum.inr h')))
    (by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_orthogonal] at hx
      have h₁ : (WithLp.ofLp x).1 = 0 := b₁.eq_zero_of_forall_inner_eq_zero fun i ↦ by
        simpa using hx _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have h₂ : (WithLp.ofLp x).2 = 0 := b₂.eq_zero_of_forall_inner_eq_zero fun j ↦ by
        simpa using hx _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      rw [Submodule.mem_bot]
      exact WithLp.ofLp_injective 2 (Prod.ext h₁ h₂))

@[simp]
theorem HilbertBasis.prod_inl (b₁ : HilbertBasis ι₁ 𝕜 F₁) (b₂ : HilbertBasis ι₂ 𝕜 F₂) (i : ι₁) :
    b₁.prod b₂ (Sum.inl i) = WithLp.toLp 2 (b₁ i, 0) := by
  simp [HilbertBasis.prod]

@[simp]
theorem HilbertBasis.prod_inr (b₁ : HilbertBasis ι₁ 𝕜 F₁) (b₂ : HilbertBasis ι₂ 𝕜 F₂) (j : ι₂) :
    b₁.prod b₂ (Sum.inr j) = WithLp.toLp 2 (0, b₂ j) := by
  simp [HilbertBasis.prod]

namespace ContinuousLinearMap

/-- The operator `x ↦ (S x, T x)` into the `L²` product of the codomains of `S` and `T`. -/
noncomputable def prodL2 (S : E →L[𝕜] F₁) (T : E →L[𝕜] F₂) : E →L[𝕜] WithLp 2 (F₁ × F₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm : F₁ × F₂ →L[𝕜] WithLp 2 (F₁ × F₂)) ∘L
    S.prod T

omit [CompleteSpace E] [CompleteSpace F₁] [CompleteSpace F₂] in
@[simp]
theorem prodL2_apply (S : E →L[𝕜] F₁) (T : E →L[𝕜] F₂) (x : E) :
    S.prodL2 T x = WithLp.toLp 2 (S x, T x) := rfl

theorem adjoint_prodL2_apply (S : E →L[𝕜] F₁) (T : E →L[𝕜] F₂) (y : WithLp 2 (F₁ × F₂)) :
    ((S.prodL2 T)†) y = (S†) (WithLp.ofLp y).1 + (T†) (WithLp.ofLp y).2 := by
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [adjoint_inner_left, inner_add_left, adjoint_inner_left, adjoint_inner_left]
  simp

theorem adjoint_prodL2_comp_prodL2 (S : E →L[𝕜] F₁) (T : E →L[𝕜] F₂) :
    (S.prodL2 T)† ∘L S.prodL2 T = S† ∘L S + T† ∘L T := by
  ext x
  simp [adjoint_prodL2_apply]

private theorem rpow_sq_toReal (x : ℝ≥0∞) (p : ℝ≥0∞) :
    (x ^ 2) ^ p.toReal = x ^ (2 * p).toReal := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  simp

private theorem eSchattenNorm_rpow_adjoint_comp_self (S : E →L[𝕜] F₁) (p : ℝ≥0∞) :
    (S† ∘L S).eSchattenNorm p ^ p.toReal = S.eSchattenNorm (2 * p) ^ (2 * p).toReal := by
  rw [eSchattenNorm_adjoint_comp_self, rpow_sq_toReal]

/-- The **`p`-triangle inequality** for the Schatten `p`-quasi-norm, `0 < p ≤ 1`, and positive
operators of the form `S† ∘L S` and `T† ∘L T`. -/
theorem eSchattenNorm_rpow_adjoint_comp_self_add_le (S : E →L[𝕜] F₁) (T : E →L[𝕜] F₂)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (S† ∘L S + T† ∘L T).eSchattenNorm p ^ p.toReal ≤
      (S† ∘L S).eSchattenNorm p ^ p.toReal + (T† ∘L T).eSchattenNorm p ^ p.toReal := by
  have hp' : p ≠ ∞ := (hp.trans_lt ENNReal.one_lt_top).ne
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  have h2p₀ : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp₀
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp'
  have h2p_le : 2 * p ≤ 2 := by simpa using mul_le_mul_right hp 2
  by_cases hS : IsCompactOperator S
  swap
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp'
      (mt isCompactOperator_adjoint_comp_self_iff.mp hS), ENNReal.top_rpow_of_pos hpos]
    simp
  by_cases hT : IsCompactOperator T
  swap
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp'
      (mt isCompactOperator_adjoint_comp_self_iff.mp hT), ENNReal.top_rpow_of_pos hpos]
    simp
  obtain ⟨w₁, b₁, hb₁⟩ := (hS.adjoint).exists_isSchmidtBasis
  obtain ⟨w₂, b₂, hb₂⟩ := (hT.adjoint).exists_isSchmidtBasis
  rw [← adjoint_prodL2_comp_prodL2, eSchattenNorm_rpow_adjoint_comp_self,
    eSchattenNorm_rpow_adjoint_comp_self, eSchattenNorm_rpow_adjoint_comp_self,
    ← eSchattenNorm_adjoint (S.prodL2 T), ← eSchattenNorm_adjoint S, ← eSchattenNorm_adjoint T,
    hb₁.eSchattenNorm_rpow hS.adjoint h2p₀ h2p, hb₂.eSchattenNorm_rpow hT.adjoint h2p₀ h2p]
  refine ((S.prodL2 T)†).eSchattenNorm_rpow_le_tsum_eNorm_apply_rpow h2p₀ h2p_le
    (b₁.prod b₂) |>.trans_eq ?_
  refine (HasSum.sum
    (f := fun k ↦ ‖((S.prodL2 T)†) (b₁.prod b₂ k)‖ₑ ^ (2 * p).toReal) ?_ ?_).tsum_eq
  · simpa [Function.comp_def, adjoint_prodL2_apply] using
      (CompleteLattice.summable (f := fun i ↦ ‖(S†) (b₁ i)‖ₑ ^ (2 * p).toReal)).hasSum
  · simpa [Function.comp_def, adjoint_prodL2_apply] using
      (CompleteLattice.summable (f := fun j ↦ ‖(T†) (b₂ j)‖ₑ ^ (2 * p).toReal)).hasSum

/-- The **`p`-triangle inequality** for the Schatten `p`-quasi-norm, `0 < p ≤ 1`, and positive
operators on a complex Hilbert space. -/
theorem IsPositive.eSchattenNorm_rpow_add_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H} (hA : A.IsPositive)
    (hB : B.IsPositive) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (A + B).eSchattenNorm p ^ p.toReal ≤
      A.eSchattenNorm p ^ p.toReal + B.eSchattenNorm p ^ p.toReal := by
  obtain ⟨S, rfl⟩ := hA.exists_adjoint_comp_self_eq
  obtain ⟨T, rfl⟩ := hB.exists_adjoint_comp_self_eq
  exact eSchattenNorm_rpow_adjoint_comp_self_add_le S T hp₀ hp

/-- A quasi-triangle inequality for the Schatten `p`-quasi-norm, `0 < p ≤ 1`, of arbitrary
operators between normed spaces: the `p`-triangle inequality holds up to a factor `2`. -/
theorem eSchattenNorm_rpow_add_le_two_mul {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S T : E →L[𝕜] F) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (S + T).eSchattenNorm p ^ p.toReal ≤
      2 * (S.eSchattenNorm p ^ p.toReal + T.eSchattenNorm p ^ p.toReal) := by
  have hp' : p ≠ ∞ := (hp.trans_lt ENNReal.one_lt_top).ne
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  have hle : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  rw [eSchattenNorm_rpow hp₀ hp', eSchattenNorm_rpow hp₀ hp', eSchattenNorm_rpow hp₀ hp']
  refine (tsum_approxNumber_add_rpow_le S T hpos.le).trans ?_
  gcongr
  exact ENNReal.tsum_add_rpow_le _ _ hpos.le hle

end ContinuousLinearMap
