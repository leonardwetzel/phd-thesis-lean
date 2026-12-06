/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.QuasiTriangle

/-!
# The self-adjoint dilation of an operator

For a continuous linear map `T : E →L[𝕜] F` between Hilbert spaces, the *self-adjoint dilation* of
`T` is the operator `(x, y) ↦ (T† y, T x)` on the `L²` product `WithLp 2 (E × F)`, that is, the
block operator matrix with `T†` and `T` off the diagonal. It is self-adjoint, additive in `T`, and
its singular values are those of `T`, each counted twice. It reduces inequalities for Schatten
norms of arbitrary operators to inequalities for self-adjoint operators.

## Main definitions

* `ContinuousLinearMap.selfAdjointDilation T`: the self-adjoint dilation of `T`.

## Main statements

* `ContinuousLinearMap.isSelfAdjoint_selfAdjointDilation`: the dilation is self-adjoint.
* `ContinuousLinearMap.selfAdjointDilation_add`: the dilation is additive in `T`.
* `ContinuousLinearMap.isCompactOperator_selfAdjointDilation_iff`: the dilation of `T` is compact
  if and only if `T` is compact.
* `ContinuousLinearMap.isSchmidtBasis_selfAdjointDilation`: Schmidt bases of `T` and `T†` combine
  to a Schmidt basis of the dilation.
* `ContinuousLinearMap.eSchattenNorm_rpow_selfAdjointDilation`: for `0 < p < ∞`, the `p`-th power
  of the Schatten `p`-norm of the dilation of `T` is twice that of `T`.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The *self-adjoint dilation* of an operator `T : E →L[𝕜] F` between Hilbert spaces: the operator
`(x, y) ↦ (T† y, T x)` on the `L²` product `WithLp 2 (E × F)`, i.e. the block operator matrix with
`T†` and `T` off the diagonal. -/
noncomputable def selfAdjointDilation (T : E →L[𝕜] F) :
    WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (T† ∘L WithLp.sndL 2 𝕜 E F).prodL2 (T ∘L WithLp.fstL 2 𝕜 E F)

/-- The self-adjoint dilation of `T` maps `(x, y)` to `(T† y, T x)`. -/
@[simp]
theorem selfAdjointDilation_apply (T : E →L[𝕜] F) (x : WithLp 2 (E × F)) :
    selfAdjointDilation T x = WithLp.toLp 2 ((T†) x.snd, T x.fst) :=
  rfl

/-- The self-adjoint dilation of `T` maps `(x, y)` to `(T† y, T x)`. -/
theorem selfAdjointDilation_toLp (T : E →L[𝕜] F) (x : E) (y : F) :
    selfAdjointDilation T (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 ((T†) y, T x) :=
  rfl

/-- The self-adjoint dilation is self-adjoint. -/
theorem isSelfAdjoint_selfAdjointDilation (T : E →L[𝕜] F) :
    IsSelfAdjoint (selfAdjointDilation T) := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  simp [adjoint_inner_left, adjoint_inner_right, add_comm]

/-- The self-adjoint dilation is additive. -/
theorem selfAdjointDilation_add (S T : E →L[𝕜] F) :
    selfAdjointDilation (S + T) = selfAdjointDilation S + selfAdjointDilation T := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [← WithLp.toLp_add]

/-- The self-adjoint dilation of `T` is compact if and only if `T` is compact. -/
theorem isCompactOperator_selfAdjointDilation_iff {T : E →L[𝕜] F} :
    IsCompactOperator (selfAdjointDilation T) ↔ IsCompactOperator T := by
  refine ⟨fun h ↦ ?_, fun hT ↦ ?_⟩
  · -- `T x` is the second component of the dilation applied to `(x, 0)`
    have h' := (h.comp_clm ((ContinuousLinearMap.id 𝕜 E).prodL2 (0 : E →L[𝕜] F))).clm_comp
      (WithLp.sndL 2 𝕜 E F)
    convert h' using 1
    ext x
    simp
  · -- the dilation is the sum of `(x, y) ↦ (T† y, 0)` and `(x, y) ↦ (0, T x)`
    have h₁ := (hT.adjoint.comp_clm (WithLp.sndL 2 𝕜 E F)).clm_comp
      ((ContinuousLinearMap.id 𝕜 E).prodL2 (0 : E →L[𝕜] F))
    have h₂ := (hT.comp_clm (WithLp.fstL 2 𝕜 E F)).clm_comp
      ((0 : F →L[𝕜] E).prodL2 (ContinuousLinearMap.id 𝕜 F))
    convert h₁.add h₂ using 1
    ext x
    simp [← WithLp.toLp_add]

/-- If `b` is a Schmidt basis for `T` and `c` is a Schmidt basis for `T†`, then the Hilbert basis
`b.prod c` of the `L²` product is a Schmidt basis for the self-adjoint dilation of `T`. -/
theorem isSchmidtBasis_selfAdjointDilation {ι κ : Type*} {T : E →L[𝕜] F}
    {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} (hb : T.IsSchmidtBasis b)
    (hc : (T†).IsSchmidtBasis c) : (selfAdjointDilation T).IsSchmidtBasis (b.prod c) := by
  rintro (i | j) (i' | j') h
  · simpa using hb fun h' ↦ h (congrArg Sum.inl h')
  · simp
  · simp
  · simpa using hc fun h' ↦ h (congrArg Sum.inr h')

/-- The singular values of the self-adjoint dilation of `T` are those of `T`, each counted twice:
for `0 < p < ∞`, the `p`-th power of the Schatten `p`-norm of the dilation is twice that of `T`. -/
theorem eSchattenNorm_rpow_selfAdjointDilation (T : E →L[𝕜] F) {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) :
    (selfAdjointDilation T).eSchattenNorm p ^ p.toReal = 2 * T.eSchattenNorm p ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  by_cases hT : IsCompactOperator T
  swap
  · rw [eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp
      (mt isCompactOperator_selfAdjointDilation_iff.mp hT),
      eSchattenNorm_eq_top_of_not_isCompactOperator hp₀ hp hT, ENNReal.top_rpow_of_pos hpos]
    simp
  obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
  obtain ⟨w', c, hc⟩ := hT.adjoint.exists_isSchmidtBasis
  calc (selfAdjointDilation T).eSchattenNorm p ^ p.toReal
      = ∑' k, ‖selfAdjointDilation T (b.prod c k)‖ₑ ^ p.toReal :=
        (isSchmidtBasis_selfAdjointDilation hb hc).eSchattenNorm_rpow
          (isCompactOperator_selfAdjointDilation_iff.mpr hT) hp₀ hp
    _ = ∑' i, ‖T (b i)‖ₑ ^ p.toReal + ∑' j, ‖(T†) (c j)‖ₑ ^ p.toReal := by
        rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
        simp [eNorm_eq_nnNorm]
    _ = 2 * T.eSchattenNorm p ^ p.toReal := by
        rw [← hb.eSchattenNorm_rpow hT hp₀ hp, ← hc.eSchattenNorm_rpow hT.adjoint hp₀ hp,
          eSchattenNorm_adjoint, two_mul]

end ContinuousLinearMap
