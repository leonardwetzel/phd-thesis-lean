/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum

/-!
# Eigenvalue sums of `T† T` and `T T†`, and of conjugate operators

For linear maps `f : V → W` and `g : W → V`, the maps `g ∘ f` and `f ∘ g` have the same non-zero
eigenvalues with the same multiplicities: for `μ ≠ 0`, `f` maps the eigenspace of `g ∘ f` for `μ`
isomorphically onto the eigenspace of `f ∘ g` for `μ`. Consequently, for an operator `T` between
Hilbert spaces and a function `h` with `h 0 = 0`, the eigenvalue sums of `h` over the eigenvalues of
`T† T` and of `T T†` coincide: `tr h(T† T) = tr h(T T†)`.

## Main definitions

* `Module.End.eigenspaceCompEquiv f g hμ`: the linear equivalence between the eigenspaces of
  `g ∘ f` and `f ∘ g` for a non-zero eigenvalue `μ`.

## Main statements

* `Module.End.finrank_eigenspace_comp`: `g ∘ f` and `f ∘ g` have the same multiplicities of
  non-zero eigenvalues.
* `Module.End.finrank_eigenspace_conj`: conjugate endomorphisms have the same multiplicities of
  eigenvalues.
* `ContinuousLinearMap.eigenvalueSum_comp_comm`: `(S ∘ T).eigenvalueSum h = (T ∘ S).eigenvalueSum h`
  if `h 0 = 0`.
* `ContinuousLinearMap.eigenvalueSum_adjoint_comp_self`:
  `(T† ∘ T).eigenvalueSum h = (T ∘ T†).eigenvalueSum h` if `h 0 = 0`.
* `ContinuousLinearMap.eigenvalueSum_conj`: the eigenvalue sum is invariant under conjugation with
  a continuous linear equivalence.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct
open Module End

namespace Module.End

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- For `μ ≠ 0`, the map `f` restricts to a linear equivalence between the eigenspace of `g ∘ f`
for `μ` and the eigenspace of `f ∘ g` for `μ`. Its inverse is `μ⁻¹ • g`. -/
noncomputable def eigenspaceCompEquiv (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0) :
    eigenspace (g ∘ₗ f) μ ≃ₗ[K] eigenspace (f ∘ₗ g) μ where
  toFun x := ⟨f x, by
    have hx := mem_eigenspace_iff.mp x.property
    rw [mem_eigenspace_iff, LinearMap.comp_apply, ← LinearMap.comp_apply (f := g), hx, map_smul]⟩
  invFun y := ⟨μ⁻¹ • g y, by
    have hy := mem_eigenspace_iff.mp y.property
    rw [mem_eigenspace_iff, map_smul, LinearMap.comp_apply, ← LinearMap.comp_apply (f := f), hy,
      map_smul, smul_comm]⟩
  map_add' x y := by
    ext
    simp
  map_smul' c x := by
    ext
    simp
  left_inv x := by
    have hx := mem_eigenspace_iff.mp x.property
    ext
    change μ⁻¹ • g (f x) = x
    rw [← LinearMap.comp_apply, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv y := by
    have hy := mem_eigenspace_iff.mp y.property
    ext
    change f (μ⁻¹ • g y) = y
    rw [map_smul, ← LinearMap.comp_apply, hy, smul_smul, inv_mul_cancel₀ hμ, one_smul]

@[simp]
theorem eigenspaceCompEquiv_apply_coe (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (x : eigenspace (g ∘ₗ f) μ) : (eigenspaceCompEquiv f g hμ x : W) = f x :=
  rfl

/-- The maps `g ∘ f` and `f ∘ g` have the same multiplicities of non-zero eigenvalues. -/
theorem finrank_eigenspace_comp (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0) :
    finrank K (eigenspace (g ∘ₗ f) μ) = finrank K (eigenspace (f ∘ₗ g) μ) :=
  (eigenspaceCompEquiv f g hμ).finrank_eq

/-- Conjugate endomorphisms have the same multiplicities of eigenvalues. -/
theorem finrank_eigenspace_conj (e : V ≃ₗ[K] W) (f : End K V) (μ : K) :
    finrank K (eigenspace ((e : V →ₗ[K] W) ∘ₗ f ∘ₗ (e.symm : W →ₗ[K] V)) μ) =
      finrank K (eigenspace f μ) := by
  have h : eigenspace ((e : V →ₗ[K] W) ∘ₗ f ∘ₗ (e.symm : W →ₗ[K] V)) μ =
      (eigenspace f μ).map (e : V →ₗ[K] W) := by
    ext y
    simp only [mem_eigenspace_iff, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mem_map]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [← e.symm_apply_apply (f (e.symm y)), hy, map_smul]
    · rintro ⟨x, hx, rfl⟩
      rw [e.symm_apply_apply, hx, map_smul]
  rw [h]
  exact (e.submoduleMap (eigenspace f μ)).finrank_eq.symm

end Module.End

namespace ContinuousLinearMap

variable {𝕜 E F M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [AddCommMonoid M] [TopologicalSpace M]

/-- For a function `h` with `h 0 = 0`, the eigenvalue sums of `h` for `S ∘ T` and for `T ∘ S`
coincide. -/
theorem eigenvalueSum_comp_comm (S : F →L[𝕜] E) (T : E →L[𝕜] F) {h : ℝ → M} (h0 : h 0 = 0) :
    (S ∘L T).eigenvalueSum h = (T ∘L S).eigenvalueSum h := by
  refine tsum_congr fun μ ↦ ?_
  obtain rfl | hμ := eq_or_ne μ 0
  · simp [h0]
  · have hμ' : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ
    exact congrArg (· • h μ) (finrank_eigenspace_comp (T : E →ₗ[𝕜] F) (S : F →ₗ[𝕜] E) hμ')

/-- For a function `h` with `h 0 = 0`, the eigenvalue sums of `h` for `T† T` and for `T T†`
coincide: `tr h(T† T) = tr h(T T†)`. -/
theorem eigenvalueSum_adjoint_comp_self [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F)
    {h : ℝ → M} (h0 : h 0 = 0) :
    (T† ∘L T).eigenvalueSum h = (T ∘L T†).eigenvalueSum h :=
  eigenvalueSum_comp_comm (T†) T h0

/-- The eigenvalue sum is invariant under conjugation with a continuous linear equivalence. -/
theorem eigenvalueSum_conj (e : E ≃L[𝕜] F) (A : E →L[𝕜] E) (h : ℝ → M) :
    ((e : E →L[𝕜] F) ∘L A ∘L (e.symm : F →L[𝕜] E)).eigenvalueSum h = A.eigenvalueSum h :=
  tsum_congr fun μ ↦ congrArg (· • h μ)
    (finrank_eigenspace_conj e.toLinearEquiv (A : End 𝕜 E) (μ : 𝕜))

end ContinuousLinearMap
