/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Hilbert bases of eigenvectors of compact self-adjoint operators

Mathlib's version of the spectral theorem for a compact self-adjoint operator `T` on a Hilbert
space, `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`, states that the
eigenspaces of `T` have trivial common orthogonal complement. Here we derive the equivalent
formulation in terms of bases.

## Main statements

* `ContinuousLinearMap.exists_hilbertBasis_eigenvectors`: a compact self-adjoint operator on a
  Hilbert space admits a Hilbert basis consisting of eigenvectors.
* `HilbertBasis.eq_zero_of_forall_inner_eq_zero`: a vector orthogonal to all elements of a Hilbert
  basis vanishes.
-/

public section

open scoped InnerProductSpace
open Module End

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A vector which is orthogonal to all elements of a Hilbert basis vanishes. -/
theorem HilbertBasis.eq_zero_of_forall_inner_eq_zero (b : HilbertBasis ι 𝕜 E) {x : E}
    (h : ∀ i, ⟪b i, x⟫_𝕜 = 0) : x = 0 := by
  refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [b.repr_apply_apply, h i, map_zero]
  rfl

/-- Two vectors with the same inner products against all elements of a Hilbert basis are equal. -/
theorem HilbertBasis.ext_inner (b : HilbertBasis ι 𝕜 E) {x y : E}
    (h : ∀ i, ⟪b i, x⟫_𝕜 = ⟪b i, y⟫_𝕜) : x = y :=
  sub_eq_zero.mp (b.eq_zero_of_forall_inner_eq_zero fun i ↦ by rw [inner_sub_right, h i, sub_self])

namespace ContinuousLinearMap

variable [CompleteSpace E] {T : E →L[𝕜] E}

/-- The **spectral theorem** for compact self-adjoint operators: a compact self-adjoint operator on
a Hilbert space admits a Hilbert basis of eigenvectors. -/
theorem exists_hilbertBasis_eigenvectors (hT : IsCompactOperator T) (hT' : T.IsSymmetric) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E),
      ⇑b = ((↑) : w → E) ∧ ∀ x ∈ w, ∃ μ : 𝕜, T x = μ • x := by
  have key : ∀ μ : 𝕜, ∃ (w : Set (eigenspace (T : End 𝕜 E) μ))
      (b : HilbertBasis w 𝕜 (eigenspace (T : End 𝕜 E) μ)), ⇑b = ((↑) : w → _) :=
    fun μ ↦ exists_hilbertBasis 𝕜 _
  choose w b hb using key
  let v : (Σ μ : 𝕜, w μ) → E := fun p ↦ ((b p.1 p.2 : eigenspace (T : End 𝕜 E) p.1) : E)
  have hv : Orthonormal 𝕜 v :=
    hT'.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ ↦ (b μ).orthonormal
  have hsp : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [← orthogonalComplement_iSup_eigenspaces_eq_bot hT hT', ← Submodule.iInf_orthogonal,
      Submodule.mem_iInf]
    intro μ
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
    refine (b μ).eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
  let B : HilbertBasis (Σ μ : 𝕜, w μ) 𝕜 E := HilbertBasis.mkOfOrthogonalEqBot hv hsp
  have hB : ⇑B = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv hsp
  have hinj : Function.Injective v := hv.linearIndependent.injective
  refine ⟨Set.range v, B.reindex (Equiv.ofInjective v hinj), funext fun x ↦ ?_, ?_⟩
  · rw [HilbertBasis.reindex_apply, hB]
    exact Equiv.apply_ofInjective_symm hinj x
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1, mem_eigenspace_iff.mp (b p.1 p.2).property⟩

end ContinuousLinearMap
