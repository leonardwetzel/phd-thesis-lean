/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.SingularValueSeq

/-!
# Horn's inequality for approximation numbers

For operators `T : E → F` and `S : F → G` between complex Hilbert spaces with `T` compact, Horn's
inequality states that `∏_{k<n} a_k(S ∘ T) ≤ ∏_{k<n} a_k(S) a_k(T)` for every `n`, where `a_k` are
the approximation numbers, i.e. the singular values. It is the key step towards Hölder's inequality
for Schatten quasi-norms with constant `1`.

The proof compresses the operators to `n`-dimensional spaces, where products of singular values are
absolute values of determinants:

* in finite dimension, `|det M|` is the product of the singular values of `M`, by the singular value
  decomposition;
* hence, by the ideal property of the approximation numbers, `|det (W† T U)| ≤ ∏_{k<n} a_k(T)` for
  contractions `U`, `W` from an `n`-dimensional space;
* if `T` is compact with `n` positive singular values, then there are isometries `U`, `W` from `ℂⁿ`
  onto spans of singular vectors of `T` for which `W† T U` is diagonal with the first `n` singular
  values of `T` on the diagonal, so that equality holds.

To prove Horn's inequality, choose such isometries `U`, `W` for `S ∘ T`. If the first `n` singular
values of `S ∘ T` are positive, then `T U` is injective, and for an isometry `Y` from `ℂⁿ` onto the
range of `T U` we have `W† S T U = (W† S Y) (Y† T U)`. The multiplicativity of the determinant and
the bound for compressions conclude the proof.

## Main statements

* `ContinuousLinearMap.norm_det_eq_prod_approxNumber`: in finite dimension, the absolute value of
  the determinant of an operator is the product of its singular values.
* `ContinuousLinearMap.norm_det_adjoint_comp_comp_le_prod_approxNumber`: the determinant of a
  compression `W† ∘L T ∘L U` of `T` by contractions `U`, `W` from an `n`-dimensional space is at
  most `∏_{k<n} a_k(T)` in absolute value.
* `ContinuousLinearMap.exists_norm_det_adjoint_comp_comp_eq_prod_approxNumber`: for a compact
  operator with `n` positive singular values, this bound is attained by isometries from `ℂⁿ`.
* `ContinuousLinearMap.prod_approxNumber_comp_le`: **Horn's inequality**
  `∏_{k<n} a_k(S ∘ T) ≤ ∏_{k<n} a_k(S) a_k(T)` for compact `T`.
* `ContinuousLinearMap.prod_approxNumber_comp_le_of_isCompactOperator_comp`: the same inequality
  if only `S ∘ T` is assumed to be compact.

## Implementation notes

The singular value decomposition in finite dimension is obtained from
`ContinuousLinearMap.exists_orthonormal_hasSum_singularValue` by extending the singular vectors to
orthonormal bases. The determinant of an operator `M` on `V` is `LinearMap.det (M : V →ₗ[ℂ] V)`.

## References

* A. Horn, *On the singular values of a product of completely continuous operators*,
  Proc. Nat. Acad. Sci. U.S.A. 36 (1950), 374–375.
* I. C. Gohberg, M. G. Krein, *Introduction to the theory of linear nonselfadjoint operators*,
  American Mathematical Society, 1969.

## Tags

Horn's inequality, singular value, approximation number, determinant
-/

public section

open scoped NNReal InnerProductSpace InnerProduct
open Module

namespace ContinuousLinearMap

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section SingularValueDecomposition

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : H →L[ℂ] K} {s : ι → ℝ} {φ : ι → H}
  {ψ : ι → K}

/-- If `T x = ∑ j, (s j * ⟪φ j, x⟫) • ψ j` for an orthonormal family `φ`, then
`T (φ k) = s k • ψ k`. -/
private theorem apply_eq_smul_of_hasSum (hφ : Orthonormal ℂ φ)
    (h : ∀ x, HasSum (fun j ↦ ((s j : ℂ) * ⟪φ j, x⟫_ℂ) • ψ j) (T x)) (k : ι) :
    T (φ k) = (s k : ℂ) • ψ k := by
  classical
  refine (h (φ k)).unique ?_
  convert hasSum_ite_eq k ((s k : ℂ) • ψ k) using 1
  ext j
  rw [orthonormal_iff_ite.mp hφ j k]
  split_ifs with hjk
  · rw [hjk, mul_one]
  · rw [mul_zero, zero_smul]

/-- If `T x = ∑ j, (s j * ⟪φ j, x⟫) • ψ j`, then `T` vanishes on the vectors orthogonal to all
`φ j`. -/
private theorem apply_eq_zero_of_hasSum
    (h : ∀ x, HasSum (fun j ↦ ((s j : ℂ) * ⟪φ j, x⟫_ℂ) • ψ j) (T x)) {x : H}
    (hx : ∀ j, ⟪φ j, x⟫_ℂ = 0) : T x = 0 :=
  (h x).unique (by simp [hx])

end SingularValueDecomposition

section Determinant

omit [FiniteDimensional ℂ V] in
/-- If a linear map sends a family `v` to the multiples `c k • b k` of the vectors of a basis `b`,
then `det f * b.det v = ∏ k, c k`. -/
private theorem det_mul_basis_det_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) (f : V →ₗ[ℂ] V) {v : ι → V} {c : ι → ℂ} (h : ∀ k, f (v k) = c k • b k) :
    LinearMap.det f * b.det v = ∏ k, c k := by
  rw [← b.det_comp f v, show (⇑f ∘ v) = fun k ↦ c k • b k from funext h,
    AlternatingMap.map_smul_univ, b.det_self, smul_eq_mul, mul_one]

/-- The singular value decomposition in finite dimension: for an operator `M` on a
finite-dimensional space `V` there are orthonormal bases `φ`, `ψ` of `V` with
`M (φ k) = a_k(M) • ψ k`. -/
private theorem exists_orthonormalBasis_apply_eq_approxNumber_smul (M : V →L[ℂ] V) :
    ∃ φ ψ : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V,
      ∀ k, M (φ k) = ((M.approxNumber k : ℝ) : ℂ) • ψ k := by
  classical
  have hM : IsCompactOperator M := isCompactOperator_of_finiteDimensional_range M
  obtain ⟨φ, ψ, hφ, hψ, hsum⟩ := exists_orthonormal_hasSum_singularValue hM
  -- only the first `finrank V` singular values can be positive
  have hlt : ∀ j, 0 < M.singularValue j → j < finrank ℂ V := by
    intro j hj
    by_contra hjn
    have h0 : M.approxNumber (finrank ℂ V) = 0 := by
      refine approxNumber_eq_zero_of_rank_le ?_
      rw [finrank_eq_rank]
      exact LinearMap.rank_le_domain _
    have h1 := M.antitone_approxNumber (not_lt.mp hjn)
    rw [singularValue_eq_approxNumber hM] at hj
    rw [h0] at h1
    exact absurd (NNReal.coe_pos.mp hj) (not_lt.mpr h1)
  -- extend the singular vectors to orthonormal bases indexed by `Fin (finrank V)`
  let s : Set (Fin (finrank ℂ V)) := {k | 0 < M.singularValue k}
  let g : s → {j : ℕ // 0 < M.singularValue j} := fun k ↦ ⟨k.val, k.property⟩
  have hg : Function.Injective g := fun a b hab ↦
    Subtype.ext (Fin.ext (congrArg Subtype.val hab))
  let v : Fin (finrank ℂ V) → V := fun k ↦ if h : 0 < M.singularValue k then φ ⟨k, h⟩ else 0
  let w : Fin (finrank ℂ V) → V := fun k ↦ if h : 0 < M.singularValue k then ψ ⟨k, h⟩ else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    have : s.domRestrict v = φ ∘ g := funext fun k ↦ dite_eq_left k.property
    rw [this]
    exact hφ.comp g hg
  have hw : Orthonormal ℂ (s.domRestrict w) := by
    have : s.domRestrict w = ψ ∘ g := funext fun k ↦ dite_eq_left k.property
    rw [this]
    exact hψ.comp g hg
  obtain ⟨bφ, hbφ⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  obtain ⟨bψ, hbψ⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨bφ, bψ, fun k ↦ ?_⟩
  rw [← singularValue_eq_approxNumber hM]
  by_cases hk : 0 < M.singularValue k
  · rw [hbφ k hk, hbψ k hk, show v k = φ ⟨k, hk⟩ from dite_eq_left hk,
      show w k = ψ ⟨k, hk⟩ from dite_eq_left hk]
    exact apply_eq_smul_of_hasSum hφ hsum ⟨k, hk⟩
  · -- `bφ k` is orthogonal to all singular vectors, hence in the kernel of `M`
    have hk0 : M.singularValue k = 0 := le_antisymm (not_lt.mp hk) (M.singularValue_nonneg k)
    rw [hk0, Complex.ofReal_zero, zero_smul]
    refine apply_eq_zero_of_hasSum hsum fun j ↦ ?_
    have hj : (⟨j, hlt j j.property⟩ : Fin (finrank ℂ V)) ∈ s := j.property
    have hφj : φ j = bφ ⟨j, hlt j j.property⟩ := by
      rw [hbφ _ hj]
      simp [v, j.property]
    rw [hφj]
    exact bφ.orthonormal.2 fun h ↦ hk (h ▸ hj)

/-- In finite dimension, the absolute value of the determinant of an operator is the product of
its singular values. -/
theorem norm_det_eq_prod_approxNumber (M : V →L[ℂ] V) :
    ‖LinearMap.det (M : V →ₗ[ℂ] V)‖ =
      ∏ k ∈ Finset.range (finrank ℂ V), (M.approxNumber k : ℝ) := by
  classical
  obtain ⟨φ, ψ, h⟩ := exists_orthonormalBasis_apply_eq_approxNumber_smul M
  have key := det_mul_basis_det_eq_prod ψ.toBasis (M : V →ₗ[ℂ] V) (v := φ)
    (c := fun k ↦ ((M.approxNumber k : ℝ) : ℂ)) fun k ↦ by simpa using h k
  have hnorm := congrArg norm key
  rw [norm_mul, ψ.det_to_matrix_orthonormalBasis φ, mul_one, norm_prod] at hnorm
  rw [hnorm, ← Fin.prod_univ_eq_prod_range (fun k ↦ (M.approxNumber k : ℝ))]
  simp

omit [CompleteSpace E] in
/-- The determinant of a compression `W† ∘L T ∘L U` of `T` to a finite-dimensional space `V` by
contractions `U` and `W` (for instance isometries) is bounded in absolute value by the product of
the first `finrank V` singular values of `T`. -/
theorem norm_det_adjoint_comp_comp_le_prod_approxNumber (T : E →L[ℂ] F) {U : V →L[ℂ] E}
    {W : V →L[ℂ] F} (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1) :
    ‖LinearMap.det ((W† ∘L T ∘L U : V →L[ℂ] V) : V →ₗ[ℂ] V)‖ ≤
      ∏ k ∈ Finset.range (finrank ℂ V), (T.approxNumber k : ℝ) := by
  rw [norm_det_eq_prod_approxNumber]
  gcongr with k
  have hW' : ‖W†‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact hW
  have hU' : ‖U‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hU
  calc (W† ∘L T ∘L U).approxNumber k ≤ ‖W†‖₊ * (T ∘L U).approxNumber k :=
        approxNumber_comp_le_left _ _ k
    _ ≤ 1 * (T.approxNumber k * 1) := by
        gcongr
        exact (approxNumber_comp_le_right _ _ k).trans (by gcongr)
    _ = T.approxNumber k := by rw [one_mul, mul_one]

end Determinant

section Attainment

/-- An orthonormal family `v` in `E`, indexed like an orthonormal basis `b` of `V`, defines an
isometry `U : V → E` with `U (b k) = v k`. -/
private theorem exists_adjoint_comp_self_eq_one_apply_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ V) {v : ι → E} (hv : Orthonormal ℂ v) :
    ∃ U : V →L[ℂ] E, U† ∘L U = 1 ∧ ∀ k, U (b k) = v k := by
  classical
  refine ⟨∑ k, (innerSL ℂ (b k)).smulRight (v k), ?_, fun j ↦ ?_⟩
  · rw [← inner_map_map_iff_adjoint_comp_self]
    intro x y
    simp only [sum_apply, smulRight_apply, innerSL_apply_apply]
    rw [hv.inner_sum, ← b.sum_inner_mul_inner]
    simp_rw [inner_conj_symm]
  · simp only [sum_apply, smulRight_apply, innerSL_apply_apply,
      orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- If the compact operator `T` has at least `n` positive singular values, then there are
isometries `U`, `W` from `ℂⁿ` with `‖det (W† ∘L T ∘L U)‖ = ∏_{k<n} a_k(T)`: they send the standard
basis to the first `n` singular vectors of `T`, so that `W† ∘L T ∘L U` is diagonal with the
first `n` singular values of `T` on the diagonal. -/
theorem exists_norm_det_adjoint_comp_comp_eq_prod_approxNumber (T : E →L[ℂ] F)
    (hT : IsCompactOperator T) {n : ℕ} (hn : ∀ k < n, 0 < T.approxNumber k) :
    ∃ (U : EuclideanSpace ℂ (Fin n) →L[ℂ] E) (W : EuclideanSpace ℂ (Fin n) →L[ℂ] F),
      U† ∘L U = 1 ∧ W† ∘L W = 1 ∧
        ‖LinearMap.det ((W† ∘L T ∘L U : EuclideanSpace ℂ (Fin n) →L[ℂ] _) :
          EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)‖ = ∏ k ∈ Finset.range n, (T.approxNumber k : ℝ) := by
  classical
  obtain ⟨φ, ψ, hφ, hψ, hsum⟩ := exists_orthonormal_hasSum_singularValue hT
  have hpos : ∀ k : Fin n, 0 < T.singularValue k := fun k ↦ by
    rw [singularValue_eq_approxNumber hT]
    exact_mod_cast hn k k.isLt
  let g : Fin n → {j : ℕ // 0 < T.singularValue j} := fun k ↦ ⟨k, hpos k⟩
  have hg : Function.Injective g := fun a b hab ↦ Fin.ext (congrArg Subtype.val hab)
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  obtain ⟨U, hU, hUb⟩ := exists_adjoint_comp_self_eq_one_apply_eq b (hφ.comp g hg)
  obtain ⟨W, hW, hWb⟩ := exists_adjoint_comp_self_eq_one_apply_eq b (hψ.comp g hg)
  refine ⟨U, W, hU, hW, ?_⟩
  have h : ∀ k, (W† ∘L T ∘L U) (b k) = ((T.approxNumber k : ℝ) : ℂ) • b k := by
    intro k
    rw [comp_apply, comp_apply, hUb, Function.comp_apply, apply_eq_smul_of_hasSum hφ hsum (g k),
      ← Function.comp_apply (f := ψ), ← hWb, map_smul, ← comp_apply, hW, one_apply_eq_self,
      singularValue_eq_approxNumber hT]
  have key := det_mul_basis_det_eq_prod b.toBasis
    ((W† ∘L T ∘L U : EuclideanSpace ℂ (Fin n) →L[ℂ] _) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)
    (v := b) (c := fun k ↦ ((T.approxNumber k : ℝ) : ℂ)) fun k ↦ by simpa using h k
  rw [← b.coe_toBasis, b.toBasis.det_self, mul_one] at key
  rw [key, norm_prod, ← Fin.prod_univ_eq_prod_range (fun k ↦ (T.approxNumber k : ℝ))]
  simp

end Attainment

section Horn

/-- An operator `U` with `U† ∘L U = 1` is a contraction. -/
private theorem norm_le_one_of_adjoint_comp_self_eq_one {U : E →L[ℂ] F} (hU : U† ∘L U = 1) :
    ‖U‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by rw [(norm_map_iff_adjoint_comp_self U).2 hU x, one_mul]

/-- **Horn's inequality** for approximation numbers, assuming only that the composition `S ∘L T`
is compact: `∏_{k<n} a_k(S ∘ T) ≤ ∏_{k<n} a_k(S) a_k(T)`. This covers the cases that `S` or `T` is
compact. -/
theorem prod_approxNumber_comp_le_of_isCompactOperator_comp (S : F →L[ℂ] G) (T : E →L[ℂ] F)
    (hST : IsCompactOperator (S ∘L T)) (n : ℕ) :
    ∏ k ∈ Finset.range n, (S ∘L T).approxNumber k ≤
      ∏ k ∈ Finset.range n, (S.approxNumber k * T.approxNumber k) := by
  classical
  by_cases h0 : ∏ k ∈ Finset.range n, (S ∘L T).approxNumber k = 0
  · rw [h0]
    exact zero_le
  have hpos : ∀ k < n, 0 < (S ∘L T).approxNumber k := fun k hk ↦
    pos_iff_ne_zero.mpr fun h ↦ h0 (Finset.prod_eq_zero (Finset.mem_range.mpr hk) h)
  obtain ⟨U, W, hU, hW, hdet⟩ :=
    exists_norm_det_adjoint_comp_comp_eq_prod_approxNumber (S ∘L T) hST hpos
  -- `W† ∘L S ∘L T ∘L U` is invertible, so `T ∘L U` is injective
  have hdet0 : LinearMap.det ((W† ∘L (S ∘L T) ∘L U : EuclideanSpace ℂ (Fin n) →L[ℂ] _) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _) ≠ 0 := by
    intro h
    apply h0
    rw [← NNReal.coe_eq_zero, NNReal.coe_prod, ← hdet, h, norm_zero]
  have hA : Function.Injective (T ∘L U) := by
    have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.not.mp hdet0
    rw [not_not, LinearMap.ker_eq_bot] at hker
    intro x y hxy
    apply hker
    change (W†) (S ((T ∘L U) x)) = (W†) (S ((T ∘L U) y))
    rw [hxy]
  -- an isometry `Y` from `ℂⁿ` onto the range of `T ∘L U`
  let K := LinearMap.range
    ((T ∘L U : EuclideanSpace ℂ (Fin n) →L[ℂ] F) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] F)
  have hK : finrank ℂ K = n := by
    rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
  let e : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] K :=
    (EuclideanSpace.basisFun (Fin n) ℂ).equiv (stdOrthonormalBasis ℂ K) (finCongr hK.symm)
  let Y : EuclideanSpace ℂ (Fin n) →L[ℂ] F :=
    (K.subtypeₗᵢ.comp e.toLinearIsometry).toContinuousLinearMap
  have hY : Y† ∘L Y = 1 :=
    (norm_map_iff_adjoint_comp_self Y).1 (K.subtypeₗᵢ.comp e.toLinearIsometry).norm_map
  have hYA : ∀ x, Y ((Y†) (T (U x))) = T (U x) := by
    intro x
    have hx : T (U x) ∈ K := LinearMap.mem_range_self _ x
    obtain ⟨v, hv⟩ : ∃ v, Y v = T (U x) := ⟨e.symm ⟨_, hx⟩, by simp [Y]⟩
    rw [← hv, ← comp_apply (Y†), hY, one_apply_eq_self]
  -- `W† S T U = (W† S Y) (Y† T U)`, and both factors are compressions
  have hsplit : W† ∘L (S ∘L T) ∘L U = (W† ∘L S ∘L Y) ∘L (Y† ∘L T ∘L U) :=
    ContinuousLinearMap.ext fun x ↦ by simp only [comp_apply, hYA]
  have h1 := norm_det_adjoint_comp_comp_le_prod_approxNumber S
    (norm_le_one_of_adjoint_comp_self_eq_one hY) (norm_le_one_of_adjoint_comp_self_eq_one hW)
  have h2 := norm_det_adjoint_comp_comp_le_prod_approxNumber T
    (norm_le_one_of_adjoint_comp_self_eq_one hU) (norm_le_one_of_adjoint_comp_self_eq_one hY)
  rw [finrank_euclideanSpace_fin] at h1 h2
  rw [← NNReal.coe_le_coe, NNReal.coe_prod, NNReal.coe_prod, ← hdet, hsplit, toLinearMap_comp,
    LinearMap.det_comp, norm_mul]
  simp only [NNReal.coe_mul, Finset.prod_mul_distrib]
  exact mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _)

/-- **Horn's inequality** for approximation numbers: for a compact operator `T` and every `n`,
`∏_{k<n} a_k(S ∘ T) ≤ ∏_{k<n} a_k(S) a_k(T)`. -/
theorem prod_approxNumber_comp_le (S : F →L[ℂ] G) (T : E →L[ℂ] F) (hT : IsCompactOperator T)
    (n : ℕ) :
    ∏ k ∈ Finset.range n, (S ∘L T).approxNumber k ≤
      ∏ k ∈ Finset.range n, (S.approxNumber k * T.approxNumber k) :=
  prod_approxNumber_comp_le_of_isCompactOperator_comp S T (hT.clm_comp S) n

end Horn

end ContinuousLinearMap
