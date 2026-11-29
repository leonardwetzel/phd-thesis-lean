/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum

/-!
# Diagonal operators

Let `V : ι → Submodule 𝕜 E` be a family of mutually orthogonal closed subspaces of a Hilbert space
`E` whose span is dense, `(⨆ i, V i)ᗮ = ⊥`, let `Pᵢ` be the orthogonal projection onto `V i` and
let `a : ι → ℝ`. The diagonal operator `A = ∑ i, a i • Pᵢ` is the (in general unbounded) operator
with domain `{x | ∑ i, a i ^ 2 * ‖Pᵢ x‖ ^ 2 < ∞}` which acts on `V i` as multiplication by `a i`.
We show that `A` is self-adjoint, we compute its eigenspaces, its resolvent, its spectrum and its
essential spectrum, and we develop the functional calculus `f(A) = ∑ i, f (a i) • Pᵢ` for
functions `f` which are bounded on the eigenvalues of `A`.

Diagonal operators are the self-adjoint operators whose eigenvectors span a dense subspace. The
Landau Hamiltonian of Section 2.1 of the thesis is of this form, with infinite-dimensional
eigenspaces (the Landau levels), so that its spectrum is purely essential, see
`LinearPMap.essentialSpectrum_diagonal`; another example is the harmonic oscillator.

## Main definitions

* `LinearPMap.diagonal V a`: the diagonal operator `∑ i, a i • Pᵢ`.
* `LinearPMap.diagonalCalculus V a f`: the bounded operator `f(A) = ∑ i, f (a i) • Pᵢ`.

## Main statements

* `OrthogonalFamily.hasSum_starProjection`, `OrthogonalFamily.hasSum_norm_starProjection_sq`:
  for a complete orthogonal family, `x = ∑ i, Pᵢ x` and `‖x‖ ^ 2 = ∑ i, ‖Pᵢ x‖ ^ 2`.
* `LinearPMap.mem_domain_diagonal_iff`, `LinearPMap.hasSum_diagonal_apply`,
  `LinearPMap.mem_graph_diagonal_iff`: the domain and the action of the diagonal operator.
* `LinearPMap.isSelfAdjoint_diagonal`: the diagonal operator is self-adjoint.
* `LinearPMap.mem_eigenspace_diagonal_iff`, `LinearPMap.hasEigenvalue_diagonal_iff`,
  `LinearPMap.eigenspace_diagonal_of_injective`: eigenspaces and eigenvalues.
* `LinearPMap.resolvent_diagonal`, `LinearPMap.norm_resolvent_diagonal_le`,
  `LinearPMap.spectrum_diagonal`: the resolvent is `∑ i, (a i - z)⁻¹ • Pᵢ`, and the spectrum is
  the closure of the set of eigenvalues.
* `LinearPMap.essentialSpectrum_diagonal`: if all nonzero `V i` are infinite-dimensional, then the
  spectrum of the diagonal operator is purely essential.
* `LinearPMap.diagonalCalculus_apply_of_mem`, `LinearPMap.eq_diagonalCalculus_of_apply`,
  `LinearPMap.diagonalCalculus_add`, `LinearPMap.diagonalCalculus_mul`,
  `LinearPMap.adjoint_diagonalCalculus`, `LinearPMap.norm_diagonalCalculus_le`: properties of the
  functional calculus.
* `LinearPMap.isStarProjection_diagonalCalculus_indicator`,
  `LinearPMap.mem_range_diagonalCalculus_indicator_iff`: spectral projections.
* `LinearPMap.diagonal_diagonalCalculus_apply`: `f(A)` commutes with `A`.
* `LinearPMap.diagonal_conj`, `LinearPMap.diagonalCalculus_conj`: unitary invariance.
* `HilbertBasis.diagonal_apply`, `HilbertBasis.spectrum_diagonal`: diagonal operators with respect
  to a Hilbert basis.

## Implementation notes

The domain of `LinearPMap.diagonal V a` is defined as the set of all `x` for which the series
`∑ i, a i • Pᵢ x` converges, which makes sense without any assumption on `V`; for an orthogonal
family `V` this is the set of all `x` with `∑ i, a i ^ 2 * ‖Pᵢ x‖ ^ 2 < ∞`. The operator
`LinearPMap.diagonalCalculus V a f` is chosen among the bounded operators which act on every `V i`
as multiplication by `f (a i)`. Such an operator is unique if `(⨆ i, V i)ᗮ = ⊥`, and it exists if
`V` is an orthogonal family and `f` is bounded on `{a i | V i ≠ ⊥}`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Two bounded operators which agree on every member of a family of subspaces with trivial
common orthogonal complement are equal. -/
theorem ContinuousLinearMap.ext_of_orthogonal_iSup_eq_bot [CompleteSpace E]
    {V : ι → Submodule 𝕜 E} (hVc : (⨆ i, V i)ᗮ = ⊥) {T S : E →L[𝕜] F}
    (h : ∀ i, ∀ x ∈ V i, T x = S x) : T = S := by
  have hd : Dense ((⨆ i, V i : Submodule 𝕜 E) : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact hVc
  refine DFunLike.coe_injective (Continuous.ext_on hd T.continuous S.continuous fun x hx ↦ ?_)
  refine Submodule.iSup_induction V (motive := fun x ↦ T x = S x) hx h (by simp) ?_
  intro x y hx hy
  rw [map_add, map_add, hx, hy]

namespace OrthogonalFamily

variable {V : ι → Submodule 𝕜 E} [∀ i, (V i).HasOrthogonalProjection]
  (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ)
include hV

/-- In an orthogonal family of subspaces, the orthogonal projection onto `V i` vanishes on `V j`
for `j ≠ i`. -/
theorem starProjection_eq_zero_of_mem {i j : ι} (hij : i ≠ j) {x : E} (hx : x ∈ V j) :
    (V i).starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 ((hV.isOrtho hij.symm).le hx)

/-- If `y = ∑ j, w j` with `w j ∈ V j` for an orthogonal family `V`, then the orthogonal projection
of `y` onto `V i` is `w i`. -/
theorem starProjection_eq_of_hasSum {w : ι → E} (hw : ∀ i, w i ∈ V i) {y : E} (h : HasSum w y)
    (i : ι) : (V i).starProjection y = w i := by
  classical
  refine (h.mapL (V i).starProjection).unique ?_
  convert hasSum_ite_eq i (w i) using 2 with j
  split_ifs with hji
  · subst hji
    exact Submodule.starProjection_eq_self_iff.2 (hw j)
  · exact hV.starProjection_eq_zero_of_mem (Ne.symm hji) (hw j)

/-- If `x ∈ V i`, then `∑ j, c j • Pⱼ x = c i • x`, where `Pⱼ` is the orthogonal projection onto
`V j`. -/
theorem hasSum_smul_starProjection_of_mem (c : ι → 𝕜) {i : ι} {x : E} (hx : x ∈ V i) :
    HasSum (fun j ↦ c j • (V j).starProjection x) (c i • x) := by
  have h := hasSum_single (f := fun j ↦ c j • (V j).starProjection x) i fun j hj ↦ by
    rw [hV.starProjection_eq_zero_of_mem hj hx, smul_zero]
  rwa [Submodule.starProjection_eq_self_iff.2 hx] at h

omit [∀ i, (V i).HasOrthogonalProjection] in
/-- A family of vectors `w i ∈ V i` is summable if and only if `∑ i, ‖w i‖ ^ 2` converges. -/
theorem summable_iff_norm_sq_summable_of_mem [CompleteSpace E] {w : ι → E}
    (hw : ∀ i, w i ∈ V i) : Summable w ↔ Summable fun i ↦ ‖w i‖ ^ 2 :=
  hV.summable_iff_norm_sq_summable fun i ↦ (⟨w i, hw i⟩ : V i)

/-- **Bessel's inequality** for the orthogonal projections onto an orthogonal family of
subspaces. -/
theorem sum_norm_starProjection_sq_le (s : Finset ι) (x : E) :
    ∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set y := ∑ i ∈ s, (V i).starProjection x
  have h1 : ‖y‖ ^ 2 = ∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2 :=
    hV.norm_sum (fun i ↦ (V i).orthogonalProjectionOnto x) s
  have h2 : ‖y‖ ^ 2 = RCLike.re ⟪y, x⟫_𝕜 := by
    rw [h1, sum_inner, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((V i).re_inner_starProjection_eq_normSq x).symm
  have h3 : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := h2 ▸ re_inner_le_norm y x
  rw [← h1]
  nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (‖y‖ - ‖x‖)]

/-- **Bessel's inequality**: the series `∑ i, ‖Pᵢ x‖ ^ 2` converges. -/
theorem summable_norm_starProjection_sq (x : E) :
    Summable fun i ↦ ‖(V i).starProjection x‖ ^ 2 :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (hV.sum_norm_starProjection_sq_le · x)

/-- The series `∑ i, Pᵢ x` converges. -/
theorem summable_starProjection [CompleteSpace E] (x : E) :
    Summable fun i ↦ (V i).starProjection x :=
  (hV.summable_iff_norm_sq_summable_of_mem fun i ↦ (V i).starProjection_apply_mem x).2
    (hV.summable_norm_starProjection_sq x)

variable [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
include hVc

/-- For a complete orthogonal family of subspaces, every vector is the sum of its orthogonal
projections onto the subspaces. -/
theorem hasSum_starProjection (x : E) : HasSum (fun i ↦ (V i).starProjection x) x := by
  obtain ⟨y, hy⟩ := hV.summable_starProjection x
  have h : ∀ i, (V i).starProjection (x - y) = 0 := fun i ↦ by
    rw [map_sub, hV.starProjection_eq_of_hasSum (fun i ↦ (V i).starProjection_apply_mem x) hy i,
      sub_self]
  have hmem : x - y ∈ (⨆ i, V i)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun i ↦ (Submodule.starProjection_apply_eq_zero_iff _).1 (h i)
  rw [hVc, Submodule.mem_bot, sub_eq_zero] at hmem
  rwa [← hmem] at hy

/-- **Parseval's identity** for a complete orthogonal family of subspaces:
`⟪x, y⟫ = ∑ i, ⟪Pᵢ x, Pᵢ y⟫`. -/
theorem hasSum_inner_starProjection (x y : E) :
    HasSum (fun i ↦ ⟪(V i).starProjection x, (V i).starProjection y⟫_𝕜) ⟪x, y⟫_𝕜 := by
  have h := (hV.hasSum_starProjection hVc y).mapL (innerSL 𝕜 x)
  simp only [innerSL_apply_apply] at h
  convert h using 2 with i
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 ((V i).starProjection_apply_mem y)]

/-- **Parseval's identity** for a complete orthogonal family of subspaces:
`‖x‖ ^ 2 = ∑ i, ‖Pᵢ x‖ ^ 2`. -/
theorem hasSum_norm_starProjection_sq (x : E) :
    HasSum (fun i ↦ ‖(V i).starProjection x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq] using
    (hV.hasSum_inner_starProjection hVc x x).mapL RCLike.reCLM

/-- For a complete orthogonal family of subspaces, a vector is determined by its orthogonal
projections onto the subspaces. -/
theorem ext_starProjection {x y : E} (h : ∀ i, (V i).starProjection x = (V i).starProjection y) :
    x = y :=
  (hV.hasSum_starProjection hVc x).unique (by simpa only [h] using hV.hasSum_starProjection hVc y)

end OrthogonalFamily

namespace LinearPMap

section Diagonal

variable (V : ι → Submodule 𝕜 E) [∀ i, (V i).HasOrthogonalProjection] (a : ι → ℝ)

/-- The domain of the diagonal operator `∑ i, a i • Pᵢ`: the submodule of all `x` for which the
series `∑ i, a i • Pᵢ x` converges. For an orthogonal family `V` this is the set of all `x` with
`∑ i, a i ^ 2 * ‖Pᵢ x‖ ^ 2 < ∞`, see `LinearPMap.mem_domain_diagonal_iff`. -/
def diagonalDomain : Submodule 𝕜 E where
  carrier := {x | Summable fun i ↦ (a i : 𝕜) • (V i).starProjection x}
  add_mem' {x y} hx hy := by
    have h : Summable fun i ↦
        (a i : 𝕜) • (V i).starProjection x + (a i : 𝕜) • (V i).starProjection y :=
      Summable.add hx hy
    change Summable fun i ↦ (a i : 𝕜) • (V i).starProjection (x + y)
    simpa only [_root_.map_add, smul_add] using h
  zero_mem' := by
    change Summable fun i ↦ (a i : 𝕜) • (V i).starProjection 0
    simp only [_root_.map_zero, smul_zero, summable_zero]
  smul_mem' c x hx := by
    have h : Summable fun i ↦ c • (a i : 𝕜) • (V i).starProjection x := Summable.const_smul c hx
    change Summable fun i ↦ (a i : 𝕜) • (V i).starProjection (c • x)
    simpa only [_root_.map_smul, smul_comm c] using h

/-- The diagonal operator `∑ i, a i • Pᵢ`, where `Pᵢ` is the orthogonal projection onto `V i`.
Its domain consists of all `x` for which the series `∑ i, a i • Pᵢ x` converges. If `V` is a
complete orthogonal family of closed subspaces, then this is the self-adjoint operator which acts
on `V i` as multiplication by `a i`, see `LinearPMap.isSelfAdjoint_diagonal`. -/
def diagonal : E →ₗ.[𝕜] E where
  domain := diagonalDomain V a
  toFun :=
    { toFun x := ∑' i, (a i : 𝕜) • (V i).starProjection (x : E)
      map_add' x y := by
        have hx : Summable fun i ↦ (a i : 𝕜) • (V i).starProjection (x : E) := x.property
        have hy : Summable fun i ↦ (a i : 𝕜) • (V i).starProjection (y : E) := y.property
        rw [← hx.tsum_add hy]
        simp only [Submodule.coe_add, _root_.map_add, smul_add]
      map_smul' c x := by
        have hx : Summable fun i ↦ (a i : 𝕜) • (V i).starProjection (x : E) := x.property
        rw [RingHom.id_apply, ← hx.tsum_const_smul c]
        simp only [Submodule.coe_smul, _root_.map_smul, smul_comm c] }

variable {V a}

/-- The domain of the diagonal operator. -/
theorem diagonal_domain : (diagonal V a).domain = diagonalDomain V a :=
  rfl

/-- `x` lies in the domain of the diagonal operator iff the series `∑ i, a i • Pᵢ x` converges. -/
theorem mem_domain_diagonal_iff_summable {x : E} :
    x ∈ (diagonal V a).domain ↔ Summable fun i ↦ (a i : 𝕜) • (V i).starProjection x :=
  Iff.rfl

/-- The diagonal operator is `∑ i, a i • Pᵢ`. -/
theorem diagonal_apply (x : (diagonal V a).domain) :
    diagonal V a x = ∑' i, (a i : 𝕜) • (V i).starProjection (x : E) :=
  rfl

/-- The diagonal operator is `∑ i, a i • Pᵢ`. -/
theorem hasSum_diagonal_apply (x : (diagonal V a).domain) :
    HasSum (fun i ↦ (a i : 𝕜) • (V i).starProjection (x : E)) (diagonal V a x) :=
  (mem_domain_diagonal_iff_summable.1 x.property).hasSum

variable (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ)
include hV

/-- For an orthogonal family `V`, the domain of the diagonal operator consists of all `x` with
`∑ i, a i ^ 2 * ‖Pᵢ x‖ ^ 2 < ∞`. -/
theorem mem_domain_diagonal_iff [CompleteSpace E] {x : E} :
    x ∈ (diagonal V a).domain ↔ Summable fun i ↦ a i ^ 2 * ‖(V i).starProjection x‖ ^ 2 := by
  rw [mem_domain_diagonal_iff_summable, hV.summable_iff_norm_sq_summable_of_mem fun i ↦
    (V i).smul_mem _ ((V i).starProjection_apply_mem x)]
  simp only [norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- `Pᵢ (A x) = a i • Pᵢ x` for the diagonal operator `A`. -/
theorem starProjection_diagonal_apply (x : (diagonal V a).domain) (i : ι) :
    (V i).starProjection (diagonal V a x) = (a i : 𝕜) • (V i).starProjection (x : E) :=
  hV.starProjection_eq_of_hasSum (fun i ↦ (V i).smul_mem _ ((V i).starProjection_apply_mem _))
    (hasSum_diagonal_apply x) i

/-- Every `V i` is contained in the domain of the diagonal operator. -/
theorem mem_domain_diagonal_of_mem {i : ι} {x : E} (hx : x ∈ V i) : x ∈ (diagonal V a).domain :=
  (hV.hasSum_smul_starProjection_of_mem (fun i ↦ (a i : 𝕜)) hx).summable

/-- The span of the `V i` is contained in the domain of the diagonal operator. -/
theorem iSup_le_domain_diagonal : ⨆ i, V i ≤ (diagonal V a).domain :=
  iSup_le fun _ _ hx ↦ mem_domain_diagonal_of_mem hV hx

/-- The diagonal operator acts on `V i` as multiplication by `a i`. -/
theorem diagonal_apply_of_mem (x : (diagonal V a).domain) {i : ι} (hx : (x : E) ∈ V i) :
    diagonal V a x = (a i : 𝕜) • (x : E) :=
  (hasSum_diagonal_apply x).unique (hV.hasSum_smul_starProjection_of_mem _ hx)

variable [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
include hVc

/-- If `Pᵢ y = a i • Pᵢ x` for all `i`, then `x` lies in the domain of the diagonal operator. -/
theorem mem_domain_diagonal_of_starProjection_eq {x y : E}
    (h : ∀ i, (V i).starProjection y = (a i : 𝕜) • (V i).starProjection x) :
    x ∈ (diagonal V a).domain := by
  have hs := hV.hasSum_starProjection hVc y
  simp only [h] at hs
  exact hs.summable

/-- If `Pᵢ y = a i • Pᵢ x` for all `i`, then `A x = y` for the diagonal operator `A`. -/
theorem diagonal_apply_eq_of_starProjection_eq (x : (diagonal V a).domain) {y : E}
    (h : ∀ i, (V i).starProjection y = (a i : 𝕜) • (V i).starProjection (x : E)) :
    diagonal V a x = y :=
  hV.ext_starProjection hVc fun i ↦ by rw [starProjection_diagonal_apply hV, h]

/-- The graph of the diagonal operator consists of all pairs `(x, y)` with `Pᵢ y = a i • Pᵢ x`
for all `i`. -/
theorem mem_graph_diagonal_iff {p : E × E} :
    p ∈ (diagonal V a).graph ↔
      ∀ i, (V i).starProjection p.2 = (a i : 𝕜) • (V i).starProjection p.1 := by
  constructor
  · intro hp i
    obtain ⟨x, hx1, hx2⟩ := (diagonal V a).mem_graph_iff.1 hp
    rw [← hx1, ← hx2]
    exact starProjection_diagonal_apply hV x i
  · intro h
    have hmem := mem_domain_diagonal_of_starProjection_eq hV hVc h
    exact (diagonal V a).mem_graph_iff.2
      ⟨⟨p.1, hmem⟩, rfl, diagonal_apply_eq_of_starProjection_eq hV hVc ⟨p.1, hmem⟩ h⟩

/-- The diagonal operator is densely defined. -/
theorem dense_domain_diagonal : Dense ((diagonal V a).domain : Set E) := by
  have hd : Dense ((⨆ i, V i : Submodule 𝕜 E) : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact hVc
  exact hd.mono (iSup_le_domain_diagonal hV)

/-- The diagonal operator is closed. -/
theorem isClosed_diagonal : (diagonal V a).IsClosed := by
  have h : ((diagonal V a).graph : Set (E × E)) =
      ⋂ i, {p | (V i).starProjection p.2 = (a i : 𝕜) • (V i).starProjection p.1} := by
    ext p
    simp only [SetLike.mem_coe, mem_graph_diagonal_iff hV hVc, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [LinearPMap.IsClosed, h]
  exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- The diagonal operator is symmetric. -/
theorem isSymmetric_diagonal : (diagonal V a).IsSymmetric := by
  intro x y
  have h1 := hV.hasSum_inner_starProjection hVc (diagonal V a x) y
  have h2 := hV.hasSum_inner_starProjection hVc x (diagonal V a y)
  simp only [starProjection_diagonal_apply hV, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal] at h1 h2
  exact h1.unique h2

/-- The adjoint of the diagonal operator is contained in the diagonal operator. -/
theorem adjoint_diagonal_le : (diagonal V a)† ≤ diagonal V a := by
  have hd : Dense ((diagonal V a).domain : Set E) := dense_domain_diagonal hV hVc
  refine le_of_le_graph fun p hp ↦ ?_
  obtain ⟨y, hy1, hy2⟩ := (diagonal V a)†.mem_graph_iff.1 hp
  rw [mem_graph_diagonal_iff hV hVc, ← hy1, ← hy2]
  intro i
  rw [← sub_eq_zero, ← _root_.map_smul, ← _root_.map_sub,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro x hx
  have h := adjoint_isFormalAdjoint hd y ⟨x, mem_domain_diagonal_of_mem hV hx⟩
  rw [diagonal_apply_of_mem hV _ hx] at h
  rw [inner_sub_right, inner_smul_right, ← inner_conj_symm, h, inner_smul_right,
    ← inner_conj_symm, map_mul, RCLike.conj_ofReal, RCLike.conj_conj, sub_self]

/-- The diagonal operator `∑ i, a i • Pᵢ` defined by a complete orthogonal family of closed
subspaces and real numbers `a i` is self-adjoint. -/
theorem isSelfAdjoint_diagonal : IsSelfAdjoint (diagonal V a) :=
  isSelfAdjoint_def.2 (le_antisymm (adjoint_diagonal_le hV hVc)
    ((isSymmetric_diagonal hV hVc).le_adjoint (dense_domain_diagonal hV hVc)))

end Diagonal

/-! ### Eigenspaces -/

section Eigenspace

variable {V : ι → Submodule 𝕜 E} [∀ i, (V i).HasOrthogonalProjection] {a : ι → ℝ}
  (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ)
include hV

/-- Every `V i` is contained in the eigenspace of the diagonal operator for the eigenvalue
`a i`. -/
theorem le_eigenspace_diagonal (i : ι) : V i ≤ (diagonal V a).eigenspace (a i) :=
  fun x hx ↦ ⟨mem_domain_diagonal_of_mem hV hx,
    diagonal_apply_of_mem hV ⟨x, mem_domain_diagonal_of_mem hV hx⟩ hx⟩

variable [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
include hVc

/-- A vector `x` lies in the eigenspace of the diagonal operator for `μ` if and only if `Pᵢ x = 0`
for all `i` with `a i ≠ μ`. -/
theorem mem_eigenspace_diagonal_iff {μ : 𝕜} {x : E} :
    x ∈ (diagonal V a).eigenspace μ ↔ ∀ i, (a i : 𝕜) ≠ μ → (V i).starProjection x = 0 := by
  rw [mem_eigenspace_iff_mem_graph, mem_graph_diagonal_iff hV hVc]
  refine forall_congr' fun i ↦ ?_
  dsimp only
  rw [_root_.map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, or_iff_not_imp_left]
  exact ⟨fun h hne ↦ h (Ne.symm hne), fun h hne ↦ h (Ne.symm hne)⟩

/-- The eigenvalues of the diagonal operator are the numbers `a i` with `V i ≠ ⊥`. -/
theorem hasEigenvalue_diagonal_iff {μ : 𝕜} :
    (diagonal V a).HasEigenvalue μ ↔ ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ := by
  constructor
  · intro h
    by_contra! H
    refine h ((Submodule.eq_bot_iff _).2 fun x hx ↦ hV.ext_starProjection hVc fun i ↦ ?_)
    rw [_root_.map_zero]
    by_cases hi : V i = ⊥
    · exact (Submodule.eq_bot_iff _).1 hi _ ((V i).starProjection_apply_mem x)
    · exact (mem_eigenspace_diagonal_iff hV hVc).1 hx i (H i hi)
  · rintro ⟨i, hi, rfl⟩ h
    exact hi (eq_bot_iff.2 (h ▸ le_eigenspace_diagonal hV i))

/-- If the numbers `a i` are pairwise distinct, then the eigenspace of the diagonal operator for
the eigenvalue `a i` is `V i`. -/
theorem eigenspace_diagonal_of_injective (ha : Function.Injective a) (i : ι) :
    (diagonal V a).eigenspace (a i) = V i := by
  refine le_antisymm (fun x hx ↦ ?_) (le_eigenspace_diagonal hV i)
  have h : ∀ j ≠ i, (V j).starProjection x = 0 := fun j hj ↦
    (mem_eigenspace_diagonal_iff hV hVc).1 hx j fun h ↦ hj (ha (RCLike.ofReal_injective h))
  rw [(hV.hasSum_starProjection hVc x).unique (hasSum_single i h)]
  exact (V i).starProjection_apply_mem x

/-- If every nonzero `V i` is infinite-dimensional, then all eigenspaces of the diagonal operator
are infinite-dimensional. -/
theorem not_finiteDimensional_eigenspace_diagonal
    (hfin : ∀ i, V i ≠ ⊥ → ¬FiniteDimensional 𝕜 (V i)) {μ : 𝕜}
    (hμ : (diagonal V a).HasEigenvalue μ) :
    ¬FiniteDimensional 𝕜 ((diagonal V a).eigenspace μ) := by
  obtain ⟨i, hi, rfl⟩ := (hasEigenvalue_diagonal_iff hV hVc).1 hμ
  intro h
  exact hfin i hi (Submodule.finiteDimensional_of_le (le_eigenspace_diagonal (a := a) hV i))

end Eigenspace

/-! ### The functional calculus of diagonal operators -/

section Calculus

open Classical in
/-- The functional calculus of diagonal operators: for `f : ℝ → 𝕜`, the bounded operator
`f(A) = ∑ i, f (a i) • Pᵢ` (a strongly convergent sum), which acts on every `V i` as
multiplication by `f (a i)`. It is chosen among the bounded operators with this property, and it
is `0` if there is no such operator (for instance, if `f` is unbounded on `{a i | V i ≠ ⊥}`). -/
def diagonalCalculus (V : ι → Submodule 𝕜 E) (a : ι → ℝ) (f : ℝ → 𝕜) : E →L[𝕜] E :=
  if h : ∃ T : E →L[𝕜] E, ∀ i, ∀ x ∈ V i, T x = f (a i) • x then Classical.choose h else 0

variable {V : ι → Submodule 𝕜 E} {a : ι → ℝ} {f g : ℝ → 𝕜}

/-- **Uniqueness**: for a complete family of subspaces, `diagonalCalculus V a f` is the only
bounded operator which acts on every `V i` as multiplication by `f (a i)`. -/
theorem eq_diagonalCalculus_of_apply [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
    {T : E →L[𝕜] E} (hT : ∀ i, ∀ x ∈ V i, T x = f (a i) • x) :
    T = diagonalCalculus V a f := by
  have h : ∃ T : E →L[𝕜] E, ∀ i, ∀ x ∈ V i, T x = f (a i) • x := ⟨T, hT⟩
  rw [diagonalCalculus, dite_eq_left h]
  exact ContinuousLinearMap.ext_of_orthogonal_iSup_eq_bot hVc fun i x hx ↦
    (hT i x hx).trans (Classical.choose_spec h i x hx).symm

/-- `diagonalCalculus V a f` only depends on the values of `f` at the numbers `a i` with
`V i ≠ ⊥`. -/
theorem diagonalCalculus_congr [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
    (h : ∀ i, V i ≠ ⊥ → f (a i) = g (a i)) :
    diagonalCalculus V a f = diagonalCalculus V a g := by
  have key : ∀ T : E →L[𝕜] E, (∀ i, ∀ x ∈ V i, T x = f (a i) • x) ↔
      ∀ i, ∀ x ∈ V i, T x = g (a i) • x := fun T ↦ forall_congr' fun i ↦ by
    by_cases hi : V i = ⊥
    · simp [hi]
    · rw [h i hi]
  by_cases hex : ∃ T : E →L[𝕜] E, ∀ i, ∀ x ∈ V i, T x = f (a i) • x
  · obtain ⟨T, hT⟩ := hex
    rw [← eq_diagonalCalculus_of_apply hVc hT, ← eq_diagonalCalculus_of_apply hVc ((key T).1 hT)]
  · have hex' : ¬∃ T : E →L[𝕜] E, ∀ i, ∀ x ∈ V i, T x = g (a i) • x :=
      fun ⟨T, hT⟩ ↦ hex ⟨T, (key T).2 hT⟩
    rw [diagonalCalculus, dite_eq_right hex, diagonalCalculus, dite_eq_right hex']

/-- The functional calculus of a constant function. -/
theorem diagonalCalculus_const [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥) (c : 𝕜) :
    diagonalCalculus V a (fun _ ↦ c) = c • 1 :=
  (eq_diagonalCalculus_of_apply hVc fun _ _ _ ↦ rfl).symm

/-- The functional calculus of the constant function `1` is the identity. -/
theorem diagonalCalculus_one [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥) :
    diagonalCalculus V a 1 = 1 :=
  (diagonalCalculus_const hVc (1 : 𝕜)).trans (one_smul 𝕜 1)

/-- The functional calculus of the constant function `0` is zero. -/
theorem diagonalCalculus_zero [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥) :
    diagonalCalculus V a 0 = 0 :=
  (diagonalCalculus_const hVc (0 : 𝕜)).trans (zero_smul 𝕜 1)

/-- If `K = ⊥`, then the orthogonal projection onto `K` vanishes. -/
private theorem starProjection_eq_zero_of_eq_bot {K : Submodule 𝕜 E} [K.HasOrthogonalProjection]
    (hK : K = ⊥) (x : E) : K.starProjection x = 0 :=
  (Submodule.eq_bot_iff _).1 hK _ (K.starProjection_apply_mem x)

/-- An estimate for `‖c • P x‖ ^ 2` if `‖c‖ ≤ C` or `P = 0`. -/
private theorem norm_smul_starProjection_sq_le {K : Submodule 𝕜 E} [K.HasOrthogonalProjection]
    {c : 𝕜} {C : ℝ} (h : K ≠ ⊥ → ‖c‖ ≤ C) (x : E) :
    ‖c • K.starProjection x‖ ^ 2 ≤ C ^ 2 * ‖K.starProjection x‖ ^ 2 := by
  rw [norm_smul, mul_pow]
  by_cases hK : K = ⊥
  · simp [starProjection_eq_zero_of_eq_bot hK]
  · gcongr
    exact h hK

variable [∀ i, (V i).HasOrthogonalProjection]
  (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ)
include hV

/-- If `Pᵢ y = c i • Pᵢ x` for all `i` and `‖c i‖ ≤ C` whenever `V i ≠ ⊥`, then
`‖y‖ ≤ C * ‖x‖`. -/
private theorem norm_le_of_starProjection_eq [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
    {c : ι → 𝕜} {C : ℝ} (hC : 0 ≤ C) (hcC : ∀ i, V i ≠ ⊥ → ‖c i‖ ≤ C) {x y : E}
    (h : ∀ i, (V i).starProjection y = c i • (V i).starProjection x) : ‖y‖ ≤ C * ‖x‖ := by
  have hle : ∀ i, ‖(V i).starProjection y‖ ^ 2 ≤ C ^ 2 * ‖(V i).starProjection x‖ ^ 2 :=
    fun i ↦ (h i).symm ▸ norm_smul_starProjection_sq_le (hcC i) x
  have h3 : ‖y‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := hasSum_le hle (hV.hasSum_norm_starProjection_sq hVc y)
    ((hV.hasSum_norm_starProjection_sq hVc x).mul_left (C ^ 2))
  rw [← mul_pow] at h3
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- If `f` is bounded on `{a i | V i ≠ ⊥}`, then there is a bounded operator which acts on every
`V i` as multiplication by `f (a i)`, namely `∑ i, f (a i) • Pᵢ`. -/
private theorem exists_diagonalCalculus [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
    (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) :
    ∃ T : E →L[𝕜] E, ∀ i, ∀ x ∈ V i, T x = f (a i) • x := by
  obtain ⟨C, hC⟩ := hf
  have hC' : ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ max C 0 := fun i hi ↦ (hC i hi).trans (le_max_left _ _)
  have hs : ∀ x : E, Summable fun i ↦ f (a i) • (V i).starProjection x := fun x ↦ by
    rw [hV.summable_iff_norm_sq_summable_of_mem fun i ↦
      (V i).smul_mem _ ((V i).starProjection_apply_mem x)]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ norm_smul_starProjection_sq_le (hC' i) x)
      ((hV.summable_norm_starProjection_sq x).mul_left (max C 0 ^ 2))
  let L : E →ₗ[𝕜] E :=
    { toFun x := ∑' i, f (a i) • (V i).starProjection x
      map_add' x y := by
        rw [← (hs x).tsum_add (hs y)]
        simp only [_root_.map_add, smul_add]
      map_smul' c x := by
        rw [RingHom.id_apply, ← (hs x).tsum_const_smul c]
        simp only [_root_.map_smul, smul_comm c] }
  have hL : ∀ x i, (V i).starProjection (L x) = f (a i) • (V i).starProjection x := fun x i ↦
    hV.starProjection_eq_of_hasSum (fun i ↦ (V i).smul_mem _ ((V i).starProjection_apply_mem x))
      (hs x).hasSum i
  have hbound : ∀ x, ‖L x‖ ≤ max C 0 * ‖x‖ := fun x ↦
    norm_le_of_starProjection_eq hV hVc (le_max_right _ _) hC' (hL x)
  exact ⟨L.mkContinuous (max C 0) hbound, fun i x hx ↦
    (hV.hasSum_smul_starProjection_of_mem (fun i ↦ f (a i)) hx).tsum_eq⟩

variable [CompleteSpace E] (hVc : (⨆ i, V i)ᗮ = ⊥)
include hVc

/-- `f(A)` acts on `V i` as multiplication by `f (a i)`. -/
theorem diagonalCalculus_apply_of_mem (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) {i : ι} {x : E}
    (hx : x ∈ V i) : diagonalCalculus V a f x = f (a i) • x := by
  have h := exists_diagonalCalculus hV hVc hf
  rw [diagonalCalculus, dite_eq_left h]
  exact Classical.choose_spec h i x hx

/-- `f(A) x = ∑ i, f (a i) • Pᵢ x`. -/
theorem hasSum_diagonalCalculus (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) (x : E) :
    HasSum (fun i ↦ f (a i) • (V i).starProjection x) (diagonalCalculus V a f x) := by
  simpa only [diagonalCalculus_apply_of_mem hV hVc hf ((V _).starProjection_apply_mem x)] using
    (hV.hasSum_starProjection hVc x).mapL (diagonalCalculus V a f)

/-- `f(A) x = ∑ i, f (a i) • Pᵢ x`. -/
theorem diagonalCalculus_apply (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) (x : E) :
    diagonalCalculus V a f x = ∑' i, f (a i) • (V i).starProjection x :=
  (hasSum_diagonalCalculus hV hVc hf x).tsum_eq.symm

/-- `Pᵢ (f(A) x) = f (a i) • Pᵢ x`. -/
theorem starProjection_diagonalCalculus_apply (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) (x : E)
    (i : ι) :
    (V i).starProjection (diagonalCalculus V a f x) = f (a i) • (V i).starProjection x :=
  hV.starProjection_eq_of_hasSum (fun i ↦ (V i).smul_mem _ ((V i).starProjection_apply_mem x))
    (hasSum_diagonalCalculus hV hVc hf x) i

/-- The functional calculus is additive. -/
theorem diagonalCalculus_add (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C)
    (hg : ∃ C, ∀ i, V i ≠ ⊥ → ‖g (a i)‖ ≤ C) :
    diagonalCalculus V a (f + g) = diagonalCalculus V a f + diagonalCalculus V a g :=
  (eq_diagonalCalculus_of_apply hVc fun i x hx ↦ by
    rw [_root_.add_apply, diagonalCalculus_apply_of_mem hV hVc hf hx,
      diagonalCalculus_apply_of_mem hV hVc hg hx, Pi.add_apply, add_smul]).symm

/-- The functional calculus is homogeneous. -/
theorem diagonalCalculus_smul (c : 𝕜) (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) :
    diagonalCalculus V a (c • f) = c • diagonalCalculus V a f :=
  (eq_diagonalCalculus_of_apply hVc fun i x hx ↦ by
    rw [_root_.smul_apply, diagonalCalculus_apply_of_mem hV hVc hf hx, smul_smul,
      Pi.smul_apply, smul_eq_mul]).symm

/-- The functional calculus is multiplicative. -/
theorem diagonalCalculus_mul (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C)
    (hg : ∃ C, ∀ i, V i ≠ ⊥ → ‖g (a i)‖ ≤ C) :
    diagonalCalculus V a (f * g) = diagonalCalculus V a f * diagonalCalculus V a g :=
  (eq_diagonalCalculus_of_apply hVc fun i x hx ↦ by
    rw [mul_apply_eq_comp, diagonalCalculus_apply_of_mem hV hVc hg hx, _root_.map_smul,
      diagonalCalculus_apply_of_mem hV hVc hf hx, smul_smul, Pi.mul_apply, mul_comm]).symm

/-- The adjoint of `f(A)` is `f̄(A)`, where `f̄ = star f` is the complex conjugate of `f`. -/
theorem adjoint_diagonalCalculus (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) :
    ContinuousLinearMap.adjoint (diagonalCalculus V a f) = diagonalCalculus V a (star f) := by
  refine eq_diagonalCalculus_of_apply hVc fun i x hx ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, Pi.star_apply, RCLike.star_def,
    RCLike.conj_conj]
  calc ⟪x, diagonalCalculus V a f y⟫_𝕜
      = ⟪x, (V i).starProjection (diagonalCalculus V a f y)⟫_𝕜 := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hx]
    _ = f (a i) * ⟪x, y⟫_𝕜 := by
        rw [starProjection_diagonalCalculus_apply hV hVc hf, inner_smul_right,
          ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hx]

/-- For a real-valued function `h`, the operator `h(A)` is self-adjoint. -/
theorem isSelfAdjoint_diagonalCalculus_ofReal {h : ℝ → ℝ}
    (hh : ∃ C, ∀ i, V i ≠ ⊥ → |h (a i)| ≤ C) :
    IsSelfAdjoint (diagonalCalculus V a fun t ↦ (h t : 𝕜)) := by
  have hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖((h (a i) : ℝ) : 𝕜)‖ ≤ C := by
    simpa only [RCLike.norm_ofReal] using hh
  rw [ContinuousLinearMap.isSelfAdjoint_iff',
    adjoint_diagonalCalculus (f := fun t ↦ (h t : 𝕜)) hV hVc hf]
  congr 1
  funext t
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]

/-- The operator norm of `f(A)` is bounded by every bound for `‖f (a i)‖` on the indices with
`V i ≠ ⊥`. -/
theorem norm_diagonalCalculus_le {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) :
    ‖diagonalCalculus V a f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ norm_le_of_starProjection_eq hV hVc hC hfC
    (starProjection_diagonalCalculus_apply hV hVc ⟨C, hfC⟩ x)

/-- `f(A)` maps the domain of `A` into itself. -/
theorem diagonalCalculus_apply_mem_domain_diagonal (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C)
    {x : E} (hx : x ∈ (diagonal V a).domain) :
    diagonalCalculus V a f x ∈ (diagonal V a).domain :=
  mem_domain_diagonal_of_starProjection_eq hV hVc
    (y := diagonalCalculus V a f (diagonal V a ⟨x, hx⟩)) fun i ↦ by
      rw [starProjection_diagonalCalculus_apply hV hVc hf, starProjection_diagonal_apply hV,
        starProjection_diagonalCalculus_apply hV hVc hf, smul_comm]

/-- `f(A)` commutes with `A`: `A (f(A) x) = f(A) (A x)` for `x` in the domain of `A`. -/
theorem diagonal_diagonalCalculus_apply (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C)
    (x : (diagonal V a).domain) :
    diagonal V a ⟨diagonalCalculus V a f x,
        diagonalCalculus_apply_mem_domain_diagonal hV hVc hf x.property⟩ =
      diagonalCalculus V a f (diagonal V a x) :=
  diagonal_apply_eq_of_starProjection_eq hV hVc _ fun i ↦ by
    rw [starProjection_diagonalCalculus_apply hV hVc hf, starProjection_diagonal_apply hV,
      starProjection_diagonalCalculus_apply hV hVc hf, smul_comm]

end Calculus

/-! ### Operators whose eigenspaces are infinite-dimensional -/

section EssentialSpectrum

variable {K X : Type*} [NontriviallyNormedField K] [NormedAddCommGroup X] [NormedSpace K X]
  {T : X →ₗ.[K] X}

/-- An operator all of whose eigenspaces are infinite-dimensional has no discrete spectrum. -/
theorem discreteSpectrum_eq_empty_of_forall_not_finiteDimensional
    (h : ∀ μ, T.HasEigenvalue μ → ¬FiniteDimensional K (T.eigenspace μ)) :
    T.discreteSpectrum = ∅ :=
  Set.eq_empty_of_forall_notMem fun μ hμ ↦ h μ hμ.1 hμ.2.1

/-- If all eigenspaces of an operator are infinite-dimensional, then its essential spectrum is its
whole spectrum. -/
theorem essentialSpectrum_eq_spectrum_of_forall_not_finiteDimensional
    (h : ∀ μ, T.HasEigenvalue μ → ¬FiniteDimensional K (T.eigenspace μ)) :
    T.essentialSpectrum = T.spectrum :=
  essentialSpectrum_eq_spectrum_iff.2 (discreteSpectrum_eq_empty_of_forall_not_finiteDimensional h)

end EssentialSpectrum

/-! ### Resolvent and spectrum -/

section Spectrum

variable {V : ι → Submodule 𝕜 E} {a : ι → ℝ} {z : 𝕜}

/-- The distance of `z` to the eigenvalues `a i` bounds `‖(a i - z)⁻¹‖`. -/
private theorem norm_inv_sub_le (hz : z ∉ _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ})
    (i : ι) (hi : V i ≠ ⊥) :
    ‖((a i : 𝕜) - z)⁻¹‖ ≤ (Metric.infDist z {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ})⁻¹ := by
  have hmem : (a i : 𝕜) ∈ {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ} := ⟨i, hi, rfl⟩
  have hpos := (Metric.infDist_pos_iff_notMem_closure ⟨_, hmem⟩).1 hz
  rw [norm_inv, ← dist_eq_norm']
  exact inv_anti₀ hpos (Metric.infDist_le_dist_of_mem hmem)

/-- Indicator functions are bounded by one. -/
private theorem exists_bound_indicator (Ω : Set ℝ) :
    ∃ C, ∀ i, V i ≠ ⊥ → ‖Ω.indicator (1 : ℝ → 𝕜) (a i)‖ ≤ C :=
  ⟨1, fun _ _ ↦ (norm_indicator_le_norm_self _ _).trans (by simp)⟩

variable [∀ i, (V i).HasOrthogonalProjection]
  (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) [CompleteSpace E]
  (hVc : (⨆ i, V i)ᗮ = ⊥)
include hV hVc

/-- Outside the closure of the set of eigenvalues, the resolvent of the diagonal operator `A` is
`(A - z)⁻¹ = ∑ i, (a i - z)⁻¹ • Pᵢ`. -/
theorem hasResolvent_diagonal (hz : z ∉ _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ}) :
    (diagonal V a).HasResolvent z (diagonalCalculus V a fun t ↦ ((t : 𝕜) - z)⁻¹) := by
  have hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖((a i : 𝕜) - z)⁻¹‖ ≤ C := ⟨_, norm_inv_sub_le hz⟩
  have hne : ∀ i, V i ≠ ⊥ → (a i : 𝕜) - z ≠ 0 := fun i hi h ↦
    hz (subset_closure ⟨i, hi, sub_eq_zero.1 h⟩)
  have hP : ∀ (x : E) (i : ι), (V i).starProjection
      (diagonalCalculus V a (fun t ↦ ((t : 𝕜) - z)⁻¹) x) =
        ((a i : 𝕜) - z)⁻¹ • (V i).starProjection x :=
    starProjection_diagonalCalculus_apply hV hVc hf
  rw [hasResolvent_iff_graph]
  intro p
  rw [mem_graph_diagonal_iff hV hVc]
  constructor
  · intro h
    refine hV.ext_starProjection hVc fun i ↦ ?_
    rw [hP, _root_.map_sub, _root_.map_smul, h i]
    by_cases hi : V i = ⊥
    · simp [starProjection_eq_zero_of_eq_bot hi]
    · rw [← sub_smul, smul_smul, inv_mul_cancel₀ (hne i hi), one_smul]
  · intro h i
    have h' := congrArg (V i).starProjection h
    rw [hP, _root_.map_sub, _root_.map_smul] at h'
    by_cases hi : V i = ⊥
    · simp [starProjection_eq_zero_of_eq_bot hi]
    · have h'' := congrArg (((a i : 𝕜) - z) • ·) h'
      simp only [smul_smul, mul_inv_cancel₀ (hne i hi), one_smul, sub_smul] at h''
      exact sub_left_injective h''

/-- Every point outside the closure of the set of eigenvalues lies in the resolvent set of the
diagonal operator. -/
theorem mem_resolventSet_diagonal
    (hz : z ∉ _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ}) :
    z ∈ (diagonal V a).resolventSet :=
  (hasResolvent_diagonal hV hVc hz).mem_resolventSet

/-- The resolvent of the diagonal operator is `(A - z)⁻¹ = ∑ i, (a i - z)⁻¹ • Pᵢ`. -/
theorem resolvent_diagonal (hz : z ∉ _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ}) :
    (diagonal V a).resolvent z = diagonalCalculus V a fun t ↦ ((t : 𝕜) - z)⁻¹ :=
  (hasResolvent_diagonal hV hVc hz).resolvent_eq

/-- The resolvent of the diagonal operator is `(A - z)⁻¹ = ∑ i, (a i - z)⁻¹ • Pᵢ`. -/
theorem hasSum_resolvent_diagonal
    (hz : z ∉ _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ}) (x : E) :
    HasSum (fun i ↦ ((a i : 𝕜) - z)⁻¹ • (V i).starProjection x)
      ((diagonal V a).resolvent z x) := by
  rw [resolvent_diagonal hV hVc hz]
  exact hasSum_diagonalCalculus hV hVc ⟨_, norm_inv_sub_le hz⟩ x

/-- The norm of the resolvent of the diagonal operator is at most the inverse of the distance of
`z` to the set of eigenvalues. -/
theorem norm_resolvent_diagonal_le
    (hz : z ∉ _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ}) :
    ‖(diagonal V a).resolvent z‖ ≤
      (Metric.infDist z {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ})⁻¹ := by
  rw [resolvent_diagonal hV hVc hz]
  exact norm_diagonalCalculus_le hV hVc (inv_nonneg.2 Metric.infDist_nonneg) (norm_inv_sub_le hz)

/-- The spectrum of the diagonal operator is the closure of the set of its eigenvalues `a i`,
`V i ≠ ⊥`. -/
theorem spectrum_diagonal :
    (diagonal V a).spectrum = _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ} := by
  refine Set.Subset.antisymm (fun z hz ↦ by_contra fun h ↦ hz
    (mem_resolventSet_diagonal hV hVc h)) ?_
  exact closure_minimal (fun μ hμ ↦ ((hasEigenvalue_diagonal_iff hV hVc).2 hμ).mem_spectrum)
    isClosed_spectrum

/-- If every nonzero `V i` is infinite-dimensional, then the diagonal operator has no discrete
spectrum. -/
theorem discreteSpectrum_diagonal_eq_empty
    (hfin : ∀ i, V i ≠ ⊥ → ¬FiniteDimensional 𝕜 (V i)) :
    (diagonal V a).discreteSpectrum = ∅ :=
  discreteSpectrum_eq_empty_of_forall_not_finiteDimensional fun _ ↦
    not_finiteDimensional_eigenspace_diagonal hV hVc hfin

/-- If every nonzero `V i` is infinite-dimensional, then the essential spectrum of the diagonal
operator is its whole spectrum. -/
theorem essentialSpectrum_diagonal_eq_spectrum
    (hfin : ∀ i, V i ≠ ⊥ → ¬FiniteDimensional 𝕜 (V i)) :
    (diagonal V a).essentialSpectrum = (diagonal V a).spectrum :=
  essentialSpectrum_eq_spectrum_iff.2 (discreteSpectrum_diagonal_eq_empty hV hVc hfin)

/-- If every nonzero `V i` is infinite-dimensional, then the essential spectrum of the diagonal
operator is its whole spectrum, the closure of the set of its eigenvalues. -/
theorem essentialSpectrum_diagonal (hfin : ∀ i, V i ≠ ⊥ → ¬FiniteDimensional 𝕜 (V i)) :
    (diagonal V a).essentialSpectrum =
      _root_.closure {μ : 𝕜 | ∃ i, V i ≠ ⊥ ∧ (a i : 𝕜) = μ} := by
  rw [essentialSpectrum_diagonal_eq_spectrum hV hVc hfin, spectrum_diagonal hV hVc]

/-- For `Ω ⊆ ℝ`, the spectral projection `1_Ω(A)` of the diagonal operator is an orthogonal
projection. -/
theorem isStarProjection_diagonalCalculus_indicator (Ω : Set ℝ) :
    IsStarProjection (diagonalCalculus V a (Ω.indicator 1)) := by
  have hb := exists_bound_indicator (V := V) (a := a) (𝕜 := 𝕜) Ω
  have h1 : Ω.indicator (1 : ℝ → 𝕜) * Ω.indicator 1 = Ω.indicator 1 := by
    funext t
    by_cases ht : t ∈ Ω <;> simp [ht]
  have h2 : star (Ω.indicator (1 : ℝ → 𝕜)) = Ω.indicator 1 := by
    funext t
    by_cases ht : t ∈ Ω <;> simp [ht]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← diagonalCalculus_mul hV hVc hb hb, h1]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_diagonalCalculus hV hVc hb, h2]

/-- The range of the spectral projection `1_Ω(A)` of the diagonal operator consists of all `x`
with `Pᵢ x = 0` whenever `a i ∉ Ω`. -/
theorem mem_range_diagonalCalculus_indicator_iff (Ω : Set ℝ) {x : E} :
    x ∈ LinearMap.range (diagonalCalculus V a (Ω.indicator 1) : E →ₗ[𝕜] E) ↔
      ∀ i, a i ∉ Ω → (V i).starProjection x = 0 := by
  have hb := exists_bound_indicator (V := V) (a := a) (𝕜 := 𝕜) Ω
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [ContinuousLinearMap.coe_coe, starProjection_diagonalCalculus_apply hV hVc hb,
      Set.indicator_of_notMem hi, zero_smul]
  · intro h
    refine ⟨x, hV.ext_starProjection hVc fun i ↦ ?_⟩
    rw [ContinuousLinearMap.coe_coe, starProjection_diagonalCalculus_apply hV hVc hb]
    by_cases hi : a i ∈ Ω
    · rw [Set.indicator_of_mem hi, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem hi, zero_smul, h i hi]

end Spectrum

/-! ### Unitary equivalence -/

section Conj

variable {V : ι → Submodule 𝕜 E}

/-- The image of an orthogonal family of subspaces under a linear isometric equivalence is an
orthogonal family. -/
theorem _root_.OrthogonalFamily.map_linearIsometryEquiv
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) (U : E ≃ₗᵢ[𝕜] F) :
    OrthogonalFamily 𝕜 (fun i ↦ (V i).map (U.toLinearEquiv : E →ₗ[𝕜] F))
      fun i ↦ ((V i).map (U.toLinearEquiv : E →ₗ[𝕜] F)).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hij ↦ (Submodule.IsOrtho.map_iff U).2 (hV.isOrtho hij)

/-- The image of a complete family of subspaces under a linear isometric equivalence is
complete. -/
theorem _root_.Submodule.orthogonal_iSup_map_eq_bot (hVc : (⨆ i, V i)ᗮ = ⊥)
    (U : E ≃ₗᵢ[𝕜] F) : (⨆ i, (V i).map (U.toLinearEquiv : E →ₗ[𝕜] F))ᗮ = ⊥ := by
  rw [← Submodule.map_iSup, ← Submodule.map_orthogonal_equiv, hVc, Submodule.map_bot]

variable [∀ i, (V i).HasOrthogonalProjection]

/-- Unitary invariance of diagonal operators: `U (∑ i, a i • Pᵢ) U⁻¹ = ∑ i, a i • Qᵢ`, where `Qᵢ`
is the orthogonal projection onto `U (V i)`. -/
theorem diagonal_conj (a : ι → ℝ) (U : E ≃ₗᵢ[𝕜] F) :
    (diagonal V a).conj U = diagonal (fun i ↦ (V i).map (U.toLinearEquiv : E →ₗ[𝕜] F)) a := by
  have hP : ∀ i (y : F), ((V i).map (U.toLinearEquiv : E →ₗ[𝕜] F)).starProjection y =
      U ((V i).starProjection (U.symm y)) := fun i y ↦ Submodule.starProjection_map_apply U (V i) y
  refine LinearPMap.ext (Submodule.ext fun y ↦ ?_) fun y hy hy' ↦ ?_
  · rw [mem_conj_domain, mem_domain_diagonal_iff_summable, mem_domain_diagonal_iff_summable]
    simp only [hP, ← LinearIsometryEquiv.map_smul]
    exact U.toContinuousLinearEquiv.summable.symm
  · rw [conj_apply, diagonal_apply, diagonal_apply]
    simp only [hP, ← LinearIsometryEquiv.map_smul]
    exact U.toContinuousLinearEquiv.map_tsum

/-- Unitary invariance of the functional calculus of diagonal operators. -/
theorem diagonalCalculus_conj [CompleteSpace E] [CompleteSpace F]
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) (hVc : (⨆ i, V i)ᗮ = ⊥)
    {a : ι → ℝ} {f : ℝ → 𝕜} (hf : ∃ C, ∀ i, V i ≠ ⊥ → ‖f (a i)‖ ≤ C) (U : E ≃ₗᵢ[𝕜] F) :
    diagonalCalculus (fun i ↦ (V i).map (U.toLinearEquiv : E →ₗ[𝕜] F)) a f =
      (U : E →L[𝕜] F) ∘L diagonalCalculus V a f ∘L (U.symm : F →L[𝕜] E) := by
  refine (eq_diagonalCalculus_of_apply (Submodule.orthogonal_iSup_map_eq_bot hVc U)
    fun i y hy ↦ ?_).symm
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  simp [diagonalCalculus_apply_of_mem hV hVc hf hx]

end Conj

end LinearPMap

/-! ### Diagonal operators with respect to a Hilbert basis -/

namespace HilbertBasis

variable (b : HilbertBasis ι 𝕜 E)

/-- The lines spanned by the vectors of a Hilbert basis form an orthogonal family. -/
theorem orthogonalFamily_span_singleton :
    OrthogonalFamily 𝕜 (fun i ↦ 𝕜 ∙ b i) fun i ↦ (𝕜 ∙ b i).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun i j hij ↦ Submodule.isOrtho_span.2 fun u hu v hv ↦ by
    rw [Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
    exact b.orthonormal.2 hij

/-- The lines spanned by the vectors of a Hilbert basis have trivial common orthogonal
complement. -/
theorem orthogonal_iSup_span_singleton_eq_bot [CompleteSpace E] : (⨆ i, 𝕜 ∙ b i)ᗮ = ⊥ := by
  rw [← Submodule.span_range_eq_iSup, ← Submodule.topologicalClosure_eq_top_iff]
  exact b.dense_span

/-- The orthogonal projection onto the line spanned by `b i` is `x ↦ ⟪b i, x⟫ • b i`. -/
theorem starProjection_span_singleton (i : ι) (x : E) :
    (𝕜 ∙ b i).starProjection x = ⟪b i, x⟫_𝕜 • b i :=
  Submodule.starProjection_unit_singleton 𝕜 (b.orthonormal.1 i) x

variable (a : ι → ℝ)

/-- The diagonal operator with respect to a Hilbert basis `b` is `x ↦ ∑ i, a i ⟪b i, x⟫ • b i`. -/
theorem hasSum_diagonal_apply (x : (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a).domain) :
    HasSum (fun i ↦ ((a i : 𝕜) * ⟪b i, (x : E)⟫_𝕜) • b i)
      (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a x) := by
  simpa only [starProjection_span_singleton, smul_smul] using LinearPMap.hasSum_diagonal_apply x

/-- The diagonal operator with respect to a Hilbert basis `b` is `x ↦ ∑ i, a i ⟪b i, x⟫ • b i`. -/
theorem diagonal_apply (x : (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a).domain) :
    LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a x = ∑' i, ((a i : 𝕜) * ⟪b i, (x : E)⟫_𝕜) • b i :=
  (b.hasSum_diagonal_apply a x).tsum_eq.symm

/-- The domain of the diagonal operator with respect to a Hilbert basis `b` consists of all `x`
with `∑ i, a i ^ 2 * ‖⟪b i, x⟫‖ ^ 2 < ∞`. -/
theorem mem_domain_diagonal_iff [CompleteSpace E] {x : E} :
    x ∈ (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a).domain ↔
      Summable fun i ↦ a i ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
  rw [LinearPMap.mem_domain_diagonal_iff b.orthogonalFamily_span_singleton]
  simp only [starProjection_span_singleton, norm_smul, b.orthonormal.1, mul_one]

/-- The diagonal operator with respect to a Hilbert basis `b` maps `b i` to `a i • b i`. -/
theorem diagonal_apply_self (i : ι) (hi : b i ∈ (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a).domain) :
    LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a ⟨b i, hi⟩ = (a i : 𝕜) • b i :=
  LinearPMap.diagonal_apply_of_mem b.orthogonalFamily_span_singleton _
    (Submodule.mem_span_singleton_self _)

variable [CompleteSpace E]

/-- The diagonal operator with respect to a Hilbert basis is self-adjoint. -/
theorem isSelfAdjoint_diagonal : IsSelfAdjoint (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a) :=
  LinearPMap.isSelfAdjoint_diagonal b.orthogonalFamily_span_singleton
    b.orthogonal_iSup_span_singleton_eq_bot

/-- The spectrum of the diagonal operator with respect to a Hilbert basis is the closure of the
set of its diagonal entries. -/
theorem spectrum_diagonal :
    (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a).spectrum = closure (Set.range fun i ↦ (a i : 𝕜)) := by
  rw [LinearPMap.spectrum_diagonal b.orthogonalFamily_span_singleton
    b.orthogonal_iSup_span_singleton_eq_bot]
  congr 1
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_range, ne_eq, Submodule.span_singleton_eq_bot,
    b.orthonormal.ne_zero, not_false_eq_true, true_and]

end HilbertBasis
