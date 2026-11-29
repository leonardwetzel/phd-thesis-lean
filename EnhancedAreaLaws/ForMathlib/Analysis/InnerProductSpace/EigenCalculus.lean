/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum

/-!
# The functional calculus of compact self-adjoint operators

Let `A` be a compact self-adjoint operator on a Hilbert space and let `h : ℝ → 𝕜` be a function
which is bounded on the eigenvalues of `A`. The operator `h(A)` of the (Borel) functional calculus
acts on the eigenspace of `A` for the eigenvalue `μ` as multiplication by `h μ`; in other words,
`h(A) = ∑ μ, h μ • P_μ`, where `P_μ` is the orthogonal projection onto the eigenspace of `A` for
`μ` (including the kernel of `A`) and the sum converges in the strong operator topology. Since the
eigenvectors of `A` span a dense subspace, `h(A)` is uniquely determined by its action on the
eigenvectors. No continuity of `h` is required, in contrast to the continuous functional calculus
`cfc`, with which `h(A)` agrees for continuous `h`. This makes sense of `h(A)` and `tr h(A)` for
piecewise continuous functions `h`.

## Main definitions

* `ContinuousLinearMap.BoundedOnEigenvalues A h`: the function `h` is bounded on the real
  eigenvalues of `A`.
* `ContinuousLinearMap.eigenCalculus A h`: the operator `h(A)`. It is `0` if `A` is not compact
  and self-adjoint or if `h` is unbounded on the eigenvalues of `A`.

## Main statements

* `ContinuousLinearMap.exists_forall_apply_eq_smul_iff`: there is an operator acting on the
  eigenvectors of `A` as multiplication by `h` of the eigenvalue if and only if `h` is bounded on
  the eigenvalues of `A`.
* `ContinuousLinearMap.eigenCalculus_apply_of_apply_eq_smul`: `h(A) x = h μ • x` if `A x = μ • x`.
* `ContinuousLinearMap.eq_eigenCalculus_of_apply`: this property characterizes `h(A)`.
* `ContinuousLinearMap.hasSum_eigenCalculus`: `h(A) x = ∑ μ, h μ • P_μ x`.
* `ContinuousLinearMap.eigenCalculus_add`, `ContinuousLinearMap.eigenCalculus_mul`,
  `ContinuousLinearMap.eigenCalculus_polynomial`, `ContinuousLinearMap.adjoint_eigenCalculus`,
  `ContinuousLinearMap.isPositive_eigenCalculus`, `ContinuousLinearMap.norm_eigenCalculus_le`:
  algebraic, order and norm properties of the functional calculus.
* `ContinuousLinearMap.cfc_apply_of_apply_eq_smul`: an eigenvector of a self-adjoint operator `A`
  with eigenvalue `μ` is an eigenvector of `cfc f A` with eigenvalue `f μ`.
* `ContinuousLinearMap.eigenCalculus_eq_cfc`: for functions which are continuous on the spectrum,
  `eigenCalculus` agrees with the continuous functional calculus.
* `ContinuousLinearMap.eSchattenNorm_rpow_eigenCalculus`,
  `ContinuousLinearMap.eSchattenNorm_one_eigenCalculus_ne_top_iff`,
  `ContinuousLinearMap.trace_eigenCalculus`: for `h 0 = 0`, the Schatten norms and the trace of
  `h(A)` are sums over the eigenvalues of `A`.

## Implementation notes

The operator `eigenCalculus A h` is chosen among the operators which act on the eigenvectors of
`A` in the prescribed way. Such an operator exists since `A` has a Hilbert basis of eigenvectors,
with respect to which it is a diagonal operator, and it is unique since the eigenvectors of `A`
span a dense subspace.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct lp Polynomial
open Module End

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section Diagonal

/-! ### Diagonal operators with respect to a Hilbert basis -/

variable (b : HilbertBasis ι 𝕜 E) (c : ℓ^∞(ι, 𝕜))

private theorem memℓp_mul_apply (f : ℓ²(ι, 𝕜)) : Memℓp (fun i ↦ c i * f i) 2 :=
  ((lp.memℓp f).norm.const_mul ‖c‖).mono fun i ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
      (norm_nonneg _)

private theorem norm_mul_apply_le (f : ℓ²(ι, 𝕜)) :
    ‖(⟨fun i ↦ c i * f i, memℓp_mul_apply c f⟩ : ℓ²(ι, 𝕜))‖ ≤ ‖c‖ * ‖f‖ := by
  calc _ ≤ ‖((‖c‖ : ℝ) : 𝕜) • f‖ := lp.norm_mono two_ne_zero fun i ↦ ?_
    _ = ‖c‖ * ‖f‖ := by rw [lp.norm_const_smul two_ne_zero, RCLike.norm_ofReal, abs_norm]
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, RCLike.norm_ofReal,
    abs_norm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
    (norm_nonneg _)

/-- The operator which is diagonal with respect to the Hilbert basis `b`, with diagonal entries
`c`. -/
private noncomputable def diagonalOp : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun x := b.repr.symm ⟨fun i ↦ c i * b.repr x i, memℓp_mul_apply c (b.repr x)⟩
      map_add' x y := by
        rw [← map_add]
        congr 1
        ext i
        simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' a x := by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext i
        simp [mul_left_comm] }
    ‖c‖ fun x ↦ by
      simpa [LinearIsometryEquiv.norm_map] using norm_mul_apply_le c (b.repr x)

private theorem inner_diagonalOp (i : ι) (x : E) :
    ⟪b i, diagonalOp b c x⟫_𝕜 = c i * ⟪b i, x⟫_𝕜 := by
  rw [← b.repr_apply_apply, ← b.repr_apply_apply]
  simp [diagonalOp]

private theorem diagonalOp_apply_self (i : ι) : diagonalOp b c (b i) = c i • b i := by
  refine b.ext_inner fun j ↦ ?_
  rw [inner_diagonalOp, inner_smul_right]
  obtain rfl | hij := eq_or_ne j i
  · rfl
  · rw [b.orthonormal.2 hij, mul_zero, mul_zero]

private theorem norm_diagonalOp_le : ‖diagonalOp b c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

end Diagonal

section Bounded

/-! ### Functions which are bounded on the eigenvalues of an operator -/

variable {A : E →L[𝕜] E} {h g : ℝ → 𝕜}

/-- The function `h` is bounded on the real eigenvalues of the operator `A`. -/
def BoundedOnEigenvalues (A : E →L[𝕜] E) (h : ℝ → 𝕜) : Prop :=
  ∃ C, ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖h μ‖ ≤ C

/-- A function which is dominated on the eigenvalues of `A` by a function which is bounded on the
eigenvalues is bounded on the eigenvalues. -/
theorem BoundedOnEigenvalues.mono (hh : BoundedOnEigenvalues A h)
    (H : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖g μ‖ ≤ ‖h μ‖) :
    BoundedOnEigenvalues A g := by
  obtain ⟨C, hC⟩ := hh
  exact ⟨C, fun μ hμ ↦ (H μ hμ).trans (hC μ hμ)⟩

/-- Boundedness on the eigenvalues only depends on the values at the eigenvalues. -/
theorem BoundedOnEigenvalues.congr (hh : BoundedOnEigenvalues A h)
    (H : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → h μ = g μ) :
    BoundedOnEigenvalues A g :=
  hh.mono fun μ hμ ↦ (H μ hμ).symm ▸ le_rfl

/-- Constant functions are bounded on the eigenvalues. -/
theorem boundedOnEigenvalues_const (A : E →L[𝕜] E) (c : 𝕜) :
    BoundedOnEigenvalues A fun _ ↦ c :=
  ⟨‖c‖, fun _ _ ↦ le_rfl⟩

/-- The sum of two functions which are bounded on the eigenvalues is bounded on the
eigenvalues. -/
theorem BoundedOnEigenvalues.add (hh : BoundedOnEigenvalues A h)
    (hg : BoundedOnEigenvalues A g) : BoundedOnEigenvalues A (h + g) := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun μ hμ ↦ (norm_add_le _ _).trans (add_le_add (hC μ hμ) (hD μ hμ))⟩

/-- The difference of two functions which are bounded on the eigenvalues is bounded on the
eigenvalues. -/
theorem BoundedOnEigenvalues.sub (hh : BoundedOnEigenvalues A h)
    (hg : BoundedOnEigenvalues A g) : BoundedOnEigenvalues A (h - g) := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun μ hμ ↦ (norm_sub_le _ _).trans (add_le_add (hC μ hμ) (hD μ hμ))⟩

/-- The product of two functions which are bounded on the eigenvalues is bounded on the
eigenvalues. -/
theorem BoundedOnEigenvalues.mul (hh : BoundedOnEigenvalues A h)
    (hg : BoundedOnEigenvalues A g) : BoundedOnEigenvalues A (h * g) := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun μ hμ ↦ ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC μ hμ) (hD μ hμ) (norm_nonneg _) ((norm_nonneg _).trans (hC μ hμ))

/-- A constant multiple of a function which is bounded on the eigenvalues is bounded on the
eigenvalues. -/
theorem BoundedOnEigenvalues.const_smul (hh : BoundedOnEigenvalues A h) (c : 𝕜) :
    BoundedOnEigenvalues A (c • h) := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨‖c‖ * C, fun μ hμ ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC μ hμ) (norm_nonneg c)

private theorem norm_le_opNorm_of_apply_eq_smul {B : E →L[𝕜] E}
    (hB : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → B x = h μ • x) {μ : ℝ}
    (hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)) : ‖h μ‖ ≤ ‖B‖ := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have h1 : ‖h μ‖ * ‖x‖ ≤ ‖B‖ * ‖x‖ := by
    rw [← norm_smul, ← hB x μ hx.apply_eq_smul]
    exact le_opNorm B x
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx.2)

/-- If an operator `B` acts on the eigenvectors of `A` as multiplication by `h` of the eigenvalue,
then `h` is bounded on the eigenvalues of `A`. -/
theorem BoundedOnEigenvalues.of_apply_eq_smul {B : E →L[𝕜] E}
    (hB : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → B x = h μ • x) :
    BoundedOnEigenvalues A h :=
  ⟨‖B‖, fun _ hμ ↦ norm_le_opNorm_of_apply_eq_smul hB hμ⟩

/-- The identity function is bounded on the eigenvalues of an operator. -/
theorem boundedOnEigenvalues_id (A : E →L[𝕜] E) : BoundedOnEigenvalues A fun μ ↦ (μ : 𝕜) :=
  .of_apply_eq_smul (B := A) fun _ _ hx ↦ hx

/-- The real eigenvalues of an operator are bounded by its operator norm. -/
theorem abs_le_norm_of_hasEigenvalue {μ : ℝ} (hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)) :
    |μ| ≤ ‖A‖ := by
  simpa using norm_le_opNorm_of_apply_eq_smul (h := fun μ ↦ (μ : 𝕜)) (fun _ _ hx ↦ hx) hμ

/-- A function which is continuous on `[-‖A‖, ‖A‖]` is bounded on the eigenvalues of `A`. -/
theorem boundedOnEigenvalues_of_continuousOn (hh : ContinuousOn h (Set.Icc (-‖A‖) ‖A‖)) :
    BoundedOnEigenvalues A h := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  exact ⟨C, fun μ hμ ↦ hC μ (abs_le.mp (abs_le_norm_of_hasEigenvalue hμ))⟩

private theorem hasEigenvalue_of_apply_eq_smul {x : E} {μ : 𝕜} (hx : A x = μ • x) (hx0 : x ≠ 0) :
    HasEigenvalue (A : End 𝕜 E) μ :=
  hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx, hx0⟩

private theorem memℓp_comp_of_hilbertBasis {b : HilbertBasis ι 𝕜 E} {l : ι → ℝ}
    (hb : ∀ i, A (b i) = (l i : 𝕜) • b i) {C : ℝ}
    (hC : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖h μ‖ ≤ C) :
    Memℓp (fun i ↦ h (l i)) ∞ :=
  memℓp_infty ⟨C, by
    rintro _ ⟨i, rfl⟩
    exact hC _ (hasEigenvalue_of_apply_eq_smul (hb i) (b.orthonormal.ne_zero i))⟩

private theorem aeval_apply_of_apply_eq_smul {x : E} {μ : 𝕜} (hx : A x = μ • x) (p : 𝕜[X]) :
    Polynomial.aeval A p x = p.eval μ • x := by
  have hpow : ∀ n : ℕ, (A ^ n) x = μ ^ n • x := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, algebraMap_apply, hpow,
      Polynomial.eval_monomial, smul_smul]

end Bounded

section Compact

/-! ### The functional calculus -/

variable [CompleteSpace E] {A : E →L[𝕜] E} {h g : ℝ → 𝕜}

/-- Eigenvectors of a self-adjoint operator for different real eigenvalues are orthogonal. -/
private theorem inner_eq_zero_of_apply_eq_smul (hA : IsSelfAdjoint A) {x y : E} {μ ν : ℝ}
    (hx : A x = (μ : 𝕜) • x) (hy : A y = (ν : 𝕜) • y) (hμν : μ ≠ ν) : ⟪x, y⟫_𝕜 = 0 := by
  have h1 : ⟪A x, y⟫_𝕜 = ⟪x, A y⟫_𝕜 := hA.isSymmetric x y
  rw [hx, hy, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
  have h2 : ((μ : 𝕜) - ν) * ⟪x, y⟫_𝕜 = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hμν))

/-- An operator which acts on a Hilbert basis of eigenvectors of a self-adjoint operator `A` as
multiplication by `h` of the eigenvalue acts on all eigenvectors of `A` in this way. -/
private theorem apply_eq_smul_of_hilbertBasis (hA : IsSelfAdjoint A) {b : HilbertBasis ι 𝕜 E}
    {l : ι → ℝ} (hb : ∀ i, A (b i) = (l i : 𝕜) • b i) {T : E →L[𝕜] E}
    (hT : ∀ i, T (b i) = h (l i) • b i) {x : E} {μ : ℝ} (hx : A x = (μ : 𝕜) • x) :
    T x = h μ • x := by
  have key : ∀ i, T (b.repr x i • b i) = h μ • (b.repr x i • b i) := fun i ↦ by
    rw [map_smul, hT, smul_comm]
    obtain hi | hi := eq_or_ne (l i) μ
    · rw [hi]
    · rw [b.repr_apply_apply, inner_eq_zero_of_apply_eq_smul hA (hb i) hx hi, zero_smul,
        smul_zero, smul_zero]
  have h1 : HasSum (fun i ↦ h μ • (b.repr x i • b i)) (T x) := by
    simpa only [key] using (b.hasSum_repr x).mapL T
  exact h1.unique ((b.hasSum_repr x).const_smul (h μ))

/-- Two operators which act on the eigenvectors of a compact self-adjoint operator in the same way
are equal. -/
private theorem ext_of_apply_eq_smul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {S T : E →L[𝕜] E} (hS : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → S x = h μ • x)
    (hT : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → T x = h μ • x) : S = T := by
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  refine ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  rw [hS _ _ (hb i), hT _ _ (hb i)]

/-- For a compact self-adjoint operator `A`, there is an operator which acts on the eigenvectors of
`A` as multiplication by `h` of the eigenvalue if and only if `h` is bounded on the eigenvalues of
`A`. -/
theorem exists_forall_apply_eq_smul_iff (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) :
    (∃ T : E →L[𝕜] E, ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → T x = h μ • x) ↔
      BoundedOnEigenvalues A h := by
  refine ⟨fun ⟨T, hT⟩ ↦ .of_apply_eq_smul hT, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  exact ⟨diagonalOp b ⟨fun i ↦ h (l i), memℓp_comp_of_hilbertBasis hb hC⟩, fun x μ hx ↦
    apply_eq_smul_of_hilbertBasis hA hb (diagonalOp_apply_self b _) hx⟩

private theorem norm_le_of_apply_eq_smul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {T : E →L[𝕜] E} (hT : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → T x = h μ • x) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖h μ‖ ≤ C) :
    ‖T‖ ≤ C := by
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  let c : ℓ^∞(w, 𝕜) := ⟨fun i ↦ h (l i), memℓp_comp_of_hilbertBasis hb hC⟩
  have hTc : T = diagonalOp b c := ext_of_apply_eq_smul hA hc hT fun x μ hx ↦
    apply_eq_smul_of_hilbertBasis hA hb (diagonalOp_apply_self b c) hx
  rw [hTc]
  exact (norm_diagonalOp_le b c).trans (lp.norm_le_of_forall_le hC0 fun i ↦
    hC _ (hasEigenvalue_of_apply_eq_smul (hb i) (b.orthonormal.ne_zero i)))

open scoped Classical in
/-- The operator `h(A)` of the functional calculus of a compact self-adjoint operator `A`, for a
function `h` which is bounded on the eigenvalues of `A`: on the eigenspace of `A` for the
eigenvalue `μ` it acts as multiplication by `h μ`. It is `0` if `A` is not compact and
self-adjoint or if `h` is unbounded on the eigenvalues of `A`. -/
noncomputable def eigenCalculus (A : E →L[𝕜] E) (h : ℝ → 𝕜) : E →L[𝕜] E :=
  if H : IsSelfAdjoint A ∧ IsCompactOperator A ∧ BoundedOnEigenvalues A h then
    ((exists_forall_apply_eq_smul_iff H.1 H.2.1).mpr H.2.2).choose
  else 0

/-- The operator `h(A)` acts on an eigenvector of `A` with eigenvalue `μ` as multiplication by
`h μ`. -/
theorem eigenCalculus_apply_of_apply_eq_smul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) {x : E} {μ : ℝ} (hx : A x = (μ : 𝕜) • x) :
    eigenCalculus A h x = h μ • x := by
  rw [eigenCalculus, dite_eq_left ⟨hA, hc, hh⟩]
  exact ((exists_forall_apply_eq_smul_iff hA hc).mpr hh).choose_spec x μ hx

/-- The operator `h(A)` acts on the eigenspace of `A` for the eigenvalue `μ` as multiplication by
`h μ`. -/
theorem eigenCalculus_apply_of_mem_eigenspace (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) {x : E} {μ : ℝ}
    (hx : x ∈ eigenspace (A : End 𝕜 E) (μ : 𝕜)) : eigenCalculus A h x = h μ • x :=
  eigenCalculus_apply_of_apply_eq_smul hA hc hh (mem_eigenspace_iff.mp hx)

/-- An operator which acts on the eigenvectors of a compact self-adjoint operator `A` as
multiplication by `h` of the eigenvalue is `h(A)`. -/
theorem eq_eigenCalculus_of_apply (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {B : E →L[𝕜] E} (hB : ∀ (x : E) (μ : ℝ), A x = (μ : 𝕜) • x → B x = h μ • x) :
    B = eigenCalculus A h :=
  ext_of_apply_eq_smul hA hc hB fun _ _ hx ↦
    eigenCalculus_apply_of_apply_eq_smul hA hc (.of_apply_eq_smul hB) hx

/-- The junk value of the functional calculus of an operator which is not self-adjoint. -/
theorem eigenCalculus_of_not_isSelfAdjoint (hA : ¬IsSelfAdjoint A) (h : ℝ → 𝕜) :
    eigenCalculus A h = 0 := by
  rw [eigenCalculus, dite_eq_right fun H ↦ hA H.1]

/-- The junk value of the functional calculus of an operator which is not compact. -/
theorem eigenCalculus_of_not_isCompactOperator (hc : ¬IsCompactOperator A) (h : ℝ → 𝕜) :
    eigenCalculus A h = 0 := by
  rw [eigenCalculus, dite_eq_right fun H ↦ hc H.2.1]

/-- The junk value of the functional calculus for a function which is unbounded on the
eigenvalues. -/
theorem eigenCalculus_of_not_boundedOnEigenvalues (hh : ¬BoundedOnEigenvalues A h) :
    eigenCalculus A h = 0 := by
  rw [eigenCalculus, dite_eq_right fun H ↦ hh H.2.2]

/-- The operator `h(A)` only depends on the values of `h` at the eigenvalues of `A`. -/
theorem eigenCalculus_congr (H : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → h μ = g μ) :
    eigenCalculus A h = eigenCalculus A g := by
  by_cases hA : IsSelfAdjoint A
  swap
  · rw [eigenCalculus_of_not_isSelfAdjoint hA, eigenCalculus_of_not_isSelfAdjoint hA]
  by_cases hc : IsCompactOperator A
  swap
  · rw [eigenCalculus_of_not_isCompactOperator hc, eigenCalculus_of_not_isCompactOperator hc]
  by_cases hh : BoundedOnEigenvalues A h
  · refine eq_eigenCalculus_of_apply hA hc fun x μ hx ↦ ?_
    rw [eigenCalculus_apply_of_apply_eq_smul hA hc hh hx]
    obtain rfl | hx0 := eq_or_ne x 0
    · rw [smul_zero, smul_zero]
    · rw [H μ (hasEigenvalue_of_apply_eq_smul hx hx0)]
  · rw [eigenCalculus_of_not_boundedOnEigenvalues hh,
      eigenCalculus_of_not_boundedOnEigenvalues fun hg ↦ hh (hg.congr fun μ hμ ↦ (H μ hμ).symm)]

/-- The functional calculus of the zero function. -/
@[simp]
theorem eigenCalculus_zero (A : E →L[𝕜] E) : eigenCalculus A 0 = 0 := by
  by_cases hA : IsSelfAdjoint A
  swap
  · exact eigenCalculus_of_not_isSelfAdjoint hA 0
  by_cases hc : IsCompactOperator A
  swap
  · exact eigenCalculus_of_not_isCompactOperator hc 0
  exact (eq_eigenCalculus_of_apply hA hc fun x μ _ ↦ by
    rw [zero_apply, Pi.zero_apply, zero_smul]).symm

/-- The functional calculus of the constant function `1` is the identity. -/
theorem eigenCalculus_one (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) :
    eigenCalculus A 1 = 1 :=
  (eq_eigenCalculus_of_apply hA hc fun x μ _ ↦ by
    rw [one_apply_eq_self, Pi.one_apply, one_smul]).symm

/-- The functional calculus of a constant function. -/
theorem eigenCalculus_const (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) (c : 𝕜) :
    eigenCalculus A (fun _ ↦ c) = algebraMap 𝕜 (E →L[𝕜] E) c :=
  (eq_eigenCalculus_of_apply hA hc fun x _ _ ↦ algebraMap_apply c x).symm

/-- The functional calculus of the identity function is the operator itself. -/
theorem eigenCalculus_id (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) :
    eigenCalculus A (fun μ ↦ (μ : 𝕜)) = A :=
  (eq_eigenCalculus_of_apply hA hc fun _ _ hx ↦ hx).symm

/-- The functional calculus is additive. -/
theorem eigenCalculus_add (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (hg : BoundedOnEigenvalues A g) :
    eigenCalculus A (h + g) = eigenCalculus A h + eigenCalculus A g :=
  (eq_eigenCalculus_of_apply hA hc fun x μ hx ↦ by
    rw [add_apply, eigenCalculus_apply_of_apply_eq_smul hA hc hh hx,
      eigenCalculus_apply_of_apply_eq_smul hA hc hg hx, Pi.add_apply, add_smul]).symm

/-- The functional calculus commutes with subtraction. -/
theorem eigenCalculus_sub (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (hg : BoundedOnEigenvalues A g) :
    eigenCalculus A (h - g) = eigenCalculus A h - eigenCalculus A g :=
  (eq_eigenCalculus_of_apply hA hc fun x μ hx ↦ by
    rw [sub_apply, eigenCalculus_apply_of_apply_eq_smul hA hc hh hx,
      eigenCalculus_apply_of_apply_eq_smul hA hc hg hx, Pi.sub_apply, sub_smul]).symm

/-- The functional calculus commutes with multiplication by constants. -/
theorem eigenCalculus_smul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (c : 𝕜) :
    eigenCalculus A (c • h) = c • eigenCalculus A h :=
  (eq_eigenCalculus_of_apply hA hc fun x μ hx ↦ by
    rw [smul_apply, eigenCalculus_apply_of_apply_eq_smul hA hc hh hx, Pi.smul_apply, smul_eq_mul,
      mul_smul]).symm

/-- The functional calculus is multiplicative: `(h g)(A) = h(A) g(A)`. -/
theorem eigenCalculus_mul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (hg : BoundedOnEigenvalues A g) :
    eigenCalculus A (h * g) = eigenCalculus A h * eigenCalculus A g :=
  (eq_eigenCalculus_of_apply hA hc fun x μ hx ↦ by
    rw [mul_apply_eq_comp, eigenCalculus_apply_of_apply_eq_smul hA hc hg hx, map_smul,
      eigenCalculus_apply_of_apply_eq_smul hA hc hh hx, smul_smul, Pi.mul_apply, mul_comm]).symm

/-- For a polynomial `p`, the operator `p(A)` defined by the functional calculus is the usual
polynomial expression in `A`. -/
theorem eigenCalculus_polynomial (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (p : 𝕜[X]) : eigenCalculus A (fun μ ↦ p.eval (μ : 𝕜)) = Polynomial.aeval A p :=
  (eq_eigenCalculus_of_apply hA hc fun _ _ hx ↦ aeval_apply_of_apply_eq_smul hx p).symm

/-- The adjoint of `h(A)` is `h̄(A)`. -/
theorem adjoint_eigenCalculus (A : E →L[𝕜] E) (h : ℝ → 𝕜) :
    (eigenCalculus A h)† = eigenCalculus A fun μ ↦ star (h μ) := by
  by_cases H : IsSelfAdjoint A ∧ IsCompactOperator A ∧ BoundedOnEigenvalues A h
  swap
  · have H' : ¬(IsSelfAdjoint A ∧ IsCompactOperator A ∧
        BoundedOnEigenvalues A fun μ ↦ star (h μ)) := fun H' ↦
      H ⟨H'.1, H'.2.1, H'.2.2.mono fun μ _ ↦ (norm_star (h μ)).ge⟩
    rw [eigenCalculus, eigenCalculus, dite_eq_right H, dite_eq_right H', map_zero]
  obtain ⟨hA, hc, hh⟩ := H
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  refine eq_eigenCalculus_of_apply hA hc fun x μ hx ↦ b.ext_inner fun i ↦ ?_
  rw [adjoint_inner_right, eigenCalculus_apply_of_apply_eq_smul hA hc hh (hb i), inner_smul_left,
    inner_smul_right, starRingEnd_apply]
  obtain hi | hi := eq_or_ne (l i) μ
  · rw [hi]
  · rw [inner_eq_zero_of_apply_eq_smul hA (hb i) hx hi, mul_zero, mul_zero]

/-- For a real-valued function `g`, the operator `g(A)` is self-adjoint. -/
theorem isSelfAdjoint_eigenCalculus (A : E →L[𝕜] E) (g : ℝ → ℝ) :
    IsSelfAdjoint (eigenCalculus A fun μ ↦ (g μ : 𝕜)) := by
  rw [isSelfAdjoint_iff', adjoint_eigenCalculus]
  simp only [RCLike.star_def, RCLike.conj_ofReal]

/-- For a real-valued function `g` which is non-negative on the eigenvalues of `A`, the operator
`g(A)` is positive. -/
theorem isPositive_eigenCalculus (A : E →L[𝕜] E) {g : ℝ → ℝ}
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ g μ) :
    (eigenCalculus A fun μ ↦ (g μ : 𝕜)).IsPositive := by
  by_cases H : IsSelfAdjoint A ∧ IsCompactOperator A ∧ BoundedOnEigenvalues A fun μ ↦ (g μ : 𝕜)
  swap
  · rw [eigenCalculus, dite_eq_right H]
    exact isPositive_zero
  obtain ⟨hA, hc, C, hC⟩ := H
  have hs : BoundedOnEigenvalues A fun μ ↦ ((√(g μ) : ℝ) : 𝕜) := by
    refine ⟨√C, fun μ hμ ↦ ?_⟩
    have h1 := hC μ hμ
    rw [RCLike.norm_ofReal, abs_of_nonneg (hg μ hμ)] at h1
    rw [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  have h1 : (eigenCalculus A fun μ ↦ (g μ : 𝕜)) =
      eigenCalculus A ((fun μ ↦ ((√(g μ) : ℝ) : 𝕜)) * fun μ ↦ ((√(g μ) : ℝ) : 𝕜)) :=
    eigenCalculus_congr fun μ hμ ↦ by
      rw [Pi.mul_apply, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hg μ hμ)]
  have h2 := isPositive_adjoint_comp_self (eigenCalculus A fun μ ↦ ((√(g μ) : ℝ) : 𝕜))
  rw [isSelfAdjoint_iff'.mp (isSelfAdjoint_eigenCalculus A fun μ ↦ √(g μ))] at h2
  rwa [h1, eigenCalculus_mul hA hc hs hs, mul_def]

/-- The operator norm of `h(A)` is bounded by every bound of `‖h‖` on the eigenvalues of `A`. -/
theorem norm_eigenCalculus_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖h μ‖ ≤ C) :
    ‖eigenCalculus A h‖ ≤ C := by
  by_cases H : IsSelfAdjoint A ∧ IsCompactOperator A
  · exact norm_le_of_apply_eq_smul H.1 H.2
      (fun _ _ hx ↦ eigenCalculus_apply_of_apply_eq_smul H.1 H.2 ⟨C, hC⟩ hx) hC0 hC
  · rw [eigenCalculus, dite_eq_right fun H' ↦ H ⟨H'.1, H'.2.1⟩, norm_zero]
    exact hC0

/-! ### The decomposition into eigenspaces -/

/-- Every vector is the sum of its orthogonal projections onto the eigenspaces of a compact
self-adjoint operator. -/
private theorem hasSum_starProjection_eigenspace (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) (x : E) :
    HasSum (fun μ : ℝ ↦ (eigenspace (A : End 𝕜 E) (μ : 𝕜)).starProjection x) x := by
  have hV : OrthogonalFamily 𝕜 (fun μ : ℝ ↦ eigenspace (A : End 𝕜 E) (μ : 𝕜))
      fun μ ↦ (eigenspace (A : End 𝕜 E) (μ : 𝕜)).subtypeₗᵢ :=
    hA.isSymmetric.orthogonalFamily_eigenspaces.comp RCLike.ofReal_injective
  obtain ⟨w, b, l, hb, -⟩ := exists_hilbertBasis_real_eigenvalues hA hc
  have hdense : ⊤ ≤ (⨆ μ : ℝ, eigenspace (A : End 𝕜 E) (μ : 𝕜)).topologicalClosure := by
    rw [← b.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (l i) (mem_eigenspace_iff.mpr (hb i))
  have hH := IsHilbertSum.mkInternal _ hV hdense
  set u := hH.linearIsometryEquiv x
  have h1 : HasSum (fun μ : ℝ ↦ ((u μ : eigenspace (A : End 𝕜 E) (μ : 𝕜)) : E)) x := by
    simpa [u] using hH.hasSum_linearIsometryEquiv_symm u
  have h2 (μ : ℝ) : (eigenspace (A : End 𝕜 E) (μ : 𝕜)).starProjection x = u μ := by
    have h3 := h1.mapL (eigenspace (A : End 𝕜 E) (μ : 𝕜)).starProjection
    have h4 (ν : ℝ) : (eigenspace (A : End 𝕜 E) (μ : 𝕜)).starProjection (u ν : E) =
        if ν = μ then (u μ : E) else 0 := by
      split_ifs with hνμ
      · subst hνμ
        exact Submodule.starProjection_eq_self_iff.mpr (u ν).property
      · exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
          ((hV.isOrtho hνμ).le (u ν).property)
    simp only [h4] at h3
    exact h3.unique (hasSum_ite_eq μ _)
  simpa only [h2] using h1

/-- The **spectral decomposition** of `h(A)`: `h(A) = ∑ μ, h μ • P_μ`, where `P_μ` is the
orthogonal projection onto the eigenspace of `A` for the eigenvalue `μ` and the sum converges in
the strong operator topology. -/
theorem hasSum_eigenCalculus (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (x : E) :
    HasSum (fun μ : ℝ ↦ h μ • (eigenspace (A : End 𝕜 E) (μ : 𝕜)).starProjection x)
      (eigenCalculus A h x) := by
  simpa only [eigenCalculus_apply_of_mem_eigenspace hA hc hh
    (Submodule.starProjection_apply_mem _ x)] using
    (hasSum_starProjection_eigenspace hA hc x).mapL (eigenCalculus A h)

/-! ### Schatten norms and trace -/

/-- The `p`-th power of the Schatten `p`-norm of `h(A)` is the sum of `‖h μ‖ ^ p` over the
eigenvalues `μ` of `A`, counted with multiplicity, if `h 0 = 0`. -/
theorem eSchattenNorm_rpow_eigenCalculus (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (h0 : h 0 = 0) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    (eigenCalculus A h).eSchattenNorm p ^ p.toReal =
      A.eigenvalueSum fun μ ↦ ‖h μ‖ₑ ^ p.toReal :=
  eSchattenNorm_rpow_eq_eigenvalueSum_of_apply_eq hA hc h0
    (fun _ _ hx ↦ eigenCalculus_apply_of_apply_eq_smul hA hc hh hx) hp₀ hp

/-- For `h 0 = 0`, the operator `h(A)` is trace class if and only if the sum of `h μ` over the
eigenvalues `μ` of `A`, counted with multiplicity, converges (absolutely). -/
theorem eSchattenNorm_one_eigenCalculus_ne_top_iff (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) (hh : BoundedOnEigenvalues A h) (h0 : h 0 = 0) :
    (eigenCalculus A h).eSchattenNorm 1 ≠ ∞ ↔
      Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • h μ := by
  have h1 := eSchattenNorm_rpow_eigenCalculus hA hc hh h0 one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
  have key : ∀ μ : ℝ, finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • ‖h μ‖ₑ =
      ‖finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • h μ‖ₑ := fun μ ↦ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, RCLike.nnNorm_nsmul 𝕜, ENNReal.coe_nsmul]
  rw [h1, eigenvalueSum, tsum_congr key]
  exact tsum_eNorm_ne_top_iff_summable_norm.trans summable_norm_iff

/-- For `h 0 = 0` and trace class `h(A)`, the trace of `h(A)` is the sum of `h μ` over the
eigenvalues `μ` of `A`, counted with multiplicity. -/
theorem trace_eigenCalculus (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (h0 : h 0 = 0)
    (h1 : (eigenCalculus A h).eSchattenNorm 1 ≠ ∞) :
    (eigenCalculus A h).trace = A.eigenvalueSum h :=
  trace_eq_eigenvalueSum_of_apply_eq hA hc h0
    (fun _ _ hx ↦ eigenCalculus_apply_of_apply_eq_smul hA hc hh hx) h1

end Compact

section CFC

/-! ### Comparison with the continuous functional calculus -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- If `x` is an eigenvector of a self-adjoint operator `A` with eigenvalue `μ`, then `x` is an
eigenvector of `cfc f A` with eigenvalue `f μ`. -/
theorem cfc_apply_of_apply_eq_smul {A : F →L[ℂ] F} (f : ℝ → ℝ) {x : F} {μ : ℝ}
    (hx : A x = (μ : ℂ) • x) (hA : IsSelfAdjoint A := by cfc_tac)
    (hf : ContinuousOn f (spectrum ℝ A) := by cfc_cont_tac) :
    cfc f A x = (f μ : ℂ) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · rw [map_zero, smul_zero]
  have hμ : μ ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, isUnit_iff_bijective]
    refine fun hbij ↦ hx0 (hbij.1 ?_)
    rw [map_zero, sub_apply, algebraMap_apply, hx, Complex.coe_smul, sub_self]
  have key : ∀ φ : C(spectrum ℝ A, ℝ), cfcHom hA φ x = (φ ⟨μ, hμ⟩ : ℂ) • x := by
    have hid : cfcHom hA ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) x =
        (((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) ⟨μ, hμ⟩ : ℂ) • x := by
      rw [cfcHom_id hA, hx]
      rfl
    intro φ
    induction φ using ContinuousMap.induction_on_of_compact with
    | const r =>
      have h1 : ContinuousMap.const (spectrum ℝ A) r = algebraMap ℝ C(spectrum ℝ A, ℝ) r := by
        ext
        simp
      rw [ContinuousMap.const_apply, Complex.coe_smul, h1, AlgHomClass.commutes,
        algebraMap_apply]
    | id => exact hid
    | star_id => rwa [star_trivial]
    | add φ ψ hφ hψ =>
      rw [map_add, add_apply, hφ, hψ, ContinuousMap.add_apply, Complex.ofReal_add, add_smul]
    | mul φ ψ hφ hψ =>
      rw [map_mul, mul_apply_eq_comp, hψ, map_smul, hφ, smul_smul, ContinuousMap.mul_apply,
        Complex.ofReal_mul, mul_comm]
    | frequently φ hφ =>
      have hcl : IsClosed {ψ : C(spectrum ℝ A, ℝ) | cfcHom hA ψ x = (ψ ⟨μ, hμ⟩ : ℂ) • x} :=
        isClosed_eq ((cfcHom_continuous hA).clm_apply continuous_const)
          ((Complex.continuous_ofReal.comp (continuous_eval_const _)).smul continuous_const)
      exact hcl.mem_of_frequently_of_tendsto hφ Filter.tendsto_id
  rw [cfc_apply f A hA hf]
  exact key _

/-- For a compact self-adjoint operator `A` on a complex Hilbert space and a real function `f`
which is continuous on the spectrum of `A`, the functional calculus `eigenCalculus` agrees with the
continuous functional calculus. -/
theorem eigenCalculus_eq_cfc {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ A) := by cfc_cont_tac) :
    eigenCalculus A (fun μ ↦ (f μ : ℂ)) = cfc f A :=
  (eq_eigenCalculus_of_apply hA hc fun _ _ hx ↦ cfc_apply_of_apply_eq_smul f hx hA hf).symm

end CFC

end ContinuousLinearMap
