/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSum
public import EnhancedAreaLaws.MainResults.EnhancedAreaLaw
public import EnhancedAreaLaws.MainResults.Statements
public import EnhancedAreaLaws.MainResults.TestFunctions

/-!
# From polynomials to all admissible test functions (thesis, Section 4.4)

Let `A l`, `l : ℝ`, be a family of operators whose eigenvalues lie in `[0, 1]`, and write
`tr g(A l)` for the eigenvalue sum `(A l).eigenvalueSum g`. This file contains the abstract
approximation argument of Section 4.4 of the thesis. Suppose that the asymptotic formula
`tr p(A l) = I(p) N(l) + o(N(l))` as `l → ∞` holds for all real polynomials `p` with
`p 0 = p 1 = 0`, where `I` is the functional `EnhancedAreaLaws.asymptoticCoeff`, and that
`tr (s₁ ^ r)(A l) ≤ C_r N(l)` for large `l`, for the powers of the function
`s₁ t = t * (1 - t)` with small exponents `r > 0`. Then the asymptotic formula holds for all test
functions `h` with `h 1 = 0`. If moreover `tr (s₁ ^ r)(A l)` is finite for all `l`, then the
eigenvalue sums of `h` converge for all `l`.

The proof has the following steps.

0. A function which is bounded by a multiple of `s₁ ^ r` on `[0, 1]` has convergent eigenvalue
   sums, and on such functions the eigenvalue sum is linear and monotone. Every test function `h`
   with `h 1 = 0` is bounded by a multiple of `s₁ ^ q` for some `q > 0`.
1. A squeeze principle: the asymptotic formula holds for `h` if `h` can be squeezed between
   functions `u ≤ h ≤ v` for which it holds up to an arbitrarily small error.
2. A continuous function `h` on `[0, 1]` with `|h| ≤ C s₁ ^ q` for some `q > r` can be
   approximated by polynomials `p` with `p 0 = p 1 = 0` in the sense that `|h - p| ≤ η s₁ ^ r`,
   for every `η > 0`. This follows from the Weierstrass approximation theorem, and it implies the
   asymptotic formula for `h`.
3. A function `h` with `|h| ≤ C s₁ ^ q` which is continuous on `[0, 1]` up to finitely many points
   can be squeezed between continuous functions `u ≤ h ≤ v` with the same bound, such that
   `I(v) - I(u)` is arbitrarily small.
4. A complex-valued function is decomposed into its real and its imaginary part.

## Main statements

* `ContinuousLinearMap.eigenvalueSum_fun_add_of_summable`,
  `ContinuousLinearMap.eigenvalueSum_fun_sub_of_summable`,
  `ContinuousLinearMap.eigenvalueSum_const_smul`,
  `ContinuousLinearMap.eigenvalueSum_mono_of_summable`: linearity and monotonicity of the eigenvalue
  sum for functions whose eigenvalue sums converge.
* `ContinuousLinearMap.summable_finrank_eigenspace_smul_of_norm_le_mul`,
  `ContinuousLinearMap.norm_eigenvalueSum_le_of_norm_le_mul`: a function which is dominated at the
  eigenvalues by a function with a finite eigenvalue sum has a convergent eigenvalue sum, with the
  corresponding bound.
* `EnhancedAreaLaws.summable_finrank_eigenspace_smul_of_norm_le_mul_rpow`: the special case of the
  weights `s₁ ^ r` for an operator with eigenvalues in `[0, 1]`.
* `IsCompact.isBigO_principal_of_forall_nhdsWithin`: a bound `‖f‖ ≤ C * ‖g‖` on a compact set
  follows from local bounds.
* `EnhancedAreaLaws.IsTestFunction.exists_norm_le_mul_rpow`: a test function `h` with `h 1 = 0`
  satisfies `‖h t‖ ≤ C * (t * (1 - t)) ^ q` on `[0, 1]` for some `q > 0`.
* `EnhancedAreaLaws.exists_polynomial_abs_sub_le_mul_rpow`: the weighted polynomial approximation
  of Step 2.
* `EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_of_squeeze`: the squeeze principle.
* `EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn`,
  `EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn_diff`,
  `EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_asymptoticCoeff_of_continuousOn_diff`: Steps 2, 3
  and 4 for a fixed exponent `r`.
* `EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_of_polynomial`: the approximation theorem. Its two
  parts are `EnhancedAreaLaws.eigenvalueSummable_of_isTestFunction` (convergence of the eigenvalue
  sums) and `EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_asymptoticCoeff_of_isTestFunction` (the
  asymptotic formula).

## Implementation notes

The hypotheses on the eigenvalue sums of `s₁ ^ r` are only used for one exponent `r`, which
depends on the test function. Steps 2, 3 and 4 are therefore stated for a fixed exponent
`0 < r ≤ 1`, and they hold for operators on real or complex inner product spaces. They only
require the bound `tr (s₁ ^ r)(A l) ≤ C_r N(l)` for large `l`. The finiteness of
`tr (s₁ ^ r)(A l)` for all `l` is only used for the convergence of the eigenvalue sums of `h` for
all `l`.

In Step 2 the function `h` is cut off near the endpoints by a truncation of its values: the
function `h - max (-c) (min h c)` vanishes where `|h| ≤ c`, in particular near the endpoints `0`
and `1`. The asymptotic formula for `h` then follows from the one for the approximating polynomial
by the triangle inequality. The asymptotic formula for `s₁` itself is not needed.

In Step 3 the functions `u` and `v` are `(1 - χ) h - χ C s₁ ^ q` and `(1 - χ) h + χ C s₁ ^ q`,
where `χ t = (1 + n * (∏ a ∈ s, (t - a)) ^ 2)⁻¹` is equal to `1` on the finite set `s` of points
of discontinuity of `h` and tends to `0` elsewhere as `n → ∞`. Then `u` and `v` satisfy the same
bound as `h`, the points of discontinuity need not be separated from the endpoints, and
`I(v) - I(u) → 0` follows from the dominated convergence theorem.
-/

public section

open Set Filter Asymptotics Module End MeasureTheory
open scoped ENNReal Topology Real

/-- If `f =O[𝓝[K] x] g` for every point `x` of a compact set `K`, then `f =O[𝓟 K] g`, that is,
`‖f‖ ≤ C * ‖g‖` on `K` for some constant `C`. -/
theorem IsCompact.isBigO_principal_of_forall_nhdsWithin {α E F : Type*} [TopologicalSpace α]
    [Norm E] [SeminormedAddCommGroup F] {f : α → E} {g : α → F} {K : Set α} (hK : IsCompact K)
    (H : ∀ x ∈ K, f =O[𝓝[K] x] g) : f =O[𝓟 K] g := by
  refine hK.induction_on (p := fun S : Set α ↦ f =O[𝓟 S] g) ?_ ?_ ?_ ?_
  · rw [principal_empty]
    exact isBigO_bot f g
  · exact fun S T hST hT ↦ hT.mono (principal_mono.2 hST)
  · intro S T hS hT
    rw [← sup_principal]
    exact hS.sup hT
  · intro x hx
    obtain ⟨c, hc⟩ := (H x hx).bound
    exact ⟨_, hc, isBigO_principal.2 ⟨c, fun y hy ↦ hy⟩⟩

namespace ContinuousLinearMap

/-! ### Linearity, monotonicity and convergence of eigenvalue sums -/

section EigenvalueSum

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {A : E →L[𝕜] E}

/-- Additivity of the eigenvalue sum for functions whose eigenvalue sums converge. -/
theorem eigenvalueSum_fun_add_of_summable {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] {g₁ g₂ : ℝ → M}
    (h₁ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₁ μ)
    (h₂ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₂ μ) :
    A.eigenvalueSum (fun t ↦ g₁ t + g₂ t) = A.eigenvalueSum g₁ + A.eigenvalueSum g₂ := by
  simp only [eigenvalueSum, nsmul_add]
  exact h₁.tsum_add h₂

/-- The eigenvalue sum of a difference of functions whose eigenvalue sums converge. -/
theorem eigenvalueSum_fun_sub_of_summable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [T2Space M] {g₁ g₂ : ℝ → M}
    (h₁ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₁ μ)
    (h₂ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₂ μ) :
    A.eigenvalueSum (fun t ↦ g₁ t - g₂ t) = A.eigenvalueSum g₁ - A.eigenvalueSum g₂ := by
  simp only [eigenvalueSum, nsmul_sub]
  exact h₁.tsum_sub h₂

/-- The eigenvalue sum commutes with the multiplication by a scalar. -/
theorem eigenvalueSum_const_smul {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [T2Space M] [ContinuousConstSMul R M] (A : E →L[𝕜] E) (c : R)
    (g : ℝ → M) : A.eigenvalueSum (fun t ↦ c • g t) = c • A.eigenvalueSum g := by
  simp only [eigenvalueSum, ← tsum_const_smul'']
  exact tsum_congr fun μ ↦ smul_comm _ _ _

/-- Monotonicity of the eigenvalue sum for real-valued functions whose eigenvalue sums converge:
only the values of the functions at the eigenvalues of `A` matter. -/
theorem eigenvalueSum_mono_of_summable {g₁ g₂ : ℝ → ℝ}
    (h₁ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₁ μ)
    (h₂ : Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g₂ μ)
    (H : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → g₁ μ ≤ g₂ μ) :
    A.eigenvalueSum g₁ ≤ A.eigenvalueSum g₂ := by
  refine Summable.tsum_le_tsum (fun μ ↦ ?_) h₁ h₂
  by_cases hμ : HasEigenvalue (A : End 𝕜 E) (μ : 𝕜)
  · exact nsmul_le_nsmul_right (H μ hμ) _
  · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]

variable {F : Type*} [NormedAddCommGroup F]

/-- If the `ℝ≥0∞`-valued eigenvalue sum of `‖g ·‖ₑ` is finite, then the eigenvalue sum of `g`
converges. -/
theorem summable_finrank_eigenspace_smul_of_eigenvalueSum_eNorm_ne_top [CompleteSpace F]
    {g : ℝ → F} (hg : A.eigenvalueSum (fun t ↦ ‖g t‖ₑ) ≠ ∞) :
    Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ := by
  refine Summable.of_norm_bounded (ENNReal.summable_toReal hg) fun μ ↦ ?_
  rw [ENNReal.toReal_nsmul, toReal_eNorm, nsmul_eq_mul]
  exact norm_nsmul_le

/-- The triangle inequality for eigenvalue sums. -/
theorem eNorm_eigenvalueSum_le (A : E →L[𝕜] E) (g : ℝ → F) :
    ‖A.eigenvalueSum g‖ₑ ≤ A.eigenvalueSum (fun t ↦ ‖g t‖ₑ) := by
  refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun μ ↦ ?_
  change ‖finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ‖ₑ ≤
    finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • ‖g μ‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal norm_nsmul_le

/-- If `‖g‖ ≤ C * w` at the eigenvalues of `A`, where `w` is non-negative there, then the
eigenvalue sum of `‖g ·‖ₑ` is at most `C` times the eigenvalue sum of `w`. -/
theorem eigenvalueSum_eNorm_le_of_norm_le_mul {g : ℝ → F} {w : ℝ → ℝ} {C : ℝ}
    (hw : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ w μ)
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖g μ‖ ≤ C * w μ) :
    A.eigenvalueSum (fun t ↦ ‖g t‖ₑ) ≤
      ENNReal.ofReal C * A.eigenvalueSum (fun t ↦ ENNReal.ofReal (w t)) := by
  rw [← eigenvalueSum_const_mul]
  refine eigenvalueSum_mono fun μ hμ ↦ ?_
  rw [← ENNReal.ofReal_mul' (hw μ hμ), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hg μ hμ)

/-- If `‖g‖ ≤ C * w` at the eigenvalues of `A`, where `w` is non-negative there and the eigenvalue
sum of `w` is finite, then the eigenvalue sum of `g` converges. -/
theorem summable_finrank_eigenspace_smul_of_norm_le_mul [CompleteSpace F] {g : ℝ → F}
    {w : ℝ → ℝ} {C : ℝ} (hfin : A.eigenvalueSum (fun t ↦ ENNReal.ofReal (w t)) ≠ ∞)
    (hw : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ w μ)
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖g μ‖ ≤ C * w μ) :
    Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ :=
  summable_finrank_eigenspace_smul_of_eigenvalueSum_eNorm_ne_top
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      (eigenvalueSum_eNorm_le_of_norm_le_mul hw hg))

/-- If `‖g‖ ≤ C * w` at the eigenvalues of `A`, where `w` is non-negative there and the eigenvalue
sum of `w` is at most `b`, then the eigenvalue sum of `g` is bounded by `C * b`. -/
theorem norm_eigenvalueSum_le_of_norm_le_mul {g : ℝ → F} {w : ℝ → ℝ} {C b : ℝ} (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hw : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → 0 ≤ w μ)
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → ‖g μ‖ ≤ C * w μ)
    (hS : A.eigenvalueSum (fun t ↦ ENNReal.ofReal (w t)) ≤ ENNReal.ofReal b) :
    ‖A.eigenvalueSum g‖ ≤ C * b := by
  have h1 : ENNReal.ofReal ‖A.eigenvalueSum g‖ ≤ ENNReal.ofReal (C * b) := by
    rw [ofReal_norm, ENNReal.ofReal_mul hC]
    exact ((eNorm_eigenvalueSum_le A g).trans (eigenvalueSum_eNorm_le_of_norm_le_mul hw hg)).trans
      (mul_le_mul_right hS _)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hb)).1 h1

end EigenvalueSum

end ContinuousLinearMap

namespace EnhancedAreaLaws

/-! ### The weight function `t * (1 - t)` -/

section Weight

private theorem mul_one_sub_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ t * (1 - t) :=
  mul_nonneg ht.1 (sub_nonneg.mpr ht.2)

private theorem mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * (1 - t) ≤ 1 := by
  nlinarith [ht.1, ht.2]

/-- On `[0, 1]`, the powers `(t * (1 - t)) ^ q` are decreasing in the exponent `q ≥ 0`. -/
private theorem mul_one_sub_rpow_le_of_le {t r q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (hrq : r ≤ q) : (t * (1 - t)) ^ q ≤ (t * (1 - t)) ^ r :=
  Real.rpow_le_rpow_of_exponent_ge' (mul_one_sub_nonneg ht) (mul_one_sub_le_one ht) hr hrq

private theorem mul_one_sub_rpow_div_le {t q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hq : 0 < q) :
    (t * (1 - t)) ^ q / (t * (1 - t)) ≤ t ^ (q - 1) + (1 - t) ^ (q - 1) := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hnn : 0 ≤ t ^ (q - 1) + (1 - t) ^ (q - 1) :=
    add_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg h1 _)
  rcases ht.1.eq_or_lt with h0 | h0
  · have h2 : t * (1 - t) = 0 := by rw [← h0, zero_mul]
    rwa [h2, div_zero]
  rcases h1.eq_or_lt with h1' | h1'
  · have h2 : t * (1 - t) = 0 := by rw [← h1', mul_zero]
    rwa [h2, div_zero]
  rw [Real.mul_rpow h0.le h1, Real.rpow_sub_one h0.ne', Real.rpow_sub_one h1'.ne']
  have ha : t ^ q ≤ 1 := Real.rpow_le_one h0.le ht.2 hq.le
  have hb : (1 - t) ^ q ≤ 1 := Real.rpow_le_one h1 (by linarith) hq.le
  have ha0 : 0 ≤ t ^ q := Real.rpow_nonneg h0.le _
  have hb0 : 0 ≤ (1 - t) ^ q := Real.rpow_nonneg h1 _
  rw [div_add_div _ _ h0.ne' h1'.ne']
  gcongr
  nlinarith [mul_nonneg (mul_nonneg ha0 h1) (sub_nonneg.mpr hb),
    mul_nonneg (mul_nonneg hb0 h0.le) (sub_nonneg.mpr ha)]

private theorem intervalIntegrable_rpow_sub_one_add {q : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1) + (1 - t) ^ (q - 1)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := (h1.comp_sub_left 1 (by simp)).symm
  simp only [sub_zero, sub_self] at h2
  exact h1.add h2

private theorem continuous_mul_one_sub_rpow {q : ℝ} (hq : 0 ≤ q) :
    Continuous fun t : ℝ ↦ (t * (1 - t)) ^ q :=
  Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hq

/-- The constant in a bound `|g t| ≤ C * (t * (1 - t)) ^ q` on `[0, 1]` is non-negative. -/
private theorem nonneg_of_forall_abs_le_mul_rpow {g : ℝ → ℝ} {C q : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C * (t * (1 - t)) ^ q) : 0 ≤ C := by
  have h2 : 0 < ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  exact nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hC (1 / 2) ⟨by norm_num, by norm_num⟩)) h2

/-- A function with a bound `|g t| ≤ C * (t * (1 - t)) ^ q` on `[0, 1]` vanishes at `1`. -/
private theorem eq_zero_of_forall_abs_le_mul_rpow {g : ℝ → ℝ} {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C * (t * (1 - t)) ^ q) : g 1 = 0 := by
  have h1 := hC 1 (right_mem_Icc.2 zero_le_one)
  rw [sub_self, mul_zero, Real.zero_rpow hq.ne', mul_zero] at h1
  exact abs_nonpos_iff.1 h1

/-- A function which is continuous on `[0, 1]` up to finitely many points is almost everywhere
strongly measurable on `(0, 1]`. -/
private theorem aestronglyMeasurable_of_continuousOn_diff {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : ContinuousOn g (Icc 0 1 \ s)) :
    AEStronglyMeasurable g (volume.restrict (Ioc 0 1)) := by
  have h1 := hg.aestronglyMeasurable (μ := volume) (measurableSet_Icc.diff s.measurableSet)
  rw [Measure.restrict_congr_set (sdiff_null_ae_eq_self (s.measure_zero volume))] at h1
  exact h1.mono_set Ioc_subset_Icc_self

/-- If `g` is continuous on `[0, 1]` up to finitely many points and bounded by a multiple of a
positive power of `t * (1 - t)`, then `g t / (t * (1 - t))` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_div_mul_one_sub {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : ContinuousOn g (Icc 0 1 \ s)) {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C * (t * (1 - t)) ^ q) :
    IntervalIntegrable (fun t ↦ g t / (t * (1 - t))) volume 0 1 := by
  have hC0 : 0 ≤ C := nonneg_of_forall_abs_le_mul_rpow hC
  refine ((intervalIntegrable_rpow_sub_one_add hq).const_mul C).mono_fun' ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact ((aestronglyMeasurable_of_continuousOn_diff hg).aemeasurable.div
      (by fun_prop)).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    change ‖g t / (t * (1 - t))‖ ≤ C * (t ^ (q - 1) + (1 - t) ^ (q - 1))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_one_sub_nonneg ht')]
    calc |g t| / (t * (1 - t)) ≤ C * (t * (1 - t)) ^ q / (t * (1 - t)) :=
          div_le_div_of_nonneg_right (hC t ht') (mul_one_sub_nonneg ht')
      _ = C * ((t * (1 - t)) ^ q / (t * (1 - t))) := mul_div_assoc _ _ _
      _ ≤ C * (t ^ (q - 1) + (1 - t) ^ (q - 1)) :=
          mul_le_mul_of_nonneg_left (mul_one_sub_rpow_div_le ht' hq) hC0

/-- The function `(t * (1 - t)) ^ q / (t * (1 - t))` is integrable on `[0, 1]` for `q > 0`. -/
theorem intervalIntegrable_mul_one_sub_rpow_div {q : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ ↦ (t * (1 - t)) ^ q / (t * (1 - t))) volume 0 1 := by
  refine intervalIntegrable_div_mul_one_sub (s := ∅) (C := 1)
    (continuous_mul_one_sub_rpow hq.le).continuousOn hq fun t ht ↦ ?_
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (mul_one_sub_nonneg ht) _)]

end Weight

/-! ### The asymptotic coefficient of real-valued functions -/

section AsymptoticCoeff

/-- The asymptotic coefficient of a real-valued function which vanishes at `1`. -/
theorem re_asymptoticCoeff_ofReal {g : ℝ → ℝ} (hg : g 1 = 0) :
    (asymptoticCoeff fun t ↦ ((g t : ℝ) : ℂ)).re =
      (π ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, g t / (t * (1 - t)) := by
  have h : ∀ t : ℝ, ((g t : ℂ) - t * ((g 1 : ℝ) : ℂ)) / ((t : ℂ) * (1 - t)) =
      ((g t / (t * (1 - t)) : ℝ) : ℂ) := fun t ↦ by
    rw [hg]
    push_cast
    ring
  rw [asymptoticCoeff]
  simp only [h]
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private theorem abs_integral_div_sub_integral_div_le {g₁ g₂ e : ℝ → ℝ}
    (h₁ : IntervalIntegrable (fun t ↦ g₁ t / (t * (1 - t))) volume 0 1)
    (h₂ : IntervalIntegrable (fun t ↦ g₂ t / (t * (1 - t))) volume 0 1)
    (he : IntervalIntegrable (fun t ↦ e t / (t * (1 - t))) volume 0 1)
    (H : ∀ t ∈ Icc (0 : ℝ) 1, |g₁ t - g₂ t| ≤ e t) :
    |(∫ t in (0 : ℝ)..1, g₁ t / (t * (1 - t))) - ∫ t in (0 : ℝ)..1, g₂ t / (t * (1 - t))| ≤
      ∫ t in (0 : ℝ)..1, e t / (t * (1 - t)) := by
  rw [← intervalIntegral.integral_sub h₁ h₂, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ ?_) he
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_one_sub_nonneg ht')]
  exact div_le_div_of_nonneg_right (H t ht') (mul_one_sub_nonneg ht')

/-- If `|g₁ - g₂| ≤ e` on `[0, 1]`, then the asymptotic coefficients of `g₁` and `g₂` differ at
most by `π⁻²` times the integral of `e t / (t * (1 - t))`. -/
theorem abs_re_asymptoticCoeff_sub_le {g₁ g₂ e : ℝ → ℝ} (hg₁ : g₁ 1 = 0) (hg₂ : g₂ 1 = 0)
    (h₁ : IntervalIntegrable (fun t ↦ g₁ t / (t * (1 - t))) volume 0 1)
    (h₂ : IntervalIntegrable (fun t ↦ g₂ t / (t * (1 - t))) volume 0 1)
    (he : IntervalIntegrable (fun t ↦ e t / (t * (1 - t))) volume 0 1)
    (H : ∀ t ∈ Icc (0 : ℝ) 1, |g₁ t - g₂ t| ≤ e t) :
    |(asymptoticCoeff fun t ↦ ((g₁ t : ℝ) : ℂ)).re -
      (asymptoticCoeff fun t ↦ ((g₂ t : ℝ) : ℂ)).re| ≤
      (π ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, e t / (t * (1 - t)) := by
  rw [re_asymptoticCoeff_ofReal hg₁, re_asymptoticCoeff_ofReal hg₂, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg π))]
  exact mul_le_mul_of_nonneg_left (abs_integral_div_sub_integral_div_le h₁ h₂ he H)
    (inv_nonneg.2 (sq_nonneg π))

end AsymptoticCoeff

/-! ### Test functions -/

section TestFunction

/-- A test function which vanishes at `1` is bounded by a multiple of a positive power of
`t * (1 - t)` on `[0, 1]`. -/
theorem IsTestFunction.exists_norm_le_mul_rpow {h : ℝ → ℂ} (hh : IsTestFunction h)
    (h1 : h 1 = 0) :
    ∃ C q : ℝ, 0 < q ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ C * (t * (1 - t)) ^ q := by
  obtain ⟨q₀, hq₀, hO₀⟩ := hh.isBigO_zero
  obtain ⟨q₁, hq₁, hO₁⟩ := hh.isBigO_one
  simp only [h1, sub_zero] at hO₁
  have hq : 0 < min q₀ q₁ := lt_min hq₀ hq₁
  have key : h =O[𝓟 (Icc (0 : ℝ) 1)] fun t ↦ (t * (1 - t)) ^ min q₀ q₁ := by
    refine isCompact_Icc.isBigO_principal_of_forall_nhdsWithin fun x hx ↦ ?_
    rcases hx.1.eq_or_lt with rfl | hx0
    · -- the left endpoint, where `h` is Hölder continuous
      have e1 : 𝓝[Icc (0 : ℝ) 1] 0 ≤ pure 0 ⊔ 𝓝[>] 0 := by
        rw [← nhdsWithin_insert, insert_Ioi]
        exact nhdsWithin_mono _ Icc_subset_Ici_self
      refine IsBigO.mono (IsBigO.sup (isBigO_pure.2 fun _ ↦ hh.map_zero) ?_) e1
      refine hO₀.trans (IsBigO.of_bound (2 ^ min q₀ q₁) ?_)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      have ht0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), ← Real.mul_rpow zero_le_two ht0]
      calc t ^ q₀ ≤ t ^ min q₀ q₁ :=
            Real.rpow_le_rpow_of_exponent_ge ht.1 (by linarith [ht.2]) (min_le_left _ _)
        _ ≤ (2 * (t * (1 - t))) ^ min q₀ q₁ :=
            Real.rpow_le_rpow ht.1.le (by nlinarith [ht.1, ht.2]) hq.le
    rcases hx.2.eq_or_lt with rfl | hx1
    · -- the right endpoint, where `h` is Hölder continuous
      have e1 : 𝓝[Icc (0 : ℝ) 1] 1 ≤ pure 1 ⊔ 𝓝[<] 1 := by
        rw [← nhdsWithin_insert, insert_Iio]
        exact nhdsWithin_mono _ Icc_subset_Iic_self
      refine IsBigO.mono (IsBigO.sup (isBigO_pure.2 fun _ ↦ h1) ?_) e1
      refine hO₁.trans (IsBigO.of_bound (2 ^ min q₀ q₁) ?_)
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have ht0 : 0 ≤ t * (1 - t) := mul_nonneg (by linarith [ht.1]) ht1.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht1.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), ← Real.mul_rpow zero_le_two ht0]
      calc (1 - t) ^ q₁ ≤ (1 - t) ^ min q₀ q₁ :=
            Real.rpow_le_rpow_of_exponent_ge ht1 (by linarith [ht.1]) (min_le_right _ _)
        _ ≤ (2 * (t * (1 - t))) ^ min q₀ q₁ :=
            Real.rpow_le_rpow ht1.le (by nlinarith [ht.1, ht.2]) hq.le
    · -- interior points, where `h` is bounded and the weight is bounded from below
      obtain ⟨cl, hl⟩ := hh.exists_tendsto_left x ⟨hx0, hx.2⟩
      obtain ⟨cr, hr⟩ := hh.exists_tendsto_right x ⟨hx.1, hx1⟩
      have h2 : h =O[𝓝 x] fun _ ↦ (1 : ℝ) := by
        rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
        exact ((hl.isBigO_one ℝ).sup (hr.isBigO_one ℝ)).sup
          (isBigO_pure.2 fun h0 ↦ absurd h0 one_ne_zero)
      have hx' : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
      have hw : 0 < (x * (1 - x)) ^ min q₀ q₁ := Real.rpow_pos_of_pos hx' _
      have hc : ContinuousAt (fun t : ℝ ↦ (t * (1 - t)) ^ min q₀ q₁) x :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl hx'.ne')
      have hw' : (x * (1 - x)) ^ min q₀ q₁ / 2 < ‖(x * (1 - x)) ^ min q₀ q₁‖ := by
        rw [Real.norm_of_nonneg hw.le]
        exact half_lt_self hw
      have h3 : (fun _ ↦ (1 : ℝ)) =O[𝓝 x] fun t : ℝ ↦ (t * (1 - t)) ^ min q₀ q₁ :=
        (isBigO_const_left_iff_pos_le_norm one_ne_zero).2
          ⟨_, half_pos hw, (hc.norm.eventually (lt_mem_nhds hw')).mono fun t ht ↦ ht.le⟩
      exact (h2.trans h3).mono nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := isBigO_principal.1 key
  refine ⟨C, min q₀ q₁, hq, fun t ht ↦ ?_⟩
  have h2 := hC t ht
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (mul_one_sub_nonneg ht) _)] at h2

end TestFunction

/-! ### Weighted polynomial approximation -/

section Polynomial

/-- A continuous function on `[0, 1]` which is bounded by a multiple of `(t * (1 - t)) ^ q` can be
approximated by polynomials vanishing at `0` and `1`, uniformly with respect to the weight
`(t * (1 - t)) ^ r`, if `0 < r < q` and `r ≤ 1`. -/
theorem exists_polynomial_abs_sub_le_mul_rpow {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1))
    {C r q : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrq : r < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) {η : ℝ} (hη : 0 < η) :
    ∃ p : Polynomial ℝ, p.eval 0 = 0 ∧ p.eval 1 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |h t - p.eval t| ≤ η * (t * (1 - t)) ^ r := by
  have hq : 0 < q := hr.trans hrq
  have hC0 : 0 ≤ C := nonneg_of_forall_abs_le_mul_rpow hC
  -- the threshold `ε`
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ C * ε ^ (q - r) ≤ η / 2 := by
    have ht : Tendsto (fun x : ℝ ↦ C * x ^ (q - r)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const (sub_pos.2 hrq).le).tendsto 0).const_mul C
      rw [Real.zero_rpow (sub_pos.2 hrq).ne', mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε1, hε2⟩ :=
      ((ht.eventually (gt_mem_nhds (half_pos hη))).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε2, hε1.le⟩
  have hc0 : 0 ≤ C * ε ^ q := mul_nonneg hC0 (Real.rpow_nonneg hε.le _)
  -- the truncation `g` of `h` vanishes where `t * (1 - t) ≤ ε`, and `|h - g| ≤ C * ε ^ q`
  set g : ℝ → ℝ := fun t ↦ h t - max (-(C * ε ^ q)) (min (h t) (C * ε ^ q)) with hg_def
  have hg0 : ∀ t ∈ Icc (0 : ℝ) 1, t * (1 - t) ≤ ε → g t = 0 := by
    intro t ht hte
    have h1 : |h t| ≤ C * ε ^ q :=
      (hC t ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_one_sub_nonneg ht) hte hq.le) hC0)
    have h2 := abs_le.1 h1
    simp only [hg_def]
    rw [min_eq_left h2.2, max_eq_right h2.1, sub_self]
  have hhg : ∀ t ∈ Icc (0 : ℝ) 1, |h t - g t| ≤ η / 2 * (t * (1 - t)) ^ r := by
    intro t ht
    have hs0 := mul_one_sub_nonneg ht
    rcases le_or_gt (t * (1 - t)) ε with hte | hte
    · rw [hg0 t ht hte, sub_zero]
      calc |h t| ≤ C * (t * (1 - t)) ^ q := hC t ht
        _ = C * ((t * (1 - t)) ^ (q - r) * (t * (1 - t)) ^ r) := by
          rw [← Real.rpow_add' hs0 (by simpa using hq.ne'), sub_add_cancel]
        _ ≤ C * (ε ^ (q - r) * (t * (1 - t)) ^ r) := by gcongr
        _ = C * ε ^ (q - r) * (t * (1 - t)) ^ r := (mul_assoc _ _ _).symm
        _ ≤ η / 2 * (t * (1 - t)) ^ r := by gcongr
    · have h1 : h t - g t = max (-(C * ε ^ q)) (min (h t) (C * ε ^ q)) := by simp [hg_def]
      rw [h1]
      calc |max (-(C * ε ^ q)) (min (h t) (C * ε ^ q))| ≤ C * ε ^ q :=
            abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
        _ = C * ε ^ (q - r) * ε ^ r := by
          rw [mul_assoc, ← Real.rpow_add hε, sub_add_cancel]
        _ ≤ η / 2 * (t * (1 - t)) ^ r := by gcongr
  -- the quotient `k` of `g` by `t * (1 - t)` is continuous on `[0, 1]`
  set k : ℝ → ℝ := fun t ↦ g t / max (t * (1 - t)) ε with hk_def
  have hgc : ContinuousOn g (Icc 0 1) :=
    Continuous.comp_continuousOn
      (g := fun x : ℝ ↦ x - max (-(C * ε ^ q)) (min x (C * ε ^ q))) (by fun_prop) hc
  have hkc : ContinuousOn k (Icc 0 1) :=
    hgc.div (by fun_prop) fun t _ ↦ (lt_max_of_lt_right hε).ne'
  have hgk : ∀ t ∈ Icc (0 : ℝ) 1, g t = t * (1 - t) * k t := by
    intro t ht
    rcases le_or_gt (t * (1 - t)) ε with hte | hte
    · simp [hk_def, hg0 t ht hte]
    · simp only [hk_def]
      rw [max_eq_left hte.le, mul_div_cancel₀ _ (hε.trans hte).ne']
  -- the Weierstrass approximation theorem for `k`
  obtain ⟨ζ, hζ⟩ := exists_polynomial_near_of_continuousOn 0 1 k hkc (η / 2) (half_pos hη)
  refine ⟨Polynomial.X * (1 - Polynomial.X) * ζ, by simp, by simp, fun t ht ↦ ?_⟩
  have hs0 := mul_one_sub_nonneg ht
  have e1 : |g t - (Polynomial.X * (1 - Polynomial.X) * ζ).eval t| ≤
      η / 2 * (t * (1 - t)) ^ r := by
    have h1 : g t - (Polynomial.X * (1 - Polynomial.X) * ζ).eval t =
        t * (1 - t) * (k t - ζ.eval t) := by
      rw [hgk t ht, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
      ring
    have h2 : |k t - ζ.eval t| ≤ η / 2 := by
      rw [abs_sub_comm]
      exact (hζ t ht).le
    have h3 : t * (1 - t) ≤ (t * (1 - t)) ^ r :=
      Real.self_le_rpow_of_le_one hs0 (mul_one_sub_le_one ht) hr1
    rw [h1, abs_mul, abs_of_nonneg hs0, mul_comm]
    gcongr
  calc |h t - (Polynomial.X * (1 - Polynomial.X) * ζ).eval t|
      = |(h t - g t) + (g t - (Polynomial.X * (1 - Polynomial.X) * ζ).eval t)| := by ring_nf
    _ ≤ |h t - g t| + |g t - (Polynomial.X * (1 - Polynomial.X) * ζ).eval t| := abs_add_le _ _
    _ ≤ η / 2 * (t * (1 - t)) ^ r + η / 2 * (t * (1 - t)) ^ r := add_le_add (hhg t ht) e1
    _ = η * (t * (1 - t)) ^ r := by ring

end Polynomial

/-! ### Piecewise continuous functions -/

section Piecewise

/-- The product of a bounded function which is continuous on `S` up to finitely many points and a
continuous function which vanishes at these points is continuous on `S`. -/
theorem continuousOn_mul_of_continuousOn_diff {S : Set ℝ} {s : Finset ℝ} {h χ : ℝ → ℝ}
    (hh : ContinuousOn h (S \ s)) {M : ℝ} (hM : ∀ t ∈ S, |h t| ≤ M) (hχ : Continuous χ)
    (hs : ∀ t ∈ s, χ t = 0) : ContinuousOn (fun t ↦ χ t * h t) S := by
  intro t ht
  by_cases hts : t ∈ s
  · have h0 : χ t * h t = 0 := by rw [hs t hts, zero_mul]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun x ↦ |χ x| * M) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)
    · have h1 : Tendsto (fun x ↦ |χ x| * M) (𝓝 t) (𝓝 (|χ t| * M)) :=
        (hχ.abs.mul continuous_const).tendsto t
      rw [hs t hts, abs_zero, zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  · have h1 : S \ (s : Set ℝ) ∈ 𝓝[S] t := by
      rw [sdiff_eq]
      exact inter_mem_nhdsWithin S (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hts)
    exact hχ.continuousWithinAt.mul ((hh t ⟨ht, hts⟩).mono_of_mem_nhdsWithin h1)

end Piecewise

/-! ### Asymptotics of eigenvalue sums -/

section Asymptotics

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If the eigenvalues of `A` lie in `[0, 1]` and the eigenvalue sum of `(t * (1 - t)) ^ r` is
finite, then the eigenvalue sum of every function `g` with `‖g t‖ ≤ C * (t * (1 - t)) ^ q` on
`[0, 1]` for some `q ≥ r` converges. -/
theorem summable_finrank_eigenspace_smul_of_norm_le_mul_rpow {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {A : E →L[𝕜] E}
    (hA : ∀ μ : ℝ, HasEigenvalue (A : End 𝕜 E) (μ : 𝕜) → μ ∈ Icc (0 : ℝ) 1) {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q)
    (hfin : A.eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≠ ∞) {g : ℝ → F} {C : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ C * (t * (1 - t)) ^ q) :
    Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A : End 𝕜 E) (μ : 𝕜)) • g μ := by
  refine ContinuousLinearMap.summable_finrank_eigenspace_smul_of_norm_le_mul (C := |C|) hfin
    (fun μ hμ ↦ Real.rpow_nonneg (mul_one_sub_nonneg (hA μ hμ)) _) fun μ hμ ↦ ?_
  have hμ' := hA μ hμ
  calc ‖g μ‖ ≤ C * (μ * (1 - μ)) ^ q := hg μ hμ'
    _ ≤ |C| * (μ * (1 - μ)) ^ q :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (mul_one_sub_nonneg hμ') _)
    _ ≤ |C| * (μ * (1 - μ)) ^ r :=
      mul_le_mul_of_nonneg_left (mul_one_sub_rpow_le_of_le hμ' hr hrq) (abs_nonneg C)

/-- **Squeeze principle** for the asymptotics of eigenvalue sums. If for every `ε > 0` there are
functions `u` and `v` such that eventually `u ≤ h ≤ v` at the eigenvalues of `A l`,
`(c - ε) * N l ≤ (A l).eigenvalueSum u` and `(A l).eigenvalueSum v ≤ (c + ε) * N l`, where the
eigenvalue sums of `u`, `h` and `v` converge, then `(A l).eigenvalueSum h = c * N l + o(N l)`. -/
theorem isLittleO_eigenvalueSum_sub_of_squeeze {ι : Type*} {𝓕 : Filter ι} {A : ι → E →L[𝕜] E}
    {N : ι → ℝ} (hN : ∀ᶠ l in 𝓕, 0 ≤ N l) {h : ℝ → ℝ} {c : ℝ}
    (hh : ∀ᶠ l in 𝓕,
      Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A l : End 𝕜 E) (μ : 𝕜)) • h μ)
    (H : ∀ ε > 0, ∃ u v : ℝ → ℝ,
      (∀ᶠ l in 𝓕,
        Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A l : End 𝕜 E) (μ : 𝕜)) • u μ) ∧
      (∀ᶠ l in 𝓕,
        Summable fun μ : ℝ ↦ finrank 𝕜 (eigenspace (A l : End 𝕜 E) (μ : 𝕜)) • v μ) ∧
      (∀ᶠ l in 𝓕, ∀ μ : ℝ, HasEigenvalue (A l : End 𝕜 E) (μ : 𝕜) → u μ ≤ h μ ∧ h μ ≤ v μ) ∧
      (∀ᶠ l in 𝓕, (c - ε) * N l ≤ (A l).eigenvalueSum u) ∧
      ∀ᶠ l in 𝓕, (A l).eigenvalueSum v ≤ (c + ε) * N l) :
    (fun l ↦ (A l).eigenvalueSum h - c * N l) =o[𝓕] N := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨u, v, hu, hv, huv, hlow, hup⟩ := H ε hε
  filter_upwards [hN, hh, hu, hv, huv, hlow, hup] with l hl0 hlh hlu hlv hluv hl1 hl2
  have h1 := ContinuousLinearMap.eigenvalueSum_mono_of_summable hlu hlh fun μ hμ ↦ (hluv μ hμ).1
  have h2 := ContinuousLinearMap.eigenvalueSum_mono_of_summable hlh hlv fun μ hμ ↦ (hluv μ hμ).2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0, abs_le]
  constructor <;> linarith

/-!
In the remainder of this section we fix an exponent `0 < r ≤ 1` and a family of operators `A l`
with eigenvalues in `[0, 1]` such that the eigenvalue sums of `(t * (1 - t)) ^ r` are bounded by a
multiple of `N l` as `l → ∞`, and such that the asymptotic formula holds for all polynomials which
vanish at `0` and `1`.
-/

variable {A : ℝ → E →L[𝕜] E} {N : ℝ → ℝ} {r : ℝ}
  (hA : ∀ (l μ : ℝ), HasEigenvalue (A l : End 𝕜 E) (μ : 𝕜) → μ ∈ Icc (0 : ℝ) 1)
  (hN : ∀ᶠ l in atTop, 0 < N l) (hr : 0 < r) (hr1 : r ≤ 1)
  (hbound : ∃ C : ℝ, ∀ᶠ l in atTop,
    (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≤ ENNReal.ofReal (C * N l))
  (hpoly : ∀ p : Polynomial ℝ, p.eval 0 = 0 → p.eval 1 = 0 →
    (fun l ↦ (A l).eigenvalueSum (fun t ↦ p.eval t) -
      (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * N l) =o[atTop] N)

include hA hN hr hr1 hbound hpoly

/-- The asymptotic formula for the eigenvalue sums of polynomials extends to real-valued functions
which are continuous on `[0, 1]` and bounded by a multiple of `(t * (1 - t)) ^ q` for some
`q > r`. -/
theorem isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1)) {C q : ℝ} (hrq : r < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    (fun l ↦ (A l).eigenvalueSum h - (asymptoticCoeff fun t ↦ ((h t : ℝ) : ℂ)).re * N l)
      =o[atTop] N := by
  have hq : 0 < q := hr.trans hrq
  have hC0 : 0 ≤ C := nonneg_of_forall_abs_le_mul_rpow hC
  have hcs : ContinuousOn h (Icc 0 1 \ ((∅ : Finset ℝ) : Set ℝ)) := by simpa using hc
  have hw0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t * (1 - t)) ^ r := fun t ht ↦
    Real.rpow_nonneg (mul_one_sub_nonneg ht) _
  -- the bound `K * N l` for the eigenvalue sums of the weight `(t * (1 - t)) ^ r`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l in atTop,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≤
        ENNReal.ofReal (K * N l) := by
    obtain ⟨K, hK⟩ := hbound
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    filter_upwards [hK, hN] with l hl hl0
    exact hl.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0.le))
  -- the asymptotic coefficient `b` of the weight
  have hbi := intervalIntegrable_mul_one_sub_rpow_div hr
  have hb0 : 0 ≤ ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ r / (t * (1 - t)) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      div_nonneg (hw0 t ht) (mul_one_sub_nonneg ht)
  set b : ℝ := (π ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ r / (t * (1 - t)) with hb_def
  have hb0' : 0 ≤ b := mul_nonneg (inv_nonneg.2 (sq_nonneg π)) hb0
  rw [isLittleO_iff]
  intro c hc0
  -- a polynomial `p` with `|h - p| ≤ η * (t * (1 - t)) ^ r`, where `η * (K + b) ≤ c / 2`
  have hden : 0 < 2 * (K + b + 1) := by positivity
  set η : ℝ := c / (2 * (K + b + 1)) with hη_def
  have hη : 0 < η := div_pos hc0 hden
  have hηc : η * (K + b) ≤ c / 2 := by
    rw [hη_def, div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
    nlinarith
  obtain ⟨p, hp0, hp1, hp⟩ := exists_polynomial_abs_sub_le_mul_rpow hc hr hr1 hrq hC hη
  have hpC : ∀ t ∈ Icc (0 : ℝ) 1, |p.eval t| ≤ (C + η) * (t * (1 - t)) ^ r := by
    intro t ht
    have h1 : |p.eval t| - |h t| ≤ |h t - p.eval t| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have h2 : |h t| ≤ C * (t * (1 - t)) ^ r :=
      (hC t ht).trans (mul_le_mul_of_nonneg_left (mul_one_sub_rpow_le_of_le ht hr.le hrq.le) hC0)
    have h3 := hp t ht
    rw [add_mul]
    linarith
  -- the asymptotic coefficients of `h` and `p` differ at most by `η * b`
  have hJ : |(asymptoticCoeff fun t ↦ ((h t : ℝ) : ℂ)).re -
      (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re| ≤ η * b := by
    have h1 := abs_re_asymptoticCoeff_sub_le (e := fun t ↦ η * (t * (1 - t)) ^ r)
      (eq_zero_of_forall_abs_le_mul_rpow hq hC) hp1
      (intervalIntegrable_div_mul_one_sub hcs hq hC)
      (intervalIntegrable_div_mul_one_sub (s := ∅) p.continuousOn hr hpC)
      (by simpa only [mul_div_assoc] using hbi.const_mul η) hp
    simp only [mul_div_assoc, intervalIntegral.integral_const_mul] at h1
    rw [hb_def, mul_left_comm]
    exact h1
  have hpl := isLittleO_iff.1 (hpoly p hp0 hp1) (half_pos hc0)
  filter_upwards [hpl, hK, hN] with l hl1 hl2 hl3
  -- the eigenvalue sums of `h` and `p` converge and differ at most by `η * K * N l`
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl2
  have hsh := summable_finrank_eigenspace_smul_of_norm_le_mul_rpow (g := h) (hA l) hr.le hrq.le
    hfin hC
  have hsp := summable_finrank_eigenspace_smul_of_norm_le_mul_rpow (g := fun t ↦ p.eval t) (hA l)
    hr.le le_rfl hfin hpC
  have hS : |(A l).eigenvalueSum h - (A l).eigenvalueSum (fun t ↦ p.eval t)| ≤
      η * (K * N l) := by
    rw [← ContinuousLinearMap.eigenvalueSum_fun_sub_of_summable hsh hsp, ← Real.norm_eq_abs]
    exact ContinuousLinearMap.norm_eigenvalueSum_le_of_norm_le_mul hη.le
      (mul_nonneg hK0 hl3.le) (fun μ hμ ↦ hw0 μ (hA l μ hμ)) (fun μ hμ ↦ hp μ (hA l μ hμ)) hl2
  -- the triangle inequality
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl3] at hl1 ⊢
  have h1 := abs_le.1 hJ
  have h2 := mul_le_mul_of_nonneg_right h1.1 hl3.le
  have h3 := mul_le_mul_of_nonneg_right h1.2 hl3.le
  have h4 := mul_le_mul_of_nonneg_right hηc hl3.le
  rw [abs_le] at hS hl1 ⊢
  constructor <;> linarith [hS.1, hS.2, hl1.1, hl1.2]

/-- The asymptotic formula for the eigenvalue sums of polynomials extends to real-valued functions
which are continuous on `[0, 1]` up to finitely many points and bounded by a multiple of
`(t * (1 - t)) ^ q` for some `q > r`. -/
theorem isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn_diff {h : ℝ → ℝ}
    {s : Finset ℝ} (hc : ContinuousOn h (Icc 0 1 \ s)) {C q : ℝ} (hrq : r < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    (fun l ↦ (A l).eigenvalueSum h - (asymptoticCoeff fun t ↦ ((h t : ℝ) : ℂ)).re * N l)
      =o[atTop] N := by
  have hq : 0 < q := hr.trans hrq
  have hC0 : 0 ≤ C := nonneg_of_forall_abs_le_mul_rpow hC
  have hw0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ C * (t * (1 - t)) ^ q := fun t ht ↦
    mul_nonneg hC0 (Real.rpow_nonneg (mul_one_sub_nonneg ht) _)
  have hwc : Continuous fun t : ℝ ↦ C * (t * (1 - t)) ^ q :=
    continuous_const.mul (continuous_mul_one_sub_rpow hq.le)
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C := fun t ht ↦ (hC t ht).trans
    (mul_le_of_le_one_right hC0
      (Real.rpow_le_one (mul_one_sub_nonneg ht) (mul_one_sub_le_one ht) hq.le))
  -- continuous functions `χ n` with values in `[0, 1]` which are equal to `1` on `s` and tend to
  -- `0` pointwise outside of `s`
  have hPc : Continuous fun t : ℝ ↦ ∏ a ∈ s, (t - a) :=
    continuous_finsetProd _ fun a _ ↦ by fun_prop
  set χ : ℕ → ℝ → ℝ := fun n t ↦ (1 + n * (∏ a ∈ s, (t - a)) ^ 2)⁻¹ with hχ_def
  have hχpos : ∀ (n : ℕ) (t : ℝ), 0 < 1 + (n : ℝ) * (∏ a ∈ s, (t - a)) ^ 2 := fun n t ↦ by
    positivity
  have hχc : ∀ n, Continuous (χ n) := fun n ↦
    Continuous.inv₀ (continuous_const.add (continuous_const.mul (hPc.pow 2))) fun t ↦
      (hχpos n t).ne'
  have hχ0 : ∀ n t, 0 ≤ χ n t := fun n t ↦ inv_nonneg.2 (hχpos n t).le
  have hχ1 : ∀ n t, χ n t ≤ 1 := fun n t ↦
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hχs : ∀ n, ∀ t ∈ s, 1 - χ n t = 0 := fun n t ht ↦ by
    simp [hχ_def, Finset.prod_eq_zero ht (sub_self t)]
  have hχlim : ∀ t, t ∉ s → Tendsto (fun n : ℕ ↦ χ n t) atTop (𝓝 0) := by
    intro t ht
    have hP : 0 < (∏ a ∈ s, (t - a)) ^ 2 := by
      have h1 : ∏ a ∈ s, (t - a) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun a ha ↦ sub_ne_zero.2 (by rintro rfl; exact ht ha)
      positivity
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hP))
  -- the functions `g σ n` for `|σ| ≤ 1` are continuous on `[0, 1]` and satisfy the same bound
  -- as `h`, and `g (-1) n ≤ h ≤ g 1 n`
  set g : ℝ → ℕ → ℝ → ℝ := fun σ n t ↦
    (1 - χ n t) * h t + σ * (χ n t * (C * (t * (1 - t)) ^ q)) with hg_def
  have hgc : ∀ σ n, ContinuousOn (g σ n) (Icc 0 1) := fun σ n ↦
    (continuousOn_mul_of_continuousOn_diff hc hM (continuous_const.sub (hχc n)) (hχs n)).add
      (continuous_const.mul ((hχc n).mul hwc)).continuousOn
  have hgC : ∀ σ : ℝ, |σ| ≤ 1 → ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      |g σ n t| ≤ C * (t * (1 - t)) ^ q := by
    intro σ hσ n t ht
    have h1 := abs_le.1 (hC t ht)
    have h2 := abs_le.1 hσ
    have h3 := mul_nonneg (hχ0 n t) (hw0 t ht)
    simp only [hg_def]
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 (hχ1 n t)) (sub_nonneg.2 h1.1),
        mul_nonneg h3 (sub_nonneg.2 h2.1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 (hχ1 n t)) (sub_nonneg.2 h1.2),
        mul_nonneg h3 (sub_nonneg.2 h2.2)]
  have hge : ∀ σ : ℝ, |σ| ≤ 1 → ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      |g σ n t - h t| ≤ 2 * χ n t * (C * (t * (1 - t)) ^ q) := by
    intro σ hσ n t ht
    have h1 := abs_le.1 (hC t ht)
    have h2 := abs_le.1 hσ
    have h3 : g σ n t - h t = χ n t * (σ * (C * (t * (1 - t)) ^ q) - h t) := by
      simp only [hg_def]
      ring
    have h4 : |σ * (C * (t * (1 - t)) ^ q) - h t| ≤ 2 * (C * (t * (1 - t)) ^ q) := by
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (hw0 t ht) (sub_nonneg.2 h2.1)]
      · nlinarith [mul_nonneg (hw0 t ht) (sub_nonneg.2 h2.2)]
    rw [h3, abs_mul, abs_of_nonneg (hχ0 n t)]
    calc χ n t * |σ * (C * (t * (1 - t)) ^ q) - h t|
        ≤ χ n t * (2 * (C * (t * (1 - t)) ^ q)) := mul_le_mul_of_nonneg_left h4 (hχ0 n t)
      _ = 2 * χ n t * (C * (t * (1 - t)) ^ q) := by ring
  -- by dominated convergence, the asymptotic coefficients of `g σ n` converge to the one of `h`
  have hδ : Tendsto (fun n : ℕ ↦ (π ^ 2)⁻¹ *
      ∫ t in (0 : ℝ)..1, 2 * χ n t * (C * (t * (1 - t)) ^ q) / (t * (1 - t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ∫ t in (0 : ℝ)..1, 2 * χ n t * (C * (t * (1 - t)) ^ q) / (t * (1 - t))) atTop
        (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ 2 * C * ((t * (1 - t)) ^ q / (t * (1 - t)))) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun n ↦
          (((continuous_const.mul (hχc n)).mul hwc).measurable.div
            (by fun_prop)).aestronglyMeasurable
      · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
        have h2 : 0 ≤ 2 * C * ((t * (1 - t)) ^ q / (t * (1 - t))) :=
          mul_nonneg (mul_nonneg zero_le_two hC0)
            (div_nonneg (Real.rpow_nonneg (mul_one_sub_nonneg ht') _) (mul_one_sub_nonneg ht'))
        have h3 : 2 * χ n t * (C * (t * (1 - t)) ^ q) / (t * (1 - t)) =
            χ n t * (2 * C * ((t * (1 - t)) ^ q / (t * (1 - t)))) := by ring
        rw [h3, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ0 n t) h2)]
        exact mul_le_of_le_one_left h2 (hχ1 n t)
      · exact (intervalIntegrable_mul_one_sub_rpow_div hq).const_mul _
      · refine (measure_eq_zero_iff_ae_notMem.1 (s.measure_zero volume)).mono fun t ht _ ↦ ?_
        simpa using (((hχlim t ht).const_mul 2).mul_const (C * (t * (1 - t)) ^ q)).div_const
          (t * (1 - t))
    simpa using h1.const_mul (π ^ 2)⁻¹
  have hJ : ∀ σ : ℝ, |σ| ≤ 1 → ∀ n,
      |(asymptoticCoeff fun t ↦ ((g σ n t : ℝ) : ℂ)).re -
        (asymptoticCoeff fun t ↦ ((h t : ℝ) : ℂ)).re| ≤ (π ^ 2)⁻¹ *
          ∫ t in (0 : ℝ)..1, 2 * χ n t * (C * (t * (1 - t)) ^ q) / (t * (1 - t)) := by
    intro σ hσ n
    refine abs_re_asymptoticCoeff_sub_le (eq_zero_of_forall_abs_le_mul_rpow hq (hgC σ hσ n))
      (eq_zero_of_forall_abs_le_mul_rpow hq hC)
      (intervalIntegrable_div_mul_one_sub (s := ∅) (by simpa using hgc σ n) hq (hgC σ hσ n))
      (intervalIntegrable_div_mul_one_sub hc hq hC) ?_ (hge σ hσ n)
    refine intervalIntegrable_div_mul_one_sub (s := ∅) (C := 2 * C)
      ((continuous_const.mul (hχc n)).mul hwc).continuousOn hq fun t ht ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (hχ0 n t)) (hw0 t ht)), mul_assoc,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hw0 t ht) (hχ1 n t)) zero_le_two
  -- the squeeze principle; the eigenvalue sums of the weight are eventually finite
  have hfin : ∀ᶠ l in atTop,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≠ ∞ := by
    obtain ⟨K, hK⟩ := hbound
    exact hK.mono fun l hl ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have hsum : ∀ σ : ℝ, |σ| ≤ 1 → ∀ n, ∀ᶠ l in atTop, Summable fun μ : ℝ ↦
      finrank 𝕜 (eigenspace (A l : End 𝕜 E) (μ : 𝕜)) • g σ n μ := fun σ hσ n ↦
    hfin.mono fun l hl ↦ summable_finrank_eigenspace_smul_of_norm_le_mul_rpow (g := g σ n)
      (hA l) hr.le hrq.le hl (hgC σ hσ n)
  have hone : |(1 : ℝ)| ≤ 1 := by simp
  have hneg : |(-1 : ℝ)| ≤ 1 := by simp
  refine isLittleO_eigenvalueSum_sub_of_squeeze (hN.mono fun l hl ↦ hl.le)
    (hfin.mono fun l hl ↦ summable_finrank_eigenspace_smul_of_norm_le_mul_rpow (g := h) (hA l)
      hr.le hrq.le hl hC) fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨g (-1) n, g 1 n, hsum _ hneg n, hsum _ hone n,
    Eventually.of_forall fun l μ hμ ↦ ?_, ?_, ?_⟩
  · have h1 := abs_le.1 (hC μ (hA l μ hμ))
    have h2 := mul_nonneg (hχ0 n μ) (sub_nonneg.2 h1.1)
    have h3 := mul_nonneg (hχ0 n μ) (sub_nonneg.2 h1.2)
    simp only [hg_def]
    constructor <;> linarith
  · have h1 := isLittleO_iff.1 (isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn hA
      hN hr hr1 hbound hpoly (hgc (-1) n) hrq (hgC _ hneg n)) (half_pos hε)
    filter_upwards [h1, hN] with l hl hl0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0] at hl
    have h2 := abs_le.1 hl
    have h3 := abs_le.1 ((hJ _ hneg n).trans hn.le)
    have h4 := mul_le_mul_of_nonneg_right h3.1 hl0.le
    linarith [h2.1]
  · have h1 := isLittleO_iff.1 (isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn hA
      hN hr hr1 hbound hpoly (hgc 1 n) hrq (hgC _ hone n)) (half_pos hε)
    filter_upwards [h1, hN] with l hl hl0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0] at hl
    have h2 := abs_le.1 hl
    have h3 := abs_le.1 ((hJ _ hone n).trans hn.le)
    have h4 := mul_le_mul_of_nonneg_right h3.2 hl0.le
    linarith [h2.2]

/-- The asymptotic formula for the eigenvalue sums of polynomials extends to complex-valued
functions which are continuous on `[0, 1]` up to finitely many points and bounded by a multiple of
`(t * (1 - t)) ^ q` for some `q > r`. -/
theorem isLittleO_eigenvalueSum_sub_asymptoticCoeff_of_continuousOn_diff {h : ℝ → ℂ}
    {s : Finset ℝ} (hc : ContinuousOn h (Icc 0 1 \ s)) {C q : ℝ} (hrq : r < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ C * (t * (1 - t)) ^ q) :
    (fun l ↦ (A l).eigenvalueSum h - asymptoticCoeff h * N l) =o[atTop] N := by
  have hq : 0 < q := hr.trans hrq
  -- the real and the imaginary part of `h`
  have hcr : ContinuousOn (fun t ↦ (h t).re) (Icc 0 1 \ s) :=
    Complex.continuous_re.comp_continuousOn hc
  have hci : ContinuousOn (fun t ↦ (h t).im) (Icc 0 1 \ s) :=
    Complex.continuous_im.comp_continuousOn hc
  have hCr : ∀ t ∈ Icc (0 : ℝ) 1, |(h t).re| ≤ C * (t * (1 - t)) ^ q := fun t ht ↦
    (Complex.abs_re_le_norm _).trans (hC t ht)
  have hCi : ∀ t ∈ Icc (0 : ℝ) 1, |(h t).im| ≤ C * (t * (1 - t)) ^ q := fun t ht ↦
    (Complex.abs_im_le_norm _).trans (hC t ht)
  have hr' := isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn_diff hA hN hr hr1
    hbound hpoly hcr hrq hCr
  have hi' := isLittleO_eigenvalueSum_sub_re_asymptoticCoeff_of_continuousOn_diff hA hN hr hr1
    hbound hpoly hci hrq hCi
  -- the asymptotic coefficient of `h` in terms of the real and the imaginary part
  have h1 : h 1 = 0 := by
    have h2 := hC 1 (right_mem_Icc.2 zero_le_one)
    rw [sub_self, mul_zero, Real.zero_rpow hq.ne', mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  have hcoeff : asymptoticCoeff h =
      ((asymptoticCoeff fun t ↦ (((h t).re : ℝ) : ℂ)).re : ℂ) +
        Complex.I * ((asymptoticCoeff fun t ↦ (((h t).im : ℝ) : ℂ)).re : ℂ) := by
    have h2 : ∀ t : ℝ, (h t - t * h 1) / ((t : ℂ) * (1 - t)) =
        (((h t).re / (t * (1 - t)) : ℝ) : ℂ) +
          Complex.I * (((h t).im / (t * (1 - t)) : ℝ) : ℂ) := fun t ↦ by
      rw [h1]
      conv_lhs => rw [← Complex.re_add_im (h t)]
      push_cast
      ring
    have hir : IntervalIntegrable (fun t : ℝ ↦ (((h t).re / (t * (1 - t)) : ℝ) : ℂ)) volume 0 1 :=
      have h3 := intervalIntegrable_div_mul_one_sub hcr hq hCr
      ⟨h3.1.ofReal, h3.2.ofReal⟩
    have hii : IntervalIntegrable
        (fun t : ℝ ↦ Complex.I * (((h t).im / (t * (1 - t)) : ℝ) : ℂ)) volume 0 1 :=
      have h3 := intervalIntegrable_div_mul_one_sub hci hq hCi
      IntervalIntegrable.const_mul ⟨h3.1.ofReal, h3.2.ofReal⟩ Complex.I
    rw [re_asymptoticCoeff_ofReal (g := fun t ↦ (h t).re) (by simp [h1]),
      re_asymptoticCoeff_ofReal (g := fun t ↦ (h t).im) (by simp [h1]), asymptoticCoeff]
    simp only [h2]
    rw [intervalIntegral.integral_add hir hii, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    push_cast
    ring
  -- the eigenvalue sums of `h` in terms of the real and the imaginary part, for large `l`
  have hsum : ∀ᶠ l in atTop, (A l).eigenvalueSum h =
      (((A l).eigenvalueSum fun t ↦ (h t).re : ℝ) : ℂ) +
        Complex.I * (((A l).eigenvalueSum fun t ↦ (h t).im : ℝ) : ℂ) := by
    obtain ⟨K, hK⟩ := hbound
    filter_upwards [hK] with l hl
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
    have hsr := summable_finrank_eigenspace_smul_of_norm_le_mul_rpow
      (g := fun t ↦ (((h t).re : ℝ) : ℂ)) (hA l) hr.le hrq.le hfin (C := C) fun t ht ↦ by
        rw [Complex.norm_real]
        exact hCr t ht
    have hsi := summable_finrank_eigenspace_smul_of_norm_le_mul_rpow
      (g := fun t ↦ Complex.I * (((h t).im : ℝ) : ℂ)) (hA l) hr.le hrq.le hfin (C := C)
      fun t ht ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact hCi t ht
    have h2 : (A l).eigenvalueSum h = (A l).eigenvalueSum fun t ↦
        (((h t).re : ℝ) : ℂ) + Complex.I * (((h t).im : ℝ) : ℂ) := by
      congr 1
      ext t
      rw [mul_comm, Complex.re_add_im]
    rw [h2, ContinuousLinearMap.eigenvalueSum_fun_add_of_summable hsr hsi,
      ContinuousLinearMap.eigenvalueSum_ofReal]
    congr 1
    rw [← ContinuousLinearMap.eigenvalueSum_ofReal]
    exact ContinuousLinearMap.eigenvalueSum_const_smul (A l) Complex.I _
  refine ((Complex.isLittleO_ofReal_left.2 hr').add
    ((Complex.isLittleO_ofReal_left.2 hi').const_mul_left Complex.I)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsum] with l hl
  rw [hl, hcoeff]
  push_cast
  ring

end Asymptotics

/-! ### The approximation theorem -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A test function which vanishes at `1` is bounded by a multiple of `(t * (1 - t)) ^ q` on
`[0, 1]` for some `0 < q ≤ 1 / 2`. -/
private theorem IsTestFunction.exists_norm_le_mul_rpow_le_half {h : ℝ → ℂ}
    (hh : IsTestFunction h) (h1 : h 1 = 0) :
    ∃ C q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ C * (t * (1 - t)) ^ q := by
  obtain ⟨C, q, hq, hC⟩ := hh.exists_norm_le_mul_rpow h1
  have hq' : 0 < min q (1 / 2) := lt_min hq (by norm_num)
  refine ⟨|C|, min q (1 / 2), hq', min_le_right _ _, fun t ht ↦ ?_⟩
  calc ‖h t‖ ≤ C * (t * (1 - t)) ^ q := hC t ht
    _ ≤ |C| * (t * (1 - t)) ^ q :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (mul_one_sub_nonneg ht) _)
    _ ≤ |C| * (t * (1 - t)) ^ min q (1 / 2) :=
      mul_le_mul_of_nonneg_left (mul_one_sub_rpow_le_of_le ht hq'.le (min_le_left _ _))
        (abs_nonneg C)

/-- If the eigenvalues of `A` lie in `[0, 1]` and the eigenvalue sums of `(t * (1 - t)) ^ r` are
finite for all `0 < r < 1 / 2`, then the eigenvalue sum of every test function `h` with `h 1 = 0`
converges. -/
theorem eigenvalueSummable_of_isTestFunction {A : E →L[ℂ] E}
    (hA : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1)
    (hfin : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      A.eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≠ ∞)
    {h : ℝ → ℂ} (hh : IsTestFunction h) (h1 : h 1 = 0) : EigenvalueSummable A h := by
  obtain ⟨C, q, hq, hq2, hC⟩ := hh.exists_norm_le_mul_rpow_le_half h1
  exact summable_finrank_eigenspace_smul_of_norm_le_mul_rpow hA (half_pos hq).le
    (half_le_self hq.le) (hfin _ (half_pos hq) (by linarith)) hC

/-- The asymptotic formula of the approximation theorem
`EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_of_polynomial`. Let `A l` be a family of operators
whose eigenvalues lie in `[0, 1]`. Suppose that the eigenvalue sums of `(t * (1 - t)) ^ r` are
bounded by a multiple of `N l` as `l → ∞`, for every `0 < r < 1 / 2`, and that the eigenvalue sums
of every polynomial `p` with `p 0 = p 1 = 0` are `I(p) * N l + o(N l)` as `l → ∞`. Then the
eigenvalue sums of every test function `h` with `h 1 = 0` are `I(h) * N l + o(N l)` as `l → ∞`.
The eigenvalue sums of `(t * (1 - t)) ^ r` need not be finite for all `l`. -/
theorem isLittleO_eigenvalueSum_sub_asymptoticCoeff_of_isTestFunction {A : ℝ → E →L[ℂ] E}
    {N : ℝ → ℝ} (hA : ∀ (l μ : ℝ), HasEigenvalue (A l : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1)
    (hN : ∀ᶠ l in atTop, 0 < N l)
    (hbound : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∃ C : ℝ, ∀ᶠ l in atTop,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≤ ENNReal.ofReal (C * N l))
    (hpoly : ∀ p : Polynomial ℝ, p.eval 0 = 0 → p.eval 1 = 0 →
      (fun l ↦ (A l).eigenvalueSum (fun t ↦ p.eval t) -
        (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * N l) =o[atTop] N)
    {h : ℝ → ℂ} (hh : IsTestFunction h) (h1 : h 1 = 0) :
    (fun l ↦ (A l).eigenvalueSum h - asymptoticCoeff h * N l) =o[atTop] N := by
  obtain ⟨C, q, hq, hq2, hC⟩ := hh.exists_norm_le_mul_rpow_le_half h1
  obtain ⟨s, hs⟩ := hh.exists_finset_continuousOn
  -- we use the weight `(t * (1 - t)) ^ (q / 2)`
  exact isLittleO_eigenvalueSum_sub_asymptoticCoeff_of_continuousOn_diff hA hN (half_pos hq)
    (by linarith) (hbound _ (half_pos hq) (by linarith)) hpoly hs (half_lt_self hq) hC

/-- **From polynomials to all admissible test functions** (thesis, Section 4.4). Let `A l` be a
family of operators whose eigenvalues lie in `[0, 1]`. Suppose that the eigenvalue sums of
`(t * (1 - t)) ^ r` are finite for all `l` and bounded by a multiple of `N l` as `l → ∞`, for
every `0 < r < 1 / 2`, and that the eigenvalue sums of every polynomial `p` with `p 0 = p 1 = 0`
are `I(p) * N l + o(N l)` as `l → ∞`. Then for every test function `h` with `h 1 = 0` the
eigenvalue sums of `h` converge, and they are `I(h) * N l + o(N l)` as `l → ∞`. -/
theorem isLittleO_eigenvalueSum_sub_of_polynomial {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}
    (hA : ∀ (l μ : ℝ), HasEigenvalue (A l : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1)
    (hN : ∀ᶠ l in atTop, 0 < N l)
    (hfin : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ l,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≠ ∞)
    (hbound : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∃ C : ℝ, ∀ᶠ l in atTop,
      (A l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≤ ENNReal.ofReal (C * N l))
    (hpoly : ∀ p : Polynomial ℝ, p.eval 0 = 0 → p.eval 1 = 0 →
      (fun l ↦ (A l).eigenvalueSum (fun t ↦ p.eval t) -
        (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * N l) =o[atTop] N)
    {h : ℝ → ℂ} (hh : IsTestFunction h) (h1 : h 1 = 0) :
    (∀ l, EigenvalueSummable (A l) h) ∧
      (fun l ↦ (A l).eigenvalueSum h - asymptoticCoeff h * N l) =o[atTop] N :=
  ⟨fun l ↦ eigenvalueSummable_of_isTestFunction (hA l) (fun r hr hr2 ↦ hfin r hr hr2 l) hh h1,
    isLittleO_eigenvalueSum_sub_asymptoticCoeff_of_isTestFunction hA hN hbound hpoly hh h1⟩

end Main

end EnhancedAreaLaws
