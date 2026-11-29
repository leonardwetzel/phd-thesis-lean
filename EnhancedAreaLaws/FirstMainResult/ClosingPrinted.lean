/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.MainResults.PrintedStatements
public import EnhancedAreaLaws.FirstMainResult.Closing
public import EnhancedAreaLaws.FirstMainResult.TraceClass
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Positive
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceSum

/-!
# Closing the asymptotics as printed (thesis, Section 4.4, Steps (ii)–(iv))

Section 4.4 of the thesis proves the asymptotics (4.148),
`tr h(1_Γ T_l 1_Γ) = I(h) l log l + o(l log l)` as `l → ∞` for every test function `h ∈ ℍ` with
`h(1) = 0`, in four steps for test functions of increasing generality: polynomials (Step (i)),
functions which are differentiable at the endpoints (Step (ii)), continuous functions which are
Hölder continuous at the endpoints (Step (iii)) and piecewise continuous functions (Step (iv)).
This file verifies Steps (ii)–(iv) as printed, with the corrections of the erratum. As in the
thesis, `h(A)` is the operator of the functional calculus of the compact self-adjoint operator
`A` (`ContinuousLinearMap.eigenCalculus`), `tr` is the trace (`ContinuousLinearMap.trace`), and
the monotonicity and the linearity of the trace are applied to these operators.

The project also contains a shorter proof of the result of Section 4.4, which merges Steps (ii) and
(iii) into one weighted polynomial approximation and works with sums over eigenvalues
(`EnhancedAreaLaws.isLittleO_eigenvalueSum_sub_of_polynomial`). The proof in this file does not
use that argument. It uses Step (i) (`EnhancedAreaLaws.isLittleO_eigenvalueSum_polynomial`) and
some auxiliary facts from `EnhancedAreaLaws.FirstMainResult.Approximation`: the bound
`|h| ≤ C s₁ ^ q` for test functions, the integrability of `h / s₁`, the estimate of `I(g₁) - I(g₂)`
by an integral, and the convergence of eigenvalue sums dominated by `s₁ ^ r`.

The argument is carried out for a family of operators `A l` and a normalization `N l` satisfying
the hypotheses used in the printed proof (`EnhancedAreaLaws.ClosingHypotheses`): `A l` is compact
with `0 ≤ A l ≤ 1`, Step (i) holds, and `‖s₁(A l)‖_r ^ r ≤ K N l` for large `l` and
`0 < r < 1 / 2`, where `s₁(λ) = λ (1 - λ)`; this is the bound (E21) of the erratum which replaces
the last equality of (4.162). The operators `A_l = 1_{βΓ} T_l 1_{βΓ}` and `N l = l log l / β`
satisfy these hypotheses, given Theorem 4.2.1, Theorem 4.3.1 and the area-law bound of Leschke,
Sobolev and Spitzer; the thesis treats `β = 1`.

## Main statements

* `ContinuousLinearMap.trace_eigenCalculus_add`, `ContinuousLinearMap.trace_eigenCalculus_smul`,
  `ContinuousLinearMap.re_trace_eigenCalculus_mono`,
  `ContinuousLinearMap.norm_trace_eigenCalculus_le`: linearity and monotonicity of `h ↦ tr h(A)`,
  and `|tr h(A)| ≤ tr |h|(A)`.
* Step (ii): `EnhancedAreaLaws.exists_continuousOn_eq_mul_one_sub_mul` (the factorization
  `h = s₁ g`), `EnhancedAreaLaws.exists_polynomial_mul_one_sub_sandwich` ((4.151)–(4.153)),
  `EnhancedAreaLaws.ClosingHypotheses.eventually_re_trace_sandwich` (4.154),
  `EnhancedAreaLaws.ClosingHypotheses.eventually_abs_re_trace_sub_le_of_sandwich` (4.155),
  `EnhancedAreaLaws.abs_re_asymptoticCoeff_sub_le_of_abs_sub_le` (4.156),
  `EnhancedAreaLaws.ClosingHypotheses.eventually_abs_re_trace_sub_le_of_differentiableWithinAt`
  ((4.157), (4.158)) and
  `EnhancedAreaLaws.ClosingHypotheses.isLittleO_re_trace_of_differentiableWithinAt`.
* Step (iii): `EnhancedAreaLaws.exists_contDiff_cutoff_endpoints` (4.160),
  `EnhancedAreaLaws.abs_cutoff_mul_le_mul_rpow` (4.161),
  `EnhancedAreaLaws.eSchattenNorm_one_eigenCalculus_cutoff_mul_le` (4.162),
  `EnhancedAreaLaws.ClosingHypotheses.exists_eventually_norm_trace_cutoff_mul_le` (4.163),
  `EnhancedAreaLaws.ClosingHypotheses.isLittleO_re_trace_one_sub_cutoff_mul` (4.164),
  `EnhancedAreaLaws.abs_re_asymptoticCoeff_one_sub_cutoff_mul_sub_le` and
  `EnhancedAreaLaws.integral_rpow_sub_one_mul_add_integral_le` (4.165),
  `EnhancedAreaLaws.ClosingHypotheses.exists_eventually_abs_re_trace_sub_le_of_continuousOn`
  (4.166) and `EnhancedAreaLaws.ClosingHypotheses.isLittleO_re_trace_of_continuousOn`.
* Step (iv): `EnhancedAreaLaws.exists_continuousOn_sandwich_of_continuousOn_sdiff` (the functions
  `h₁`, `h₂`), `EnhancedAreaLaws.abs_re_asymptoticCoeff_sub_le_of_sandwich` (4.167),
  `EnhancedAreaLaws.ClosingHypotheses.eventually_re_trace_le` (4.168),
  `EnhancedAreaLaws.ClosingHypotheses.exists_eventually_abs_re_trace_sub_le_of_continuousOn_sdiff`
  (4.169) and `EnhancedAreaLaws.ClosingHypotheses.isLittleO_re_trace_of_continuousOn_sdiff`.
* (4.148): `EnhancedAreaLaws.ClosingHypotheses.isLittleO_trace_eigenCalculus` for the family,
  `EnhancedAreaLaws.closingHypotheses_bandOperator`,
  `EnhancedAreaLaws.isLittleO_trace_eigenCalculus_bandOperator` for `βΓ` and
  `EnhancedAreaLaws.isLittleO_trace_eigenCalculus_bandOperator_bandSet` for `Γ` as printed;
  `EnhancedAreaLaws.szegoAsymptoticsDimensionlessTrace_of_polynomialAsymptotics` deduces
  Theorem 3.1.3 as printed with Lemma 4.1.1.

## Implementation notes

* An upper bound `limsup f(l) / N l ≤ c` and a lower bound `liminf f(l) / N l ≥ c'` are stated
  in the form: for every `δ > 0`, eventually `f(l) ≤ (c + δ) N l`, respectively
  `(c' - δ) N l ≤ f(l)`. Upper and lower bounds which the thesis derives "in the same way" are
  proved together, as one bound for `|f(l) - c N l|`.
* Real-valued test functions are functions `h : ℝ → ℝ`, with `h(A)` the operator of the
  functional calculus of `fun μ ↦ (h μ : ℂ)`; their traces are real, and the statements are about
  the real parts of the traces and of `I(h)`.
* Differentiability at `0` and at `1` is differentiability within `[0, 1]`. Hölder continuity at
  the endpoints is used in the form (4.159), `|h| ≤ C s₁ ^ q` on `[0, 1]`, with `0 < q < 1` as in
  the erratum. Piecewise continuity is continuity on `[0, 1]` up to finitely many points.
* The cut-off `ζ_ε` of (4.160) is built from `Real.smoothTransition`, for `0 < ε ≤ 1 / 2`. The
  functions `h₁` and `h₂` of Step (iv), whose existence the thesis asserts, are constructed:
  `h₁ = (1 - χ) h - C χ` and `h₂ = (1 - χ) h + C χ` with a continuous `χ` with values in `[0, 1]`
  which is equal to `1` at the points of discontinuity of `h` in `(0, 1)` and vanishes outside
  small neighbourhoods of them.
* (4.169) is proved with `I(h)` in place of the misprint `2 I(h)`, as in the erratum.
-/

@[expose] public section

open Set Filter Asymptotics Module End MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology Real InnerProductSpace Polynomial

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →L[ℂ] E} {h g : ℝ → ℂ}

/-- The sum of two trace class operators `h(A)` and `g(A)` is the trace class operator
`(h + g)(A)`. -/
theorem eSchattenNorm_one_eigenCalculus_add_ne_top (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) (hh : BoundedOnEigenvalues A h) (hg : BoundedOnEigenvalues A g)
    (hh1 : (eigenCalculus A h).eSchattenNorm 1 ≠ ∞)
    (hg1 : (eigenCalculus A g).eSchattenNorm 1 ≠ ∞) :
    (eigenCalculus A (h + g)).eSchattenNorm 1 ≠ ∞ := by
  rw [eigenCalculus_add hA hc hh hg]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hh1, hg1⟩) (eSchattenNorm_one_add_le _ _)

/-- Linearity of the trace: `tr (h + g)(A) = tr h(A) + tr g(A)` for trace class `h(A)`, `g(A)`. -/
theorem trace_eigenCalculus_add (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (hg : BoundedOnEigenvalues A g)
    (hh1 : (eigenCalculus A h).eSchattenNorm 1 ≠ ∞)
    (hg1 : (eigenCalculus A g).eSchattenNorm 1 ≠ ∞) :
    (eigenCalculus A (h + g)).trace = (eigenCalculus A h).trace + (eigenCalculus A g).trace := by
  rw [eigenCalculus_add hA hc hh hg, trace_add hh1 hg1]

/-- Linearity of the trace: `tr (h - g)(A) = tr h(A) - tr g(A)` for trace class `h(A)`, `g(A)`. -/
theorem trace_eigenCalculus_sub (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (hg : BoundedOnEigenvalues A g)
    (hh1 : (eigenCalculus A h).eSchattenNorm 1 ≠ ∞)
    (hg1 : (eigenCalculus A g).eSchattenNorm 1 ≠ ∞) :
    (eigenCalculus A (h - g)).trace = (eigenCalculus A h).trace - (eigenCalculus A g).trace := by
  rw [eigenCalculus_sub hA hc hh hg, trace_sub hh1 hg1]

/-- Linearity of the trace: `tr (c h)(A) = c tr h(A)`. -/
theorem trace_eigenCalculus_smul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h) (c : ℂ) :
    (eigenCalculus A (c • h)).trace = c * (eigenCalculus A h).trace := by
  rw [eigenCalculus_smul hA hc hh, trace_smul]

/-- The trace of `g(A)` is real for a real-valued function `g`. -/
theorem im_trace_eigenCalculus_ofReal (A : E →L[ℂ] E) (g : ℝ → ℝ) :
    (eigenCalculus A fun μ ↦ (g μ : ℂ)).trace.im = 0 := by
  have hsa : IsSelfAdjoint (eigenCalculus A fun μ ↦ (g μ : ℂ)) := isSelfAdjoint_eigenCalculus A g
  have h := trace_adjoint (eigenCalculus A fun μ ↦ (g μ : ℂ))
  rw [hsa.adjoint_eq] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The trace of `g(A)` for a real-valued function `g` is the real number `re (tr g(A))`. -/
theorem trace_eigenCalculus_ofReal (A : E →L[ℂ] E) (g : ℝ → ℝ) :
    (eigenCalculus A fun μ ↦ (g μ : ℂ)).trace =
      (((eigenCalculus A fun μ ↦ (g μ : ℂ)).trace.re : ℝ) : ℂ) := by
  conv_lhs => rw [← Complex.re_add_im (eigenCalculus A fun μ ↦ (g μ : ℂ)).trace]
  rw [im_trace_eigenCalculus_ofReal, Complex.ofReal_zero, zero_mul, add_zero]

/-- The trace of `g(A)` is non-negative if the real function `g` is non-negative at the
eigenvalues of `A`: then `g(A)` is a positive operator. -/
theorem re_trace_eigenCalculus_nonneg {g : ℝ → ℝ}
    (hg : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → 0 ≤ g μ) :
    0 ≤ (eigenCalculus A fun μ ↦ (g μ : ℂ)).trace.re := by
  have hpos : (eigenCalculus A fun μ ↦ (g μ : ℂ)).IsPositive := isPositive_eigenCalculus A hg
  rw [hpos.trace_eq, Complex.ofReal_re]
  exact ENNReal.toReal_nonneg

/-- **Monotonicity of the trace**: if `g₁ ≤ g₂` at the eigenvalues of `A` and `g₁(A)`, `g₂(A)` are
trace class, then `tr g₁(A) ≤ tr g₂(A)`. The operator `g₂(A) - g₁(A) = (g₂ - g₁)(A)` is
positive. -/
theorem re_trace_eigenCalculus_mono (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {g₁ g₂ : ℝ → ℝ} (hb₁ : BoundedOnEigenvalues A fun μ ↦ (g₁ μ : ℂ))
    (hb₂ : BoundedOnEigenvalues A fun μ ↦ (g₂ μ : ℂ))
    (h₁ : (eigenCalculus A fun μ ↦ (g₁ μ : ℂ)).eSchattenNorm 1 ≠ ∞)
    (h₂ : (eigenCalculus A fun μ ↦ (g₂ μ : ℂ)).eSchattenNorm 1 ≠ ∞)
    (H : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → g₁ μ ≤ g₂ μ) :
    (eigenCalculus A fun μ ↦ (g₁ μ : ℂ)).trace.re ≤
      (eigenCalculus A fun μ ↦ (g₂ μ : ℂ)).trace.re := by
  have h0 := re_trace_eigenCalculus_nonneg (A := A) (g := fun μ ↦ g₂ μ - g₁ μ)
    fun μ hμ ↦ sub_nonneg.mpr (H μ hμ)
  have hfun : (fun μ ↦ ((g₂ μ - g₁ μ : ℝ) : ℂ)) =
      (fun μ ↦ (g₂ μ : ℂ)) - fun μ ↦ (g₁ μ : ℂ) := by
    ext μ
    simp
  rw [hfun, trace_eigenCalculus_sub hA hc hb₂ hb₁ h₂ h₁, Complex.sub_re] at h0
  linarith

/-- The function `z ↦ z / |z|` has norm at most `1`. -/
private theorem norm_div_norm_le_one (z : ℂ) : ‖z / (‖z‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self_le_one _

/-- Every complex number is `z = (z / |z|) |z|`. -/
private theorem div_norm_mul_norm (z : ℂ) : z / (‖z‖ : ℂ) * (‖z‖ : ℂ) = z := by
  obtain rfl | hz := eq_or_ne z 0
  · simp
  · exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

/-- The trace norm of `h(A)` is at most the trace norm of `|h|(A)`: `h(A) = u(A) |h|(A)` with
`‖u(A)‖ ≤ 1`. -/
theorem eSchattenNorm_one_eigenCalculus_le_norm (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) (hh : BoundedOnEigenvalues A h) :
    (eigenCalculus A h).eSchattenNorm 1 ≤
      (eigenCalculus A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ)).eSchattenNorm 1 := by
  set u : ℝ → ℂ := fun μ ↦ h μ / (‖h μ‖ : ℂ) with hu
  have hub : BoundedOnEigenvalues A u := ⟨1, fun μ _ ↦ norm_div_norm_le_one (h μ)⟩
  have hab : BoundedOnEigenvalues A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ) :=
    hh.mono fun μ _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hfac : h = u * fun μ ↦ ((‖h μ‖ : ℝ) : ℂ) := by
    ext μ
    exact (div_norm_mul_norm (h μ)).symm
  have hnorm : ‖eigenCalculus A u‖ ≤ 1 :=
    norm_eigenCalculus_le zero_le_one fun μ _ ↦ norm_div_norm_le_one (h μ)
  have hnorm' : ‖eigenCalculus A u‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hnorm
  calc (eigenCalculus A h).eSchattenNorm 1
      = (eigenCalculus A u ∘L eigenCalculus A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ)).eSchattenNorm 1 := by
        rw [← mul_def, ← eigenCalculus_mul hA hc hub hab, ← hfac]
    _ ≤ ‖eigenCalculus A u‖ₑ * (eigenCalculus A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ)).eSchattenNorm 1 :=
        eSchattenNorm_comp_le_left _ _ _
    _ ≤ _ := mul_le_of_le_one_left' hnorm'

/-- `|tr h(A)| ≤ tr |h|(A)`, if `|h|(A)` is trace class. -/
theorem norm_trace_eigenCalculus_le (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    (hh : BoundedOnEigenvalues A h)
    (h1 : (eigenCalculus A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ)).eSchattenNorm 1 ≠ ∞) :
    ‖(eigenCalculus A h).trace‖ ≤ (eigenCalculus A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ)).trace.re := by
  have hpos : (eigenCalculus A fun μ ↦ ((‖h μ‖ : ℝ) : ℂ)).IsPositive :=
    isPositive_eigenCalculus A (g := fun μ ↦ ‖h μ‖) fun μ _ ↦ norm_nonneg _
  rw [hpos.trace_eq, Complex.ofReal_re, ← toReal_eNorm]
  exact ENNReal.toReal_mono h1
    ((eNorm_trace_le _).trans (eSchattenNorm_one_eigenCalculus_le_norm hA hc hh))

/-- **A trace norm bound through a weight**: if `‖g μ‖ ≤ c ‖w μ‖ ^ r` at the eigenvalues `μ` of
`A`, where `g 0 = w 0 = 0`, then `‖g(A)‖₁ ≤ c ‖w(A)‖_r ^ r`. -/
theorem eSchattenNorm_one_eigenCalculus_le_mul_rpow (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A) {w : ℝ → ℂ} (hg : BoundedOnEigenvalues A g) (hg0 : g 0 = 0)
    (hw : BoundedOnEigenvalues A w) (hw0 : w 0 = 0) {c r : ℝ} (hr : 0 < r)
    (H : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → ‖g μ‖ ≤ c * ‖w μ‖ ^ r) :
    (eigenCalculus A g).eSchattenNorm 1 ≤
      ENNReal.ofReal c * (eigenCalculus A w).eSchattenNorm (ENNReal.ofReal r) ^ r := by
  have h1 := eSchattenNorm_rpow_eigenCalculus hA hc hg hg0 one_ne_zero ENNReal.one_ne_top
  have h2 := eSchattenNorm_rpow_eigenCalculus hA hc hw hw0
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_one, ENNReal.rpow_one] at h1
  rw [ENNReal.toReal_ofReal hr.le] at h2
  rw [h1, h2, ← eigenvalueSum_const_mul]
  refine eigenvalueSum_mono fun μ hμ ↦ ?_
  rw [ENNReal.rpow_one, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (H μ hμ)

end ContinuousLinearMap

namespace EnhancedAreaLaws

/-- **Step (ii) of Section 4.4**: a function `h` which is continuous on `[0, 1]`, differentiable
at `0` and at `1` (from within `[0, 1]`) and vanishes at `0` and `1` is of the form
`h(λ) = λ (1 - λ) g(λ)` with a function `g` which is continuous on `[0, 1]`. -/
theorem exists_continuousOn_eq_mul_one_sub_mul {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1))
    (hd₀ : DifferentiableWithinAt ℝ h (Icc 0 1) 0)
    (hd₁ : DifferentiableWithinAt ℝ h (Icc 0 1) 1) (h₀ : h 0 = 0) (h₁ : h 1 = 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, h t = t * (1 - t) * g t := by
  classical
  set d₀ := derivWithin h (Icc 0 1) 0
  set d₁ := derivWithin h (Icc 0 1) 1
  set g : ℝ → ℝ := fun t ↦
    if t = 0 then d₀ else if t = 1 then -d₁ else h t / (t * (1 - t)) with hg
  have hgt : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → g t = h t / (t * (1 - t)) := fun t ht0 ht1 ↦ by
    simp [hg, ht0, ht1]
  refine ⟨g, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · -- the left endpoint: `g t = slope h 0 t / (1 - t)` near `0`
      have hs := hd₀.hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope] at hs
      have h2 : Tendsto (fun t : ℝ ↦ slope h 0 t * (1 - t)⁻¹) (𝓝[Icc 0 1 \ {0}] 0)
          (𝓝 (d₀ * (1 - 0)⁻¹)) :=
        hs.mul (((tendsto_const_nhds.sub tendsto_id).inv₀ (by norm_num)).mono_left
          nhdsWithin_le_nhds)
      rw [sub_zero, inv_one, mul_one] at h2
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt]
      have hg0 : g 0 = d₀ := by simp [hg]
      rw [hg0]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
        with t ht ht1
      rw [hgt t ht.2 (ne_of_lt ht1), slope_def_field, h₀, sub_zero, sub_zero, ← div_eq_mul_inv,
        div_div]
    rcases eq_or_ne t 1 with rfl | ht1
    · -- the right endpoint: `g t = - slope h 1 t / t` near `1`
      have hs := hd₁.hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope] at hs
      have h2 : Tendsto (fun t : ℝ ↦ -slope h 1 t * t⁻¹) (𝓝[Icc 0 1 \ {1}] 1)
          (𝓝 (-d₁ * (1 : ℝ)⁻¹)) :=
        hs.neg.mul ((tendsto_id.inv₀ one_ne_zero).mono_left nhdsWithin_le_nhds)
      rw [inv_one, mul_one] at h2
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt]
      have hg1 : g 1 = -d₁ := by simp [hg]
      rw [hg1]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
        with t ht ht0
      have ht0' : t ≠ 0 := (ne_of_lt (show (0 : ℝ) < t from ht0)).symm
      have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2
      have ht1'' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht.2)
      rw [hgt t ht0' ht.2, slope_def_field, h₁, sub_zero]
      field_simp
      ring
    · -- interior points
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      have hden : t * (1 - t) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1))
      have h2 : ContinuousWithinAt (fun x ↦ h x / (x * (1 - x))) (Icc 0 1) t :=
        (hc t ht).div (by fun_prop) hden
      refine h2.congr_of_eventuallyEq ?_ (hgt t ht0 ht1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht')] with x hx
      exact hgt x (ne_of_gt hx.1) (ne_of_lt hx.2)
  · rcases eq_or_ne t 0 with rfl | ht0
    · rw [h₀, zero_mul, zero_mul]
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [h₁, sub_self, mul_zero, zero_mul]
    rw [hgt t ht0 ht1, mul_div_cancel₀ _ (mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1)))]

/-! ### Hypotheses on the family of operators -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The hypotheses on a family of operators `A l`, `l ∈ ℝ`, and a normalization `N l` under which
the closing argument of Section 4.4 is carried out. For `A l = 1_Γ T_l 1_Γ` and `N l = l log l`
they are: `A l` is compact and `0 ≤ A l ≤ 1`, i.e. self-adjoint with eigenvalues in `[0, 1]`;
Step (i), the asymptotics `tr p(A l) = I(p) N l + o(N l)` for polynomials `p` with
`p 0 = p 1 = 0`, which follows from Theorem 4.2.1 by linearity; and the bound
`‖s₁(A l)‖_r ^ r ≤ K N l` for large `l` and `0 < r < 1 / 2`, where `s₁(λ) = λ (1 - λ)`, which is
(E21) of the erratum, a consequence of Theorem 4.3.1 and Lemma 1 of the erratum. Here `p(A l)` and
`s₁(A l)` are the operators of the functional calculus. -/
structure ClosingHypotheses (A : ℝ → E →L[ℂ] E) (N : ℝ → ℝ) : Prop where
  /-- The operators `A l` are self-adjoint. -/
  isSelfAdjoint (l : ℝ) : IsSelfAdjoint (A l)
  /-- The operators `A l` are compact. -/
  isCompactOperator (l : ℝ) : IsCompactOperator (A l)
  /-- The eigenvalues of `A l` lie in `[0, 1]`. -/
  mem_Icc (l μ : ℝ) : HasEigenvalue (A l : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1
  /-- The normalization is eventually positive. -/
  eventually_pos : ∀ᶠ l in atTop, 0 < N l
  /-- Step (i): `tr p(A l) = I(p) N l + o(N l)` for every real polynomial `p` with
  `p 0 = p 1 = 0`. -/
  isLittleO_polynomial (p : ℝ[X]) : p.eval 0 = 0 → p.eval 1 = 0 →
    (fun l ↦ (eigenCalculus (A l) fun μ ↦ ((p.eval μ : ℝ) : ℂ)).trace -
      asymptoticCoeff (fun t ↦ ((p.eval t : ℝ) : ℂ)) * N l) =o[atTop] N
  /-- The bound `‖s₁(A l)‖_r ^ r ≤ K N l` for large `l`, for every `0 < r < 1 / 2`. -/
  exists_eSchattenNorm_rpow_le (r : ℝ) : 0 < r → r < 1 / 2 → ∃ K : ℝ, ∀ᶠ l in atTop,
    (eigenCalculus (A l) fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).eSchattenNorm (ENNReal.ofReal r) ^ r ≤
      ENNReal.ofReal (K * N l)

section Operator

variable {A : E →L[ℂ] E}

/-- If `‖f t‖ ≤ c (t (1 - t)) ^ r` on `[0, 1]` and the eigenvalues of `A` lie in `[0, 1]`, then
`‖f(A)‖₁ ≤ c ‖s₁(A)‖_r ^ r`. -/
theorem eSchattenNorm_one_eigenCalculus_le_of_norm_le (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A)
    (hmem : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℂ}
    {c r : ℝ} (hr : 0 < r) (hf : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ c * (t * (1 - t)) ^ r) :
    (eigenCalculus A f).eSchattenNorm 1 ≤
      ENNReal.ofReal c *
        (eigenCalculus A fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).eSchattenNorm (ENNReal.ofReal r) ^ r := by
  have hs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t) := fun t ht ↦ mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hs1 : ∀ t ∈ Icc (0 : ℝ) 1, t * (1 - t) ≤ 1 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hf0 : f 0 = 0 := by
    have h := hf 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_mul, Real.zero_rpow hr.ne', mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hfb : BoundedOnEigenvalues A f := ⟨|c|, fun μ hμ ↦ by
    have hμ' := hmem μ hμ
    refine (hf μ hμ').trans ?_
    calc c * (μ * (1 - μ)) ^ r ≤ |c| * (μ * (1 - μ)) ^ r :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg (hs0 μ hμ') _)
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (hs0 μ hμ') (hs1 μ hμ') hr.le) (abs_nonneg c)
      _ = |c| := mul_one _⟩
  have hwb : BoundedOnEigenvalues A fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ) := ⟨1, fun μ hμ ↦ by
    have hμ' := hmem μ hμ
    rw [Complex.norm_real, Real.norm_of_nonneg (hs0 μ hμ')]
    exact hs1 μ hμ'⟩
  refine eSchattenNorm_one_eigenCalculus_le_mul_rpow hA hc hfb hf0 hwb (by simp) hr
    fun μ hμ ↦ ?_
  have hμ' := hmem μ hμ
  rw [Complex.norm_real, Real.norm_of_nonneg (hs0 μ hμ')]
  exact hf μ hμ'

/-- If `‖f t‖ ≤ C (t (1 - t)) ^ q` on `[0, 1]`, the eigenvalues of `A` lie in `[0, 1]` and
`s₁(A)` belongs to the Schatten class of exponent `r ≤ q`, then `f(A)` is trace class. -/
theorem eSchattenNorm_one_eigenCalculus_ne_top_of_norm_le (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A)
    (hmem : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℂ}
    {C q r : ℝ} (hr : 0 < r) (hrq : r ≤ q)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C * (t * (1 - t)) ^ q)
    (hfin : (eigenCalculus A fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).eSchattenNorm
      (ENNReal.ofReal r) ^ r ≠ ∞) :
    (eigenCalculus A f).eSchattenNorm 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (eSchattenNorm_one_eigenCalculus_le_of_norm_le hA hc hmem hr (c := |C|) fun t ht ↦ ?_)
  have hs0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hs1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  calc ‖f t‖ ≤ C * (t * (1 - t)) ^ q := hf t ht
    _ ≤ |C| * (t * (1 - t)) ^ q := mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.rpow_nonneg hs0 _)
    _ ≤ |C| * (t * (1 - t)) ^ r := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 hr.le hrq) (abs_nonneg C)

/-- Linearity of the trace for real-valued functions:
`tr (f + c g)(A) = tr f(A) + c tr g(A)`. -/
theorem re_trace_eigenCalculus_add_mul (hA : IsSelfAdjoint A) (hc : IsCompactOperator A)
    {f g : ℝ → ℝ} (c : ℝ) (hf : BoundedOnEigenvalues A fun μ ↦ (f μ : ℂ))
    (hg : BoundedOnEigenvalues A fun μ ↦ (g μ : ℂ))
    (hf1 : (eigenCalculus A fun μ ↦ (f μ : ℂ)).eSchattenNorm 1 ≠ ∞)
    (hg1 : (eigenCalculus A fun μ ↦ (g μ : ℂ)).eSchattenNorm 1 ≠ ∞) :
    (eigenCalculus A fun μ ↦ ((f μ + c * g μ : ℝ) : ℂ)).trace.re =
      (eigenCalculus A fun μ ↦ (f μ : ℂ)).trace.re +
        c * (eigenCalculus A fun μ ↦ (g μ : ℂ)).trace.re := by
  have hfun : (fun μ ↦ ((f μ + c * g μ : ℝ) : ℂ)) =
      (fun μ ↦ (f μ : ℂ)) + (c : ℂ) • fun μ ↦ (g μ : ℂ) := by
    ext μ
    simp
  have hcg : BoundedOnEigenvalues A ((c : ℂ) • fun μ ↦ (g μ : ℂ)) := hg.const_smul _
  have hcg1 : (eigenCalculus A ((c : ℂ) • fun μ ↦ (g μ : ℂ))).eSchattenNorm 1 ≠ ∞ := by
    rw [eigenCalculus_smul hA hc hg, eSchattenNorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hg1
  rw [hfun, trace_eigenCalculus_add hA hc hf hcg hf1 hcg1, trace_eigenCalculus_smul hA hc hg,
    Complex.add_re, Complex.re_ofReal_mul]

end Operator

/-! ### Asymptotic bounds -/

private theorem eventually_abs_sub_le_of_isLittleO {f N : ℝ → ℝ} {c : ℝ}
    (hN : ∀ᶠ l in atTop, 0 < N l) (hf : (fun l ↦ f l - c * N l) =o[atTop] N) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ l in atTop, |f l - c * N l| ≤ δ * N l := by
  filter_upwards [isLittleO_iff.mp hf hδ, hN] with l hl hl0
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg hl0.le] at hl

private theorem isLittleO_of_eventually_abs_sub_le {f N : ℝ → ℝ} {c : ℝ}
    (hN : ∀ᶠ l in atTop, 0 < N l)
    (H : ∀ δ : ℝ, 0 < δ → ∀ᶠ l in atTop, |f l - c * N l| ≤ δ * N l) :
    (fun l ↦ f l - c * N l) =o[atTop] N := by
  rw [isLittleO_iff]
  intro δ hδ
  filter_upwards [H δ hδ, hN] with l hl hl0
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg hl0.le]

private theorem isLittleO_re_sub_mul {f : ℝ → ℂ} {N : ℝ → ℝ} {c : ℂ}
    (hf : (fun l ↦ f l - c * N l) =o[atTop] N) :
    (fun l ↦ (f l).re - c.re * N l) =o[atTop] N := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ ?_)) hf
  have h1 : (f l).re - c.re * N l = (f l - c * N l).re := by simp
  rw [h1, Real.norm_eq_abs, one_mul]
  exact Complex.abs_re_le_norm _

namespace ClosingHypotheses

variable {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}

/-- The Schatten quasi-norms `‖s₁(A l)‖_r ^ r`, `0 < r < 1 / 2`, are eventually finite. -/
theorem eventually_eSchattenNorm_rpow_ne_top (H : ClosingHypotheses A N) {r : ℝ} (hr : 0 < r)
    (hr2 : r < 1 / 2) : ∀ᶠ l in atTop,
      (eigenCalculus (A l) fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).eSchattenNorm
        (ENNReal.ofReal r) ^ r ≠ ∞ := by
  obtain ⟨K, hK⟩ := H.exists_eSchattenNorm_rpow_le r hr hr2
  exact hK.mono fun l hl ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl

/-- If `‖f t‖ ≤ C (t (1 - t)) ^ q` on `[0, 1]` for some `q > 0`, then `f(A l)` is eventually
trace class. -/
theorem eventually_eSchattenNorm_one_ne_top (H : ClosingHypotheses A N) {f : ℝ → ℂ} {C q : ℝ}
    (hq : 0 < q) (hf : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C * (t * (1 - t)) ^ q) :
    ∀ᶠ l in atTop, (eigenCalculus (A l) f).eSchattenNorm 1 ≠ ∞ := by
  have hr : 0 < min q (1 / 4) := lt_min hq (by norm_num)
  filter_upwards [H.eventually_eSchattenNorm_rpow_ne_top hr
    ((min_le_right _ _).trans_lt (by norm_num))] with l hl
  exact eSchattenNorm_one_eigenCalculus_ne_top_of_norm_le (H.isSelfAdjoint l)
    (H.isCompactOperator l) (H.mem_Icc l) hr (min_le_left _ _) hf hl

/-- The version of `ClosingHypotheses.eventually_eSchattenNorm_one_ne_top` for real-valued
functions. -/
theorem eventually_eSchattenNorm_one_ne_top_ofReal (H : ClosingHypotheses A N) {f : ℝ → ℝ}
    {C q : ℝ} (hq : 0 < q) (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C * (t * (1 - t)) ^ q) :
    ∀ᶠ l in atTop, (eigenCalculus (A l) fun μ ↦ (f μ : ℂ)).eSchattenNorm 1 ≠ ∞ :=
  H.eventually_eSchattenNorm_one_ne_top hq fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht

/-- A real function which is bounded on `[0, 1]` is bounded on the eigenvalues of `A l`. -/
theorem boundedOnEigenvalues_ofReal (H : ClosingHypotheses A N) (l : ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) :
    BoundedOnEigenvalues (A l) fun μ ↦ (f μ : ℂ) :=
  ⟨M, fun μ hμ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf μ (H.mem_Icc l μ hμ)⟩

/-- Step (i) for the real parts: `tr p(A l) = I(p) N l + o(N l)`. -/
theorem isLittleO_re_polynomial (H : ClosingHypotheses A N) {p : ℝ[X]} (hp₀ : p.eval 0 = 0)
    (hp₁ : p.eval 1 = 0) :
    (fun l ↦ (eigenCalculus (A l) fun μ ↦ ((p.eval μ : ℝ) : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * N l) =o[atTop] N :=
  isLittleO_re_sub_mul (H.isLittleO_polynomial p hp₀ hp₁)

/-- A real function `f` with `|f t| ≤ C (t (1 - t)) ^ q` on `[0, 1]`, `q ≥ 0`, is bounded on the
eigenvalues of `A l`. -/
theorem boundedOnEigenvalues_of_abs_le_mul_rpow (H : ClosingHypotheses A N) (l : ℝ)
    {f : ℝ → ℝ} {C q : ℝ} (hq : 0 ≤ q) (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C * (t * (1 - t)) ^ q) :
    BoundedOnEigenvalues (A l) fun μ ↦ (f μ : ℂ) :=
  H.boundedOnEigenvalues_ofReal l (M := |C|) fun t ht ↦ by
    have hs0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have hs1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    calc |f t| ≤ C * (t * (1 - t)) ^ q := hf t ht
      _ ≤ |C| * (t * (1 - t)) ^ q := mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg hs0 _)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hs0 hs1 hq) (abs_nonneg C)
      _ = |C| := mul_one _

end ClosingHypotheses

/-- The functional `I` of the function `s₁(λ) = λ (1 - λ)`: `I(s₁) = π⁻²`. -/
theorem re_asymptoticCoeff_ofReal_mul_one_sub :
    (asymptoticCoeff fun t ↦ ((t * (1 - t) : ℝ) : ℂ)).re = (π ^ 2)⁻¹ := by
  have h : (fun t : ℝ ↦ ((t * (1 - t) : ℝ) : ℂ)) = fun t : ℝ ↦ (t : ℂ) * (1 - (t : ℂ)) := by
    ext t
    push_cast
    ring
  rw [h, asymptoticCoeff_mul_one_sub, ← Complex.ofReal_inv, Complex.ofReal_re]

/-! ### Step (ii): functions which are differentiable at the endpoints -/

/-- **(4.151)–(4.153)**: if `h = s₁ g` on `[0, 1]` with `s₁(λ) = λ (1 - λ)` and a continuous
function `g`, then for every `ε > 0` the Weierstraß approximation theorem gives a polynomial `ζ`
with `|g - ζ| ≤ ε` on `[0, 1]`, and then `ζ̃ - ε s₁ ≤ h ≤ ζ̃ + ε s₁` on `[0, 1]` for
`ζ̃(λ) = λ (1 - λ) ζ(λ)`. -/
theorem exists_polynomial_mul_one_sub_sandwich {h g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hhg : ∀ t ∈ Icc (0 : ℝ) 1, h t = t * (1 - t) * g t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ[X], (∀ t ∈ Icc (0 : ℝ) 1, |g t - ζ.eval t| ≤ ε) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (Polynomial.X * (1 - Polynomial.X) * ζ).eval t - ε * (t * (1 - t)) ≤ h t ∧
          h t ≤ (Polynomial.X * (1 - Polynomial.X) * ζ).eval t + ε * (t * (1 - t)) := by
  obtain ⟨ζ, hζ⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hε
  have hζ' : ∀ t ∈ Icc (0 : ℝ) 1, |g t - ζ.eval t| ≤ ε := fun t ht ↦ by
    rw [abs_sub_comm]
    exact (hζ t ht).le
  refine ⟨ζ, hζ', fun t ht ↦ ?_⟩
  have hs : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have h1 := abs_le.1 (hζ' t ht)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  rw [hhg t ht]
  constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 h1.1), mul_nonneg hs (sub_nonneg.2 h1.2)]

namespace ClosingHypotheses

variable {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}

/-- **(4.154)**, together with the corresponding lower bound which follows from (4.153): by the
monotonicity and the linearity of the trace,
`tr ζ̃(A l) - ε tr s₁(A l) ≤ tr h(A l) ≤ tr ζ̃(A l) + ε tr s₁(A l)` for large `l`. -/
theorem eventually_re_trace_sandwich (H : ClosingHypotheses A N) {h : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t))) {ζ : ℝ[X]} {ε : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      (Polynomial.X * (1 - Polynomial.X) * ζ).eval t - ε * (t * (1 - t)) ≤ h t ∧
        h t ≤ (Polynomial.X * (1 - Polynomial.X) * ζ).eval t + ε * (t * (1 - t))) :
    ∀ᶠ l in atTop,
      (eigenCalculus (A l) fun μ ↦
            (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ : ℝ) : ℂ)).trace.re -
          ε * (eigenCalculus (A l) fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).trace.re ≤
        (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re ∧
      (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re ≤
        (eigenCalculus (A l) fun μ ↦
            (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ : ℝ) : ℂ)).trace.re +
          ε * (eigenCalculus (A l) fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).trace.re := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ζ.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t) := fun t ht ↦
    mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hζt : ∀ t ∈ Icc (0 : ℝ) 1,
      |(Polynomial.X * (1 - Polynomial.X) * ζ).eval t| ≤ M * (t * (1 - t)) ^ (1 : ℝ) := by
    intro t ht
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Real.rpow_one]
    rw [abs_mul, abs_of_nonneg (hs0 t ht), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hM t ht) (hs0 t ht)
  have hs₁ : ∀ t ∈ Icc (0 : ℝ) 1, |t * (1 - t)| ≤ 1 * (t * (1 - t)) ^ (1 : ℝ) := fun t ht ↦ by
    rw [Real.rpow_one, one_mul, abs_of_nonneg (hs0 t ht)]
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ (1 : ℝ) := fun t ht ↦ by
    rw [Real.rpow_one]
    exact hC t ht
  filter_upwards [H.eventually_eSchattenNorm_one_ne_top_ofReal one_pos hζt,
    H.eventually_eSchattenNorm_one_ne_top_ofReal one_pos hs₁,
    H.eventually_eSchattenNorm_one_ne_top_ofReal one_pos hh] with l hl₁ hl₂ hl₃
  have hA := H.isSelfAdjoint l
  have hc := H.isCompactOperator l
  have hb₁ := H.boundedOnEigenvalues_of_abs_le_mul_rpow l zero_le_one hζt
  have hb₂ := H.boundedOnEigenvalues_of_abs_le_mul_rpow l zero_le_one hs₁
  have hb₃ := H.boundedOnEigenvalues_of_abs_le_mul_rpow l zero_le_one hh
  -- the operators `(ζ̃ ± ε s₁)(A l)`
  have hlin : ∀ c : ℝ, (eigenCalculus (A l) fun μ ↦
      (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ + c * (μ * (1 - μ)) : ℝ) : ℂ)).trace.re =
      (eigenCalculus (A l) fun μ ↦
        (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ : ℝ) : ℂ)).trace.re +
        c * (eigenCalculus (A l) fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).trace.re := fun c ↦
    re_trace_eigenCalculus_add_mul hA hc c hb₁ hb₂ hl₁ hl₂
  have hfin : ∀ c : ℝ, (eigenCalculus (A l) fun μ ↦
      (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ + c * (μ * (1 - μ)) : ℝ) : ℂ)).eSchattenNorm
        1 ≠ ∞ ∧ BoundedOnEigenvalues (A l) fun μ ↦
      (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ + c * (μ * (1 - μ)) : ℝ) : ℂ) := by
    intro c
    have hfun : (fun μ ↦
        (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ + c * (μ * (1 - μ)) : ℝ) : ℂ)) =
        (fun μ ↦ (((Polynomial.X * (1 - Polynomial.X) * ζ).eval μ : ℝ) : ℂ)) +
          (c : ℂ) • fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ) := by
      ext μ
      simp
    rw [hfun]
    refine ⟨?_, hb₁.add (hb₂.const_smul _)⟩
    refine eSchattenNorm_one_eigenCalculus_add_ne_top hA hc hb₁ (hb₂.const_smul _) hl₁ ?_
    rw [eigenCalculus_smul hA hc hb₂, eSchattenNorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hl₂
  constructor
  · have h1 := re_trace_eigenCalculus_mono hA hc (hfin (-ε)).2 hb₃ (hfin (-ε)).1 hl₃
      fun μ hμ ↦ by
        have h2 := (hb μ (H.mem_Icc l μ hμ)).1
        linarith
    rw [hlin] at h1
    linarith
  · have h1 := re_trace_eigenCalculus_mono hA hc hb₃ (hfin ε).2 hl₃ (hfin ε).1
      fun μ hμ ↦ (hb μ (H.mem_Icc l μ hμ)).2
    rwa [hlin] at h1

/-- **(4.155)**, together with the corresponding lower bound: by Step (i) for the polynomials `ζ̃`
and `s₁`, `limsup tr h(A l) / N l ≤ I(ζ̃) + ε I(s₁) = I(ζ̃) + ε / π²` and
`liminf tr h(A l) / N l ≥ I(ζ̃) - ε / π²`, in the form: for every `δ > 0`, eventually
`|tr h(A l) - I(ζ̃) N l| ≤ (ε / π² + δ) N l`. -/
theorem eventually_abs_re_trace_sub_le_of_sandwich (H : ClosingHypotheses A N) {h : ℝ → ℝ}
    {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t))) {ζ : ℝ[X]} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      (Polynomial.X * (1 - Polynomial.X) * ζ).eval t - ε * (t * (1 - t)) ≤ h t ∧
        h t ≤ (Polynomial.X * (1 - Polynomial.X) * ζ).eval t + ε * (t * (1 - t)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in atTop, |(eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ (((Polynomial.X * (1 - Polynomial.X) * ζ).eval t : ℝ) : ℂ)).re *
        N l| ≤ (ε / π ^ 2 + δ) * N l := by
  -- Step (i) for `ζ̃` and for `s₁`
  have hζ := H.isLittleO_re_polynomial (p := Polynomial.X * (1 - Polynomial.X) * ζ)
    (by simp) (by simp)
  have hs := H.isLittleO_re_polynomial (p := Polynomial.X * (1 - Polynomial.X)) (by simp)
    (by simp)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    at hs
  rw [re_asymptoticCoeff_ofReal_mul_one_sub] at hs
  have hδ₂ : 0 < δ / (2 * (ε + 1)) := by positivity
  have hεδ : ε * (δ / (2 * (ε + 1))) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  filter_upwards [eventually_abs_sub_le_of_isLittleO H.eventually_pos hζ (half_pos hδ),
    eventually_abs_sub_le_of_isLittleO H.eventually_pos hs hδ₂,
    H.eventually_re_trace_sandwich hC hb, H.eventually_pos] with l h₁ h₂ h₃ hN
  have e₁ := abs_le.1 h₁
  have e₂ := abs_le.1 h₂
  have e₃ := mul_le_mul_of_nonneg_left e₂.2 hε
  have e₄ := mul_le_mul_of_nonneg_left e₂.1 hε
  have e₅ := mul_le_mul_of_nonneg_right hεδ hN.le
  rw [abs_le, div_eq_mul_inv]
  constructor <;> nlinarith [h₃.1, h₃.2]

end ClosingHypotheses

/-- **(4.156)**: if `h = s₁ g` and `|g - ζ| ≤ ε` on `[0, 1]`, then
`|I(h) - I(ζ̃)| = |I(h - ζ̃)| ≤ ε / π²`. -/
theorem abs_re_asymptoticCoeff_sub_le_of_abs_sub_le {h g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hhg : ∀ t ∈ Icc (0 : ℝ) 1, h t = t * (1 - t) * g t)
    {ζ : ℝ[X]} {ε : ℝ} (hε : 0 ≤ ε) (hζ : ∀ t ∈ Icc (0 : ℝ) 1, |g t - ζ.eval t| ≤ ε) :
    |(asymptoticCoeff fun t ↦ (h t : ℂ)).re -
      (asymptoticCoeff fun t ↦ (((Polynomial.X * (1 - Polynomial.X) * ζ).eval t : ℝ) : ℂ)).re| ≤
      ε / π ^ 2 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ζ.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t) := fun t ht ↦
    mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hζt : ∀ t, (Polynomial.X * (1 - Polynomial.X) * ζ).eval t = t * (1 - t) * ζ.eval t := by
    intro t
    simp
  have hhc : ContinuousOn h (Icc 0 1) :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.mul hg).congr hhg
  have hint₁ : IntervalIntegrable (fun t ↦ h t / (t * (1 - t))) volume 0 1 := by
    refine intervalIntegrable_div_mul_one_sub (s := ∅) (C := M) (q := 1) (by simpa using hhc)
      one_pos fun t ht ↦ ?_
    rw [hhg t ht, Real.rpow_one, abs_mul, abs_of_nonneg (hs0 t ht), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hM t ht) (hs0 t ht)
  have hint₂ : IntervalIntegrable
      (fun t ↦ (Polynomial.X * (1 - Polynomial.X) * ζ).eval t / (t * (1 - t))) volume 0 1 := by
    refine intervalIntegrable_div_mul_one_sub (s := ∅) (C := M') (q := 1)
      (by rw [Finset.coe_empty, sdiff_empty]
          exact (Polynomial.X * (1 - Polynomial.X) * ζ).continuous.continuousOn) one_pos
      fun t ht ↦ ?_
    rw [hζt, Real.rpow_one, abs_mul, abs_of_nonneg (hs0 t ht), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hM' t ht) (hs0 t ht)
  have hint₃ : IntervalIntegrable (fun t ↦ ε * (t * (1 - t)) / (t * (1 - t))) volume 0 1 := by
    refine intervalIntegrable_div_mul_one_sub (s := ∅) (C := ε) (q := 1)
      (by rw [Finset.coe_empty, sdiff_empty]
          exact (by fun_prop : Continuous fun t : ℝ ↦ ε * (t * (1 - t))).continuousOn) one_pos
      fun t ht ↦ ?_
    rw [Real.rpow_one, abs_of_nonneg (mul_nonneg hε (hs0 t ht))]
  have h1 := abs_re_asymptoticCoeff_sub_le (e := fun t ↦ ε * (t * (1 - t)))
    (by simpa using hhg 1 (right_mem_Icc.2 zero_le_one)) (by simp) hint₁ hint₂ hint₃
    fun t ht ↦ by
      rw [hhg t ht, hζt, ← mul_sub, abs_mul, abs_of_nonneg (hs0 t ht), mul_comm]
      exact mul_le_mul_of_nonneg_right (hζ t ht) (hs0 t ht)
  have h2 : ∫ t in (0 : ℝ)..1, ε * (t * (1 - t)) / (t * (1 - t)) = ε := by
    have h3 : ∫ t in (0 : ℝ)..1, ε * (t * (1 - t)) / (t * (1 - t)) = ∫ _ in (0 : ℝ)..1, ε := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      have h1 : ∀ᵐ t : ℝ, t ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton 1)
      filter_upwards [h0, h1] with t ht0 ht1 _
      rw [mul_div_assoc, div_self (mul_ne_zero ht0 (sub_ne_zero.2 (Ne.symm ht1))), mul_one]
    rw [h3, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [h2] at h1
  rw [div_eq_mul_inv, mul_comm ε]
  exact h1

namespace ClosingHypotheses

variable {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}

/-- **(4.157)** and **(4.158)**: for a function `h` which is continuous on `[0, 1]`,
differentiable at `0` and at `1` and vanishes at `0` and at `1`, and for every `ε > 0`,
`limsup tr h(A l) / N l ≤ I(h) + 2 ε / π²` and `liminf tr h(A l) / N l ≥ I(h) - 2 ε / π²`, in the
form: for every `δ > 0`, eventually `|tr h(A l) - I(h) N l| ≤ (2 ε / π² + δ) N l`. -/
theorem eventually_abs_re_trace_sub_le_of_differentiableWithinAt (H : ClosingHypotheses A N)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1)) (hd₀ : DifferentiableWithinAt ℝ h (Icc 0 1) 0)
    (hd₁ : DifferentiableWithinAt ℝ h (Icc 0 1) 1) (h₀ : h 0 = 0) (h₁ : h 1 = 0) {ε : ℝ}
    (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in atTop, |(eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ (h t : ℂ)).re * N l| ≤ (2 * ε / π ^ 2 + δ) * N l := by
  obtain ⟨g, hg, hhg⟩ := exists_continuousOn_eq_mul_one_sub_mul hc hd₀ hd₁ h₀ h₁
  obtain ⟨ζ, hζ, hb⟩ := exists_polynomial_mul_one_sub_sandwich hg hhg hε
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ M * (t * (1 - t)) := fun t ht ↦ by
    rw [hhg t ht, abs_mul, abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hM t ht)
      (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
  have hI := abs_re_asymptoticCoeff_sub_le_of_abs_sub_le hg hhg hε.le hζ
  filter_upwards [H.eventually_abs_re_trace_sub_le_of_sandwich hC hε.le hb hδ, H.eventually_pos]
    with l hl hN
  set x := (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re
  set a := (asymptoticCoeff fun t ↦ (h t : ℂ)).re
  set b := (asymptoticCoeff fun t ↦
    (((Polynomial.X * (1 - Polynomial.X) * ζ).eval t : ℝ) : ℂ)).re
  calc |x - a * N l| = |(x - b * N l) - (a - b) * N l| := by ring_nf
    _ ≤ |x - b * N l| + |(a - b) * N l| := abs_sub _ _
    _ = |x - b * N l| + |a - b| * N l := by rw [abs_mul, abs_of_pos hN]
    _ ≤ (ε / π ^ 2 + δ) * N l + ε / π ^ 2 * N l :=
        add_le_add hl (mul_le_mul_of_nonneg_right hI hN.le)
    _ = (2 * ε / π ^ 2 + δ) * N l := by ring

/-- **Step (ii)**: for a function `h` which is continuous on `[0, 1]`, differentiable at `0` and
at `1` and vanishes at `0` and at `1`, `tr h(A l) = I(h) N l + o(N l)`. -/
theorem isLittleO_re_trace_of_differentiableWithinAt (H : ClosingHypotheses A N) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1)) (hd₀ : DifferentiableWithinAt ℝ h (Icc 0 1) 0)
    (hd₁ : DifferentiableWithinAt ℝ h (Icc 0 1) 1) (h₀ : h 0 = 0) (h₁ : h 1 = 0) :
    (fun l ↦ (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ (h t : ℂ)).re * N l) =o[atTop] N := by
  refine isLittleO_of_eventually_abs_sub_le H.eventually_pos fun δ hδ ↦ ?_
  have h1 := H.eventually_abs_re_trace_sub_le_of_differentiableWithinAt hc hd₀ hd₁ h₀ h₁
    (ε := δ * π ^ 2 / 4) (by positivity) (half_pos hδ)
  have h2 : 2 * (δ * π ^ 2 / 4) / π ^ 2 + δ / 2 = δ := by
    field_simp
    ring
  rwa [h2] at h1

end ClosingHypotheses

/-! ### Step (iii): functions which are Hölder continuous at the endpoints -/

/-- The constant in a bound `|h t| ≤ C (t (1 - t)) ^ q` on `[0, 1]` is non-negative. -/
private theorem nonneg_of_abs_le_mul_rpow {h : ℝ → ℝ} {C q : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) : 0 ≤ C := by
  have h2 : 0 < ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  exact nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hC (1 / 2) ⟨by norm_num, by norm_num⟩)) h2

/-- A function with a bound `|h t| ≤ C (t (1 - t)) ^ q` on `[0, 1]`, `q > 0`, vanishes at `0` and
at `1`. -/
private theorem eq_zero_of_abs_le_mul_rpow {h : ℝ → ℝ} {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) : h 0 = 0 ∧ h 1 = 0 := by
  have h0 := hC 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hC 1 (right_mem_Icc.2 zero_le_one)
  rw [zero_mul, Real.zero_rpow hq.ne', mul_zero] at h0
  rw [sub_self, mul_zero, Real.zero_rpow hq.ne', mul_zero] at h1
  exact ⟨abs_nonpos_iff.1 h0, abs_nonpos_iff.1 h1⟩

/-- **(4.160)**: for `0 < ε ≤ 1 / 2` there is a smooth function `ζ_ε` with `0 ≤ ζ_ε ≤ 1` which is
equal to `1` on `[0, ε / 2] ∪ [1 - ε / 2, 1]` and to `0` on `[ε, 1 - ε]`. -/
theorem exists_contDiff_cutoff_endpoints {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
      (∀ t ∈ Icc 0 (ε / 2) ∪ Icc (1 - ε / 2) 1, ζ t = 1) ∧ ∀ t ∈ Icc ε (1 - ε), ζ t = 0 := by
  have hε' : 0 < ε / 2 := half_pos hε
  have h1 : ∀ t, ε ≤ t → Real.smoothTransition ((ε - t) / (ε / 2)) = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε'.le)
  have h2 : ∀ t, t ≤ 1 - ε → Real.smoothTransition ((t - (1 - ε)) / (ε / 2)) = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε'.le)
  refine ⟨fun t ↦ Real.smoothTransition ((ε - t) / (ε / 2)) +
    Real.smoothTransition ((t - (1 - ε)) / (ε / 2)), ?_, fun t ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).add
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  · dsimp only
    rcases le_or_gt ε t with ht | ht
    · rw [h1 t ht, zero_add]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [h2 t (by linarith), add_zero]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · dsimp only
    rcases ht with ht | ht
    · rw [h2 t (by linarith [ht.2]), add_zero]
      exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε']; linarith [ht.2])
    · rw [h1 t (by linarith [ht.1]), zero_add]
      exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε']; linarith [ht.1])
  · dsimp only
    rw [h1 t ht.1, h2 t ht.2, add_zero]

/-- **(4.161)**: with `r = q / 2`,
`|(ζ_ε h)(λ)| ≤ C (λ (1 - λ)) ^ q ζ_ε(λ) ≤ C ε ^ r (λ (1 - λ)) ^ r` for `λ ∈ [0, 1]`, if
`|h| ≤ C s₁ ^ q` on `[0, 1]`, `0 ≤ ζ_ε ≤ 1` and `ζ_ε = 0` on `[ε, 1 - ε]`. -/
theorem abs_cutoff_mul_le_mul_rpow {h ζ : ℝ → ℝ} {C q ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) (hζ : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1)
    (hζ0 : ∀ t ∈ Icc ε (1 - ε), ζ t = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |ζ t * h t| ≤ C * (t * (1 - t)) ^ q * ζ t ∧
      C * (t * (1 - t)) ^ q * ζ t ≤ C * ε ^ (q / 2) * (t * (1 - t)) ^ (q / 2) := by
  have hC0 := nonneg_of_abs_le_mul_rpow hC
  have hs0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (hζ t).1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t ht) (hζ t).1
  · by_cases hζt : ζ t = 0
    · rw [hζt, mul_zero]
      positivity
    -- on the support of `ζ_ε`, `t (1 - t) ≤ ε`
    have hsε : t * (1 - t) ≤ ε := by
      by_contra hcon
      refine hζt (hζ0 t ⟨?_, ?_⟩) <;> nlinarith [ht.1, ht.2]
    have hsplit : (t * (1 - t)) ^ q = (t * (1 - t)) ^ (q / 2) * (t * (1 - t)) ^ (q / 2) := by
      rw [← Real.rpow_add' hs0 (by positivity), add_halves]
    calc C * (t * (1 - t)) ^ q * ζ t ≤ C * (t * (1 - t)) ^ q * 1 :=
          mul_le_mul_of_nonneg_left (hζ t).2 (by positivity)
      _ = C * ((t * (1 - t)) ^ (q / 2) * (t * (1 - t)) ^ (q / 2)) := by rw [mul_one, hsplit]
      _ ≤ C * (ε ^ (q / 2) * (t * (1 - t)) ^ (q / 2)) := by
          gcongr
      _ = C * ε ^ (q / 2) * (t * (1 - t)) ^ (q / 2) := by ring

section Operator

variable {A : E →L[ℂ] E}

/-- **(4.162)**, in the form corrected by the erratum (Section 1.3.4): with `r = q / 2`,
`‖(ζ_ε h)(A)‖₁ ≤ C ε ^ r ‖s₁(A)‖_r ^ r` for an operator `A` with eigenvalues in `[0, 1]`. The
last equality of the printed (4.162) is replaced by the bound (E21) for `‖s₁(A)‖_r ^ r`. -/
theorem eSchattenNorm_one_eigenCalculus_cutoff_mul_le (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator A)
    (hmem : ∀ μ : ℝ, HasEigenvalue (A : End ℂ E) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1) {h ζ : ℝ → ℝ}
    {C q ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) (hζ : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1)
    (hζ0 : ∀ t ∈ Icc ε (1 - ε), ζ t = 0) :
    (eigenCalculus A fun μ ↦ ((ζ μ * h μ : ℝ) : ℂ)).eSchattenNorm 1 ≤
      ENNReal.ofReal (C * ε ^ (q / 2)) *
        (eigenCalculus A fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).eSchattenNorm
          (ENNReal.ofReal (q / 2)) ^ (q / 2) := by
  refine eSchattenNorm_one_eigenCalculus_le_of_norm_le hA hc hmem (half_pos hq) fun t ht ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_cutoff_mul_le_mul_rpow hq hε hC hζ hζ0 ht
  exact h1.1.trans h1.2

end Operator

namespace ClosingHypotheses

variable {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}

/-- **(4.163)**, with the bound (E21) of the erratum in place of Theorem 4.3.1: with `r = q / 2`
there is a constant `K` such that for every `ε > 0` and every function `ζ_ε` with
`0 ≤ ζ_ε ≤ 1` which vanishes on `[ε, 1 - ε]`, `|tr (ζ_ε h)(A l)| ≤ K ε ^ r N l` for large `l`. -/
theorem exists_eventually_norm_trace_cutoff_mul_le (H : ClosingHypotheses A N) {h : ℝ → ℝ}
    {C q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ → ℝ, (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) →
      (∀ t ∈ Icc ε (1 - ε), ζ t = 0) → ∀ᶠ l in atTop,
        ‖(eigenCalculus (A l) fun μ ↦ ((ζ μ * h μ : ℝ) : ℂ)).trace‖ ≤ K * ε ^ (q / 2) * N l := by
  have hC0 := nonneg_of_abs_le_mul_rpow hC
  obtain ⟨K₀, hK₀⟩ := H.exists_eSchattenNorm_rpow_le (q / 2) (half_pos hq) (by linarith)
  refine ⟨C * max K₀ 0, mul_nonneg hC0 (le_max_right _ _), fun ε hε ζ hζ hζ0 ↦ ?_⟩
  filter_upwards [hK₀, H.eventually_pos] with l hl hN
  have hCε : 0 ≤ C * ε ^ (q / 2) := mul_nonneg hC0 (Real.rpow_nonneg hε.le _)
  have h1 := eSchattenNorm_one_eigenCalculus_cutoff_mul_le (H.isSelfAdjoint l)
    (H.isCompactOperator l) (H.mem_Icc l) hq hε hC hζ hζ0
  have h2 : ENNReal.ofReal (K₀ * N l) ≤ ENNReal.ofReal (max K₀ 0 * N l) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hN.le)
  have h3 : ‖(eigenCalculus (A l) fun μ ↦ ((ζ μ * h μ : ℝ) : ℂ)).trace‖ₑ ≤
      ENNReal.ofReal (C * max K₀ 0 * ε ^ (q / 2) * N l) := by
    refine (eNorm_trace_le _).trans (h1.trans ?_)
    rw [show C * max K₀ 0 * ε ^ (q / 2) * N l = C * ε ^ (q / 2) * (max K₀ 0 * N l) by ring,
      ENNReal.ofReal_mul hCε]
    exact mul_le_mul_right (hl.trans h2) _
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- A function which vanishes near `x` within `s` is differentiable at `x` within `s`. -/
private theorem differentiableWithinAt_of_eventuallyEq_zero {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : f =ᶠ[𝓝[s] x] fun _ ↦ 0) (hx : f x = 0) : DifferentiableWithinAt ℝ f s x :=
  ((hasDerivWithinAt_const x s (0 : ℝ)).congr_of_eventuallyEq hf hx).differentiableWithinAt

/-- **(4.164)**: the function `g_ε = (1 - ζ_ε) h` vanishes in a neighbourhood of `0` and of `1`,
hence it is differentiable at `0` and at `1`, and Step (ii) gives
`tr g_ε(A l) = I(g_ε) N l + o(N l)`. -/
theorem isLittleO_re_trace_one_sub_cutoff_mul (H : ClosingHypotheses A N) {h ζ : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1)) {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) {ε : ℝ} (hε : 0 < ε)
    (hζc : Continuous ζ) (hζ1 : ∀ t ∈ Icc 0 (ε / 2) ∪ Icc (1 - ε / 2) 1, ζ t = 1) :
    (fun l ↦ (eigenCalculus (A l) fun μ ↦ (((1 - ζ μ) * h μ : ℝ) : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ (((1 - ζ t) * h t : ℝ) : ℂ)).re * N l) =o[atTop] N := by
  obtain ⟨h₀, h₁⟩ := eq_zero_of_abs_le_mul_rpow hq hC
  refine H.isLittleO_re_trace_of_differentiableWithinAt (h := fun t ↦ (1 - ζ t) * h t)
    ((continuous_const.sub hζc).continuousOn.mul hc) ?_ ?_ (by simp [h₀]) (by simp [h₁])
  · refine differentiableWithinAt_of_eventuallyEq_zero ?_ (by simp [h₀])
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hε))] with t ht ht'
    rw [hζ1 t (Or.inl ⟨ht.1, le_of_lt ht'⟩), sub_self, zero_mul]
  · refine differentiableWithinAt_of_eventuallyEq_zero ?_ (by simp [h₁])
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - ε / 2 < 1 by linarith))] with t ht ht'
    rw [hζ1 t (Or.inr ⟨le_of_lt ht', ht.2⟩), sub_self, zero_mul]

end ClosingHypotheses

/-- On `[0, 1]`, `(t (1 - t)) ^ q / (t (1 - t)) = t ^ (q - 1) (1 - t) ^ (q - 1)` for `q ≠ 1`. -/
private theorem mul_one_sub_rpow_div_eq {q t : ℝ} (hq1 : q ≠ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (t * (1 - t)) ^ q / (t * (1 - t)) = t ^ (q - 1) * (1 - t) ^ (q - 1) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.2 hq1
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simp [Real.zero_rpow hq1']
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1]
    simp [Real.zero_rpow hq1']
  rw [← Real.rpow_sub_one (mul_pos h0 (sub_pos.2 h1)).ne' q,
    Real.mul_rpow h0.le (sub_pos.2 h1).le]

/-- The function `t ^ (q - 1) (1 - t) ^ (q - 1)` is integrable on `[0, 1]` for `0 < q < 1`. -/
private theorem intervalIntegrable_rpow_sub_one_mul {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1) * (1 - t) ^ (q - 1)) volume 0 1 :=
  (intervalIntegrable_mul_one_sub_rpow_div hq).congr fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    exact mul_one_sub_rpow_div_eq hq1.ne (Ioc_subset_Icc_self ht)

/-- **(4.165)**, first inequality: the asymptotic coefficients of `g_ε = (1 - ζ_ε) h` and `h`
satisfy `|I(g_ε) - I(h)| ≤ C ∫₀^ε t^(q-1) (1-t)^(q-1) dt + C ∫_{1-ε}^1 t^(q-1) (1-t)^(q-1) dt`,
here with the constant `π⁻² C`, if `|h| ≤ C s₁ ^ q` on `[0, 1]`. -/
theorem abs_re_asymptoticCoeff_one_sub_cutoff_mul_sub_le {h ζ : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1)) {C q ε : ℝ} (hq : 0 < q) (hq1 : q < 1) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q)
    (hζc : Continuous ζ) (hζ : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) (hζ0 : ∀ t ∈ Icc ε (1 - ε), ζ t = 0) :
    |(asymptoticCoeff fun t ↦ (((1 - ζ t) * h t : ℝ) : ℂ)).re -
        (asymptoticCoeff fun t ↦ (h t : ℂ)).re| ≤
      (π ^ 2)⁻¹ * C * ((∫ t in (0 : ℝ)..ε, t ^ (q - 1) * (1 - t) ^ (q - 1)) +
        ∫ t in (1 - ε)..1, t ^ (q - 1) * (1 - t) ^ (q - 1)) := by
  have hC0 := nonneg_of_abs_le_mul_rpow hC
  obtain ⟨h₀, h₁⟩ := eq_zero_of_abs_le_mul_rpow hq hC
  have hs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t) := fun t ht ↦
    mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hwc : Continuous fun t : ℝ ↦ (t * (1 - t)) ^ q :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hq.le
  have hec : Continuous fun t ↦ C * (t * (1 - t)) ^ q * ζ t :=
    (continuous_const.mul hwc).mul hζc
  have heC : ∀ t ∈ Icc (0 : ℝ) 1, |C * (t * (1 - t)) ^ q * ζ t| ≤ C * (t * (1 - t)) ^ q := by
    intro t ht
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (hs0 t ht) _)) (hζ t).1)]
    exact mul_le_of_le_one_right (mul_nonneg hC0 (Real.rpow_nonneg (hs0 t ht) _)) (hζ t).2
  have hgC : ∀ t ∈ Icc (0 : ℝ) 1, |(1 - ζ t) * h t| ≤ C * (t * (1 - t)) ^ q := by
    intro t ht
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hζ t).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hζ t).1])).trans (hC t ht)
  have hint₁ := intervalIntegrable_div_mul_one_sub (s := ∅) (g := fun t ↦ (1 - ζ t) * h t)
    (by rw [Finset.coe_empty, sdiff_empty]; exact (continuous_const.sub hζc).continuousOn.mul hc)
    hq hgC
  have hint₂ := intervalIntegrable_div_mul_one_sub (s := ∅) (g := h)
    (by rw [Finset.coe_empty, sdiff_empty]; exact hc) hq hC
  have hint₃ := intervalIntegrable_div_mul_one_sub (s := ∅)
    (g := fun t ↦ C * (t * (1 - t)) ^ q * ζ t)
    (by rw [Finset.coe_empty, sdiff_empty]; exact hec.continuousOn) hq heC
  have h1 := abs_re_asymptoticCoeff_sub_le (g₁ := fun t ↦ (1 - ζ t) * h t) (g₂ := h)
    (e := fun t ↦ C * (t * (1 - t)) ^ q * ζ t) (by simp [h₁]) h₁ hint₁ hint₂ hint₃
    fun t ht ↦ by
      have h2 : (1 - ζ t) * h t - h t = -(ζ t * h t) := by ring
      rw [h2, abs_neg]
      exact (abs_cutoff_mul_le_mul_rpow hq hε hC hζ hζ0 ht).1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- split the integral over `[0, 1]` at `ε` and `1 - ε`
  have hε1 : ε ≤ 1 - ε := by linarith
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t ↦ C * (t * (1 - t)) ^ q * ζ t / (t * (1 - t))) volume a b :=
    fun a b ha hab hb ↦ hint₃.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb)
  have hfi := intervalIntegrable_rpow_sub_one_mul hq hq1
  have hfsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1) * (1 - t) ^ (q - 1)) volume a b :=
    fun a b ha hab hb ↦ hfi.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb)
  -- the integrand is bounded by `C t ^ (q - 1) (1 - t) ^ (q - 1)` and vanishes on `[ε, 1 - ε]`
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, C * (t * (1 - t)) ^ q * ζ t / (t * (1 - t)) ≤
      C * (t ^ (q - 1) * (1 - t) ^ (q - 1)) := by
    intro t ht
    rw [← mul_one_sub_rpow_div_eq hq1.ne ht]
    have h2 : 0 ≤ C * ((t * (1 - t)) ^ q / (t * (1 - t))) :=
      mul_nonneg hC0 (div_nonneg (Real.rpow_nonneg (hs0 t ht) _) (hs0 t ht))
    calc C * (t * (1 - t)) ^ q * ζ t / (t * (1 - t))
        = C * ((t * (1 - t)) ^ q / (t * (1 - t))) * ζ t := by ring
      _ ≤ C * ((t * (1 - t)) ^ q / (t * (1 - t))) * 1 :=
          mul_le_mul_of_nonneg_left (hζ t).2 h2
      _ = C * ((t * (1 - t)) ^ q / (t * (1 - t))) := mul_one _
  have hmid : ∫ t in ε..(1 - ε), C * (t * (1 - t)) ^ q * ζ t / (t * (1 - t)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := ε) (b := 1 - ε) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hε1] at ht
    simp [hζ0 t ht]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub 0 ε le_rfl hε.le (by linarith))
      (hsub ε 1 hε.le (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub ε (1 - ε) hε.le hε1 (by linarith))
      (hsub (1 - ε) 1 (by linarith) (by linarith) le_rfl), hmid, zero_add, mul_add,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine add_le_add ?_ ?_
  · exact intervalIntegral.integral_mono_on hε.le (hsub 0 ε le_rfl hε.le (by linarith))
      ((hfsub 0 ε le_rfl hε.le (by linarith)).const_mul C)
      fun t ht ↦ hpt t ⟨ht.1, by linarith [ht.2]⟩
  · exact intervalIntegral.integral_mono_on (by linarith)
      (hsub (1 - ε) 1 (by linarith) (by linarith) le_rfl)
      ((hfsub (1 - ε) 1 (by linarith) (by linarith) le_rfl).const_mul C)
      fun t ht ↦ hpt t ⟨by linarith [ht.1], ht.2⟩

/-- **(4.165)**, second inequality: for `0 < q < 1` and `0 < ε ≤ 1 / 2`,
`∫₀^ε t^(q-1) (1-t)^(q-1) dt + ∫_{1-ε}^1 t^(q-1) (1-t)^(q-1) dt ≤ 2 · 2^(1-q) ε^q / q`. -/
theorem integral_rpow_sub_one_mul_add_integral_le {q ε : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..ε, t ^ (q - 1) * (1 - t) ^ (q - 1)) +
        (∫ t in (1 - ε)..1, t ^ (q - 1) * (1 - t) ^ (q - 1)) ≤ 2 * 2 ^ (1 - q) / q * ε ^ q := by
  -- the substitution `t ↦ 1 - t`
  have hsymm : ∫ t in (1 - ε)..1, t ^ (q - 1) * (1 - t) ^ (q - 1) =
      ∫ t in (0 : ℝ)..ε, t ^ (q - 1) * (1 - t) ^ (q - 1) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := ε)
      (fun t : ℝ ↦ t ^ (q - 1) * (1 - t) ^ (q - 1)) 1
    simp only [sub_zero, sub_sub_cancel] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hsymm]
  -- `(1 - t) ^ (q - 1) ≤ 2 ^ (1 - q)` for `t ≤ 1 / 2`
  have hbound : ∀ t ∈ Icc (0 : ℝ) ε,
      t ^ (q - 1) * (1 - t) ^ (q - 1) ≤ 2 ^ (1 - q) * t ^ (q - 1) := by
    intro t ht
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.1 _)
    calc (1 - t) ^ (q - 1) ≤ (1 / 2) ^ (q - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [ht.2]) (by linarith)
      _ = 2 ^ (1 - q) := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint' : IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1) * (1 - t) ^ (q - 1)) volume 0 ε :=
    (intervalIntegrable_rpow_sub_one_mul hq hq1).mono_set (by
      rw [uIcc_of_le hε.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by linarith))
  have h1 := intervalIntegral.integral_mono_on hε.le hint' (hint.const_mul (2 ^ (1 - q))) hbound
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hq.ne', sub_zero] at h1
  calc _ = 2 * ∫ t in (0 : ℝ)..ε, t ^ (q - 1) * (1 - t) ^ (q - 1) := by ring
    _ ≤ 2 * (2 ^ (1 - q) * (ε ^ q / q)) := by gcongr
    _ = 2 * 2 ^ (1 - q) / q * ε ^ q := by ring

/-- For `r > 0` and `δ > 0` there is `ε ∈ (0, 1 / 2]` with `K ε ^ r ≤ δ`. -/
private theorem exists_pos_le_half_mul_rpow_le (K : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ K * ε ^ r ≤ δ := by
  have ht : Tendsto (fun x : ℝ ↦ K * x ^ r) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuous_rpow_const hr.le).tendsto 0).const_mul K
    rw [Real.zero_rpow hr.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε1, hε2⟩ := ((ht.eventually (gt_mem_nhds hδ)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  exact ⟨ε, hε2.1, hε2.2.le, hε1.le⟩

namespace ClosingHypotheses

variable {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}

/-- **(4.166)**: let `h` be continuous on `[0, 1]` with `|h| ≤ C s₁ ^ q` on `[0, 1]`, `0 < q < 1`,
and `r = q / 2`. Then there is a constant `K` such that for every `ε ∈ (0, 1 / 2]`,
`limsup |tr h(A l) / N l - I(h)| ≤ C ε ^ r + C ε ^ q ≤ K ε ^ r`, in the form: for every `δ > 0`,
eventually `|tr h(A l) - I(h) N l| ≤ (K ε ^ r + δ) N l`. The proof combines (4.163), (4.164) and
(4.165). -/
theorem exists_eventually_abs_re_trace_sub_le_of_continuousOn (H : ClosingHypotheses A N)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1)) {C q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → ∀ᶠ l in atTop,
      |(eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
        (asymptoticCoeff fun t ↦ (h t : ℂ)).re * N l| ≤ (K * ε ^ (q / 2) + δ) * N l := by
  have hC0 := nonneg_of_abs_le_mul_rpow hC
  obtain ⟨K₁, hK₁, hK⟩ := H.exists_eventually_norm_trace_cutoff_mul_le hq hq1 hC
  set K₂ : ℝ := (π ^ 2)⁻¹ * C * (2 * 2 ^ (1 - q) / q) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂0, fun ε hε hε2 δ hδ ↦ ?_⟩
  obtain ⟨ζ, hζs, hζ, hζ1, hζ0⟩ := exists_contDiff_cutoff_endpoints hε hε2
  have hζc : Continuous ζ := hζs.continuous
  -- (4.165)
  have hI : |(asymptoticCoeff fun t ↦ (((1 - ζ t) * h t : ℝ) : ℂ)).re -
      (asymptoticCoeff fun t ↦ (h t : ℂ)).re| ≤ K₂ * ε ^ q := by
    refine (abs_re_asymptoticCoeff_one_sub_cutoff_mul_sub_le hc hq hq1 hε hε2 hC hζc hζ
      hζ0).trans ?_
    calc _ ≤ (π ^ 2)⁻¹ * C * (2 * 2 ^ (1 - q) / q * ε ^ q) :=
          mul_le_mul_of_nonneg_left (integral_rpow_sub_one_mul_add_integral_le hq hq1 hε hε2)
            (mul_nonneg (inv_nonneg.2 (sq_nonneg π)) hC0)
      _ = K₂ * ε ^ q := by
          rw [hK₂]
          ring
  have hεq : ε ^ q ≤ ε ^ (q / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hε (by linarith) (by linarith)
  -- the bounds for `ζ_ε h` and `g_ε = (1 - ζ_ε) h`
  have hζC : ∀ t ∈ Icc (0 : ℝ) 1, |ζ t * h t| ≤ C * (t * (1 - t)) ^ q := fun t ht ↦
    (abs_cutoff_mul_le_mul_rpow hq hε hC hζ hζ0 ht).1.trans (mul_le_of_le_one_right
      (mul_nonneg hC0 (Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) _)) (hζ t).2)
  have hgC : ∀ t ∈ Icc (0 : ℝ) 1, |(1 - ζ t) * h t| ≤ C * (t * (1 - t)) ^ q := by
    intro t ht
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hζ t).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hζ t).1])).trans (hC t ht)
  filter_upwards [hK ε hε ζ hζ hζ0, eventually_abs_sub_le_of_isLittleO H.eventually_pos
      (H.isLittleO_re_trace_one_sub_cutoff_mul hc hq hC hε hζc hζ1) hδ,
    H.eventually_eSchattenNorm_one_ne_top_ofReal hq hζC,
    H.eventually_eSchattenNorm_one_ne_top_ofReal hq hgC, H.eventually_pos]
    with l h₁ h₂ h₃ h₄ hN
  -- linearity: `tr h(A l) = tr (ζ_ε h)(A l) + tr g_ε(A l)`
  have hsplit := re_trace_eigenCalculus_add_mul (H.isSelfAdjoint l) (H.isCompactOperator l) 1
    (H.boundedOnEigenvalues_of_abs_le_mul_rpow l hq.le hζC)
    (H.boundedOnEigenvalues_of_abs_le_mul_rpow l hq.le hgC) h₃ h₄
  have hfun : (fun μ ↦ ((ζ μ * h μ + 1 * ((1 - ζ μ) * h μ) : ℝ) : ℂ)) = fun μ ↦ (h μ : ℂ) := by
    ext μ
    congr 1
    ring
  rw [hfun, one_mul] at hsplit
  set T := (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re
  set T₁ := (eigenCalculus (A l) fun μ ↦ ((ζ μ * h μ : ℝ) : ℂ)).trace
  set T₂ := (eigenCalculus (A l) fun μ ↦ (((1 - ζ μ) * h μ : ℝ) : ℂ)).trace.re
  set I := (asymptoticCoeff fun t ↦ (h t : ℂ)).re
  set Ig := (asymptoticCoeff fun t ↦ (((1 - ζ t) * h t : ℝ) : ℂ)).re
  calc |T - I * N l| = |T₁.re + (T₂ - Ig * N l) + (Ig - I) * N l| := by
        rw [hsplit]
        ring_nf
    _ ≤ |T₁.re| + |T₂ - Ig * N l| + |(Ig - I) * N l| := abs_add_three _ _ _
    _ ≤ K₁ * ε ^ (q / 2) * N l + δ * N l + K₂ * ε ^ q * N l := by
        rw [abs_mul _ (N l), abs_of_pos hN]
        gcongr
        exact (Complex.abs_re_le_norm T₁).trans h₁
    _ ≤ K₁ * ε ^ (q / 2) * N l + δ * N l + K₂ * ε ^ (q / 2) * N l := by gcongr
    _ = ((K₁ + K₂) * ε ^ (q / 2) + δ) * N l := by ring

/-- **Step (iii)**: for a function `h` which is continuous on `[0, 1]` and satisfies the Hölder
bound (4.159), `|h| ≤ C s₁ ^ q` on `[0, 1]` with `0 < q < 1`,
`tr h(A l) = I(h) N l + o(N l)`. -/
theorem isLittleO_re_trace_of_continuousOn (H : ClosingHypotheses A N) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1)) {C q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    (fun l ↦ (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ (h t : ℂ)).re * N l) =o[atTop] N := by
  obtain ⟨K, -, hK⟩ := H.exists_eventually_abs_re_trace_sub_le_of_continuousOn hc hq hq1 hC
  refine isLittleO_of_eventually_abs_sub_le H.eventually_pos fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hε2, hKε⟩ := exists_pos_le_half_mul_rpow_le K (half_pos hq) (half_pos hδ)
  filter_upwards [hK ε hε hε2 (δ / 2) (half_pos hδ), H.eventually_pos] with l hl hN
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) hN.le)

end ClosingHypotheses

/-! ### Step (iv): piecewise continuous functions -/

/-- A function with `|h| ≤ C s₁ ^ q` on `[0, 1]`, `q > 0`, is continuous within `[0, 1]` at `0` and
at `1`. -/
private theorem continuousWithinAt_of_abs_le_mul_rpow {h : ℝ → ℝ} {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    ContinuousWithinAt h (Icc 0 1) x := by
  obtain ⟨h₀, h₁⟩ := eq_zero_of_abs_le_mul_rpow hq hC
  have hhx : h x = 0 := by rcases hx with rfl | rfl <;> assumption
  have hwx : C * (x * (1 - x)) ^ q = 0 := by
    rcases hx with rfl | rfl <;> simp [Real.zero_rpow hq.ne']
  have hw : Tendsto (fun t : ℝ ↦ C * (t * (1 - t)) ^ q) (𝓝[Icc 0 1] x) (𝓝 0) := by
    rw [← hwx]
    exact ((continuous_const.mul (Continuous.rpow_const (by fun_prop)
      fun _ ↦ Or.inr hq.le)).tendsto x).mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, hhx]
  refine squeeze_zero_norm' ?_ hw
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs]
  exact hC t ht

/-- If `h` is continuous on `[0, 1]` up to a finite set `s` and continuous within `[0, 1]` at `0`
and at `1`, then it is continuous on `[0, 1]` up to the points of `s` in `(0, 1)`. -/
private theorem continuousOn_sdiff_filter_mem_Ioo {h : ℝ → ℝ} {s : Finset ℝ}
    (hc : ContinuousOn h (Icc 0 1 \ s)) (h₀ : ContinuousWithinAt h (Icc 0 1) 0)
    (h₁ : ContinuousWithinAt h (Icc 0 1) 1) :
    ContinuousOn h (Icc 0 1 \ (s.filter (· ∈ Ioo (0 : ℝ) 1) : Finset ℝ)) := by
  intro t ht
  have ht' : t ∉ s.filter (· ∈ Ioo (0 : ℝ) 1) := ht.2
  rw [Finset.mem_filter, not_and] at ht'
  by_cases hts : t ∈ s
  · have h2 : t = 0 ∨ t = 1 := by
      by_contra hcon
      rw [not_or] at hcon
      exact ht' hts ⟨lt_of_le_of_ne ht.1.1 (Ne.symm hcon.1), lt_of_le_of_ne ht.1.2 hcon.2⟩
    rcases h2 with rfl | rfl
    · exact h₀.mono sdiff_subset
    · exact h₁.mono sdiff_subset
  · refine (hc t ⟨ht.1, hts⟩).mono_of_mem_nhdsWithin ?_
    have hopen : ((s : Set ℝ))ᶜ ∈ 𝓝 t := s.finite_toSet.isClosed.isOpen_compl.mem_nhds hts
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with x hx hx'
    exact ⟨hx.1, hx'⟩

/-- For a finite subset `s` of `(0, 1)` there is `δ ∈ (0, 1 / 8]` with `s ⊆ [3δ, 1 - 3δ]`. -/
private theorem exists_pos_forall_mem_Icc {s : Finset ℝ} (hs : ∀ a ∈ s, a ∈ Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ a ∈ s, 3 * δ ≤ a ∧ a ≤ 1 - 3 * δ := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ s, 3 * δ ≤ a ∧ a ≤ 1 - 3 * δ := by
    refine (eventually_all_finset s).2 fun a ha ↦ ?_
    have ha' := hs a ha
    have hpos : 0 < min a (1 - a) / 3 := by
      have := ha'.1
      have := ha'.2
      positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with δ hδ
    have hδ' : δ < min a (1 - a) / 3 := hδ
    have e1 := min_le_left a (1 - a)
    have e2 := min_le_right a (1 - a)
    constructor <;> linarith
  obtain ⟨δ, hδ1, hδ2⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  exact ⟨δ, hδ2.1, hδ2.2.le, hδ1⟩

/-- **Step (iv)**, the construction of the functions `h₁` and `h₂`: let `h` be continuous on
`[0, 1]` up to finitely many points and satisfy `|h| ≤ C s₁ ^ q` on `[0, 1]` for some `q > 0`
(piecewise continuity and Hölder continuity at `0` and `1`). Then there is `δ ∈ (0, 1 / 2)` such
that `h` is continuous on `[0, 2δ] ∪ [1 - 2δ, 1]`, and for every `ε > 0` there are functions
`h₁`, `h₂` which are continuous on `[0, 1]` and satisfy a bound `|h_i| ≤ C' s₁ ^ q` (so that they
belong to the test function space and vanish at `0` and `1`), such that
(1) `h = h₁ = h₂` on `[0, 2δ] ∪ [1 - 2δ, 1]`, (2) `h₁ ≤ h ≤ h₂` on `[0, 1]`, and
(3) `‖h₁ - h₂‖_{L¹} < ε`. The thesis asserts the existence of these functions; here
`h₁ = (1 - χ) h - C χ` and `h₂ = (1 - χ) h + C χ`, where `χ` is a continuous function with values
in `[0, 1]` which is equal to `1` at the points of discontinuity of `h` and vanishes outside small
neighbourhoods of them. -/
theorem exists_continuousOn_sandwich_of_continuousOn_sdiff {h : ℝ → ℝ} {s : Finset ℝ}
    (hc : ContinuousOn h (Icc 0 1 \ s)) {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ContinuousOn h (Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1) ∧
      ∃ C' : ℝ, ∀ ε : ℝ, 0 < ε → ∃ h₁ h₂ : ℝ → ℝ,
        ContinuousOn h₁ (Icc 0 1) ∧ ContinuousOn h₂ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, |h₁ t| ≤ C' * (t * (1 - t)) ^ q ∧
          |h₂ t| ≤ C' * (t * (1 - t)) ^ q) ∧
        (∀ t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1, h₁ t = h t ∧ h₂ t = h t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h₁ t ≤ h t ∧ h t ≤ h₂ t) ∧
        ∫ t in (0 : ℝ)..1, |h₁ t - h₂ t| < ε := by
  have hC0 := nonneg_of_abs_le_mul_rpow hC
  have hs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t) := fun t ht ↦
    mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C := fun t ht ↦ (hC t ht).trans
    (mul_le_of_le_one_right hC0 (Real.rpow_le_one (hs0 t ht) (by nlinarith [ht.1, ht.2]) hq.le))
  -- the points of discontinuity in `(0, 1)` and the number `δ`
  set s' : Finset ℝ := s.filter (· ∈ Ioo (0 : ℝ) 1) with hs'
  have hcs' : ContinuousOn h (Icc 0 1 \ s') := continuousOn_sdiff_filter_mem_Ioo hc
    (continuousWithinAt_of_abs_le_mul_rpow hq hC (Or.inl rfl))
    (continuousWithinAt_of_abs_le_mul_rpow hq hC (Or.inr rfl))
  have hs'mem : ∀ a ∈ s', a ∈ Ioo (0 : ℝ) 1 := fun a ha ↦ (Finset.mem_filter.1 ha).2
  obtain ⟨δ, hδ, hδ8, hδs⟩ := exists_pos_forall_mem_Icc hs'mem
  -- the end pieces `[0, 2δ] ∪ [1 - 2δ, 1]` and their distance to `s'`
  have hend : ∀ t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1, ∀ a ∈ s', δ ≤ |t - a| := by
    intro t ht a ha
    have h1 := hδs a ha
    rcases ht with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.2]
    · rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
  have hendIcc : Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rintro t (ht | ht)
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], ht.2⟩
  refine ⟨δ, hδ, by linarith, hcs'.mono fun t ht ↦ ⟨hendIcc ht, fun hts ↦ ?_⟩, ?_⟩
  · have h1 := hend t ht t hts
    rw [sub_self, abs_zero] at h1
    linarith
  -- on the middle piece, `t (1 - t) ≥ σ = 2δ (1 - 2δ)`
  set σ : ℝ := 2 * δ * (1 - 2 * δ) with hσ
  have hσ0 : 0 < σ := mul_pos (by linarith) (by linarith)
  refine ⟨C + C / σ ^ q, fun ε hε ↦ ?_⟩
  -- the cut-off functions `χ n`, equal to `1` on `s'` and supported near `s'`
  set χ : ℕ → ℝ → ℝ := fun n t ↦ min 1 (∑ a ∈ s', max 0 (1 - |t - a| * (n + 1))) with hχ
  have hχc : ∀ n, Continuous (χ n) := fun n ↦ continuous_const.min
    (continuous_finsetSum _ fun a _ ↦ continuous_const.max (continuous_const.sub
      ((continuous_id.sub continuous_const).abs.mul continuous_const)))
  have hχ0 : ∀ n t, 0 ≤ χ n t := fun n t ↦
    le_min zero_le_one (Finset.sum_nonneg fun a _ ↦ le_max_left _ _)
  have hχ1 : ∀ n t, χ n t ≤ 1 := fun n t ↦ min_le_left _ _
  have hχs : ∀ n, ∀ a ∈ s', χ n a = 1 := by
    intro n a ha
    refine min_eq_left ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun b ↦ max 0 (1 - |a - b| * (n + 1)))
      (fun b _ ↦ le_max_left _ _) ha)
    simp
  have hχz : ∀ (n : ℕ) (t : ℝ), (∀ a ∈ s', 1 ≤ |t - a| * ((n : ℝ) + 1)) → χ n t = 0 := by
    intro n t ht
    have h1 : ∑ a ∈ s', max 0 (1 - |t - a| * ((n : ℝ) + 1)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ max_eq_left (by linarith [ht a ha])
    simp only [hχ, h1]
    exact min_eq_right zero_le_one
  have hχlim : ∀ t, t ∉ s' → Tendsto (fun n ↦ χ n t) atTop (𝓝 0) := by
    intro t ht
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ n : ℕ in atTop, ∀ a ∈ s', 1 ≤ |t - a| * ((n : ℝ) + 1) := by
      refine (eventually_all_finset s').2 fun a ha ↦ ?_
      have hpos : 0 < |t - a| := abs_pos.2 (sub_ne_zero.2 fun h' ↦ ht (h' ▸ ha))
      have h2 : Tendsto (fun n : ℕ ↦ |t - a| * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hpos
      exact h2.eventually_ge_atTop 1
    filter_upwards [h1] with n hn
    exact (hχz n t hn).symm
  -- by dominated convergence, the integrals of `χ n` tend to `0`
  have hint : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, χ n t) atTop (𝓝 0) := by
    have h1 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := 1) (F := χ) (f := fun _ ↦ (0 : ℝ)) (l := atTop)
      (fun _ ↦ 1) (Eventually.of_forall fun n ↦ (hχc n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 n t)]
        exact hχ1 n t)
      intervalIntegrable_const
      ((measure_eq_zero_iff_ae_notMem.1 (s'.measure_zero volume)).mono fun t ht _ ↦
        hχlim t ht)
    simpa using h1
  -- the choice of `n`
  have hn1 : ∀ᶠ n : ℕ in atTop, 2 * C * ∫ t in (0 : ℝ)..1, χ n t < ε := by
    have h1 := hint.const_mul (2 * C)
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hε)
  have hn2 : ∀ᶠ n : ℕ in atTop, 1 ≤ δ * ((n : ℝ) + 1) :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      hδ).eventually_ge_atTop 1
  obtain ⟨n, hnε, hnδ⟩ := (hn1.and hn2).exists
  -- `χ n` vanishes on the end pieces
  have hχend : ∀ t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1, χ n t = 0 := fun t ht ↦
    hχz n t fun a ha ↦ hnδ.trans (mul_le_mul_of_nonneg_right (hend t ht a ha) (by positivity))
  -- the functions `h₁` and `h₂`
  have hcont : ContinuousOn (fun t ↦ (1 - χ n t) * h t) (Icc 0 1) :=
    continuousOn_mul_of_continuousOn_diff hcs' hM (continuous_const.sub (hχc n))
      fun t ht ↦ by rw [hχs n t ht, sub_self]
  have hbound : ∀ σ' : ℝ, |σ'| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      |(1 - χ n t) * h t + σ' * (C * χ n t)| ≤ (C + C / σ ^ q) * (t * (1 - t)) ^ q := by
    intro σ' hσ' t ht
    have hw : 0 ≤ (t * (1 - t)) ^ q := Real.rpow_nonneg (hs0 t ht) _
    by_cases hχt : χ n t = 0
    · rw [hχt, sub_zero, one_mul, mul_zero, mul_zero, add_zero]
      exact (hC t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        hw)
    -- where `χ n t ≠ 0`, `t` lies in the middle piece, where `t (1 - t) ≥ σ`
    have hmid : σ ≤ t * (1 - t) := by
      have ht' : t ∉ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1 := fun h' ↦ hχt (hχend t h')
      simp only [mem_union, mem_Icc, not_or, not_and, not_le] at ht'
      have h1 := ht'.1 ht.1
      have h2 : t < 1 - 2 * δ := by
        by_contra hcon
        exact absurd (ht'.2 (not_lt.1 hcon)) (not_lt.2 ht.2)
      rw [hσ]
      nlinarith
    have hσq : σ ^ q ≤ (t * (1 - t)) ^ q := Real.rpow_le_rpow hσ0.le hmid hq.le
    have hσq0 : 0 < σ ^ q := Real.rpow_pos_of_pos hσ0 q
    have h1 : |(1 - χ n t) * h t + σ' * (C * χ n t)| ≤ C := by
      calc |(1 - χ n t) * h t + σ' * (C * χ n t)|
          ≤ |(1 - χ n t) * h t| + |σ' * (C * χ n t)| := abs_add_le _ _
        _ = (1 - χ n t) * |h t| + |σ'| * (C * χ n t) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ1 n t)),
              abs_of_nonneg (mul_nonneg hC0 (hχ0 n t))]
        _ ≤ (1 - χ n t) * C + 1 * (C * χ n t) := by
            gcongr
            · exact sub_nonneg.2 (hχ1 n t)
            · exact hM t ht
        _ = C := by ring
    have h2 : C ≤ C / σ ^ q * (t * (1 - t)) ^ q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσq0]
      exact mul_le_mul_of_nonneg_left hσq hC0
    calc _ ≤ C := h1
      _ ≤ C / σ ^ q * (t * (1 - t)) ^ q := h2
      _ ≤ (C + C / σ ^ q) * (t * (1 - t)) ^ q :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) hw
  refine ⟨fun t ↦ (1 - χ n t) * h t + (-1) * (C * χ n t),
    fun t ↦ (1 - χ n t) * h t + 1 * (C * χ n t),
    hcont.add (continuous_const.mul (continuous_const.mul (hχc n))).continuousOn,
    hcont.add (continuous_const.mul (continuous_const.mul (hχc n))).continuousOn,
    fun t ht ↦ ⟨hbound (-1) (by simp) t ht, hbound 1 (by simp) t ht⟩,
    fun t ht ↦ ⟨by simp [hχend t ht], by simp [hχend t ht]⟩, fun t ht ↦ ?_, ?_⟩
  · have h1 := abs_le.1 (hM t ht)
    have h2 := mul_nonneg (hχ0 n t) (by linarith [h1.1] : 0 ≤ h t + C)
    have h3 := mul_nonneg (hχ0 n t) (by linarith [h1.2] : 0 ≤ C - h t)
    constructor <;> nlinarith
  · have h1 : ∫ t in (0 : ℝ)..1,
        |(1 - χ n t) * h t + (-1) * (C * χ n t) - ((1 - χ n t) * h t + 1 * (C * χ n t))| =
        2 * C * ∫ t in (0 : ℝ)..1, χ n t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have h2 : (1 - χ n t) * h t + (-1) * (C * χ n t) - ((1 - χ n t) * h t + 1 * (C * χ n t)) =
          -(2 * C * χ n t) := by ring
      rw [h2, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hC0) (hχ0 n t))]
    rw [h1]
    exact hnε

/-- The functional `I` of `g` and of `h` differ at most by `(π² 2δ (1 - 2δ))⁻¹ ∫₀¹ e` if
`|g - h| ≤ e` on `[0, 1]` and `e` vanishes on `[0, 2δ] ∪ [1 - 2δ, 1]`. -/
private theorem abs_re_asymptoticCoeff_sub_le_of_eqOn {g h e : ℝ → ℝ} {s : Finset ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1 \ s))
    (he : ContinuousOn e (Icc 0 1)) {C q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hgC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C * (t * (1 - t)) ^ q)
    (hhC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q)
    (heC : ∀ t ∈ Icc (0 : ℝ) 1, |e t| ≤ C * (t * (1 - t)) ^ q)
    (he0 : ∀ t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1, e t = 0)
    (hge : ∀ t ∈ Icc (0 : ℝ) 1, |g t - h t| ≤ e t) :
    |(asymptoticCoeff fun t ↦ (g t : ℂ)).re - (asymptoticCoeff fun t ↦ (h t : ℂ)).re| ≤
      (π ^ 2 * (2 * δ * (1 - 2 * δ)))⁻¹ * ∫ t in (0 : ℝ)..1, e t := by
  have hσ0 : 0 < 2 * δ * (1 - 2 * δ) := mul_pos (by linarith) (by linarith)
  have h1 := abs_re_asymptoticCoeff_sub_le (g₁ := g) (g₂ := h) (e := e)
    (eq_zero_of_abs_le_mul_rpow hq hgC).2 (eq_zero_of_abs_le_mul_rpow hq hhC).2
    (intervalIntegrable_div_mul_one_sub (s := ∅) (by rw [Finset.coe_empty, sdiff_empty]; exact hg)
      hq hgC)
    (intervalIntegrable_div_mul_one_sub hh hq hhC)
    (intervalIntegrable_div_mul_one_sub (s := ∅) (by rw [Finset.coe_empty, sdiff_empty]; exact he)
      hq heC) hge
  refine h1.trans ?_
  have hint : IntervalIntegrable (fun t ↦ e t / (t * (1 - t))) volume 0 1 :=
    intervalIntegrable_div_mul_one_sub (s := ∅)
      (by rw [Finset.coe_empty, sdiff_empty]; exact he) hq heC
  have h2 : ∫ t in (0 : ℝ)..1, e t / (t * (1 - t)) ≤
      ∫ t in (0 : ℝ)..1, e t / (2 * δ * (1 - 2 * δ)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint
      ((he.intervalIntegrable_of_Icc zero_le_one).div_const _) fun t ht ↦ ?_
    have het : 0 ≤ e t := (abs_nonneg _).trans (hge t ht)
    by_cases hend : t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1
    · rw [he0 t hend, zero_div, zero_div]
    · simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hend
      have ht1 := hend.1 ht.1
      have ht2 : t < 1 - 2 * δ := by
        by_contra hcon
        exact absurd (hend.2 (not_lt.1 hcon)) (not_lt.2 ht.2)
      exact div_le_div_of_nonneg_left het hσ0 (by nlinarith)
  rw [intervalIntegral.integral_div] at h2
  calc (π ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, e t / (t * (1 - t))
      ≤ (π ^ 2)⁻¹ * ((∫ t in (0 : ℝ)..1, e t) / (2 * δ * (1 - 2 * δ))) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (sq_nonneg π))
    _ = (π ^ 2 * (2 * δ * (1 - 2 * δ)))⁻¹ * ∫ t in (0 : ℝ)..1, e t := by
        rw [mul_inv]
        ring

/-- **(4.167)**: if `h₁ = h₂ = h` on `[0, 2δ] ∪ [1 - 2δ, 1]` and `h₁ ≤ h ≤ h₂` on `[0, 1]`, then
`|I(h₁) - I(h)|, |I(h₂) - I(h)| ≤ C ‖h₁ - h₂‖_{L¹}` with `C = (π² 2δ (1 - 2δ))⁻¹`. -/
theorem abs_re_asymptoticCoeff_sub_le_of_sandwich {h h₁ h₂ : ℝ → ℝ} {s : Finset ℝ}
    (hc : ContinuousOn h (Icc 0 1 \ s)) (hc₁ : ContinuousOn h₁ (Icc 0 1))
    (hc₂ : ContinuousOn h₂ (Icc 0 1)) {C q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q)
    (hC₁₂ : ∀ t ∈ Icc (0 : ℝ) 1, |h₁ t| ≤ C * (t * (1 - t)) ^ q ∧ |h₂ t| ≤ C * (t * (1 - t)) ^ q)
    (heq : ∀ t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1, h₁ t = h t ∧ h₂ t = h t)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, h₁ t ≤ h t ∧ h t ≤ h₂ t) :
    |(asymptoticCoeff fun t ↦ (h₁ t : ℂ)).re - (asymptoticCoeff fun t ↦ (h t : ℂ)).re| ≤
        (π ^ 2 * (2 * δ * (1 - 2 * δ)))⁻¹ * ∫ t in (0 : ℝ)..1, |h₁ t - h₂ t| ∧
      |(asymptoticCoeff fun t ↦ (h₂ t : ℂ)).re - (asymptoticCoeff fun t ↦ (h t : ℂ)).re| ≤
        (π ^ 2 * (2 * δ * (1 - 2 * δ)))⁻¹ * ∫ t in (0 : ℝ)..1, |h₁ t - h₂ t| := by
  have he : ContinuousOn (fun t ↦ |h₁ t - h₂ t|) (Icc 0 1) := (hc₁.sub hc₂).abs
  have heC : ∀ t ∈ Icc (0 : ℝ) 1, |(fun t ↦ |h₁ t - h₂ t|) t| ≤
      (C + C) * (t * (1 - t)) ^ q := fun t ht ↦ by
    rw [abs_abs, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hC₁₂ t ht).1 (hC₁₂ t ht).2)
  have hC' : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ (C + C) * (t * (1 - t)) ^ q := fun t ht ↦
    (hC t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (nonneg_of_abs_le_mul_rpow hC)) (Real.rpow_nonneg
        (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) _))
  have hC₁ : ∀ t ∈ Icc (0 : ℝ) 1, |h₁ t| ≤ (C + C) * (t * (1 - t)) ^ q := fun t ht ↦
    (hC₁₂ t ht).1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (nonneg_of_abs_le_mul_rpow hC)) (Real.rpow_nonneg
        (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) _))
  have hC₂ : ∀ t ∈ Icc (0 : ℝ) 1, |h₂ t| ≤ (C + C) * (t * (1 - t)) ^ q := fun t ht ↦
    (hC₁₂ t ht).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (nonneg_of_abs_le_mul_rpow hC)) (Real.rpow_nonneg
        (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) _))
  have he0 : ∀ t ∈ Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1, |h₁ t - h₂ t| = 0 := fun t ht ↦ by
    rw [(heq t ht).1, (heq t ht).2, sub_self, abs_zero]
  refine ⟨abs_re_asymptoticCoeff_sub_le_of_eqOn hc₁ hc he hq hδ hδ2 hC₁ hC' heC he0
    fun t ht ↦ ?_, abs_re_asymptoticCoeff_sub_le_of_eqOn hc₂ hc he hq hδ hδ2 hC₂ hC' heC he0
    fun t ht ↦ ?_⟩
  · rw [abs_sub_comm (h₁ t) (h t), abs_sub_comm (h₁ t) (h₂ t),
      abs_of_nonneg (sub_nonneg.2 (hle t ht).1),
      abs_of_nonneg (sub_nonneg.2 ((hle t ht).1.trans (hle t ht).2))]
    linarith [(hle t ht).2]
  · rw [abs_of_nonneg (sub_nonneg.2 (hle t ht).2), abs_sub_comm (h₁ t) (h₂ t),
      abs_of_nonneg (sub_nonneg.2 ((hle t ht).1.trans (hle t ht).2))]
    linarith [(hle t ht).1]

namespace ClosingHypotheses

variable {A : ℝ → E →L[ℂ] E} {N : ℝ → ℝ}

/-- **(4.168)**: monotonicity of the trace. If `g₁ ≤ g₂` on `[0, 1]`, where `|g_i| ≤ C s₁ ^ q` on
`[0, 1]` for some `q > 0`, then `tr g₁(A l) ≤ tr g₂(A l)` for large `l`. -/
theorem eventually_re_trace_le (H : ClosingHypotheses A N) {g₁ g₂ : ℝ → ℝ} {C q : ℝ}
    (hq : 0 < q) (hC₁ : ∀ t ∈ Icc (0 : ℝ) 1, |g₁ t| ≤ C * (t * (1 - t)) ^ q)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) 1, |g₂ t| ≤ C * (t * (1 - t)) ^ q)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, g₁ t ≤ g₂ t) :
    ∀ᶠ l in atTop, (eigenCalculus (A l) fun μ ↦ (g₁ μ : ℂ)).trace.re ≤
      (eigenCalculus (A l) fun μ ↦ (g₂ μ : ℂ)).trace.re := by
  filter_upwards [H.eventually_eSchattenNorm_one_ne_top_ofReal hq hC₁,
    H.eventually_eSchattenNorm_one_ne_top_ofReal hq hC₂] with l h₁ h₂
  exact re_trace_eigenCalculus_mono (H.isSelfAdjoint l) (H.isCompactOperator l)
    (H.boundedOnEigenvalues_of_abs_le_mul_rpow l hq.le hC₁)
    (H.boundedOnEigenvalues_of_abs_le_mul_rpow l hq.le hC₂) h₁ h₂
    fun μ hμ ↦ hle μ (H.mem_Icc l μ hμ)

/-- **(4.169)**, with the misprint `2 I(h)` corrected to `I(h)`: for `h` continuous on `[0, 1]` up
to finitely many points with `|h| ≤ C s₁ ^ q` on `[0, 1]`, `0 < q < 1`, there is a constant `K`
such that for every `ε > 0`, `limsup |tr h(A l) / N l - I(h)| ≤ K ε`, in the form: for every
`δ > 0`, eventually `|tr h(A l) - I(h) N l| ≤ (K ε + δ) N l`. The proof applies Step (iii) to the
functions `h₁ ≤ h ≤ h₂` of the construction, and uses (4.167) and (4.168). -/
theorem exists_eventually_abs_re_trace_sub_le_of_continuousOn_sdiff (H : ClosingHypotheses A N)
    {h : ℝ → ℝ} {s : Finset ℝ} (hc : ContinuousOn h (Icc 0 1 \ s)) {C q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ l in atTop,
      |(eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
        (asymptoticCoeff fun t ↦ (h t : ℂ)).re * N l| ≤ (K * ε + δ) * N l := by
  obtain ⟨δ₀, hδ₀, hδ₀2, -, C', hcon⟩ := exists_continuousOn_sandwich_of_continuousOn_sdiff hc hq hC
  have hC0 := nonneg_of_abs_le_mul_rpow hC
  refine ⟨(π ^ 2 * (2 * δ₀ * (1 - 2 * δ₀)))⁻¹,
    inv_nonneg.2 (mul_nonneg (sq_nonneg π) (mul_nonneg (by linarith) (by linarith))),
    fun ε hε δ hδ ↦ ?_⟩
  obtain ⟨h₁, h₂, hc₁, hc₂, hC₁₂, heq, hle, hL1⟩ := hcon ε hε
  -- a common bound for `h`, `h₁` and `h₂`
  set D : ℝ := |C| + |C'| with hD
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t * (1 - t)) ^ q := fun t ht ↦
    Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) _
  have hDC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ D * (t * (1 - t)) ^ q := fun t ht ↦
    (hC t ht).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (hw t ht))
  have hDC₁ : ∀ t ∈ Icc (0 : ℝ) 1, |h₁ t| ≤ D * (t * (1 - t)) ^ q := fun t ht ↦
    (hC₁₂ t ht).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C').trans
      (le_add_of_nonneg_left (abs_nonneg _))) (hw t ht))
  have hDC₂ : ∀ t ∈ Icc (0 : ℝ) 1, |h₂ t| ≤ D * (t * (1 - t)) ^ q := fun t ht ↦
    (hC₁₂ t ht).2.trans (mul_le_mul_of_nonneg_right ((le_abs_self C').trans
      (le_add_of_nonneg_left (abs_nonneg _))) (hw t ht))
  -- (4.167)
  obtain ⟨hI₁, hI₂⟩ := abs_re_asymptoticCoeff_sub_le_of_sandwich hc hc₁ hc₂ hq hδ₀ hδ₀2 hDC
    (fun t ht ↦ ⟨hDC₁ t ht, hDC₂ t ht⟩) heq hle
  have hK0 : 0 ≤ (π ^ 2 * (2 * δ₀ * (1 - 2 * δ₀)))⁻¹ :=
    inv_nonneg.2 (mul_nonneg (sq_nonneg π) (mul_nonneg (by linarith) (by linarith)))
  have hI₁' := hI₁.trans (mul_le_mul_of_nonneg_left hL1.le hK0)
  have hI₂' := hI₂.trans (mul_le_mul_of_nonneg_left hL1.le hK0)
  -- Step (iii) for `h₁` and `h₂`, and (4.168)
  filter_upwards [eventually_abs_sub_le_of_isLittleO H.eventually_pos
      (H.isLittleO_re_trace_of_continuousOn hc₁ hq hq1 hDC₁) hδ,
    eventually_abs_sub_le_of_isLittleO H.eventually_pos
      (H.isLittleO_re_trace_of_continuousOn hc₂ hq hq1 hDC₂) hδ,
    H.eventually_re_trace_le hq hDC₁ hDC (fun t ht ↦ (hle t ht).1),
    H.eventually_re_trace_le hq hDC hDC₂ (fun t ht ↦ (hle t ht).2), H.eventually_pos]
    with l e₁ e₂ e₃ e₄ hN
  have f₁ := abs_le.1 e₁
  have f₂ := abs_le.1 e₂
  have f₃ := mul_le_mul_of_nonneg_right (abs_le.1 hI₁').1 hN.le
  have f₄ := mul_le_mul_of_nonneg_right (abs_le.1 hI₂').2 hN.le
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- **Step (iv)** for real-valued functions: for `h` continuous on `[0, 1]` up to finitely many
points with `|h| ≤ C s₁ ^ q` on `[0, 1]` for some `q > 0` (piecewise continuity, Hölder
continuity at the endpoints and `h(0) = h(1) = 0`), `tr h(A l) = I(h) N l + o(N l)`. -/
theorem isLittleO_re_trace_of_continuousOn_sdiff (H : ClosingHypotheses A N) {h : ℝ → ℝ}
    {s : Finset ℝ} (hc : ContinuousOn h (Icc 0 1 \ s)) {C q : ℝ} (hq : 0 < q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C * (t * (1 - t)) ^ q) :
    (fun l ↦ (eigenCalculus (A l) fun μ ↦ (h μ : ℂ)).trace.re -
      (asymptoticCoeff fun t ↦ (h t : ℂ)).re * N l) =o[atTop] N := by
  -- the exponent may be assumed to be smaller than `1`
  have hq' : 0 < min q (1 / 2) := lt_min hq (by norm_num)
  have hC' : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ |C| * (t * (1 - t)) ^ min q (1 / 2) := by
    intro t ht
    have hs0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    calc |h t| ≤ C * (t * (1 - t)) ^ q := hC t ht
      _ ≤ |C| * (t * (1 - t)) ^ q :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hs0 _)
      _ ≤ |C| * (t * (1 - t)) ^ min q (1 / 2) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' hs0 (by nlinarith [ht.1, ht.2]) hq'.le
            (min_le_left _ _)) (abs_nonneg C)
  obtain ⟨K, hK0, hK⟩ := H.exists_eventually_abs_re_trace_sub_le_of_continuousOn_sdiff hc hq'
    ((min_le_right _ _).trans_lt (by norm_num)) hC'
  refine isLittleO_of_eventually_abs_sub_le H.eventually_pos fun δ hδ ↦ ?_
  have hε : 0 < δ / (2 * (K + 1)) := by positivity
  have hKε : K * (δ / (2 * (K + 1))) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  filter_upwards [hK _ hε (δ / 2) (half_pos hδ), H.eventually_pos] with l hl hN
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) hN.le)

/-! ### The conclusion (4.148) -/

/-- **(4.148)** for the family `A l`: for every test function `h ∈ ℍ` with `h(1) = 0`, the operator
`h(A l)` of the functional calculus is trace class for large `l`, and
`tr h(A l) = I(h) N l + o(N l)`. As in the thesis, the complex-valued case is reduced to the real
and the imaginary part of `h`, to which Step (iv) applies. -/
theorem isLittleO_trace_eigenCalculus (H : ClosingHypotheses A N) {h : ℝ → ℂ}
    (hh : IsTestFunction h) (h1 : h 1 = 0) :
    (∀ᶠ l in atTop, (eigenCalculus (A l) h).eSchattenNorm 1 ≠ ∞) ∧
      (fun l ↦ (eigenCalculus (A l) h).trace - asymptoticCoeff h * N l) =o[atTop] N := by
  obtain ⟨C, q, hq, hC⟩ := hh.exists_norm_le_mul_rpow h1
  obtain ⟨s, hs⟩ := hh.exists_finset_continuousOn
  refine ⟨H.eventually_eSchattenNorm_one_ne_top hq hC, ?_⟩
  -- the real and the imaginary part of `h`
  have hcr : ContinuousOn (fun t ↦ (h t).re) (Icc 0 1 \ s) :=
    Complex.continuous_re.comp_continuousOn hs
  have hci : ContinuousOn (fun t ↦ (h t).im) (Icc 0 1 \ s) :=
    Complex.continuous_im.comp_continuousOn hs
  have hCr : ∀ t ∈ Icc (0 : ℝ) 1, |(h t).re| ≤ C * (t * (1 - t)) ^ q := fun t ht ↦
    (Complex.abs_re_le_norm _).trans (hC t ht)
  have hCi : ∀ t ∈ Icc (0 : ℝ) 1, |(h t).im| ≤ C * (t * (1 - t)) ^ q := fun t ht ↦
    (Complex.abs_im_le_norm _).trans (hC t ht)
  have hr := H.isLittleO_re_trace_of_continuousOn_sdiff hcr hq hCr
  have hi := H.isLittleO_re_trace_of_continuousOn_sdiff hci hq hCi
  -- the functional `I` of `h` in terms of the real and the imaginary part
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
  -- linearity: the trace of `h(A l)` in terms of the real and the imaginary part, for large `l`
  have htr : ∀ᶠ l in atTop, (eigenCalculus (A l) h).trace =
      (((eigenCalculus (A l) fun μ ↦ (((h μ).re : ℝ) : ℂ)).trace.re : ℝ) : ℂ) +
        Complex.I * (((eigenCalculus (A l) fun μ ↦ (((h μ).im : ℝ) : ℂ)).trace.re : ℝ) : ℂ) := by
    filter_upwards [H.eventually_eSchattenNorm_one_ne_top_ofReal hq hCr,
      H.eventually_eSchattenNorm_one_ne_top_ofReal hq hCi] with l hlr hli
    have hA := H.isSelfAdjoint l
    have hc := H.isCompactOperator l
    have hbr := H.boundedOnEigenvalues_of_abs_le_mul_rpow l hq.le hCr
    have hbi := H.boundedOnEigenvalues_of_abs_le_mul_rpow l hq.le hCi
    have hfun : h = (fun μ ↦ (((h μ).re : ℝ) : ℂ)) +
        Complex.I • fun μ ↦ (((h μ).im : ℝ) : ℂ) := by
      ext μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact (Complex.re_add_im (h μ)).symm
    have hIi : (eigenCalculus (A l)
        (Complex.I • fun μ ↦ (((h μ).im : ℝ) : ℂ))).eSchattenNorm 1 ≠ ∞ := by
      rw [eigenCalculus_smul hA hc hbi, eSchattenNorm_smul]
      exact ENNReal.mul_ne_top eNorm_ne_top hli
    conv_lhs => rw [hfun]
    rw [trace_eigenCalculus_add hA hc hbr (hbi.const_smul _) hlr hIi,
      trace_eigenCalculus_smul hA hc hbi]
    congr 1
    · exact trace_eigenCalculus_ofReal _ _
    · congr 1
      exact trace_eigenCalculus_ofReal _ _
  refine ((Complex.isLittleO_ofReal_left.2 hr).add
    ((Complex.isLittleO_ofReal_left.2 hi).const_mul_left Complex.I)).congr' ?_ EventuallyEq.rfl
  filter_upwards [htr] with l hl
  rw [hl, hcoeff]
  push_cast
  ring

end ClosingHypotheses

end Family

/-! ### The operators `A_l = 1_Γ T_l 1_Γ` -/

section BandOperator

/-- The operator `A_l = 1_Γ T_l 1_Γ` only depends on the set `Γ`. -/
private theorem bandOperator_congr {Γ Γ' : Set ℝ} (h : Γ = Γ') (hΓ : MeasurableSet Γ)
    (hΓ' : MeasurableSet Γ') (l : ℝ) : bandOperator one_pos hΓ l = bandOperator one_pos hΓ' l := by
  subst h
  rfl

/-- The `r`-th power of the Schatten quasi-norm `‖s₁(A_l)‖_r` of the operator `s₁(A_l)` of the
functional calculus is the sum of `(μ (1 - μ)) ^ r` over the eigenvalues `μ` of `A_l`. -/
theorem eSchattenNorm_rpow_eigenCalculus_bandOperator {Γ : Set ℝ} (hΓ : MeasurableSet Γ)
    (l : ℝ) {r : ℝ} (hr : 0 < r) :
    (eigenCalculus (bandOperator one_pos hΓ l) fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ)).eSchattenNorm
        (ENNReal.ofReal r) ^ r =
      (bandOperator one_pos hΓ l).eigenvalueSum fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r) := by
  have hmem : ∀ μ : ℝ, HasEigenvalue (bandOperator one_pos hΓ l :
      End ℂ (Lp ℂ 2 (volume : Measure ℝ))) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1 := fun μ hμ ↦
    eigenvalue_bandOperator_mem_Icc one_pos hΓ l hμ
  have hb : BoundedOnEigenvalues (bandOperator one_pos hΓ l)
      fun μ ↦ ((μ * (1 - μ) : ℝ) : ℂ) := ⟨1, fun μ hμ ↦ by
    have h1 := hmem μ hμ
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h1.1 (sub_nonneg.2 h1.2))]
    nlinarith [h1.1, h1.2]⟩
  have h := eSchattenNorm_rpow_eigenCalculus (isPositive_bandOperator one_pos hΓ l).isSelfAdjoint
    (isCompactOperator_bandOperator one_pos hΓ l) hb (by simp)
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  rw [h]
  refine eigenvalueSum_congr fun μ hμ ↦ ?_
  have h1 := hmem μ hμ
  have h0 : 0 ≤ μ * (1 - μ) := mul_nonneg h1.1 (sub_nonneg.2 h1.2)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0,
    ENNReal.ofReal_rpow_of_nonneg h0 hr.le]

variable {β : ℝ}

/-- The operators `A_l = 1_{βΓ} T_l 1_{βΓ}` and the normalization `N l = l log l / β` satisfy the
hypotheses of the closing argument, given Theorem 4.2.1 and Theorem 4.3.1 for `βΓ` and the
area-law bound of Leschke, Sobolev and Spitzer: Step (i) is
`EnhancedAreaLaws.isLittleO_eigenvalueSum_polynomial`, and the bound for `‖s₁(A_l)‖_r ^ r` is
(E21) of the erratum, `EnhancedAreaLaws.exists_forall_eigenvalueSum_bandOperator_rpow_le`. -/
theorem closingHypotheses_bandOperator (hβ : 0 < β) (hpoly : PolynomialAsymptotics β)
    (hS : SchattenBound β) (hLSS : LowestLandauLevelAreaLawBound) :
    ClosingHypotheses
      (fun l ↦ bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l)
      fun l ↦ l * Real.log l / β where
  isSelfAdjoint l := (isPositive_bandOperator one_pos _ l).isSelfAdjoint
  isCompactOperator l := isCompactOperator_bandOperator one_pos _ l
  mem_Icc l _ hμ := eigenvalue_bandOperator_mem_Icc one_pos _ l hμ
  eventually_pos := by
    filter_upwards [eventually_gt_atTop 1] with l hl
    exact div_pos (mul_pos (by linarith) (Real.log_pos hl)) hβ
  isLittleO_polynomial p hp₀ hp₁ := by
    have hΓ := measurableSet_dilate β measurableSet_bandSet
    have hA : ∀ (l μ : ℝ), HasEigenvalue (bandOperator one_pos hΓ l :
        End ℂ (Lp ℂ 2 (volume : Measure ℝ))) (μ : ℂ) → μ ∈ Icc (0 : ℝ) 1 :=
      fun l _ hμ ↦ eigenvalue_bandOperator_mem_Icc one_pos _ l hμ
    have hs : ∀ l, (bandOperator one_pos hΓ l).eigenvalueSum
        (fun t ↦ ENNReal.ofReal (t * (1 - t))) ≠ ∞ := fun l ↦ by
      simpa only [Real.rpow_one] using hLSS.eigenvalueSum_bandOperator_rpow_ne_top hΓ l one_pos
        le_rfl
    have hO : (fun l : ℝ ↦ l * Real.log l) =O[atTop] fun l ↦ l * Real.log l / β := by
      refine ((isBigO_refl (fun l : ℝ ↦ l * Real.log l / β) atTop).const_mul_left
        β).congr_left fun l ↦ ?_
      field_simp
    -- Step (i), with the traces expressed as eigenvalue sums
    have hstep := isLittleO_eigenvalueSum_polynomial (N := fun l ↦ l * Real.log l / β) hA hs
      (fun J hJ ↦ (hpoly J hJ).1.trans_isBigO hO) (fun J hJ ↦ (hpoly J hJ).2.trans_isBigO hO)
      hp₀ hp₁
    -- the operators `p(A_l)` are trace class, and their traces are the eigenvalue sums
    obtain ⟨q, hq⟩ := exists_eq_symmPoly_one_mul hp₀ hp₁
    obtain ⟨C, hC⟩ := exists_forall_abs_eval_symmPoly_one_mul_le q
    rw [← hq] at hC
    have htr : ∀ l, (eigenCalculus (bandOperator one_pos hΓ l)
        fun μ ↦ ((p.eval μ : ℝ) : ℂ)).trace =
        (((bandOperator one_pos hΓ l).eigenvalueSum fun t ↦ p.eval t : ℝ) : ℂ) := by
      intro l
      have hsum := ContinuousLinearMap.summable_finrank_eigenspace_smul_of_abs_le (hA l) (hs l) hC
      have hb : BoundedOnEigenvalues (bandOperator one_pos hΓ l)
          fun μ ↦ ((p.eval μ : ℝ) : ℂ) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
        exact ⟨M, fun μ hμ ↦ by simpa using hM μ (hA l μ hμ)⟩
      have h0 : ((p.eval 0 : ℝ) : ℂ) = 0 := by simp [hp₀]
      have h1 : (eigenCalculus (bandOperator one_pos hΓ l)
          fun μ ↦ ((p.eval μ : ℝ) : ℂ)).eSchattenNorm 1 ≠ ∞ := by
        refine (eSchattenNorm_one_eigenCalculus_ne_top_iff
          (isPositive_bandOperator one_pos hΓ l).isSelfAdjoint
          (isCompactOperator_bandOperator one_pos hΓ l) hb h0).2 ?_
        exact (Complex.summable_ofReal.mpr hsum).congr fun μ ↦ by simp
      rw [trace_eigenCalculus (isPositive_bandOperator one_pos hΓ l).isSelfAdjoint
        (isCompactOperator_bandOperator one_pos hΓ l) hb h0 h1, eigenvalueSum_ofReal]
    have hreal : asymptoticCoeff (fun t ↦ ((p.eval t : ℝ) : ℂ)) =
        (((asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      rw [asymptoticCoeff_ofReal, Complex.ofReal_re]
    refine (Complex.isLittleO_ofReal_left.2 hstep).congr' (Eventually.of_forall fun l ↦ ?_)
      EventuallyEq.rfl
    simp only
    rw [htr l, hreal, Complex.ofReal_re]
    push_cast
    ring
  exists_eSchattenNorm_rpow_le r hr hr2 := by
    obtain ⟨C₁, C₂, hC⟩ := exists_forall_eigenvalueSum_bandOperator_rpow_le hS hLSS hr hr2
    refine ⟨(C₁ + C₂) * β, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with l hl
    have hlog : 1 ≤ Real.log l := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hl
    have hl0 : 0 ≤ l := by linarith
    have hle : l ≤ l * Real.log l := le_mul_of_one_le_right hl0 hlog
    rw [eSchattenNorm_rpow_eigenCalculus_bandOperator _ l hr]
    refine (hC l (by linarith)).trans ?_
    have h3 : (C₁ + C₂ : ℝ) * β * (l * Real.log l / β) = (C₁ + C₂) * (l * Real.log l) := by
      field_simp
    rw [h3, ← ENNReal.ofReal_coe_nnreal (p := C₁), ← ENNReal.ofReal_coe_nnreal (p := C₂),
      ← ENNReal.ofReal_mul C₁.coe_nonneg, ← ENNReal.ofReal_mul C₂.coe_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [C₂.coe_nonneg, C₁.coe_nonneg]

/-- **(4.148)** for the set `βΓ`, with the operators `h(A_l)` of the functional calculus and their
traces: given Theorem 4.2.1 and Theorem 4.3.1 for `βΓ` and the area-law bound of Leschke, Sobolev
and Spitzer, for every test function `h ∈ ℍ` with `h(1) = 0` the operator `h(1_{βΓ} T_l 1_{βΓ})`
is trace class for every `l`, and `tr h(1_{βΓ} T_l 1_{βΓ}) = (I(h) / β) l log l + o(l log l)` as
`l → ∞`. The proof is the closing argument of Section 4.4 as printed, Steps (ii)–(iv). -/
theorem isLittleO_trace_eigenCalculus_bandOperator (hβ : 0 < β)
    (hpoly : PolynomialAsymptotics β) (hS : SchattenBound β)
    (hLSS : LowestLandauLevelAreaLawBound) {h : ℝ → ℂ} (hh : IsTestFunction h) (h1 : h 1 = 0) :
    (∀ l : ℝ, (eigenCalculus (bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
      l) h).eSchattenNorm 1 ≠ ∞) ∧
    (fun l : ℝ ↦ (eigenCalculus (bandOperator one_pos
        (measurableSet_dilate β measurableSet_bandSet) l) h).trace -
      asymptoticCoeff h / β * (l * Real.log l)) =o[atTop] fun l : ℝ ↦ l * Real.log l := by
  have hΓ := measurableSet_dilate β measurableSet_bandSet
  refine ⟨fun l ↦ ?_, ?_⟩
  · -- the trace class property for every `l`, from Remark 3.1.2 (i)
    obtain ⟨M, hM⟩ := hh.exists_bound
    have hb : BoundedOnEigenvalues (bandOperator one_pos hΓ l) h :=
      ⟨M, fun μ hμ ↦ hM μ (eigenvalue_bandOperator_mem_Icc one_pos hΓ l hμ)⟩
    refine (eSchattenNorm_one_eigenCalculus_ne_top_iff
      (isPositive_bandOperator one_pos hΓ l).isSelfAdjoint
      (isCompactOperator_bandOperator one_pos hΓ l) hb hh.map_zero).2 ?_
    exact eigenvalueSummable_of_isTestFunction
      (fun μ hμ ↦ eigenvalue_bandOperator_mem_Icc one_pos hΓ l hμ)
      (fun r hr hr2 ↦ hLSS.eigenvalueSum_bandOperator_rpow_ne_top hΓ l hr (by linarith)) hh h1
  · obtain ⟨-, hO⟩ :=
      (closingHypotheses_bandOperator hβ hpoly hS hLSS).isLittleO_trace_eigenCalculus hh h1
    have hN : (fun l : ℝ ↦ l * Real.log l / β) =O[atTop] fun l : ℝ ↦ l * Real.log l := by
      refine ((isBigO_refl (fun l : ℝ ↦ l * Real.log l) atTop).const_mul_left
        β⁻¹).congr_left fun l ↦ ?_
      ring
    refine (hO.trans_isBigO hN).congr' (Eventually.of_forall fun l ↦ ?_) EventuallyEq.rfl
    simp only
    push_cast
    ring

/-- **(4.148)** as printed: for `Γ = ⋃ n, [2n, 2n + 1]`, `B = 1` and every test function `h ∈ ℍ`
with `h(1) = 0`, the operator `h(1_Γ T_l 1_Γ)` of the functional calculus is trace class for every
`l`, and `tr h(1_Γ T_l 1_Γ) = I(h) l log l + o(l log l)` as `l → ∞`, given Theorem 4.2.1 and
Theorem 4.3.1 and the area-law bound of Leschke, Sobolev and Spitzer. -/
theorem isLittleO_trace_eigenCalculus_bandOperator_bandSet (hpoly : PolynomialAsymptotics 1)
    (hS : SchattenBound 1) (hLSS : LowestLandauLevelAreaLawBound) {h : ℝ → ℂ}
    (hh : IsTestFunction h) (h1 : h 1 = 0) :
    (∀ l : ℝ, (eigenCalculus (bandOperator one_pos measurableSet_bandSet l) h).eSchattenNorm 1 ≠
      ∞) ∧
    (fun l : ℝ ↦ (eigenCalculus (bandOperator one_pos measurableSet_bandSet l) h).trace -
      asymptoticCoeff h * (l * Real.log l)) =o[atTop] fun l : ℝ ↦ l * Real.log l := by
  have hdil : dilate 1 bandSet = bandSet := by
    ext x
    simp [dilate]
  have hop : ∀ l : ℝ, bandOperator one_pos (measurableSet_dilate 1 measurableSet_bandSet) l =
      bandOperator one_pos measurableSet_bandSet l := fun l ↦
    bandOperator_congr hdil _ _ l
  obtain ⟨h₁, h₂⟩ := isLittleO_trace_eigenCalculus_bandOperator one_pos hpoly hS hLSS hh h1
  simp only [hop, Complex.ofReal_one, div_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Theorem 3.1.3** as printed, obtained from (4.148) as printed: given Theorem 4.2.1,
Theorem 4.3.1 and the area-law bound of Leschke, Sobolev and Spitzer, the closing argument of
Section 4.4 (Steps (ii)–(iv)) together with Lemma 4.1.1,
`tr h(1_Λ P_Γ 1_Λ) = tr h(1_Γ T_l 1_Γ)` for `h(0) = 0`, gives the statement of Theorem 3.1.3 with
the operators `h(A)` of the functional calculus and their traces. -/
theorem szegoAsymptoticsDimensionlessTrace_of_polynomialAsymptotics
    (hpoly : PolynomialAsymptotics 1) (hS : SchattenBound 1)
    (hLSS : LowestLandauLevelAreaLawBound) : SzegoAsymptoticsDimensionlessTrace := by
  intro h hh h1
  obtain ⟨hband1, hband⟩ := isLittleO_trace_eigenCalculus_bandOperator_bandSet hpoly hS hLSS hh h1
  have hbox : ∀ l : ℝ, EigenvalueSummable (boxOperator one_pos measurableSet_bandSet l) h :=
    fun l ↦ hLSS.eigenvalueSummable_boxOperator_of_apply_one_eq_zero measurableSet_bandSet l hh h1
  refine ⟨fun l ↦ (eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff hh one_pos
    measurableSet_bandSet l).2 (hbox l), hband.congr' (Eventually.of_forall fun l ↦ ?_)
    EventuallyEq.rfl⟩
  -- Lemma 4.1.1: `tr h(1_Λ P_Γ 1_Λ) = tr h(1_Γ T_l 1_Γ)`
  obtain ⟨M, hM⟩ := hh.exists_bound
  have hb : BoundedOnEigenvalues (bandOperator one_pos measurableSet_bandSet l) h :=
    ⟨M, fun μ hμ ↦ hM μ (eigenvalue_bandOperator_mem_Icc one_pos measurableSet_bandSet l hμ)⟩
  simp only
  rw [trace_eigenCalculus_boxOperator hh one_pos measurableSet_bandSet l (hbox l),
    eigenvalueSum_boxOperator one_pos measurableSet_bandSet l hh.map_zero,
    trace_eigenCalculus (isPositive_bandOperator one_pos measurableSet_bandSet l).isSelfAdjoint
      (isCompactOperator_bandOperator one_pos measurableSet_bandSet l) hb hh.map_zero (hband1 l)]

end BandOperator

end EnhancedAreaLaws
