/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Approximation of compactly supported `C^k` functions by smooth functions

Integral identities such as the ones defining weak derivatives are usually required only for
smooth test functions with compact support. We show that such an identity then also holds for
test functions of class `C¹` with compact support.

The proof approximates a function `φ` of class `C^k` with compact support by the convolutions
`ρₙ ⋆ φ`, where `ρₙ` are normalized smooth bump functions whose supports shrink to a point. These
convolutions are smooth, supported in a fixed compact set, converge pointwise to `φ` together with
their derivatives up to order `k`, and these derivatives are uniformly bounded, so that the
dominated convergence theorem applies.

## Main statements

* `HasCompactSupport.exists_seq_contDiff_tendsto_iteratedFDeriv`: a function of class `C^k` with
  compact support is the pointwise limit of smooth functions supported in a fixed compact set,
  such that the derivatives up to order `k` converge pointwise as well and are uniformly bounded.
* `HasCompactSupport.exists_seq_contDiff_tendsto_fderiv`: the case `k = 1`, stated with `fderiv`.
* `MeasureTheory.integral_fderiv_mul_eq_of_forall_smooth`: an identity
  `∫ x, fderiv ℝ φ x v * f x ∂μ = ∫ x, φ x * g x ∂μ` for locally integrable `f` and `g` which holds
  for all smooth `φ` with compact support also holds for all `φ` of class `C¹` with compact
  support.
-/

public section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Convolution Pointwise Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convolution with a real function commutes with a linear isometric equivalence applied to the
values of the second function. -/
private theorem convolution_lsmul_comp_linearIsometryEquiv {X G G' : Type*} [Sub X]
    [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (A : G ≃ₗᵢ[ℝ] G') (f : X → ℝ) (g : X → G) (x : X) :
    (f ⋆[lsmul ℝ ℝ, ν] (A ∘ g)) x = A ((f ⋆[lsmul ℝ ℝ, ν] g) x) := by
  simp only [convolution_def, lsmul_apply, Function.comp_apply, ← A.map_smul]
  exact A.toContinuousLinearEquiv.integral_comp_comm _

namespace ContDiffBump

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The convolution of a normed bump function with a function bounded by `C` is bounded by `C`. -/
private theorem norm_normed_convolution_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (ρ : ContDiffBump (0 : E)) {g : E → G} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (x : E) : ‖(ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  simpa using dist_convolution_le (z₀ := (0 : G)) hC0 ρ.support_normed_eq.subset ρ.nonneg_normed
    ρ.integral_normed hg (fun y _ ↦ by simpa using hC y)

/-- The derivative of the convolution of a normed bump function with a `C¹` function with compact
support is the convolution with the derivative. -/
private theorem fderiv_normed_convolution (ρ : ContDiffBump (0 : E)) {φ : E → F}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (x : E) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) x = (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ φ) x := by
  have hL : (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E = lsmul ℝ ℝ := by
    ext
    simp
  rw [(hφc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) ρ.continuous_normed.locallyIntegrable hφ
    x).fderiv, hL]

/-- The iterated derivatives of order at most `k` of the convolution of a normed bump function with
a `C^k` function with compact support are the convolutions with the iterated derivatives. -/
private theorem iteratedFDeriv_normed_convolution (ρ : ContDiffBump (0 : E)) {k : ℕ∞ω}
    {φ : E → F} (hφ : ContDiff ℝ k φ) (hφc : HasCompactSupport φ) {i : ℕ} (hi : i ≤ k) :
    iteratedFDeriv ℝ i (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) =
      ρ.normed μ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ i φ := by
  induction i with
  | zero =>
    ext1 x
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      convolution_lsmul_comp_linearIsometryEquiv]
  | succ i ih =>
    ext1 x
    have h1 : 1 + (i : ℕ∞ω) ≤ k := by rw [add_comm]; exact_mod_cast hi
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      ih (le_trans (by norm_cast; omega) hi),
      fderiv_normed_convolution ρ (hφ.iteratedFDeriv_right h1) (hφc.iteratedFDeriv i),
      convolution_lsmul_comp_linearIsometryEquiv]

/-- If the outer radius of a normed bump function is at most `r`, then the support of its
convolution with `φ` lies in `closedBall 0 r + tsupport φ`. -/
private theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : E)) {φ : E → F} {r : ℝ}
    (hr : ρ.rOut ≤ r) (hK : IsClosed (closedBall (0 : E) r + tsupport φ)) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) ⊆ closedBall 0 r + tsupport φ := by
  refine closure_minimal ((support_convolution_subset _).trans ?_) hK
  rw [ρ.support_normed_eq]
  exact add_subset_add (ball_subset_closedBall.trans (closedBall_subset_closedBall hr))
    (subset_tsupport φ)

end ContDiffBump

open ContDiffBump in
/-- A function of class `C^k` with compact support on a finite-dimensional real vector space is the
pointwise limit of a sequence of smooth functions supported in a fixed compact set, such that for
every `i ≤ k` the iterated derivatives of order `i` converge pointwise as well and are uniformly
bounded. -/
theorem HasCompactSupport.exists_seq_contDiff_tendsto_iteratedFDeriv [CompleteSpace F]
    {k : ℕ∞ω} {φ : E → F} (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ k φ) :
    ∃ (K : Set E) (ψ : ℕ → E → F), IsCompact K ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n, tsupport (ψ n) ⊆ K) ∧
      (∀ i : ℕ, i ≤ k → ∀ x,
        Tendsto (fun n ↦ iteratedFDeriv ℝ i (ψ n) x) atTop (𝓝 (iteratedFDeriv ℝ i φ x))) ∧
      ∀ i : ℕ, i ≤ k → ∃ C, ∀ n x, ‖iteratedFDeriv ℝ i (ψ n) x‖ ≤ C := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hr : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), half_pos (hr n), half_lt_self (hr n)⟩
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ1 : ∀ n, (ρ n).rOut ≤ 1 := fun n ↦
    div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
  have hK : IsCompact (closedBall (0 : E) 1 + tsupport φ) := (isCompact_closedBall 0 1).add hφc
  refine ⟨closedBall 0 1 + tsupport φ, fun n ↦ (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] φ, hK,
    fun n ↦ ?_, fun n ↦ ?_, fun i hi x ↦ ?_, fun i hi ↦ ?_⟩
  · exact (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hφ.continuous.locallyIntegrable
  · exact tsupport_normed_convolution_subset (ρ n) (hρ1 n) hK.isClosed
  · simp_rw [iteratedFDeriv_normed_convolution _ hφ hφc hi]
    exact convolution_tendsto_right_of_continuous hρ (hφ.continuous_iteratedFDeriv hi) x
  · obtain ⟨C, hC⟩ := (hφ.continuous_iteratedFDeriv hi).bounded_above_of_compact_support
      (hφc.iteratedFDeriv i)
    refine ⟨C, fun n x ↦ ?_⟩
    rw [iteratedFDeriv_normed_convolution _ hφ hφc hi]
    exact norm_normed_convolution_le _ (hφ.continuous_iteratedFDeriv hi).aestronglyMeasurable hC x

/-- A function of class `C¹` with compact support on a finite-dimensional real vector space is the
pointwise limit of a sequence of smooth functions supported in a fixed compact set, such that the
derivatives converge pointwise as well and the functions and their derivatives are uniformly
bounded. -/
theorem HasCompactSupport.exists_seq_contDiff_tendsto_fderiv [CompleteSpace F] {φ : E → F}
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    ∃ (K : Set E) (ψ : ℕ → E → F), IsCompact K ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n, tsupport (ψ n) ⊆ K) ∧ (∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (φ x))) ∧
      (∀ x, Tendsto (fun n ↦ fderiv ℝ (ψ n) x) atTop (𝓝 (fderiv ℝ φ x))) ∧
      ∃ C, ∀ n x, ‖ψ n x‖ ≤ C ∧ ‖fderiv ℝ (ψ n) x‖ ≤ C := by
  obtain ⟨K, ψ, hK, hψ, hψK, hlim, hbd⟩ := hφc.exists_seq_contDiff_tendsto_iteratedFDeriv hφ
  have h0 : ((0 : ℕ) : ℕ∞ω) ≤ 1 := by simp
  have h1 : ((1 : ℕ) : ℕ∞ω) ≤ 1 := Nat.cast_one.le
  obtain ⟨C₀, hC₀⟩ := hbd 0 h0
  obtain ⟨C₁, hC₁⟩ := hbd 1 h1
  have hfderiv : ∀ (f : E → F) y,
      continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 f y) = fderiv ℝ f y := by
    intro f y
    ext v
    simp [iteratedFDeriv_one_apply]
  refine ⟨K, ψ, hK, hψ, hψK, fun x ↦ ?_, fun x ↦ ?_, max C₀ C₁, fun n x ↦ ⟨?_, ?_⟩⟩
  · simpa [Function.comp_def] using
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp (hlim 0 h0 x)
  · simpa only [Function.comp_def, hfderiv] using
      ((continuousMultilinearCurryFin1 ℝ E F).continuous.tendsto _).comp (hlim 1 h1 x)
  · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (hC₀ n x).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_one]
    exact (hC₁ n x).trans (le_max_right _ _)

namespace MeasureTheory

variable [MeasurableSpace E] [BorelSpace E]

/-- Let `f` and `g` be locally integrable. If `∫ x, fderiv ℝ φ x v * f x ∂μ = ∫ x, φ x * g x ∂μ`
holds for all smooth functions `φ` with compact support, then it holds for all functions `φ` of
class `C¹` with compact support. For a Haar measure `μ`, the hypothesis says that `-g` is the weak
derivative of `f` in the direction `v`. -/
theorem integral_fderiv_mul_eq_of_forall_smooth {μ : Measure E} {f g : E → ℂ}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) (v : E)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x v * f x ∂μ = ∫ x, φ x * g x ∂μ)
    {φ : E → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x v * f x ∂μ = ∫ x, φ x * g x ∂μ := by
  obtain ⟨K, ψ, hK, hψ, hψK, hψφ, hψφ', C, hC⟩ := hφc.exists_seq_contDiff_tendsto_fderiv hφ
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n ↦
    hK.of_isClosed_subset (isClosed_tsupport _) (hψK n)
  have hzero : ∀ n, ∀ x ∉ K, ψ n x = 0 := fun n x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hψK n hx')
  have hzero' : ∀ n, ∀ x ∉ K, fderiv ℝ (ψ n) x = 0 := fun n x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hψK n (tsupport_fderiv_subset ℝ hx'))
  have hL : Tendsto (fun n ↦ ∫ x, fderiv ℝ (ψ n) x v * f x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x v * f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x ↦ C * ‖v‖ * ‖f x‖)
      (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
    · exact (((hψ n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · exact (integrable_indicator_iff hK.measurableSet).2
        ((hf.integrableOn_isCompact hK).norm.const_mul _)
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul]
        gcongr
        exact ((fderiv ℝ (ψ n) x).le_opNorm v).trans (by gcongr; exact (hC n x).2)
      · simp [hx, hzero' n x hx]
    · exact Eventually.of_forall fun x ↦
        (((continuous_id.clm_apply continuous_const).tendsto _).comp (hψφ' x)).mul_const (f x)
  have hR : Tendsto (fun n ↦ ∫ x, ψ n x * g x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x ↦ C * ‖g x‖)
      (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
    · exact (hψ n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · exact (integrable_indicator_iff hK.measurableSet).2
        ((hg.integrableOn_isCompact hK).norm.const_mul _)
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul]
        gcongr
        exact (hC n x).1
      · simp [hx, hzero n x hx]
    · exact Eventually.of_forall fun x ↦ (hψφ x).mul_const (g x)
  exact tendsto_nhds_unique (hL.congr fun n ↦ h (ψ n) (hψ n) (hψc n)) hR

end MeasureTheory
