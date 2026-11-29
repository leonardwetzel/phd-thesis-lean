/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# `H²` regularity for the Laplacian

If a tempered distribution `f` and its Laplacian `Δ f` are both `L²` functions, then `f` lies in
the Sobolev space `H²`, so that all second derivatives of `f` are `L²` functions. The proof uses
the Fourier transform: the Bessel potential of order `2` is the operator `1 - (2 * π) ^ (-2) • Δ`.

We then reformulate this in terms of integrals against test functions, first on a
finite-dimensional real inner product space with Schwartz test functions, and then on the plane
`ℝ × ℝ` with smooth compactly supported test functions and compactly supported functions.

## Main statements

* `TemperedDistribution.besselPotential_two_apply`: the Bessel potential of order `2` is
  `f ↦ f - (2 * π) ^ (-2) • Δ f`.
* `TemperedDistribution.memSobolev_two_of_laplacian`: if `f` and `Δ f` are `L²` functions, then
  `f` belongs to the Sobolev space `H²`.
* `TemperedDistribution.memSobolev_two_iff_laplacian`: the converse also holds.
* `TemperedDistribution.memSobolev_zero_lineDerivOp_lineDerivOp_of_laplacian`: if `f` and `Δ f`
  are `L²` functions, then so are all second derivatives `∂_{v} (∂_{w} f)`.
* `MeasureTheory.exists_memLp_integral_lineDerivOp_lineDerivOp_mul_eq_of_laplacian`: if
  `G, H ∈ L²` satisfy `∫ Δ φ * G = ∫ φ * H` for all Schwartz functions `φ`, then each second
  derivative of `G` in the sense of distributions is an `L²` function.
* `MeasureTheory.exists_memLp_integral_fderiv_fderiv_mul_eq_of_laplacian`: the same statement on
  `ℝ × ℝ` for compactly supported `G, H` and smooth compactly supported test functions.
-/

public section

open scoped SchwartzMap Laplacian LineDeriv ContDiff Real
open MeasureTheory

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section normed

variable [NormedSpace ℂ F]

/-- The Fourier multiplier with a sum of two functions is the sum of the Fourier multipliers. -/
private theorem fourierMultiplierCLM_add_apply {g₁ g₂ : E → ℂ} (hg₁ : g₁.HasTemperateGrowth)
    (hg₂ : g₂.HasTemperateGrowth) (f : 𝓢'(E, F)) :
    fourierMultiplierCLM F (g₁ + g₂) f =
      fourierMultiplierCLM F g₁ f + fourierMultiplierCLM F g₂ f := by
  ext u
  simp [SchwartzMap.smulLeftCLM_add hg₁ hg₂]

/-- The Bessel potential of order `2` is the operator `1 - (2 * π) ^ (-2) • Δ`. -/
theorem besselPotential_two_apply (f : 𝓢'(E, F)) :
    besselPotential E F 2 f = f - ((2 * π) ^ 2)⁻¹ • Δ f := by
  have h : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ ↦ (1 : ℂ)) + fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    simp
  rw [besselPotential, h, fourierMultiplierCLM_add_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_const, laplacian_eq_fourierMultiplierCLM, smul_smul]
  have hπ : ((2 * π) ^ 2)⁻¹ * -(2 * π) ^ 2 = -1 := by
    rw [mul_neg, inv_mul_cancel₀ (by positivity)]
  simp [hπ, sub_eq_add_neg]

variable [CompleteSpace F]

/-- If a tempered distribution `f` and its Laplacian are `L²` functions, then `f` belongs to the
Sobolev space `H²`. -/
theorem memSobolev_two_of_laplacian {f : 𝓢'(E, F)} (hf : MemSobolev 0 2 f)
    (hΔf : MemSobolev 0 2 (Δ f)) : MemSobolev 2 2 f := by
  have h : MemSobolev 0 2 (besselPotential E F 2 f) := by
    rw [besselPotential_two_apply, ← Complex.coe_smul]
    exact hf.sub (hΔf.smul _)
  simpa using memSobolev_besselPotential_iff.mp h

end normed

section inner

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A tempered distribution belongs to the Sobolev space `H²` if and only if it and its Laplacian
are `L²` functions. -/
theorem memSobolev_two_iff_laplacian {f : 𝓢'(E, F)} :
    MemSobolev 2 2 f ↔ MemSobolev 0 2 f ∧ MemSobolev 0 2 (Δ f) :=
  ⟨fun hf ↦ ⟨hf.mono (by norm_num), by simpa using hf.laplacian⟩,
    fun h ↦ memSobolev_two_of_laplacian h.1 h.2⟩

/-- If a tempered distribution `f` and its Laplacian are `L²` functions, then so are all second
derivatives of `f`. -/
theorem memSobolev_zero_lineDerivOp_lineDerivOp_of_laplacian {f : 𝓢'(E, F)}
    (hf : MemSobolev 0 2 f) (hΔf : MemSobolev 0 2 (Δ f)) (v w : E) :
    MemSobolev 0 2 (∂_{v} (∂_{w} f)) := by
  have h := ((memSobolev_two_of_laplacian hf hΔf).lineDerivOp (m := w)).lineDerivOp (m := v)
  rwa [show (2 : ℝ) - 1 - 1 = 0 by norm_num] at h

end inner

end TemperedDistribution

namespace MeasureTheory

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The tempered distribution defined by an `L²` function `G` is `u ↦ ∫ u * G`. -/
private theorem toTemperedDistribution_toLp_apply {G : E → ℂ} (hG : MemLp G 2)
    (u : 𝓢(E, ℂ)) :
    ((hG.toLp G : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) u = ∫ x, u x * G x := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- Let `G` and `H` be `L²` functions with `Δ G = H` in the sense of distributions, i.e.
`∫ Δ φ * G = ∫ φ * H` for all Schwartz functions `φ`. Then every second derivative of `G` in the
sense of distributions is an `L²` function. Note that
`∂_{v} (∂_{w} φ) x = fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v`. -/
theorem exists_memLp_integral_lineDerivOp_lineDerivOp_mul_eq_of_laplacian {G H : E → ℂ}
    (hG : MemLp G 2) (hH : MemLp H 2)
    (h : ∀ φ : 𝓢(E, ℂ), ∫ x, Δ φ x * G x = ∫ x, φ x * H x) (v w : E) :
    ∃ W : E → ℂ, MemLp W 2 ∧ ∀ φ : 𝓢(E, ℂ), ∫ x, ∂_{v} (∂_{w} φ) x * G x = ∫ x, φ x * W x := by
  set f : 𝓢'(E, ℂ) := ((hG.toLp G : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) with hf
  have hΔ : Δ f = ((hH.toLp H : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext u
    rw [TemperedDistribution.laplacian_apply_apply, hf, toTemperedDistribution_toLp_apply,
      toTemperedDistribution_toLp_apply, h]
  have hf0 : TemperedDistribution.MemSobolev 0 2 (∂_{w} (∂_{v} f)) :=
    TemperedDistribution.memSobolev_zero_lineDerivOp_lineDerivOp_of_laplacian
      (TemperedDistribution.memSobolev_zero_iff.mpr ⟨_, rfl⟩)
      (TemperedDistribution.memSobolev_zero_iff.mpr ⟨_, hΔ⟩) w v
  obtain ⟨W, hW⟩ := TemperedDistribution.memSobolev_zero_iff.mp hf0
  refine ⟨W, Lp.memLp W, fun φ ↦ ?_⟩
  have := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hW
  simp only [TemperedDistribution.lineDerivOp_apply_apply, LineDeriv.lineDerivOp_neg,
    neg_neg] at this
  rw [hf, toTemperedDistribution_toLp_apply, Lp.toTemperedDistribution_apply] at this
  simpa only [smul_eq_mul] using this

end InnerProductSpace

section Plane

open Filter Topology

/-- Second derivatives transform under a continuous linear equivalence by the chain rule. -/
private theorem fderiv_fderiv_comp_continuousLinearEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃L[ℝ] E₂) (φ : E₂ → ℂ) (x v w : E₁) :
    fderiv ℝ (fun y ↦ fderiv ℝ (φ ∘ e) y w) x v =
      fderiv ℝ (fun z ↦ fderiv ℝ φ z (e w)) (e x) (e v) := by
  have h : (fun y ↦ fderiv ℝ (φ ∘ e) y w) = (fun z ↦ fderiv ℝ φ z (e w)) ∘ e := by
    ext y
    simp [e.comp_right_fderiv]
  rw [h, e.comp_right_fderiv]
  rfl

/-- Second derivatives at a point only depend on the function near this point. -/
private theorem fderiv_fderiv_congr_of_eventuallyEq {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {φ₁ φ₂ : E₁ → ℂ} {x : E₁} (h : φ₁ =ᶠ[𝓝 x] φ₂) (v w : E₁) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ₁ y w) x v = fderiv ℝ (fun y ↦ fderiv ℝ φ₂ y w) x v := by
  have h' : (fun y ↦ fderiv ℝ φ₁ y w) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ φ₂ y w :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp only [hy]
  rw [h'.fderiv_eq]

/-- A smooth compactly supported cut-off function which equals `1` near a given compact set. -/
private theorem exists_contDiff_hasCompactSupport_eventuallyEq_one {E₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {K : Set E₁}
    (hK : IsCompact K) :
    ∃ χ : E₁ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : E₁) := ⟨r, r + 1, hr, by linarith⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun x hx ↦ b.eventuallyEq_one_of_mem_ball (hKr hx)⟩

/-- The Euclidean plane and `ℝ × ℝ` are identified by a volume preserving linear equivalence
which maps the standard basis to `(1, 0)` and `(0, 1)`. -/
private theorem exists_euclideanSpace_equiv_prod :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ, MeasurePreserving e ∧ MeasurePreserving e.symm ∧
      e (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1, 0) ∧
      e (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, 1) := by
  refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ),
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)),
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm, ?_, ?_⟩
  · simp
  · simp

/-- Under a volume preserving identification of the Euclidean plane with `ℝ × ℝ`, the hypothesis
of `exists_memLp_integral_fderiv_fderiv_mul_eq_of_laplacian` gives the corresponding identity for
Schwartz test functions on the Euclidean plane. Since `G` and `H` have compact support, a Schwartz
function may be multiplied by a cut-off function which equals `1` near their supports. -/
private theorem integral_laplacian_mul_comp_eq_of_laplacian {G H : ℝ × ℝ → ℂ}
    (hGc : HasCompactSupport G) (hHc : HasCompactSupport H)
    (h : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (fderiv ℝ (fun y ↦ fderiv ℝ φ y (1, 0)) x (1, 0) +
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (0, 1)) x (0, 1)) * G x = ∫ x, φ x * H x)
    {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ} (he : MeasurePreserving e)
    (he0 : e (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1, 0))
    (he1 : e (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, 1))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∫ x, Δ ψ x * (G ∘ e) x = ∫ x, ψ x * (H ∘ e) x := by
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  obtain ⟨χ, hχs, hχc, hχ1⟩ :=
    exists_contDiff_hasCompactSupport_eventuallyEq_one (hGc.isCompact.union hHc.isCompact)
  set φ₀ : ℝ × ℝ → ℂ := ψ ∘ e.symm with hφ₀
  set φ : ℝ × ℝ → ℂ := fun y ↦ (χ y : ℂ) * φ₀ y with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp hχs).mul ((ψ.smooth ⊤).comp e.symm.contDiff)
  have hφc : HasCompactSupport φ := (hχc.comp_left Complex.ofReal_zero).mul_right
  have hloc : ∀ y ∈ tsupport G ∪ tsupport H, φ =ᶠ[𝓝 y] φ₀ := fun y hy ↦
    (hχ1 y hy).mono fun z hz ↦ by simp [hφ, hz]
  have hψ : (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) = φ₀ ∘ e := by
    ext y
    simp [hφ₀]
  have hΔ : ∀ x, Δ ψ x = fderiv ℝ (fun y ↦ fderiv ℝ φ₀ y (1, 0)) (e x) (1, 0) +
      fderiv ℝ (fun y ↦ fderiv ℝ φ₀ y (0, 1)) (e x) (0, 1) := by
    intro x
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ), ← he0, ← he1,
      ← fderiv_fderiv_comp_continuousLinearEquiv, ← fderiv_fderiv_comp_continuousLinearEquiv,
      ← hψ]
    simp only [Fin.sum_univ_two, add_apply]
    rfl
  have hL : ∀ y, (fderiv ℝ (fun z ↦ fderiv ℝ φ z (1, 0)) y (1, 0) +
      fderiv ℝ (fun z ↦ fderiv ℝ φ z (0, 1)) y (0, 1)) * G y =
      (fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (1, 0)) y (1, 0) +
      fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (0, 1)) y (0, 1)) * G y := by
    intro y
    by_cases hy : y ∈ tsupport G
    · rw [fderiv_fderiv_congr_of_eventuallyEq (hloc y (Or.inl hy)),
        fderiv_fderiv_congr_of_eventuallyEq (hloc y (Or.inl hy))]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hR : ∀ y, φ y * H y = φ₀ y * H y := by
    intro y
    by_cases hy : y ∈ tsupport H
    · rw [(hloc y (Or.inr hy)).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  calc ∫ x, Δ ψ x * (G ∘ e) x
      = ∫ x, (fderiv ℝ (fun y ↦ fderiv ℝ φ₀ y (1, 0)) (e x) (1, 0) +
          fderiv ℝ (fun y ↦ fderiv ℝ φ₀ y (0, 1)) (e x) (0, 1)) * G (e x) := by
        simp only [hΔ, Function.comp_apply]
    _ = ∫ y, (fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (1, 0)) y (1, 0) +
          fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (0, 1)) y (0, 1)) * G y :=
        he.integral_comp hemb (fun y ↦ (fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (1, 0)) y (1, 0) +
          fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (0, 1)) y (0, 1)) * G y)
    _ = ∫ y, (fderiv ℝ (fun z ↦ fderiv ℝ φ z (1, 0)) y (1, 0) +
          fderiv ℝ (fun z ↦ fderiv ℝ φ z (0, 1)) y (0, 1)) * G y := by
        simp only [hL]
    _ = ∫ y, φ y * H y := h φ hφs hφc
    _ = ∫ y, φ₀ y * H y := by simp only [hR]
    _ = ∫ x, φ₀ (e x) * H (e x) := (he.integral_comp hemb (fun y ↦ φ₀ y * H y)).symm
    _ = ∫ x, ψ x * (H ∘ e) x := by simp [hφ₀]

/-- **`H²` regularity for the Laplacian in the plane.** Let `G` and `H` be compactly supported
`L²` functions on `ℝ × ℝ` with `Δ G = H` in the sense of distributions, tested against smooth
compactly supported functions. Then every second derivative of `G` in the sense of distributions
is an `L²` function. -/
theorem exists_memLp_integral_fderiv_fderiv_mul_eq_of_laplacian
    {G H : ℝ × ℝ → ℂ} (hG : MemLp G 2) (hH : MemLp H 2)
    (hGc : HasCompactSupport G) (hHc : HasCompactSupport H)
    (h : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (fderiv ℝ (fun y ↦ fderiv ℝ φ y (1, 0)) x (1, 0) +
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (0, 1)) x (0, 1)) * G x = ∫ x, φ x * H x)
    (v w : ℝ × ℝ) :
    ∃ W : ℝ × ℝ → ℂ, MemLp W 2 ∧ ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v * G x = ∫ x, φ x * W x := by
  obtain ⟨e, he, he', he0, he1⟩ := exists_euclideanSpace_equiv_prod
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  obtain ⟨W, hW, hWeq⟩ := exists_memLp_integral_lineDerivOp_lineDerivOp_mul_eq_of_laplacian
    (hG.comp_measurePreserving he) (hH.comp_measurePreserving he)
    (integral_laplacian_mul_comp_eq_of_laplacian hGc hHc h he he0 he1) (e.symm v) (e.symm w)
  refine ⟨W ∘ e.symm, hW.comp_measurePreserving he', fun φ hφs hφc ↦ ?_⟩
  set ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    (hφc.comp_homeomorph e.toHomeomorph).toSchwartzMap (hφs.comp e.contDiff)
  have hψ : ∀ x, ∂_{e.symm v} (∂_{e.symm w} ψ) x = fderiv ℝ (fun y ↦ fderiv ℝ φ y w) (e x) v := by
    intro x
    have h₁ := fderiv_fderiv_comp_continuousLinearEquiv e φ x (e.symm v) (e.symm w)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h₁
    exact h₁
  calc ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v * G x
      = ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y w) (e x) v * G (e x) :=
        (he.integral_comp hemb (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y w) z v * G z)).symm
    _ = ∫ x, ψ x * W x := by
        rw [← hWeq ψ]
        simp only [hψ, Function.comp_apply]
    _ = ∫ x, φ (e x) * (W ∘ e.symm) (e x) := by
        simp [ψ]
    _ = ∫ x, φ x * (W ∘ e.symm) x := he.integral_comp hemb (fun y ↦ φ y * (W ∘ e.symm) y)

end Plane

end MeasureTheory
