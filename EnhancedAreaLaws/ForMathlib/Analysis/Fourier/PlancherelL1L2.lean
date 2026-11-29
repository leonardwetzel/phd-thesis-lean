/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Plancherel's theorem and Parseval's identity on `L¹ ∩ L²`

Mathlib defines the Fourier transform on `L²` of a finite-dimensional real inner product space by
extension from Schwartz functions (`MeasureTheory.Lp.fourierTransformₗᵢ`). This file identifies it
with the Fourier integral on `L¹ ∩ L²` and deduces Plancherel's theorem and Parseval's identity
for functions in `L¹ ∩ L²`.

## Main statements

* `MeasureTheory.MemLp.coeFn_fourier_toLp`: for `f ∈ L¹ ∩ L²`, the `L²` Fourier transform of `f` is
  almost everywhere equal to the Fourier integral `𝓕 f`.
* `MeasureTheory.MemLp.eLpNorm_fourier`, `MeasureTheory.MemLp.lintegral_eNorm_fourier_sq`:
  Plancherel's theorem on `L¹ ∩ L²`.
* `MeasureTheory.MemLp.integral_inner_fourier`: Parseval's identity on `L¹ ∩ L²`.
-/

@[expose] public section

open MeasureTheory Real FourierTransform
open scoped ENNReal SchwartzMap ContDiff InnerProduct InnerProductSpace

namespace MeasureTheory

/-- The square of the `L²` seminorm of a function is the integral of its squared norm. -/
theorem eLpNorm_two_sq_eq_lintegral {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

/-- Change of variables `x ↦ a * x` in a Lebesgue integral over the real line. -/
theorem lintegral_comp_mul_left (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ x, f (a * x) = ENNReal.ofReal |a⁻¹| * ∫⁻ x, f x := by
  rw [← (measurableEmbedding_mulLeft₀ ha).lintegral_map, Real.map_volume_mul_left ha,
    lintegral_smul_measure, smul_eq_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For a function `f` in `L¹ ∩ L²`, the `L²` Fourier transform of `f` is almost everywhere equal
to the Fourier integral `𝓕 f`. -/
theorem MemLp.coeFn_fourier_toLp {f : V → F} (hf : MemLp f 2) (hf' : Integrable f) :
    (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure V)) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf'
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hcont.locallyIntegrable fun g hg hgc ↦ ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set u : 𝓢(V, ℂ) := hg₁.toSchwartzMap hg₂
  have hu' : ∀ x, u x = (g x : ℂ) := fun x ↦ rfl
  calc ∫ x, g x • (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure V)) x
      = ∫ x, u x • (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure V)) x := by
        simp [hu']
    _ = ∫ x, 𝓕 u x • (hf.toLp f) x := by
        rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
          TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    _ = ∫ x, 𝓕 u x • f x := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]
    _ = ∫ x, u x • 𝓕 f x := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
          continuous_fourierChar continuous_inner u.integrable hf'
    _ = ∫ x, g x • 𝓕 f x := by
        simp [hu']

/-- **Plancherel's theorem** on `L¹ ∩ L²`: the Fourier integral preserves the `L²` norm. -/
theorem MemLp.eLpNorm_fourier {f : V → F} (hf : MemLp f 2) (hf' : Integrable f) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (hf.coeFn_fourier_toLp hf'), ← Lp.eNorm_def, ← Lp.eNorm_toLp hf,
    eNorm_eq_iff_norm_eq, Lp.norm_fourier_eq]

/-- The Fourier integral of a function in `L¹ ∩ L²` is in `L²`. -/
theorem MemLp.memLp_fourier {f : V → F} (hf : MemLp f 2) (hf' : Integrable f) :
    MemLp (𝓕 f) 2 volume :=
  (memLp_congr_ae (hf.coeFn_fourier_toLp hf')).1 (Lp.memLp _)

/-- **Plancherel's theorem** on `L¹ ∩ L²`, in terms of Lebesgue integrals. -/
theorem MemLp.lintegral_eNorm_fourier_sq {f : V → F} (hf : MemLp f 2) (hf' : Integrable f) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [← eLpNorm_two_sq_eq_lintegral (hf.memLp_fourier hf').aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable, hf.eLpNorm_fourier hf']

/-- **Parseval's identity** on `L¹ ∩ L²`: the Fourier integral preserves the `L²` inner
product. -/
theorem MemLp.integral_inner_fourier {f g : V → F} (hf : MemLp f 2) (hf' : Integrable f)
    (hg : MemLp g 2) (hg' : Integrable g) :
    ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ := by
  have h : ⟪(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure V)), 𝓕 (hg.toLp g)⟫_ℂ =
      ⟪hf.toLp f, hg.toLp g⟫_ℂ := Lp.inner_fourier_eq _ _
  rw [L2.inner_def, L2.inner_def] at h
  calc ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ
    _ = ∫ ξ, ⟪(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure V)) ξ,
          (𝓕 (hg.toLp g) : Lp F 2 (volume : Measure V)) ξ⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_fourier_toLp hf', hg.coeFn_fourier_toLp hg'] with ξ h₁ h₂
      rw [h₁, h₂]
    _ = ∫ x, ⟪hf.toLp f x, hg.toLp g x⟫_ℂ := h
    _ = ∫ x, ⟪f x, g x⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂]

end MeasureTheory
