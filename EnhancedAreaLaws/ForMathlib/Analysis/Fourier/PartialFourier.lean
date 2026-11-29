/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLM
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.PlancherelL1L2

/-!
# The partial Fourier transform on `L²(ℝ × ℝ)`

Lemma 2.1.3 of the thesis and the proof of Proposition 2.1.1 use the partial Fourier transform
`F₂` on `L²(ℝ²)`, the Fourier transform in the second variable. In this file we construct it as a
linear isometric equivalence of `L²(ℝ × ℝ)`, both with mathlib's normalization
`𝓕 f ξ = ∫ exp (-2πi x ξ) f x dx` and with the normalization of the thesis,
`(F₂ φ) (x, k) = (2π) ^ (-1/2) ∫ exp (-i k y) φ (x, y) dy`.

Both are special cases of the transform with frequency scale `c ≠ 0`,
`(x, k) ↦ √|c| * ∫ exp (-2πi c y k) f (x, y) dy`, whose inverse is the transform with scale `-c`.

## Main definitions

* `Real.partialFourierIntegral c f`: the function `(x, k) ↦ √|c| * ∫ exp (-2πi c y k) f (x, y) dy`
  for `f : ℝ × ℝ → ℂ`.
* `MeasureTheory.Lp.partialFourierScaled c hc`: for `c ≠ 0`, the unitary operator on `L²(ℝ × ℝ)`
  which is given by `Real.partialFourierIntegral c` on the functions `f` such that `y ↦ f (x, y)`
  is integrable for almost every `x`.
* `MeasureTheory.Lp.partialFourier`: the partial Fourier transform with mathlib's normalization,
  the case `c = 1`.
* `MeasureTheory.Lp.partialFourierAngular`: the partial Fourier transform `F₂` of the thesis, with
  angular frequency, the case `c = (2π)⁻¹`.

## Main statements

* `MeasureTheory.Lp.coeFn_partialFourier_toLp`, `MeasureTheory.Lp.coeFn_partialFourier_symm_toLp`:
  on `L¹ ∩ L²`, the partial Fourier transform and its inverse are given by the Fourier integrals in
  the second variable. The versions with the suffix `_of_ae_integrable` only assume that `f` is in
  `L²` and that `y ↦ f (x, y)` is integrable for almost every `x`.
* `MeasureTheory.Lp.coeFn_partialFourierAngular_toLp`,
  `MeasureTheory.Lp.coeFn_partialFourierAngular_symm_toLp`: the same for `F₂` and its inverse.
* `MeasureTheory.Lp.partialFourierScaled_symm`: the inverse of the transform with scale `c` is the
  transform with scale `-c`.
* `MeasureTheory.Lp.partialFourierScaled_map_of_ae_eq_mul_fst`: the partial Fourier transforms
  commute with every bounded operator which is the multiplication by a function of the first
  variable. Special cases are `MeasureTheory.Lp.partialFourier_indicatorCLM` (indicator functions
  of `S ×ˢ univ`) and `MeasureTheory.Lp.partialFourier_lpSMul` (essentially bounded functions).
* `MeasureTheory.Lp.coeFn_partialFourier_toLp_mul`: the partial Fourier transform of
  `(x, y) ↦ g x * h y` with `g ∈ L²(ℝ)` and `h ∈ L¹(ℝ) ∩ L²(ℝ)` is `(x, k) ↦ g x * 𝓕 h k`. The
  version for `F₂` is `MeasureTheory.Lp.coeFn_partialFourierAngular_toLp_mul`.
* `MeasureTheory.Lp.coeFn_partialFourier_lineDerivOp`,
  `MeasureTheory.Lp.coeFn_partialFourierAngular_lineDerivOp`: the partial Fourier transform turns
  the derivative `∂/∂y` of a Schwartz function into the multiplication by `2πi k`, and `F₂` turns
  it into the multiplication by `i k`.

## Implementation notes

* Let `D` be the subspace of `L²(ℝ × ℝ)` of the functions `f` such that `y ↦ f (x, y)` is
  integrable for almost every `x` (`MeasureTheory.Lp.aeIntegrableSliceSubmodule`). It contains
  `L¹ ∩ L²` and the Schwartz functions, hence it is dense. For `f ∈ D`, Plancherel's theorem on
  `L¹(ℝ) ∩ L²(ℝ)` on almost every line `{x} × ℝ` and Tonelli's theorem show that
  `Real.partialFourierIntegral c f` has the same `L²` norm as `f`. Hence
  `Real.partialFourierIntegral c` extends from `D` to a linear isometry of `L²(ℝ × ℝ)`,
  `MeasureTheory.Lp.partialFourierScaledₗᵢ c hc`.
* Fubini's theorem on almost every line `{x} × ℝ` shows that the isometries with the scales `c`
  and `-c` are adjoint to each other on `D`, hence on `L²(ℝ × ℝ)`. Two isometries which are adjoint
  to each other are inverse to each other, so the construction of the inverse needs no Fourier
  inversion theorem.
* The transform `F₂` of the thesis is the transform with scale `(2π)⁻¹`, so it is not necessary to
  compose with a dilation in the second variable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### The partial Fourier integral -/

namespace Real

variable {c : ℝ} {f g : ℝ × ℝ → ℂ}

/-- The Fourier integral in the second variable with frequency scale `c`, normalized so that it
preserves the `L²` norm for `c ≠ 0`: the function `(x, k) ↦ √|c| * ∫ exp (-2πi c y k) f (x, y) dy`.
-/
@[pp_nodot]
def partialFourierIntegral (c : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  √|c| * ∫ y, Complex.exp (-(2 * π * c * y * p.2 : ℝ) * Complex.I) * f (p.1, y)

/-- The partial Fourier integral in terms of the Fourier transforms of the functions
`y ↦ f (x, y)`. -/
theorem partialFourierIntegral_eq_fourier (c : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialFourierIntegral c f p = √|c| * 𝓕 (fun y ↦ f (p.1, y)) (c * p.2) := by
  rw [partialFourierIntegral, fourier_real_eq_integral_exp_smul]
  congr 2 with y
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The partial Fourier integral of a strongly measurable function is strongly measurable. -/
theorem stronglyMeasurable_partialFourierIntegral (c : ℝ) (hf : StronglyMeasurable f) :
    StronglyMeasurable (partialFourierIntegral c f) := by
  have h : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
      Complex.exp (-(2 * π * c * q.2 * q.1.2 : ℝ) * Complex.I) * f (q.1.1, q.2) :=
    (Continuous.stronglyMeasurable (by fun_prop)).mul (hf.comp_measurable (by fun_prop))
  exact stronglyMeasurable_const.mul (h.integral_prod_right' (ν := volume))

/-- The partial Fourier integral only depends on the almost everywhere class of the function. -/
theorem partialFourierIntegral_congr_ae (c : ℝ) (h : f =ᵐ[volume] g) :
    partialFourierIntegral c f =ᵐ[volume] partialFourierIntegral c g := by
  rw [Measure.volume_eq_prod] at h ⊢
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod h)] with p hp
  simp only [partialFourierIntegral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hp] with y hy
  rw [hy]

/-- The partial Fourier integral of an almost everywhere strongly measurable function is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_partialFourierIntegral (c : ℝ) (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (partialFourierIntegral c f) :=
  (stronglyMeasurable_partialFourierIntegral c
    hf.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (partialFourierIntegral_congr_ae c hf.ae_eq_mk).symm

private theorem eNorm_sqrt_abs_sq_mul (hc : c ≠ 0) :
    ‖((√|c| : ℝ) : ℂ)‖ₑ ^ 2 * ENNReal.ofReal |c⁻¹| = 1 := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg c),
    ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 hc),
    ENNReal.ofReal_one]

/-- **Plancherel's theorem** for the partial Fourier integral, in terms of Lebesgue integrals: for
`c ≠ 0` and a function `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable for almost every
`x`, the partial Fourier integral of `f` has the same `L²` norm as `f`. -/
theorem lintegral_eNorm_partialFourierIntegral_sq (hc : c ≠ 0) (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    ∫⁻ p, ‖partialFourierIntegral c f p‖ₑ ^ 2 = ∫⁻ p, ‖f p‖ₑ ^ 2 := by
  -- Plancherel's theorem on almost every line `{x} × ℝ`, and Tonelli's theorem
  have hm := aestronglyMeasurable_partialFourierIntegral c hf.aestronglyMeasurable
  rw [Measure.volume_eq_prod, lintegral_prod _ (hm.eNorm.pow_const 2),
    lintegral_prod _ (hf.aestronglyMeasurable.eNorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf', hf.prodMk_left] with x hx1 hx2
  simp_rw [partialFourierIntegral_eq_fourier, eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_comp_mul_left (fun ξ ↦ ‖𝓕 (fun y ↦ f (x, y)) ξ‖ₑ ^ 2) hc,
    hx2.lintegral_eNorm_fourier_sq hx1, ← mul_assoc, eNorm_sqrt_abs_sq_mul hc, one_mul]

/-- **Plancherel's theorem** for the partial Fourier integral. -/
theorem eLpNorm_partialFourierIntegral (hc : c ≠ 0) (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    eLpNorm (partialFourierIntegral c f) 2 volume = eLpNorm f 2 volume := by
  have h := lintegral_eNorm_partialFourierIntegral_sq hc hf hf'
  rw [← eLpNorm_two_sq_eq_lintegral
      (aestronglyMeasurable_partialFourierIntegral c hf.aestronglyMeasurable),
    ← eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable] at h
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h

/-- The partial Fourier integral of a function `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is
integrable for almost every `x` is in `L²(ℝ × ℝ)`. -/
theorem memLp_partialFourierIntegral (c : ℝ) (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    MemLp (partialFourierIntegral c f) 2 volume := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h : partialFourierIntegral 0 f = 0 := by
      ext p
      simp [partialFourierIntegral]
    rw [h]
    exact MemLp.zero
  · exact (eLpNorm_partialFourierIntegral hc hf hf').trans_lt hf

private theorem norm_cexp_neg_ofReal_mul_I (x : ℝ) :
    ‖Complex.exp (-(x : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

private theorem integrable_cexp_mul {u : ℝ → ℂ} (hu : Integrable u) (c k : ℝ) :
    Integrable fun y ↦ Complex.exp (-(2 * π * c * y * k : ℝ) * Complex.I) * u y :=
  hu.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y ↦ (norm_cexp_neg_ofReal_mul_I _).le)

/-- The partial Fourier integral is additive on the functions `f` such that `y ↦ f (x, y)` is
integrable for almost every `x`. -/
theorem partialFourierIntegral_add_ae (c : ℝ) (hf : ∀ᵐ x, Integrable fun y ↦ f (x, y))
    (hg : ∀ᵐ x, Integrable fun y ↦ g (x, y)) :
    partialFourierIntegral c (f + g) =ᵐ[volume]
      partialFourierIntegral c f + partialFourierIntegral c g := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf.and hg)] with p hp
  simp only [partialFourierIntegral, Pi.add_apply, mul_add]
  rw [integral_add (integrable_cexp_mul hp.1 c p.2) (integrable_cexp_mul hp.2 c p.2), mul_add]

/-- The partial Fourier integral commutes with the multiplication by functions of the first
variable. -/
theorem partialFourierIntegral_mul_fst (c : ℝ) (a : ℝ → ℂ) (f : ℝ × ℝ → ℂ) :
    partialFourierIntegral c (fun p ↦ a p.1 * f p) =
      fun p ↦ a p.1 * partialFourierIntegral c f p := by
  ext p
  simp only [partialFourierIntegral]
  simp_rw [← integral_const_mul]
  congr 1 with y
  ring

/-- The partial Fourier integral commutes with the multiplication by scalars. -/
theorem partialFourierIntegral_smul (c : ℝ) (a : ℂ) (f : ℝ × ℝ → ℂ) :
    partialFourierIntegral c (a • f) = a • partialFourierIntegral c f :=
  partialFourierIntegral_mul_fst c (fun _ ↦ a) f

/-- The indicator function of `S ×ˢ univ` is a function of the first variable. -/
private theorem indicator_prod_univ_eq_mul {S : Set ℝ} (g : ℝ × ℝ → ℂ) :
    (S ×ˢ Set.univ).indicator g = fun p ↦ S.indicator 1 p.1 * g p := by
  ext p
  by_cases hp : p.1 ∈ S <;> simp [Set.indicator, hp]

/-- The partial Fourier integral commutes with the multiplication by the indicator function of
`S ×ˢ univ`. -/
theorem partialFourierIntegral_indicator (c : ℝ) {S : Set ℝ} (f : ℝ × ℝ → ℂ) :
    partialFourierIntegral c ((S ×ˢ Set.univ).indicator f) =
      (S ×ˢ Set.univ).indicator (partialFourierIntegral c f) := by
  rw [indicator_prod_univ_eq_mul, indicator_prod_univ_eq_mul, partialFourierIntegral_mul_fst]

/-- The identity behind the adjoint relation between the partial Fourier integrals with scales `c`
and `-c`, on one line `{x} × ℝ`. -/
private theorem integral_conj_partialFourier_mul (c : ℝ) {u v : ℝ → ℂ} (hu : Integrable u)
    (hv : Integrable v) :
    ∫ k, conj (√|c| * ∫ y, Complex.exp (-(2 * π * c * y * k : ℝ) * Complex.I) * u y) * v k =
      ∫ y, conj (u y) *
        (√|-c| * ∫ k, Complex.exp (-(2 * π * -c * k * y : ℝ) * Complex.I) * v k) := by
  have hK (y k : ℝ) : conj (Complex.exp (-(2 * π * c * y * k : ℝ) * Complex.I)) =
      Complex.exp (-(2 * π * -c * k * y : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  calc ∫ k, conj (√|c| * ∫ y, Complex.exp (-(2 * π * c * y * k : ℝ) * Complex.I) * u y) * v k
      = ∫ k, ∫ y, √|c| * Complex.exp (-(2 * π * -c * k * y : ℝ) * Complex.I) * conj (u y) *
          v k := by
        congr 1 with k
        rw [map_mul, ← integral_conj, Complex.conj_ofReal, ← integral_const_mul,
          ← integral_mul_const]
        congr 1 with y
        rw [map_mul, hK]
        ring
    _ = ∫ y, ∫ k, √|c| * Complex.exp (-(2 * π * -c * k * y : ℝ) * Complex.I) * conj (u y) *
          v k := by
        -- Fubini's theorem; the integrand is dominated by `√|c| * ‖v k‖ * ‖u y‖`
        refine integral_integral_swap ?_
        refine Integrable.mono' (((hv.norm.mul_prod hu.norm).const_mul √|c|)) ?_
          (ae_of_all _ fun ⟨k, y⟩ ↦ ?_)
        · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (Complex.continuous_conj.comp_aestronglyMeasurable hu.1.comp_snd)).mul hv.1.comp_fst
        · simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
            norm_cexp_neg_ofReal_mul_I, RCLike.norm_conj, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          apply le_of_eq
          ring
    _ = ∫ y, conj (u y) *
          (√|-c| * ∫ k, Complex.exp (-(2 * π * -c * k * y : ℝ) * Complex.I) * v k) := by
        congr 1 with y
        rw [abs_neg, ← integral_const_mul, ← integral_const_mul]
        congr 1 with k
        ring

end Real

namespace MeasureTheory

open Real

/-- If `f = g` almost everywhere on a product space and `y ↦ f (x, y)` is integrable for almost
every `x`, then so is `y ↦ g (x, y)`. -/
theorem ae_integrable_prodMk_left_of_ae_eq {α β E : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [SFinite ν] [NormedAddCommGroup E]
    {f g : α × β → E} (hfg : f =ᵐ[μ.prod ν] g) (hf : ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ g (x, y)) ν := by
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hfg] with x hfx hx
  exact hfx.congr hx

namespace Lp

/-! ### The isometric extension from a dense subspace -/

/-- The subspace of `L²(ℝ × ℝ)` of the functions `f` such that `y ↦ f (x, y)` is integrable for
almost every `x`. It contains `L¹ ∩ L²`, and it is dense in `L²(ℝ × ℝ)`. -/
def aeIntegrableSliceSubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) where
  carrier := {f | ∀ᵐ x, Integrable fun y ↦ f (x, y)}
  add_mem' {f g} hf hg := ae_integrable_prodMk_left_of_ae_eq (Lp.coeFn_add f g).symm <| by
    filter_upwards [hf, hg] with x hfx hgx
    exact hfx.add hgx
  zero_mem' := ae_integrable_prodMk_left_of_ae_eq (Lp.coeFn_zero ℂ 2 volume).symm <| by
    filter_upwards with x
    exact integrable_zero ℝ ℂ volume
  smul_mem' a f hf := ae_integrable_prodMk_left_of_ae_eq (Lp.coeFn_smul a f).symm <| by
    filter_upwards [hf] with x hfx
    exact hfx.const_mul a

/-- A function `f ∈ L²(ℝ × ℝ)` belongs to `aeIntegrableSliceSubmodule` if and only if
`y ↦ f (x, y)` is integrable for almost every `x`. -/
theorem mem_aeIntegrableSliceSubmodule {f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} :
    f ∈ aeIntegrableSliceSubmodule ↔ ∀ᵐ x, Integrable fun y ↦ f (x, y) :=
  Iff.rfl

/-- The class in `L²(ℝ × ℝ)` of a function `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable
for almost every `x` belongs to `aeIntegrableSliceSubmodule`. -/
theorem toLp_mem_aeIntegrableSliceSubmodule {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) : hf.toLp f ∈ aeIntegrableSliceSubmodule :=
  ae_integrable_prodMk_left_of_ae_eq hf.coeFn_toLp.symm hf'

/-- The submodule `aeIntegrableSliceSubmodule` is dense in `L²(ℝ × ℝ)`, since it contains the
Schwartz functions. -/
theorem denseRange_aeIntegrableSliceSubmodule_subtype :
    DenseRange aeIntegrableSliceSubmodule.subtype := by
  refine Dense.mono ?_ (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2)
    (μ := (volume : Measure (ℝ × ℝ))) ENNReal.ofNat_ne_top)
  rintro _ ⟨φ, rfl⟩
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h : Integrable (φ : ℝ × ℝ → ℂ) ((volume : Measure ℝ).prod volume) := φ.integrable
  exact ae_integrable_prodMk_left_of_ae_eq (φ.coeFn_toLp 2 volume).symm h.prod_right_ae

/-- The partial Fourier integral `Real.partialFourierIntegral c` as a linear map from the dense
subspace `aeIntegrableSliceSubmodule` to `L²(ℝ × ℝ)`. -/
def partialFourierIntegralₗ (c : ℝ) :
    aeIntegrableSliceSubmodule →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun f := (memLp_partialFourierIntegral c (Lp.memLp f.val) f.property).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    exact (partialFourierIntegral_congr_ae c (Lp.coeFn_add _ _)).trans
      (partialFourierIntegral_add_ae c f.property g.property)
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    rw [← partialFourierIntegral_smul]
    exact partialFourierIntegral_congr_ae c (Lp.coeFn_smul _ _)

/-- The function `partialFourierIntegralₗ c f` is almost everywhere equal to the partial Fourier
integral of `f`. -/
theorem coeFn_partialFourierIntegralₗ (c : ℝ) (f : aeIntegrableSliceSubmodule) :
    partialFourierIntegralₗ c f =ᵐ[volume] partialFourierIntegral c f :=
  (memLp_partialFourierIntegral c (Lp.memLp f.val) f.property).coeFn_toLp

/-- For `c ≠ 0`, the map `partialFourierIntegralₗ c` preserves the `L²` norm. -/
theorem norm_partialFourierIntegralₗ {c : ℝ} (hc : c ≠ 0) (f : aeIntegrableSliceSubmodule) :
    ‖partialFourierIntegralₗ c f‖ = ‖aeIntegrableSliceSubmodule.subtype f‖ := by
  simp only [partialFourierIntegralₗ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.subtype_apply]
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_partialFourierIntegral hc (Lp.memLp _) f.property]

/-- For `c ≠ 0`, the extension of `partialFourierIntegralₗ c` from the dense subspace
`aeIntegrableSliceSubmodule` to a linear isometry of `L²(ℝ × ℝ)`. -/
def partialFourierScaledₗᵢ (c : ℝ) (hc : c ≠ 0) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (partialFourierIntegralₗ c).extendOfIsometry denseRange_aeIntegrableSliceSubmodule_subtype
    (norm_partialFourierIntegralₗ hc)

/-- On `aeIntegrableSliceSubmodule`, the isometry `partialFourierScaledₗᵢ c hc` agrees with
`partialFourierIntegralₗ c`. -/
theorem partialFourierScaledₗᵢ_of_mem {c : ℝ} (hc : c ≠ 0)
    {f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} (hf : f ∈ aeIntegrableSliceSubmodule) :
    partialFourierScaledₗᵢ c hc f = partialFourierIntegralₗ c ⟨f, hf⟩ :=
  (partialFourierIntegralₗ c).extendOfIsometry_eq denseRange_aeIntegrableSliceSubmodule_subtype
    (norm_partialFourierIntegralₗ hc) ⟨f, hf⟩

/-- On `aeIntegrableSliceSubmodule`, the isometry `partialFourierScaledₗᵢ c hc` is given by the
partial Fourier integral. -/
theorem coeFn_partialFourierScaledₗᵢ_of_mem {c : ℝ} (hc : c ≠ 0)
    {f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} (hf : f ∈ aeIntegrableSliceSubmodule) :
    partialFourierScaledₗᵢ c hc f =ᵐ[volume] partialFourierIntegral c f := by
  rw [partialFourierScaledₗᵢ_of_mem hc hf]
  exact coeFn_partialFourierIntegralₗ c _

/-- For `f` and `g` in `aeIntegrableSliceSubmodule`, the isometries with the scales `c` and `-c`
are adjoint to each other: this is Fubini's theorem on almost every line `{x} × ℝ`. -/
private theorem inner_partialFourierScaledₗᵢ_of_mem {c : ℝ} (hc : c ≠ 0)
    {f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} (hf : f ∈ aeIntegrableSliceSubmodule)
    (hg : g ∈ aeIntegrableSliceSubmodule) :
    ⟪partialFourierScaledₗᵢ c hc f, g⟫_ℂ =
      ⟪f, partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc) g⟫_ℂ := by
  have e1 : (fun p ↦ ⟪partialFourierScaledₗᵢ c hc f p, g p⟫_ℂ) =ᵐ[volume]
      fun p ↦ conj (partialFourierIntegral c f p) * g p := by
    filter_upwards [coeFn_partialFourierScaledₗᵢ_of_mem hc hf] with p hp
    rw [hp, RCLike.inner_apply, mul_comm]
  have e2 : (fun p ↦ ⟪f p, partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc) g p⟫_ℂ) =ᵐ[volume]
      fun p ↦ conj (f p) * partialFourierIntegral (-c) g p := by
    filter_upwards [coeFn_partialFourierScaledₗᵢ_of_mem (neg_ne_zero.2 hc) hg] with p hp
    rw [hp, RCLike.inner_apply, mul_comm]
  have i1 := (L2.integrable_inner (𝕜 := ℂ) (partialFourierScaledₗᵢ c hc f) g).congr e1
  have i2 := (L2.integrable_inner (𝕜 := ℂ) f
    (partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc) g)).congr e2
  rw [L2.inner_def, L2.inner_def, integral_congr_ae e1, integral_congr_ae e2]
  calc ∫ p, conj (partialFourierIntegral c f p) * g p
      = ∫ x, ∫ k, conj (partialFourierIntegral c f (x, k)) * g (x, k) := integral_prod _ i1
    _ = ∫ x, ∫ y, conj (f (x, y)) * partialFourierIntegral (-c) g (x, y) := by
        refine integral_congr_ae ?_
        filter_upwards [hf, hg] with x hfx hgx
        simp only [partialFourierIntegral]
        exact integral_conj_partialFourier_mul c hfx hgx
    _ = ∫ p, conj (f p) * partialFourierIntegral (-c) g p := (integral_prod _ i2).symm

/-- The isometries with the scales `c` and `-c` are adjoint to each other. -/
theorem inner_partialFourierScaledₗᵢ {c : ℝ} (hc : c ≠ 0)
    (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⟪partialFourierScaledₗᵢ c hc f, g⟫_ℂ =
      ⟪f, partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc) g⟫_ℂ := by
  refine DenseRange.induction_on₂ denseRange_aeIntegrableSliceSubmodule_subtype ?_
    (fun f g ↦ inner_partialFourierScaledₗᵢ_of_mem hc f.property g.property) f g
  exact isClosed_eq (((partialFourierScaledₗᵢ c hc).continuous.comp continuous_fst).inner
    continuous_snd) (continuous_fst.inner
      ((partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc)).continuous.comp continuous_snd))

/-! ### The partial Fourier transform with frequency scale `c` -/

/-- The partial Fourier transform with frequency scale `c ≠ 0`, a unitary operator on
`L²(ℝ × ℝ)`. On the functions `f` such that `y ↦ f (x, y)` is integrable for almost every `x`, it
is given by `(x, k) ↦ √|c| * ∫ exp (-2πi c y k) f (x, y) dy`, see
`MeasureTheory.Lp.coeFn_partialFourierScaled_toLp`. Its inverse is the transform with scale `-c`,
see `MeasureTheory.Lp.partialFourierScaled_symm`. -/
def partialFourierScaled (c : ℝ) (hc : c ≠ 0) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toLinearMap := (partialFourierScaledₗᵢ c hc).toLinearMap
  invFun := partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc)
  left_inv f := ext_inner_left ℂ fun g ↦
    (inner_partialFourierScaledₗᵢ hc g _).symm.trans
      ((partialFourierScaledₗᵢ c hc).inner_map_map g f)
  right_inv f := ext_inner_right ℂ fun g ↦
    (inner_partialFourierScaledₗᵢ hc _ g).trans
      ((partialFourierScaledₗᵢ (-c) (neg_ne_zero.2 hc)).inner_map_map f g)
  norm_map' := (partialFourierScaledₗᵢ c hc).norm_map

/-- The inverse of the partial Fourier transform with scale `c` is the partial Fourier transform
with scale `-c`. -/
theorem partialFourierScaled_symm {c : ℝ} (hc : c ≠ 0) :
    (partialFourierScaled c hc).symm = partialFourierScaled (-c) (neg_ne_zero.2 hc) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable for almost every `x`,
the partial Fourier transform with scale `c` is given by the partial Fourier integral. -/
theorem coeFn_partialFourierScaled_of_ae_integrable {c : ℝ} (hc : c ≠ 0)
    {f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} (hf : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    partialFourierScaled c hc f =ᵐ[volume] partialFourierIntegral c f :=
  coeFn_partialFourierScaledₗᵢ_of_mem hc hf

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable for almost every `x`,
the partial Fourier transform with scale `c` is given by the partial Fourier integral. -/
theorem coeFn_partialFourierScaled_toLp {c : ℝ} (hc : c ≠ 0) {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    partialFourierScaled c hc (hf.toLp f) =ᵐ[volume] partialFourierIntegral c f :=
  (coeFn_partialFourierScaled_of_ae_integrable hc
    (toLp_mem_aeIntegrableSliceSubmodule hf hf')).trans
    (partialFourierIntegral_congr_ae c hf.coeFn_toLp)

/-! ### The partial Fourier transform -/

/-- The Fourier transform in the second variable on `L²(ℝ × ℝ)`, with mathlib's normalization
`𝓕 f ξ = ∫ exp (-2πi x ξ) f x dx`. -/
def partialFourier :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  partialFourierScaled 1 one_ne_zero

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable for almost every `x`,
the partial Fourier transform is given by the Fourier integral in the second variable. -/
theorem coeFn_partialFourier_toLp_of_ae_integrable {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    partialFourier (hf.toLp f) =ᵐ[volume]
      fun p ↦ ∫ y : ℝ, Complex.exp (-(2 * π * y * p.2 : ℝ) * Complex.I) * f (p.1, y) := by
  filter_upwards [coeFn_partialFourierScaled_toLp one_ne_zero hf hf'] with p hp
  rw [partialFourier, hp, partialFourierIntegral]
  simp only [abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one]

/-- On `L¹ ∩ L²`, the partial Fourier transform is given by the Fourier integral in the second
variable. -/
theorem coeFn_partialFourier_toLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) (hf' : Integrable f) :
    partialFourier (hf.toLp f) =ᵐ[volume]
      fun p ↦ ∫ y : ℝ, Complex.exp (-(2 * π * y * p.2 : ℝ) * Complex.I) * f (p.1, y) :=
  coeFn_partialFourier_toLp_of_ae_integrable hf hf'.prod_right_ae

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable for almost every `x`,
the partial Fourier transform is given by the Fourier transforms of the functions
`y ↦ f (x, y)`. -/
theorem coeFn_partialFourier_toLp_eq_fourier {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    partialFourier (hf.toLp f) =ᵐ[volume] fun p ↦ 𝓕 (fun y ↦ f (p.1, y)) p.2 := by
  filter_upwards [coeFn_partialFourierScaled_toLp one_ne_zero hf hf'] with p hp
  rw [partialFourier, hp, partialFourierIntegral_eq_fourier]
  simp only [abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul]

/-- The inverse of the partial Fourier transform is the partial Fourier transform with
scale `-1`. -/
theorem partialFourier_symm :
    partialFourier.symm = partialFourierScaled (-1) (neg_ne_zero.2 one_ne_zero) :=
  partialFourierScaled_symm one_ne_zero

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `k ↦ f (x, k)` is integrable for almost every `x`,
the inverse partial Fourier transform is given by the inverse Fourier integral in the second
variable. -/
theorem coeFn_partialFourier_symm_toLp_of_ae_integrable {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun k ↦ f (x, k)) :
    partialFourier.symm (hf.toLp f) =ᵐ[volume]
      fun p ↦ ∫ k : ℝ, Complex.exp ((2 * π * k * p.2 : ℝ) * Complex.I) * f (p.1, k) := by
  rw [partialFourier_symm]
  filter_upwards [coeFn_partialFourierScaled_toLp (neg_ne_zero.2 one_ne_zero) hf hf'] with p hp
  rw [hp, partialFourierIntegral]
  simp only [abs_neg, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  congr 1 with k
  congr 2
  push_cast
  ring

/-- On `L¹ ∩ L²`, the inverse partial Fourier transform is given by the inverse Fourier integral in
the second variable. -/
theorem coeFn_partialFourier_symm_toLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : Integrable f) :
    partialFourier.symm (hf.toLp f) =ᵐ[volume]
      fun p ↦ ∫ k : ℝ, Complex.exp ((2 * π * k * p.2 : ℝ) * Complex.I) * f (p.1, k) :=
  coeFn_partialFourier_symm_toLp_of_ae_integrable hf hf'.prod_right_ae

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `k ↦ f (x, k)` is integrable for almost every `x`,
the inverse partial Fourier transform is given by the inverse Fourier transforms of the functions
`k ↦ f (x, k)`. -/
theorem coeFn_partialFourier_symm_toLp_eq_fourierInv {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : ∀ᵐ x, Integrable fun k ↦ f (x, k)) :
    partialFourier.symm (hf.toLp f) =ᵐ[volume] fun p ↦ 𝓕⁻ (fun k ↦ f (p.1, k)) p.2 := by
  rw [partialFourier_symm]
  filter_upwards [coeFn_partialFourierScaled_toLp (neg_ne_zero.2 one_ne_zero) hf hf'] with p hp
  rw [hp, partialFourierIntegral_eq_fourier, fourierInv_eq_fourier_neg]
  simp only [abs_neg, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul, neg_one_mul]

/-- The inverse partial Fourier transform is a left inverse of the partial Fourier transform. -/
theorem partialFourier_symm_apply_apply (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourier.symm (partialFourier f) = f :=
  partialFourier.symm_apply_apply f

/-- The inverse partial Fourier transform is a right inverse of the partial Fourier transform. -/
theorem partialFourier_apply_symm_apply (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourier (partialFourier.symm f) = f :=
  partialFourier.apply_symm_apply f

/-- **Plancherel's theorem** for the partial Fourier transform. -/
theorem norm_partialFourier (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ‖partialFourier f‖ = ‖f‖ :=
  partialFourier.norm_map f

/-- The partial Fourier transform preserves the inner product. -/
theorem inner_partialFourier (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⟪partialFourier f, partialFourier g⟫_ℂ = ⟪f, g⟫_ℂ :=
  partialFourier.inner_map_map f g

/-- The adjoint of the partial Fourier transform is its inverse. -/
theorem adjoint_partialFourier :
    ContinuousLinearMap.adjoint
        (partialFourier : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) =
      (partialFourier.symm : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) :=
  partialFourier.adjoint_eq_symm

/-- The partial Fourier transform of a product `(x, y) ↦ g x * h y` with `g ∈ L²(ℝ)` and
`h ∈ L¹(ℝ) ∩ L²(ℝ)` is the product `(x, k) ↦ g x * 𝓕 h k`. -/
theorem coeFn_partialFourier_toLp_mul {g h : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (hh' : Integrable h) :
    partialFourier (MemLp.toLp (μ := volume) (fun p : ℝ × ℝ ↦ g p.1 * h p.2) (hg.mul_prod hh))
      =ᵐ[volume] fun p ↦ g p.1 * 𝓕 h p.2 := by
  filter_upwards [coeFn_partialFourier_toLp_eq_fourier (hg.mul_prod hh)
    (ae_of_all _ fun x ↦ hh'.const_mul (g x))] with p hp
  rw [hp, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  congr 1 with y
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- The partial Fourier transform of a product `(x, y) ↦ g x * h y` with `g ∈ L²(ℝ)` and
`h ∈ L¹(ℝ) ∩ L²(ℝ)` is the product `(x, k) ↦ g x * 𝓕 h k`, as an identity in `L²(ℝ × ℝ)`. -/
theorem partialFourier_toLp_mul {g h : ℝ → ℂ} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hh' : Integrable h) :
    partialFourier (MemLp.toLp (μ := volume) (fun p : ℝ × ℝ ↦ g p.1 * h p.2) (hg.mul_prod hh)) =
      MemLp.toLp (μ := volume) (fun p : ℝ × ℝ ↦ g p.1 * 𝓕 h p.2)
        (hg.mul_prod (hh.memLp_fourier hh')) :=
  Lp.ext ((coeFn_partialFourier_toLp_mul hg hh hh').trans (MemLp.coeFn_toLp _).symm)

/-! ### The partial Fourier transform with angular frequency -/

/-- The unitary Fourier transform in the second variable with angular frequency on `L²(ℝ × ℝ)`,
`(F₂ φ) (x, k) = (2π) ^ (-1/2) ∫ exp (-i k y) φ (x, y) dy`: the partial Fourier transform with
scale `(2π)⁻¹`. -/
def partialFourierAngular :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  partialFourierScaled (2 * π)⁻¹ (inv_ne_zero (by positivity))

private theorem sqrt_abs_inv_two_pi : √|(2 * π)⁻¹| = (√(2 * π))⁻¹ := by
  rw [abs_of_pos (by positivity), Real.sqrt_inv]

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `y ↦ f (x, y)` is integrable for almost every `x`,
the partial Fourier transform with angular frequency is given by
`(x, k) ↦ (2π) ^ (-1/2) ∫ exp (-i k y) f (x, y) dy`. -/
theorem coeFn_partialFourierAngular_toLp_of_ae_integrable {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : ∀ᵐ x, Integrable fun y ↦ f (x, y)) :
    partialFourierAngular (hf.toLp f) =ᵐ[volume]
      fun p ↦ (√(2 * π))⁻¹ * ∫ y : ℝ, Complex.exp (-(p.2 * y : ℝ) * Complex.I) * f (p.1, y) := by
  filter_upwards [coeFn_partialFourierScaled_toLp (c := (2 * π)⁻¹) (inv_ne_zero (by positivity))
    hf hf'] with p hp
  have h (y : ℝ) : 2 * π * (2 * π)⁻¹ * y * p.2 = p.2 * y := by
    field_simp
  rw [partialFourierAngular, hp, partialFourierIntegral, sqrt_abs_inv_two_pi, Complex.ofReal_inv]
  simp_rw [h]

/-- On `L¹ ∩ L²`, the partial Fourier transform with angular frequency is given by
`(x, k) ↦ (2π) ^ (-1/2) ∫ exp (-i k y) f (x, y) dy`. -/
theorem coeFn_partialFourierAngular_toLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : Integrable f) :
    partialFourierAngular (hf.toLp f) =ᵐ[volume]
      fun p ↦ (√(2 * π))⁻¹ * ∫ y : ℝ, Complex.exp (-(p.2 * y : ℝ) * Complex.I) * f (p.1, y) :=
  coeFn_partialFourierAngular_toLp_of_ae_integrable hf hf'.prod_right_ae

/-- The inverse of the partial Fourier transform with angular frequency is the partial Fourier
transform with scale `-(2π)⁻¹`. -/
theorem partialFourierAngular_symm :
    partialFourierAngular.symm =
      partialFourierScaled (-(2 * π)⁻¹) (neg_ne_zero.2 (inv_ne_zero (by positivity))) :=
  partialFourierScaled_symm _

/-- On the functions `f ∈ L²(ℝ × ℝ)` such that `k ↦ f (x, k)` is integrable for almost every `x`,
the inverse of the partial Fourier transform with angular frequency is given by
`(x, y) ↦ (2π) ^ (-1/2) ∫ exp (i k y) f (x, k) dk`. -/
theorem coeFn_partialFourierAngular_symm_toLp_of_ae_integrable {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : ∀ᵐ x, Integrable fun k ↦ f (x, k)) :
    partialFourierAngular.symm (hf.toLp f) =ᵐ[volume]
      fun p ↦ (√(2 * π))⁻¹ * ∫ k : ℝ, Complex.exp ((p.2 * k : ℝ) * Complex.I) * f (p.1, k) := by
  rw [partialFourierAngular_symm]
  filter_upwards [coeFn_partialFourierScaled_toLp (c := -(2 * π)⁻¹)
    (neg_ne_zero.2 (inv_ne_zero (by positivity))) hf hf'] with p hp
  have h (k : ℝ) : 2 * π * -(2 * π)⁻¹ * k * p.2 = -(p.2 * k) := by
    field_simp
  rw [hp, partialFourierIntegral, abs_neg, sqrt_abs_inv_two_pi, Complex.ofReal_inv]
  simp_rw [h, Complex.ofReal_neg, neg_neg]

/-- On `L¹ ∩ L²`, the inverse of the partial Fourier transform with angular frequency is given by
`(x, y) ↦ (2π) ^ (-1/2) ∫ exp (i k y) f (x, k) dk`. -/
theorem coeFn_partialFourierAngular_symm_toLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : Integrable f) :
    partialFourierAngular.symm (hf.toLp f) =ᵐ[volume]
      fun p ↦ (√(2 * π))⁻¹ * ∫ k : ℝ, Complex.exp ((p.2 * k : ℝ) * Complex.I) * f (p.1, k) :=
  coeFn_partialFourierAngular_symm_toLp_of_ae_integrable hf hf'.prod_right_ae

/-- The partial Fourier transform with angular frequency of a product `(x, y) ↦ g x * h y` with
`g ∈ L²(ℝ)` and `h ∈ L¹(ℝ) ∩ L²(ℝ)` is the product of `g x` and the Fourier transform of `h` with
angular frequency. -/
theorem coeFn_partialFourierAngular_toLp_mul {g h : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (hh' : Integrable h) :
    partialFourierAngular
        (MemLp.toLp (μ := volume) (fun p : ℝ × ℝ ↦ g p.1 * h p.2) (hg.mul_prod hh)) =ᵐ[volume]
      fun p ↦ g p.1 *
        ((√(2 * π))⁻¹ * ∫ y : ℝ, Complex.exp (-(p.2 * y : ℝ) * Complex.I) * h y) := by
  filter_upwards [coeFn_partialFourierAngular_toLp_of_ae_integrable (hg.mul_prod hh)
    (ae_of_all _ fun x ↦ hh'.const_mul (g x))] with p hp
  rw [hp, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1 with y
  ring

/-- The inverse of the partial Fourier transform with angular frequency is a left inverse. -/
theorem partialFourierAngular_symm_apply_apply (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierAngular.symm (partialFourierAngular f) = f :=
  partialFourierAngular.symm_apply_apply f

/-- The inverse of the partial Fourier transform with angular frequency is a right inverse. -/
theorem partialFourierAngular_apply_symm_apply (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierAngular (partialFourierAngular.symm f) = f :=
  partialFourierAngular.apply_symm_apply f

/-- **Plancherel's theorem** for the partial Fourier transform with angular frequency. -/
theorem norm_partialFourierAngular (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ‖partialFourierAngular f‖ = ‖f‖ :=
  partialFourierAngular.norm_map f

/-- The partial Fourier transform with angular frequency preserves the inner product. -/
theorem inner_partialFourierAngular (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⟪partialFourierAngular f, partialFourierAngular g⟫_ℂ = ⟪f, g⟫_ℂ :=
  partialFourierAngular.inner_map_map f g

/-- The adjoint of the partial Fourier transform with angular frequency is its inverse. -/
theorem adjoint_partialFourierAngular :
    ContinuousLinearMap.adjoint
        (partialFourierAngular : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) =
      (partialFourierAngular.symm : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) :=
  partialFourierAngular.adjoint_eq_symm

/-! ### Multiplication by functions of the first variable -/

/-- The partial Fourier transform with scale `c` commutes with every bounded operator `M` on
`L²(ℝ × ℝ)` which is the multiplication by a function `a` of the first variable. -/
theorem partialFourierScaled_map_of_ae_eq_mul_fst {c : ℝ} (hc : c ≠ 0)
    (M : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (a : ℝ → ℂ) (hM : ∀ φ, M φ =ᵐ[volume] fun p ↦ a p.1 * φ p)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierScaled c hc (M φ) = M (partialFourierScaled c hc φ) := by
  refine DenseRange.induction_on denseRange_aeIntegrableSliceSubmodule_subtype φ
    (isClosed_eq ((partialFourierScaled c hc).continuous.comp M.continuous)
      (M.continuous.comp (partialFourierScaled c hc).continuous)) fun ⟨φ, hφ⟩ ↦ ?_
  have hMφ : ∀ᵐ x, Integrable fun y ↦ M φ (x, y) :=
    ae_integrable_prodMk_left_of_ae_eq (hM φ).symm (by
      filter_upwards [hφ] with x hx
      exact hx.const_mul (a x))
  refine Lp.ext ?_
  calc ⇑(partialFourierScaled c hc (M φ))
    _ =ᵐ[volume] partialFourierIntegral c (M φ) :=
      coeFn_partialFourierScaled_of_ae_integrable hc hMφ
    _ =ᵐ[volume] partialFourierIntegral c (fun p ↦ a p.1 * φ p) :=
      partialFourierIntegral_congr_ae c (hM φ)
    _ = fun p ↦ a p.1 * partialFourierIntegral c φ p := partialFourierIntegral_mul_fst c a _
    _ =ᵐ[volume] fun p ↦ a p.1 * partialFourierScaled c hc φ p := by
      filter_upwards [coeFn_partialFourierScaled_of_ae_integrable hc hφ] with p hp
      rw [hp]
    _ =ᵐ[volume] ⇑(M (partialFourierScaled c hc φ)) := (hM _).symm

/-- The partial Fourier transform with scale `c` commutes with the multiplication by the
indicator function of `S ×ˢ univ`. -/
theorem partialFourierScaled_indicatorCLM {c : ℝ} (hc : c ≠ 0) {S : Set ℝ}
    (hS : MeasurableSet S) (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierScaled c hc (indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) φ) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) (partialFourierScaled c hc φ) :=
  partialFourierScaled_map_of_ae_eq_mul_fst hc _ (S.indicator 1)
    (fun φ ↦ (coeFn_indicatorCLM ℂ _ φ).trans (.of_eq (indicator_prod_univ_eq_mul _))) φ

/-- The partial Fourier transform with scale `c` commutes with the multiplication by an
essentially bounded function `A` of the first variable. -/
theorem partialFourierScaled_lpSMul {c : ℝ} (hc : c ≠ 0)
    {A : Lp ℂ ∞ (volume : Measure (ℝ × ℝ))} {a : ℝ → ℂ} (hA : A =ᵐ[volume] fun p ↦ a p.1)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierScaled c hc (A • φ) = A • partialFourierScaled c hc φ := by
  -- the multiplication by `A` as a continuous linear map
  have hM (ψ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
      (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 A ψ = A • ψ := by
    refine Lp.ext ?_
    rw [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) A ψ,
      Lp.coeFn_lpSMul (r := 2) A ψ] with p h1 h2
    rw [h1, h2]
    rfl
  rw [← hM, ← hM]
  refine partialFourierScaled_map_of_ae_eq_mul_fst hc _ a (fun ψ ↦ ?_) φ
  rw [hM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) A ψ, hA] with p h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- The partial Fourier transform commutes with the multiplication by the indicator function of
`S ×ˢ univ`. -/
theorem partialFourier_indicatorCLM {S : Set ℝ} (hS : MeasurableSet S)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourier (indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) φ) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) (partialFourier φ) :=
  partialFourierScaled_indicatorCLM one_ne_zero hS φ

/-- The inverse partial Fourier transform commutes with the multiplication by the indicator
function of `S ×ˢ univ`. -/
theorem partialFourier_symm_indicatorCLM {S : Set ℝ} (hS : MeasurableSet S)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourier.symm (indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) φ) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) (partialFourier.symm φ) := by
  rw [partialFourier_symm]
  exact partialFourierScaled_indicatorCLM _ hS φ

/-- Conjugation with the partial Fourier transform leaves the multiplication by the indicator
function of `S ×ˢ univ` unchanged. -/
theorem partialFourier_comp_indicatorCLM_comp_symm {S : Set ℝ} (hS : MeasurableSet S) :
    (partialFourier : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) ∘L
        indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) ∘L
          (partialFourier.symm : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) := by
  ext1 φ
  simp only [LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [partialFourier_indicatorCLM hS, LinearIsometryEquiv.apply_symm_apply]

/-- The partial Fourier transform commutes with the multiplication by an essentially bounded
function `A` of the first variable. -/
theorem partialFourier_lpSMul {A : Lp ℂ ∞ (volume : Measure (ℝ × ℝ))} {a : ℝ → ℂ}
    (hA : A =ᵐ[volume] fun p ↦ a p.1) (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourier (A • φ) = A • partialFourier φ :=
  partialFourierScaled_lpSMul one_ne_zero hA φ

/-- The partial Fourier transform with angular frequency commutes with the multiplication by the
indicator function of `S ×ˢ univ`. -/
theorem partialFourierAngular_indicatorCLM {S : Set ℝ} (hS : MeasurableSet S)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierAngular (indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) φ) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) (partialFourierAngular φ) :=
  partialFourierScaled_indicatorCLM _ hS φ

/-- The inverse of the partial Fourier transform with angular frequency commutes with the
multiplication by the indicator function of `S ×ˢ univ`. -/
theorem partialFourierAngular_symm_indicatorCLM {S : Set ℝ} (hS : MeasurableSet S)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierAngular.symm (indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) φ) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) (partialFourierAngular.symm φ) := by
  rw [partialFourierAngular_symm]
  exact partialFourierScaled_indicatorCLM _ hS φ

/-- Conjugation with the partial Fourier transform with angular frequency leaves the
multiplication by the indicator function of `S ×ˢ univ` unchanged. -/
theorem partialFourierAngular_comp_indicatorCLM_comp_symm {S : Set ℝ} (hS : MeasurableSet S) :
    (partialFourierAngular : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) ∘L
        indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) ∘L
          (partialFourierAngular.symm : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 volume) =
      indicatorCLM ℂ 2 volume (hS.prod MeasurableSet.univ) := by
  ext1 φ
  simp only [LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [partialFourierAngular_indicatorCLM hS, LinearIsometryEquiv.apply_symm_apply]

/-- The partial Fourier transform with angular frequency commutes with the multiplication by an
essentially bounded function `A` of the first variable. -/
theorem partialFourierAngular_lpSMul {A : Lp ℂ ∞ (volume : Measure (ℝ × ℝ))} {a : ℝ → ℂ}
    (hA : A =ᵐ[volume] fun p ↦ a p.1) (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    partialFourierAngular (A • φ) = A • partialFourierAngular φ :=
  partialFourierScaled_lpSMul _ hA φ

/-! ### Derivatives in the second variable -/

section Deriv

open scoped LineDeriv SchwartzMap

/-- The partial Fourier transform with scale `c` turns the partial derivative `∂/∂y` of a Schwartz
function into the multiplication by `2πi c k`. -/
theorem coeFn_partialFourierScaled_lineDerivOp {c : ℝ} (hc : c ≠ 0) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    partialFourierScaled c hc ((∂_{((0 : ℝ), (1 : ℝ))} φ).toLp 2) =ᵐ[volume]
      fun p ↦ 2 * π * Complex.I * c * p.2 * partialFourierScaled c hc (φ.toLp 2) p := by
  set ψ := ∂_{((0 : ℝ), (1 : ℝ))} φ
  have hderiv (x : ℝ) : deriv (fun y ↦ φ (x, y)) = fun y ↦ ψ (x, y) := by
    ext y
    exact ((φ.hasFDerivAt (x, y)).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).deriv
  have hφ : Integrable (φ : ℝ × ℝ → ℂ) ((volume : Measure ℝ).prod volume) := φ.integrable
  have hψ : Integrable (ψ : ℝ × ℝ → ℂ) ((volume : Measure ℝ).prod volume) := ψ.integrable
  -- the derivative rule for the one-dimensional Fourier transform on almost every line
  have key : ∀ᵐ x, ∀ k, 𝓕 (fun y ↦ ψ (x, y)) k =
      2 * π * Complex.I * k * 𝓕 (fun y ↦ φ (x, y)) k := by
    filter_upwards [hφ.prod_right_ae, hψ.prod_right_ae] with x h1 h2
    intro k
    have h := Real.fourier_deriv h1
      (φ.differentiable.comp ((differentiable_const x).prodMk differentiable_id)) (hderiv x ▸ h2)
    rw [hderiv x] at h
    simp only [h, smul_eq_mul]
  have h1 : partialFourierScaled c hc (ψ.toLp 2) =ᵐ[volume] partialFourierIntegral c ψ :=
    coeFn_partialFourierScaled_toLp hc (ψ.memLp 2 volume) hψ.prod_right_ae
  have h2 : partialFourierScaled c hc (φ.toLp 2) =ᵐ[volume] partialFourierIntegral c φ :=
    coeFn_partialFourierScaled_toLp hc (φ.memLp 2 volume) hφ.prod_right_ae
  have key' : ∀ᵐ p : ℝ × ℝ, ∀ k, 𝓕 (fun y ↦ ψ (p.1, y)) k =
      2 * π * Complex.I * k * 𝓕 (fun y ↦ φ (p.1, y)) k :=
    Measure.quasiMeasurePreserving_fst.ae key
  filter_upwards [h1, h2, key'] with p hp1 hp2 hp3
  rw [hp1, hp2, partialFourierIntegral_eq_fourier, partialFourierIntegral_eq_fourier, hp3]
  push_cast
  ring

/-- The partial Fourier transform turns the partial derivative `∂/∂y` of a Schwartz function into
the multiplication by `2πi k`. -/
theorem coeFn_partialFourier_lineDerivOp (φ : 𝓢(ℝ × ℝ, ℂ)) :
    partialFourier ((∂_{((0 : ℝ), (1 : ℝ))} φ).toLp 2) =ᵐ[volume]
      fun p ↦ 2 * π * Complex.I * p.2 * partialFourier (φ.toLp 2) p := by
  filter_upwards [coeFn_partialFourierScaled_lineDerivOp one_ne_zero φ] with p hp
  rw [partialFourier, hp, Complex.ofReal_one, mul_one]

/-- The partial Fourier transform with angular frequency turns the partial derivative `∂/∂y` of a
Schwartz function into the multiplication by `i k`. -/
theorem coeFn_partialFourierAngular_lineDerivOp (φ : 𝓢(ℝ × ℝ, ℂ)) :
    partialFourierAngular ((∂_{((0 : ℝ), (1 : ℝ))} φ).toLp 2) =ᵐ[volume]
      fun p ↦ Complex.I * p.2 * partialFourierAngular (φ.toLp 2) p := by
  filter_upwards [coeFn_partialFourierScaled_lineDerivOp (c := (2 * π)⁻¹)
    (inv_ne_zero (by positivity)) φ] with p hp
  have h2π : 2 * (π : ℂ) * ((2 * π)⁻¹ : ℝ) = 1 := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  rw [partialFourierAngular, hp]
  linear_combination
    (Complex.I * p.2 * partialFourierScaled (2 * π)⁻¹ (inv_ne_zero (by positivity))
      (φ.toLp 2) p) * h2π

end Deriv

end Lp

end MeasureTheory
