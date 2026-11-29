/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockTraces
public import EnhancedAreaLaws.FirstMainResult.LatticeBoundApplication
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.L2Multiplier

/-!
# The operators `S_l`, `K_l` and `f ℱ g ℱ*` (thesis, Lemma 2.2.4, Sections 4.2 and 4.3)

This file contains the objects of the thesis which are defined with the unitary Fourier
transform `ℱ` on `L²(ℝ)`, in the form in which they are printed:

* the operators `S_l = ℱ* f_l ℱ` and `K_l = ℱ* 1_{[-l,l]} ℱ` of Definitions 4.2.5 and 4.2.9 and
  Remark 4.2.10, together with the convolution formulas (4.46) and (4.73) by which the thesis
  defines them;
* the operator `f ℱ g ℱ*` of Lemma 2.2.4 for `f, g ∈ L²(ℝ)`, the identity relating it to the
  operator `E_{f,g}` with kernel (2.62), and the estimates (2.64) and (2.61);
* the identity (4.141), `T_l' - T_l'' = f_l ℱ (f_l - 1_{[-l,l]}) ℱ*`, and the estimates (4.142)
  and (4.145) of Step (ii) of the proof of Theorem 4.3.1.

The rest of the project uses `S_l` and `K_l` only through their cut-offs `S_l 1_I`, `K_l 1_I`
(`EnhancedAreaLaws.gaussSineCutoff`, `EnhancedAreaLaws.sineCutoff`), and replaces (4.141) and
Lemma 2.2.4 by the comparison `X X† = (2π)⁻¹ • E E†`
(`EnhancedAreaLaws.leftConvolutionOperator_comp_adjoint_of_fourier_eq`). Here the printed objects
are connected with these: `S_l 1_I` and `K_l 1_I` are the cut-offs, the operator `X_l` of (4.48)
is `EnhancedAreaLaws.gaussSineX`, `f ℱ g ℱ*` is the operator with kernel `f (x) w (x - y)`, and
the comparison `X X† = (2π)⁻¹ • E E†` follows from the corrected printed identity.

## Main definitions

* `EnhancedAreaLaws.angularFourierIntegral u k`: the Fourier integral
  `(2π) ^ (-1/2) ∫ exp (-i k x) u (x) dx`.
* `EnhancedAreaLaws.angularFourierₗᵢ`: the unitary Fourier transform `ℱ` of the thesis on
  `L²(ℝ)`, as a linear isometric equivalence.
* `EnhancedAreaLaws.angularFourierL1`: the Fourier integral as a bounded operator
  `L¹(ℝ) → L^∞(ℝ)`.
* `EnhancedAreaLaws.gaussSineOperator l`: the operator `S_l = ℱ* f_l ℱ`.
* `EnhancedAreaLaws.sineOperator l`: the operator `K_l = ℱ* 1_{[-l,l]} ℱ`.
* `EnhancedAreaLaws.fourierSandwich hf hg`: the operator `f ℱ g ℱ*` of Lemma 2.2.4.

## Main statements

* `EnhancedAreaLaws.coeFn_angularFourierₗᵢ_toLp`: on `L¹ ∩ L²`, `ℱ` is the Fourier integral.
* `EnhancedAreaLaws.adjoint_angularFourier_comp_mulCLM_comp_angularFourier`:
  `ℱ* M_m ℱ` is the Fourier multiplier with symbol `ξ ↦ m (2π ξ)` in the normalization of mathlib.
* `EnhancedAreaLaws.gaussSineOperator_ae_eq`, `EnhancedAreaLaws.sineOperator_ae_eq`: the
  formulas (4.46) and (4.73), `(S_l φ)(x) = ∫ s_l (x - y) φ (y) dy` and
  `(K_l φ)(x) = ∫ k_l (x - y) φ (y) dy` for every `φ ∈ L²(ℝ)` and almost every `x`.
* `EnhancedAreaLaws.angularFourierₗᵢ_gaussSineKernel`,
  `EnhancedAreaLaws.angularFourierₗᵢ_sineKernel`: Remark 4.2.10 (ii), `ℱ s_l = (2π) ^ (-1/2) f_l`
  and `ℱ k_l = (2π) ^ (-1/2) 1_{[-l,l]}`.
* `EnhancedAreaLaws.isStarProjection_sineOperator`, `EnhancedAreaLaws.gaussSineOperator_nonneg`,
  `EnhancedAreaLaws.gaussSineOperator_le_one`, `EnhancedAreaLaws.norm_gaussSineOperator_le`,
  `EnhancedAreaLaws.not_isIdempotentElem_gaussSineOperator`: `K_l` is an orthogonal projection,
  `0 ≤ S_l ≤ 1`, and `S_l` is not a projection.
* `EnhancedAreaLaws.gaussSineOperator_comp_indicatorCLM`,
  `EnhancedAreaLaws.sineOperator_comp_indicatorCLM`,
  `EnhancedAreaLaws.indicatorCLM_comp_gaussSineOperator_comp_indicatorCLM_compl_comp`: the
  cut-offs `S_l 1_I`, `K_l 1_I` and the operator `X_l` of (4.48) are the existing ones.
* `EnhancedAreaLaws.fourierSandwich_ae_eq`: the formula `f ℱ g ℱ* φ = f · ℱ (g · ℱ* φ)`.
* `EnhancedAreaLaws.fourierSandwich_eq_smul_comp`: `f ℱ g ℱ* = (2π) ^ (-1/2) E_{f,g} ℱ*`, the
  corrected identity of the proof of Lemma 2.2.4.
* `EnhancedAreaLaws.eSchattenNorm_fourierSandwich_le`: estimate (2.64).
* `EnhancedAreaLaws.BirmanSolomyakLatticeBound.exists_forall_eSchattenNorm_fourierSandwich_le`:
  estimate (2.61) of Lemma 2.2.4, given the estimate (2.63).
* `EnhancedAreaLaws.fourierSandwich_eq_leftConvolutionOperator`: `f ℱ g ℱ*` is the operator with
  kernel `f (x) w (x - y)`, `w = (2π) ^ (-1/2) ℱ g`.
* `EnhancedAreaLaws.gaussSineKernel_eq_angularFourierIntegral`,
  `EnhancedAreaLaws.sineKernel_eq_angularFourierIntegral`: equations (4.138) and (4.140).
* `EnhancedAreaLaws.leftGaussOperator_sub_leftSineOperator_eq_fourierSandwich`: equation (4.141).
* The estimates (4.142) and (4.145), in the namespace
  `EnhancedAreaLaws.BirmanSolomyakLatticeBound`:
  `exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_latticeNorm`,
  `exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_mul` and
  `exists_forall_eSchattenNorm_rpow_indicatorCLM_comp_leftGaussOperator_le`.

## Implementation notes

* The Fourier transform of the thesis is `(ℱ u)(k) = (2π) ^ (-1/2) ∫ exp (-i k x) u (x) dx`. It is
  defined as `δ ∘ 𝓕`, where `𝓕` is mathlib's unitary Fourier transform on `L²(ℝ)`, normalized by
  `𝓕 u ξ = ∫ exp (-2π i x ξ) u (x) dx`, and `δ` is the unitary dilation
  `(δ v)(k) = (2π) ^ (-1/2) v (k / (2π))`.
* In Lemma 2.2.4 the functions `f, g` are only square integrable. The operator `f ℱ g ℱ*` is
  therefore built as the composition of `ℱ*`, of the multiplication by `g` from `L²` to `L¹`, of
  the Fourier integral from `L¹` to `L^∞` and of the multiplication by `f` from `L^∞` to `L²`.
  The thesis assumes `f, g ∈ ℓ^δ(L²)(ℝ)` with `δ < 2`; such functions are square integrable.
* The identity `f ℱ g ℱ* = E_{f,g} ℱ*` in the proof of Lemma 2.2.4 holds with the factor
  `(2π) ^ (-1/2)` on the right-hand side, as noted in the erratum. Since `(2π) ^ (-1/2) ≤ 1`, the
  estimate (2.64) holds as printed.
* The first inequality of (4.145) is the `q`-triangle inequality (2.44) for two operators. The
  project has it only with the constant `2`
  (`ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul`), so (4.145) is proved with the factor
  `2` in front of `‖1_Γ T_l'' 1_{Γᶜ}‖_q ^ q`.
* Within this file, `L²` denotes `Lp ℂ 2 (volume : Measure ℝ)` and `ℱ` denotes `angularFourierₗᵢ`
  as a continuous linear map; `ℱ†` is its adjoint `ℱ*`.
-/

@[expose] public section

open MeasureTheory Set Real FourierTransform
open Complex (I)
open scoped ENNReal NNReal Complex InnerProductSpace InnerProduct ComplexConjugate

local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

namespace EnhancedAreaLaws

/-! ### The unitary Fourier transform `ℱ` of the thesis -/

/-- The Fourier integral `(ℱ u)(k) = (2π) ^ (-1/2) ∫ exp (-i k x) u (x) dx` in the normalization
of the thesis. -/
noncomputable def angularFourierIntegral (u : ℝ → ℂ) (k : ℝ) : ℂ :=
  (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ x : ℝ, cexp (-(I * k * x)) * u x

private theorem norm_cexp_neg_I_mul_mul (k x : ℝ) : ‖cexp (-(I * k * x))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem integral_cexp_neg_I_mul_mul_eq_fourier (u : ℝ → ℂ) (k : ℝ) :
    ∫ x : ℝ, cexp (-(I * k * x)) * u x = 𝓕 u ((2 * π)⁻¹ * k) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h : -2 * π * x * ((2 * π)⁻¹ * k) = -(k * x) := by
    field_simp
  simp only [smul_eq_mul, h]
  push_cast
  ring_nf

/-- The Fourier integral of the thesis in terms of mathlib's Fourier integral:
`ℱ u (k) = (2π) ^ (-1/2) 𝓕 u (k / (2π))`. -/
theorem angularFourierIntegral_eq_fourier (u : ℝ → ℂ) (k : ℝ) :
    angularFourierIntegral u k =
      (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * 𝓕 u ((2 * π)⁻¹ * k) := by
  rw [angularFourierIntegral, integral_cexp_neg_I_mul_mul_eq_fourier]

/-- The function `(2π) ^ (-1/2) ℱ u` is mathlib's Fourier integral of `ξ ↦ u (2π ξ)`. This is the
form in which the Fourier representations (4.138) and (4.140) of `s_l` and `k_l` are proved in
the project. -/
theorem two_pi_rpow_neg_half_mul_angularFourierIntegral (u : ℝ → ℂ) (q : ℝ) :
    (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * angularFourierIntegral u q =
      𝓕 (fun ξ ↦ u (2 * π * ξ)) q := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hc : (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((2 * π)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2π]
    norm_num [Real.rpow_neg_one]
  rw [angularFourierIntegral, ← mul_assoc, hc, Real.fourier_real_eq_integral_exp_smul]
  -- the substitution `k = 2π ξ`
  have h := Measure.integral_comp_mul_left (fun k : ℝ ↦ cexp (-(I * q * k)) * u k) (2 * π)
  rw [abs_of_pos (inv_pos.2 h2π), Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The Fourier integral is bounded by `(2π) ^ (-1/2) ‖u‖₁`. -/
theorem norm_angularFourierIntegral_le (u : ℝ → ℂ) (k : ℝ) :
    ‖angularFourierIntegral u k‖ ≤ (2 * π) ^ (-(1 / 2 : ℝ)) * ∫ x, ‖u x‖ := by
  rw [angularFourierIntegral, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with x
  rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]

/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_angularFourierIntegral {u : ℝ → ℂ} (hu : Integrable u) :
    Continuous (angularFourierIntegral u) := by
  have hcont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu
  simp_rw [funext (angularFourierIntegral_eq_fourier u)]
  fun_prop

/-- The Fourier integral of an integrable function is essentially bounded. -/
theorem memLp_top_angularFourierIntegral {u : ℝ → ℂ} (hu : Integrable u) :
    MemLp (angularFourierIntegral u) ∞ volume :=
  memLp_top_of_bound (continuous_angularFourierIntegral hu).aestronglyMeasurable _
    (.of_forall (norm_angularFourierIntegral_le u))

/-- The Fourier integral only depends on the function up to a null set. -/
theorem angularFourierIntegral_congr_ae {u v : ℝ → ℂ} (h : u =ᵐ[volume] v) :
    angularFourierIntegral u = angularFourierIntegral v := by
  ext k
  rw [angularFourierIntegral, angularFourierIntegral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private theorem sqrt_abs_inv_two_pi : √|(2 * π)⁻¹| = (2 * π) ^ (-(1 / 2 : ℝ)) := by
  rw [abs_of_pos (by positivity), Real.sqrt_eq_rpow, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity)]

/-- The unitary Fourier transform `ℱ` on `L²(ℝ)` of the thesis, normalized by
`(ℱ u)(k) = (2π) ^ (-1/2) ∫ exp (-i k x) u (x) dx`, as a linear isometric equivalence. It is
mathlib's unitary Fourier transform `𝓕`, normalized by `𝓕 u ξ = ∫ exp (-2π i x ξ) u (x) dx`,
followed by the unitary dilation `v ↦ (2π) ^ (-1/2) v (· / (2π))`. -/
noncomputable def angularFourierₗᵢ : L² ≃ₗᵢ[ℂ] L² :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans (Lp.dilateₗᵢ (2 * π)⁻¹ (by positivity))

local notation "ℱ" => (angularFourierₗᵢ : L² →L[ℂ] L²)

/-- The Fourier transform `ℱ` is mathlib's Fourier transform followed by a dilation. -/
theorem angularFourierₗᵢ_apply (φ : L²) :
    angularFourierₗᵢ φ = Lp.dilateₗᵢ (2 * π)⁻¹ (by positivity) (𝓕 φ) :=
  rfl

/-- On `L¹ ∩ L²`, the Fourier transform `ℱ` is given by the Fourier integral
`(ℱ u)(k) = (2π) ^ (-1/2) ∫ exp (-i k x) u (x) dx`. -/
theorem coeFn_angularFourierₗᵢ_toLp {u : ℝ → ℂ} (hu : MemLp u 2 volume) (hu' : Integrable u) :
    angularFourierₗᵢ (hu.toLp u) =ᵐ[volume] angularFourierIntegral u := by
  have hc : (2 * π)⁻¹ ≠ 0 := by positivity
  rw [angularFourierₗᵢ_apply]
  filter_upwards [Lp.coeFn_dilateₗᵢ _ hc (𝓕 (hu.toLp u)),
    (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp (hu.coeFn_fourier_toLp hu')]
    with k h₁ h₂
  simp only [Function.comp_apply, smul_eq_mul] at h₂
  rw [h₁, h₂, angularFourierIntegral_eq_fourier, sqrt_abs_inv_two_pi]

/-- The adjoint `ℱ*` of the unitary Fourier transform is its inverse. -/
theorem adjoint_angularFourierₗᵢ : ℱ† = (angularFourierₗᵢ.symm : L² →L[ℂ] L²) :=
  LinearIsometryEquiv.adjoint_eq_symm _

/-- The adjoint `ℱ*` is an isometry. -/
theorem norm_adjoint_angularFourier_apply (φ : L²) : ‖(ℱ†) φ‖ = ‖φ‖ := by
  rw [adjoint_angularFourierₗᵢ]
  exact angularFourierₗᵢ.symm.norm_map φ

/-- The operator `ℱ* M_m ℱ`, where `M_m` is the multiplication by an essentially bounded function
`m`, is the Fourier multiplier with symbol `ξ ↦ m (2π ξ)` in the normalization of mathlib. -/
theorem adjoint_angularFourier_comp_mulCLM_comp_angularFourier {m : ℝ → ℂ}
    (hm : MemLp m ∞ volume) :
    ℱ† ∘L Lp.mulCLM m hm ∘L ℱ =
      Lp.fourierMultiplierCLM (fun ξ ↦ m (2 * π * ξ))
        (hm.comp_mul_left_of_ne_zero (by positivity)) := by
  have hc : (2 * π)⁻¹ ≠ 0 := by positivity
  ext1 φ
  apply angularFourierₗᵢ.injective
  have h1 : (ℱ† ∘L Lp.mulCLM m hm ∘L ℱ) φ =
      angularFourierₗᵢ.symm (Lp.mulCLM m hm (angularFourierₗᵢ φ)) := by
    rw [adjoint_angularFourierₗᵢ]
    rfl
  have h2 : 𝓕 φ = (Lp.dilateₗᵢ (2 * π)⁻¹ hc).symm (angularFourierₗᵢ φ) := by
    rw [angularFourierₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [h1, LinearIsometryEquiv.apply_symm_apply,
    angularFourierₗᵢ_apply (Lp.fourierMultiplierCLM _ _ φ), Lp.fourier_fourierMultiplierCLM, h2,
    Lp.dilateₗᵢ_mulCLM_dilateₗᵢ_symm]
  congr 1
  refine Lp.mulCLM_congr_ae _ _ (.of_forall fun x ↦ ?_)
  simp only
  congr 1
  field_simp

/-! ### The Fourier integral on `L¹(ℝ)` -/

private theorem fourier_coeFn_add (u v : Lp ℂ 1 (volume : Measure ℝ)) (ξ : ℝ) :
    𝓕 (⇑(u + v)) ξ = 𝓕 (⇑u) ξ + 𝓕 (⇑v) ξ := by
  have h := congrArg (fun F ↦ F ξ) (map_add (Lp.fourierTransformCLM ℝ ℂ) u v)
  simp only [Lp.fourierTransformCLM_apply, Lp.fourierTransform_apply, FunLike.coe_add,
    Pi.add_apply] at h
  exact h

private theorem fourier_coeFn_smul (c : ℂ) (u : Lp ℂ 1 (volume : Measure ℝ)) (ξ : ℝ) :
    𝓕 (⇑(c • u)) ξ = c * 𝓕 (⇑u) ξ := by
  have h := congrArg (fun F ↦ F ξ) (map_smul (Lp.fourierTransformCLM ℝ ℂ) c u)
  simp only [Lp.fourierTransformCLM_apply, Lp.fourierTransform_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  exact h

/-- The Fourier integral `u ↦ ℱ u` as a bounded operator from `L¹(ℝ)` to `L^∞(ℝ)`, with norm at
most `(2π) ^ (-1/2)`. -/
noncomputable def angularFourierL1 :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ ∞ (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_top_angularFourierIntegral (L1.integrable_coeFn u)).toLp _
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun k ↦ ?_)
        simp only [Pi.add_apply, angularFourierIntegral_eq_fourier, fourier_coeFn_add, mul_add]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun k ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul, angularFourierIntegral_eq_fourier,
          fourier_coeFn_smul]
        ring }
    ((2 * π) ^ (-(1 / 2 : ℝ))) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, L1.norm_eq_integral_norm]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [eLpNorm_exponent_top
        (continuous_angularFourierIntegral (L1.integrable_coeFn u)).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (.of_forall (norm_angularFourierIntegral_le _))

/-- The function `angularFourierL1 u` is almost everywhere equal to the Fourier integral of
`u`. -/
theorem coeFn_angularFourierL1 (u : Lp ℂ 1 (volume : Measure ℝ)) :
    angularFourierL1 u =ᵐ[volume] angularFourierIntegral u :=
  (memLp_top_angularFourierIntegral (L1.integrable_coeFn u)).coeFn_toLp

/-! ### The operators `S_l` and `K_l` (Definitions 4.2.5 and 4.2.9, Remark 4.2.10) -/

/-- The function `f_l` is essentially bounded. -/
theorem memLp_top_smoothedIndicator (l : ℝ) : MemLp (smoothedIndicator l) ∞ volume :=
  memLp_top_of_bound (continuous_smoothedIndicator l).aestronglyMeasurable 1
    (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_smoothedIndicator_lt_one l ξ).le)

/-- The indicator function of `[-l, l]` is essentially bounded. -/
theorem memLp_top_indicator_Icc (l : ℝ) :
    MemLp ((Icc (-l) l).indicator (1 : ℝ → ℂ)) ∞ volume :=
  (memLp_top_const (1 : ℂ)).indicator measurableSet_Icc.nullMeasurableSet

/-- The indicator function of `[-l, l]` is square integrable. -/
theorem memLp_two_indicator_Icc (l : ℝ) :
    MemLp ((Icc (-l) l).indicator (1 : ℝ → ℂ)) 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ) (.inr measure_Icc_lt_top.ne)

/-- The symbol `ξ ↦ f_l (2π ξ)` of `S_l` in the normalization of mathlib is essentially
bounded. -/
theorem memLp_top_smoothedIndicator_two_pi_mul (l : ℝ) :
    MemLp (fun ξ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ)) ∞ volume :=
  ((memLp_top_smoothedIndicator l).comp_mul_left_of_ne_zero (by positivity)).ofReal

/-- The symbol `ξ ↦ 1_{[-l,l]} (2π ξ)` of `K_l` in the normalization of mathlib is essentially
bounded. -/
theorem memLp_top_indicator_Icc_two_pi_mul (l : ℝ) :
    MemLp (fun ξ ↦ (Icc (-l) l).indicator (1 : ℝ → ℂ) (2 * π * ξ)) ∞ volume :=
  (memLp_top_indicator_Icc l).comp_mul_left_of_ne_zero (by positivity)

/-- The operator `S_l = ℱ* f_l ℱ` of Definition 4.2.5 of the thesis, in the form (4.75) of
Remark 4.2.10 (ii): `S_l` acts in Fourier space as the multiplication by the function `f_l` of
(4.5). The convolution formula (4.46), by which the thesis defines `S_l`, is
`EnhancedAreaLaws.gaussSineOperator_ae_eq`. -/
noncomputable def gaussSineOperator (l : ℝ) : L² →L[ℂ] L² :=
  ℱ† ∘L Lp.mulCLM (fun ξ ↦ ((smoothedIndicator l ξ : ℝ) : ℂ))
    ((memLp_top_smoothedIndicator l).ofReal) ∘L ℱ

/-- The operator `K_l = ℱ* 1_{[-l,l]} ℱ` of Definition 4.2.9 of the thesis, in the form (4.75) of
Remark 4.2.10 (ii): `K_l` acts in Fourier space as the multiplication by the indicator function
of `[-l, l]`. The convolution formula (4.73), by which the thesis defines `K_l`, is
`EnhancedAreaLaws.sineOperator_ae_eq`. -/
noncomputable def sineOperator (l : ℝ) : L² →L[ℂ] L² :=
  ℱ† ∘L Lp.mulCLM ((Icc (-l) l).indicator 1) (memLp_top_indicator_Icc l) ∘L ℱ

/-- The operator `S_l` is the Fourier multiplier with symbol `ξ ↦ f_l (2π ξ)` in the
normalization of mathlib. -/
theorem gaussSineOperator_eq_fourierMultiplierCLM (l : ℝ) :
    gaussSineOperator l =
      Lp.fourierMultiplierCLM (fun ξ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ))
        (memLp_top_smoothedIndicator_two_pi_mul l) :=
  adjoint_angularFourier_comp_mulCLM_comp_angularFourier _

/-- The operator `K_l` is the Fourier multiplier with symbol `ξ ↦ 1_{[-l,l]} (2π ξ)` in the
normalization of mathlib. -/
theorem sineOperator_eq_fourierMultiplierCLM (l : ℝ) :
    sineOperator l =
      Lp.fourierMultiplierCLM (fun ξ ↦ (Icc (-l) l).indicator 1 (2 * π * ξ))
        (memLp_top_indicator_Icc_two_pi_mul l) :=
  adjoint_angularFourier_comp_mulCLM_comp_angularFourier _

private theorem indicator_one_eq_ofReal (S : Set ℝ) (z : ℝ) :
    S.indicator (1 : ℝ → ℂ) z = ((S.indicator 1 z : ℝ) : ℂ) := by
  by_cases h : z ∈ S <;> simp [h]

private theorem integrable_smoothedIndicator_two_pi_mul (l : ℝ) :
    Integrable fun ξ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ) :=
  ((integrable_smoothedIndicator l).comp_mul_left' (by positivity)).ofReal

private theorem integrable_indicator_two_pi_mul (l : ℝ) :
    Integrable fun ξ ↦ (Icc (-l) l).indicator (1 : ℝ → ℂ) (2 * π * ξ) :=
  (continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc).comp_mul_left'
    (by positivity)

private theorem fourierInv_smoothedIndicator_two_pi_mul {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    𝓕⁻ (fun ξ ↦ ((smoothedIndicator l (2 * π * ξ) : ℝ) : ℂ)) q =
      ((gaussSineKernel l q : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_smoothedIndicator_two_pi_mul hl, gaussSineKernel_neg]

private theorem fourier_indicator_two_pi_mul {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    𝓕 (fun ξ ↦ (Icc (-l) l).indicator (1 : ℝ → ℂ) (2 * π * ξ)) q =
      ((sineKernel l q : ℝ) : ℂ) := by
  simp_rw [indicator_one_eq_ofReal]
  exact fourier_indicator_Icc_two_pi_mul hl q

private theorem fourierInv_indicator_two_pi_mul {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    𝓕⁻ (fun ξ ↦ (Icc (-l) l).indicator (1 : ℝ → ℂ) (2 * π * ξ)) q =
      ((sineKernel l q : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_indicator_two_pi_mul hl, sineKernel_neg]

/-- **Definition 4.2.5**, equation (4.46): for every `φ ∈ L²(ℝ)`,
`(S_l φ)(x) = ∫ s_l (x - y) φ (y) dy` for almost every `x`. The integral converges absolutely for
every `x`, see `EnhancedAreaLaws.integrable_gaussSineKernel_sub_mul`. -/
theorem gaussSineOperator_ae_eq {l : ℝ} (hl : 0 ≤ l) (φ : L²) :
    gaussSineOperator l φ =ᵐ[volume] fun x ↦ ∫ y, ((gaussSineKernel l (x - y) : ℝ) : ℂ) * φ y := by
  rw [gaussSineOperator_eq_fourierMultiplierCLM]
  filter_upwards [Lp.fourierMultiplierCLM_ae_eq (memLp_top_smoothedIndicator_two_pi_mul l)
    (integrable_smoothedIndicator_two_pi_mul l) φ] with x hx
  simp_rw [hx, fourierInv_smoothedIndicator_two_pi_mul hl]

/-- The integral `∫ s_l (x - y) φ (y) dy` in (4.46) converges absolutely for every `x`. -/
theorem integrable_gaussSineKernel_sub_mul (l : ℝ) (φ : L²) (x : ℝ) :
    Integrable fun y ↦ ((gaussSineKernel l (x - y) : ℝ) : ℂ) * φ y := by
  have h : MemLp (fun y ↦ ((gaussSineKernel l (x - y) : ℝ) : ℂ)) 2 volume :=
    (memLp_gaussSineKernel l).ofReal.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact h.integrable_mul (Lp.memLp φ)

/-- **Definition 4.2.9**, equation (4.73): for every `φ ∈ L²(ℝ)`,
`(K_l φ)(x) = ∫ k_l (x - y) φ (y) dy` for almost every `x`. The integral converges absolutely for
every `x`, see `EnhancedAreaLaws.integrable_sineKernel_sub_mul`. -/
theorem sineOperator_ae_eq {l : ℝ} (hl : 0 ≤ l) (φ : L²) :
    sineOperator l φ =ᵐ[volume] fun x ↦ ∫ y, ((sineKernel l (x - y) : ℝ) : ℂ) * φ y := by
  rw [sineOperator_eq_fourierMultiplierCLM]
  filter_upwards [Lp.fourierMultiplierCLM_ae_eq (memLp_top_indicator_Icc_two_pi_mul l)
    (integrable_indicator_two_pi_mul l) φ] with x hx
  simp_rw [hx, fourierInv_indicator_two_pi_mul hl]

/-- The integral `∫ k_l (x - y) φ (y) dy` in (4.73) converges absolutely for every `x`. -/
theorem integrable_sineKernel_sub_mul (l : ℝ) (φ : L²) (x : ℝ) :
    Integrable fun y ↦ ((sineKernel l (x - y) : ℝ) : ℂ) * φ y := by
  have h : MemLp (fun y ↦ ((sineKernel l (x - y) : ℝ) : ℂ)) 2 volume :=
    (memLp_sineKernel l).ofReal.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact h.integrable_mul (Lp.memLp φ)

/-- **Remark 4.2.10 (i)**: `s_l (x) = k_l (x) exp (-x ^ 2 / 4)` for every `x`. -/
theorem gaussSineKernel_eq_sineKernel_mul_exp (l x : ℝ) :
    gaussSineKernel l x = sineKernel l x * Real.exp (-x ^ 2 / 4) :=
  rfl

/-- **Remark 4.2.10 (ii)**: the Fourier transform of `s_l` is `ℱ s_l = (2π) ^ (-1/2) f_l`. -/
theorem angularFourierₗᵢ_gaussSineKernel {l : ℝ} (hl : 0 ≤ l) :
    angularFourierₗᵢ ((memLp_gaussSineKernel l).ofReal.toLp
        fun x ↦ ((gaussSineKernel l x : ℝ) : ℂ)) =
      (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        (memLp_smoothedIndicator l).ofReal.toLp fun k ↦ ((smoothedIndicator l k : ℝ) : ℂ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_angularFourierₗᵢ_toLp (u := fun x ↦ ((gaussSineKernel l x : ℝ) : ℂ))
      (memLp_gaussSineKernel l).ofReal (integrable_gaussSineKernel l).ofReal,
    Lp.coeFn_smul (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      ((memLp_smoothedIndicator l).ofReal.toLp fun k ↦ ((smoothedIndicator l k : ℝ) : ℂ)),
    MemLp.coeFn_toLp (f := fun k ↦ ((smoothedIndicator l k : ℝ) : ℂ))
      (memLp_smoothedIndicator l).ofReal] with k h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, angularFourierIntegral_eq_fourier,
    fourier_gaussSineKernel hl, mul_inv_cancel_left₀ (by positivity)]

/-- **Remark 4.2.10 (ii)**: the Fourier transform of the sine kernel `k_l`, which is square
integrable but not integrable, is `ℱ k_l = (2π) ^ (-1/2) 1_{[-l,l]}`. -/
theorem angularFourierₗᵢ_sineKernel {l : ℝ} (hl : 0 ≤ l) :
    angularFourierₗᵢ ((memLp_sineKernel l).ofReal.toLp fun x ↦ ((sineKernel l x : ℝ) : ℂ)) =
      (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        (memLp_two_indicator_Icc l).toLp ((Icc (-l) l).indicator 1) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  set m : ℝ → ℂ := fun ξ ↦ (Icc (-l) l).indicator (1 : ℝ → ℂ) (2 * π * ξ) with hm
  have hm₂ : MemLp m 2 volume := (memLp_two_indicator_Icc l).comp_mul_left_of_ne_zero h2π
  -- `k_l` is the inverse Fourier transform of `m ∈ L¹ ∩ L²`
  have hk : (memLp_sineKernel l).ofReal.toLp (fun x ↦ ((sineKernel l x : ℝ) : ℂ)) =
      𝓕⁻ (hm₂.toLp m) := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (f := fun x ↦ ((sineKernel l x : ℝ) : ℂ))
        (memLp_sineKernel l).ofReal,
      hm₂.coeFn_fourierInv_toLp (integrable_indicator_two_pi_mul l)] with x h₁ h₂
    rw [h₁, h₂, fourierInv_indicator_two_pi_mul hl]
  rw [hk, angularFourierₗᵢ_apply, fourier_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_dilateₗᵢ _ (inv_ne_zero h2π) (hm₂.toLp m),
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero h2π)).ae_eq_comp hm₂.coeFn_toLp,
    Lp.coeFn_smul (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      ((memLp_two_indicator_Icc l).toLp ((Icc (-l) l).indicator 1)),
    (memLp_two_indicator_Icc l).coeFn_toLp] with k h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, smul_eq_mul] at h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, smul_eq_mul, sqrt_abs_inv_two_pi]
  simp only [hm, mul_inv_cancel_left₀ h2π]

/-! ### Consequences of the Fourier representation (Remark 4.2.10 (ii)) -/

/-- **Remark 4.2.10 (ii)**: `K_l` is an orthogonal projection. -/
theorem isStarProjection_sineOperator (l : ℝ) : IsStarProjection (sineOperator l) := by
  have h : sineOperator l = angularFourierₗᵢ.symm.conjStarAlgEquiv
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (-l) l))) := by
    rw [sineOperator, adjoint_angularFourierₗᵢ, ← Lp.mulCLM_indicator measurableSet_Icc]
    rfl
  rw [h]
  exact (Lp.isStarProjection_indicatorCLM ℂ measurableSet_Icc).map _

/-- The operator `S_l` is self-adjoint. -/
theorem isSelfAdjoint_gaussSineOperator (l : ℝ) : IsSelfAdjoint (gaussSineOperator l) := by
  rw [gaussSineOperator_eq_fourierMultiplierCLM]
  exact Lp.isSelfAdjoint_fourierMultiplierCLM_ofReal
    ((memLp_top_smoothedIndicator l).comp_mul_left_of_ne_zero (by positivity))

/-- The operator `S_l` is positive for `l ≥ 0`. -/
theorem isPositive_gaussSineOperator {l : ℝ} (hl : 0 ≤ l) : (gaussSineOperator l).IsPositive := by
  rw [gaussSineOperator_eq_fourierMultiplierCLM]
  exact Lp.isPositive_fourierMultiplierCLM_ofReal
    ((memLp_top_smoothedIndicator l).comp_mul_left_of_ne_zero (by positivity))
    (.of_forall fun ξ ↦ smoothedIndicator_nonneg hl _)

/-- `0 ≤ S_l` in the Loewner order, for `l ≥ 0`. -/
theorem gaussSineOperator_nonneg {l : ℝ} (hl : 0 ≤ l) : 0 ≤ gaussSineOperator l :=
  (isPositive_gaussSineOperator hl).nonneg

/-- `S_l ≤ 1` in the Loewner order. -/
theorem gaussSineOperator_le_one (l : ℝ) : gaussSineOperator l ≤ 1 := by
  have hr : MemLp (fun ξ ↦ 1 - smoothedIndicator l (2 * π * ξ)) ∞ volume :=
    (memLp_top_const 1).sub
      ((memLp_top_smoothedIndicator l).comp_mul_left_of_ne_zero (by positivity))
  have h := Lp.isPositive_fourierMultiplierCLM_ofReal hr
    (.of_forall fun ξ ↦ sub_nonneg.2 (smoothedIndicator_le_one l _))
  rw [ContinuousLinearMap.le_def, gaussSineOperator_eq_fourierMultiplierCLM,
    ← Lp.fourierMultiplierCLM_one, ← Lp.fourierMultiplierCLM_sub]
  convert h using 1
  exact Lp.fourierMultiplierCLM_congr_ae _ _ (.of_forall fun ξ ↦ by simp)

/-- The operator `S_l` is a contraction. -/
theorem norm_gaussSineOperator_le (l : ℝ) : ‖gaussSineOperator l‖ ≤ 1 := by
  rw [gaussSineOperator_eq_fourierMultiplierCLM]
  refine Lp.norm_fourierMultiplierCLM_le_of_ae_bound _ zero_le_one (.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_smoothedIndicator_lt_one l _).le

/-- The operator `S_l` commutes with the translations `(τ_a φ)(x) = φ (x - a)`. -/
theorem translateₗᵢ_comp_gaussSineOperator (l a : ℝ) :
    (Lp.translateₗᵢ a : L² →L[ℂ] L²) ∘L gaussSineOperator l =
      gaussSineOperator l ∘L (Lp.translateₗᵢ a : L² →L[ℂ] L²) := by
  rw [gaussSineOperator_eq_fourierMultiplierCLM]
  exact Lp.translateₗᵢ_comp_fourierMultiplierCLM a _

/-- The operator `K_l` commutes with the translations `(τ_a φ)(x) = φ (x - a)`. -/
theorem translateₗᵢ_comp_sineOperator (l a : ℝ) :
    (Lp.translateₗᵢ a : L² →L[ℂ] L²) ∘L sineOperator l =
      sineOperator l ∘L (Lp.translateₗᵢ a : L² →L[ℂ] L²) := by
  rw [sineOperator_eq_fourierMultiplierCLM]
  exact Lp.translateₗᵢ_comp_fourierMultiplierCLM a _

/-- **Remark 4.2.10 (ii)**: for `l > 0`, the operator `S_l` is not a projection, since
`0 < f_l < 1`. -/
theorem not_isIdempotentElem_gaussSineOperator {l : ℝ} (hl : 0 < l) :
    ¬IsIdempotentElem (gaussSineOperator l) := by
  intro h
  set M := Lp.mulCLM (fun ξ ↦ ((smoothedIndicator l ξ : ℝ) : ℂ))
    ((memLp_top_smoothedIndicator l).ofReal) with hM
  have hS : gaussSineOperator l = angularFourierₗᵢ.symm.conjStarAlgEquiv M := by
    rw [gaussSineOperator, adjoint_angularFourierₗᵢ]
    rfl
  have hM' : IsIdempotentElem M := by
    rw [hS] at h
    have h' := h.map angularFourierₗᵢ.symm.conjStarAlgEquiv.symm
    rwa [StarAlgEquiv.symm_apply_apply] at h'
  -- apply `M ^ 2 = M` to the indicator function of `[0, 1]`
  have hu : MemLp ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (.inr measure_Icc_lt_top.ne)
  have key := congrArg (fun T : L² →L[ℂ] L² ↦ ⇑(T (hu.toLp _))) hM'.eq
  simp only [mul_apply_eq_comp] at key
  have hae : ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 := by
    filter_upwards [Lp.coeFn_mulCLM (g := fun ξ ↦ ((smoothedIndicator l ξ : ℝ) : ℂ))
        ((memLp_top_smoothedIndicator l).ofReal) (M (hu.toLp _)),
      Lp.coeFn_mulCLM (g := fun ξ ↦ ((smoothedIndicator l ξ : ℝ) : ℂ))
        ((memLp_top_smoothedIndicator l).ofReal) (hu.toLp _), hu.coeFn_toLp]
      with x h₁ h₂ h₃ hx
    have h₀ := smoothedIndicator_pos hl x
    have h₁' := smoothedIndicator_lt_one l x
    have h₄ := congrFun key x
    rw [← hM] at h₁ h₂
    rw [h₁, h₂, h₃, indicator_of_mem hx, Pi.one_apply] at h₄
    have h₅ : smoothedIndicator l x * (smoothedIndicator l x * 1) = smoothedIndicator l x * 1 := by
      exact_mod_cast h₄
    nlinarith
  rw [← measure_eq_zero_iff_ae_notMem, Real.volume_Icc] at hae
  norm_num at hae

/-! ### Connection with the cut-off operators of the project -/

/-- The operator `S_l 1_{[a,b]}` is the project's `EnhancedAreaLaws.gaussSineCutoff l a b`. -/
theorem gaussSineOperator_comp_indicatorCLM {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    gaussSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      gaussSineCutoff l a b := by
  rw [gaussSineOperator_eq_fourierMultiplierCLM,
    Lp.fourierMultiplierCLM_comp_indicatorCLM _ (integrable_smoothedIndicator_two_pi_mul l)
      measurableSet_Icc measure_Icc_lt_top.ne, gaussSineCutoff]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  dsimp only
  rw [fourierInv_smoothedIndicator_two_pi_mul hl]
  by_cases hp : p.2 ∈ Icc a b <;> simp [gaussSineCutoffKernel, hp]

/-- The operator `K_l 1_{[a,b]}` is the project's `EnhancedAreaLaws.sineCutoff l a b`. -/
theorem sineOperator_comp_indicatorCLM {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    sineOperator l ∘L Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      sineCutoff l a b := by
  rw [sineOperator_eq_fourierMultiplierCLM,
    Lp.fourierMultiplierCLM_comp_indicatorCLM _ (integrable_indicator_two_pi_mul l)
      measurableSet_Icc measure_Icc_lt_top.ne, sineCutoff]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  dsimp only
  rw [fourierInv_indicator_two_pi_mul hl]
  by_cases hp : p.2 ∈ Icc a b <;> simp [sineCutoffKernel, hp]

/-- The operator `1_{[a,b]} K_l 1_{[a,b]}` (for `[a, b] = [0, 1]` the operator of Lemma 4.2.8) is
the project's `EnhancedAreaLaws.sineBlock l a b`. -/
theorem indicatorCLM_comp_sineOperator_comp_indicatorCLM {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L sineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      sineBlock l a b := by
  rw [sineOperator_comp_indicatorCLM hl, sineBlock]

/-- The operator `1_{[a,b]} S_l 1_{[a,b]}` is the project's
`EnhancedAreaLaws.gaussSineBlock l a b`. -/
theorem indicatorCLM_comp_gaussSineOperator_comp_indicatorCLM {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L
        gaussSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      gaussSineBlock l a b := by
  rw [gaussSineOperator_comp_indicatorCLM hl, gaussSineBlock]

/-- The operator `1_{ℝ \ [a,b]} S_l 1_{[a,b]}` is the project's
`EnhancedAreaLaws.gaussSineBoundary l a b`. -/
theorem indicatorCLM_compl_comp_gaussSineOperator_comp_indicatorCLM {l : ℝ} (hl : 0 ≤ l)
    (a b : ℝ) :
    Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
        gaussSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      gaussSineBoundary l a b := by
  rw [gaussSineOperator_comp_indicatorCLM hl, gaussSineBoundary]

/-- Equation (4.48): the operator `X_l = 1_{[a,b]} S_l 1_{ℝ \ [a,b]} S_l 1_{[a,b]}` (in the thesis
for `[a, b] = [0, 1]`, and `[a, b] = [0, β]` in (4.181)) is the project's
`EnhancedAreaLaws.gaussSineX l a b`, which is defined as `N† N` with
`N = 1_{ℝ \ [a,b]} S_l 1_{[a,b]}`. -/
theorem indicatorCLM_comp_gaussSineOperator_comp_indicatorCLM_compl_comp {l : ℝ} (hl : 0 ≤ l)
    (a b : ℝ) :
    Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L
        gaussSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl ∘L
        gaussSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) =
      gaussSineX l a b := by
  have hQ := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ
    (measurableSet_Icc : MeasurableSet (Icc a b)).compl).eq
  rw [ContinuousLinearMap.mul_def] at hQ
  rw [gaussSineX, ← indicatorCLM_compl_comp_gaussSineOperator_comp_indicatorCLM hl,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, Lp.adjoint_indicatorCLM,
    Lp.adjoint_indicatorCLM, (isSelfAdjoint_gaussSineOperator l).adjoint_eq]
  simp only [ContinuousLinearMap.comp_assoc]
  conv_rhs => rw [← ContinuousLinearMap.comp_assoc _ _ (gaussSineOperator l ∘L _), hQ]

/-! ### The operator `f ℱ g ℱ*` of Lemma 2.2.4 -/

/-- The operator `f ℱ g ℱ*` of Lemma 2.2.4 of the thesis, for square-integrable functions `f` and
`g`: for `φ ∈ L²(ℝ)`, the function `g · ℱ* φ` is integrable, its Fourier integral `ℱ (g · ℱ* φ)`
is bounded, and `f · ℱ (g · ℱ* φ)` is square integrable. As a composition of bounded operators it
is `ℱ*`, followed by the multiplication by `g` from `L²` to `L¹`, the Fourier integral from `L¹`
to `L^∞` and the multiplication by `f` from `L^∞` to `L²`. -/
noncomputable def fourierSandwich {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : L² →L[ℂ] L² :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ∞ 2 (hf.toLp f) ∘L angularFourierL1 ∘L
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 (hg.toLp g) ∘L ℱ†

private theorem coeFn_holderL_mul_toLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] {g : ℝ → ℂ} (hg : MemLp g p volume)
    (u : Lp ℂ q (volume : Measure ℝ)) :
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume p q r (hg.toLp g) u =ᵐ[volume]
      fun x ↦ g x * u x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := r) (hg.toLp g) u,
    hg.coeFn_toLp] with x h₁ h₂
  rw [ContinuousLinearMap.holderL_apply_apply, h₁, ContinuousLinearMap.mul_apply', h₂]

/-- **Lemma 2.2.4**, the operator `f ℱ g ℱ*`: for every `φ ∈ L²(ℝ)`,
`(f ℱ g ℱ* φ)(x) = f (x) (ℱ (g · ℱ* φ))(x)` for almost every `x`, where `ℱ (g · ℱ* φ)` is the
Fourier integral of the integrable function `g · ℱ* φ`. -/
theorem fourierSandwich_ae_eq {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (φ : L²) :
    fourierSandwich hf hg φ =ᵐ[volume]
      fun x ↦ f x * angularFourierIntegral (fun y ↦ g y * ((ℱ†) φ) y) x := by
  set v := (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 (hg.toLp g) ((ℱ†) φ)
  have hF : angularFourierIntegral ⇑v = angularFourierIntegral (fun y ↦ g y * ((ℱ†) φ) y) :=
    angularFourierIntegral_congr_ae (coeFn_holderL_mul_toLp (r := 1) hg _)
  have key : fourierSandwich hf hg φ =
      (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ∞ 2 (hf.toLp f) (angularFourierL1 v) :=
    rfl
  rw [key]
  filter_upwards [coeFn_holderL_mul_toLp (r := 2) hf (angularFourierL1 v), coeFn_angularFourierL1 v]
    with x h₁ h₂
  rw [h₁, h₂, hF]

/-- In Lemma 2.2.4, the function `g · ℱ* φ` is integrable for `g, φ ∈ L²(ℝ)`. -/
theorem integrable_mul_adjoint_angularFourier {g : ℝ → ℂ} (hg : MemLp g 2 volume) (φ : L²) :
    Integrable fun y ↦ g y * ((ℱ†) φ) y :=
  hg.integrable_mul (Lp.memLp _)

/-- In Lemma 2.2.4, the Fourier integral `ℱ (g · ℱ* φ)` is bounded by
`(2π) ^ (-1/2) ‖g‖₂ ‖φ‖₂`. -/
theorem norm_angularFourierIntegral_mul_adjoint_le {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (φ : L²) (k : ℝ) :
    ‖angularFourierIntegral (fun y ↦ g y * ((ℱ†) φ) y) k‖ ≤
      (2 * π) ^ (-(1 / 2 : ℝ)) * ((eLpNorm g 2 volume).toReal * ‖φ‖) := by
  set v := (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 (hg.toLp g) ((ℱ†) φ)
  have h₁ : ∫ y, ‖g y * ((ℱ†) φ) y‖ = ‖v‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_holderL_mul_toLp (r := 1) hg ((ℱ†) φ)] with y hy
    rw [hy]
  have h₂ : ‖v‖ ≤ (eLpNorm g 2 volume).toReal * ‖φ‖ := by
    rw [← norm_adjoint_angularFourier_apply φ, ← Lp.norm_toLp g hg]
    refine ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := 1) _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  refine (norm_angularFourierIntegral_le _ k).trans ?_
  rw [h₁]
  gcongr

/-- In Lemma 2.2.4, the function `f · ℱ (g · ℱ* φ)` is square integrable. -/
theorem memLp_mul_angularFourierIntegral_mul_adjoint {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (φ : L²) :
    MemLp (fun x ↦ f x * angularFourierIntegral (fun y ↦ g y * ((ℱ†) φ) y) x) 2 volume :=
  (Lp.memLp _).ae_eq (fourierSandwich_ae_eq hf hg φ)

/-- The identity `f ℱ g ℱ* = E_{f,g} ℱ*` of the proof of Lemma 2.2.4, where `E_{f,g}` is the
integral operator with the kernel `f (x) exp (-i x y) g (y)` of (2.62). For the unitary Fourier
transform `ℱ` it holds with the factor `(2π) ^ (-1/2)`, as noted in the erratum. -/
theorem fourierSandwich_eq_smul_comp {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    fourierSandwich hf hg = (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)) ∘L ℱ†) := by
  ext1 φ
  refine Lp.ext ?_
  filter_upwards [fourierSandwich_ae_eq hf hg φ,
    Lp.coeFn_smul (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      ((integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)) ∘L ℱ†) φ),
    integralOperator_toLp_ae_eq (memLp_oscillatoryKernel hf hg) ((ℱ†) φ)] with x h₁ h₂ h₃
  rw [h₁, smul_apply, h₂, Pi.smul_apply, ContinuousLinearMap.comp_apply, h₃,
    smul_eq_mul, angularFourierIntegral, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1 with y
  simp only [oscillatoryKernel]
  ring

/-- By the unitarity of `ℱ`, every Schatten (quasi-)norm of `f ℱ g ℱ*` is `(2π) ^ (-1/2)` times
the corresponding Schatten (quasi-)norm of the operator `E_{f,g}` of (2.62). -/
theorem eSchattenNorm_fourierSandwich {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (p : ℝ≥0∞) :
    (fourierSandwich hf hg).eSchattenNorm p =
      ENNReal.ofReal ((2 * π) ^ (-(1 / 2 : ℝ))) *
        (integralOperator ((memLp_oscillatoryKernel hf hg).toLp
          (oscillatoryKernel f g))).eSchattenNorm p := by
  rw [fourierSandwich_eq_smul_comp, ContinuousLinearMap.eSchattenNorm_smul,
    adjoint_angularFourierₗᵢ, ContinuousLinearMap.eSchattenNorm_comp_linearIsometryEquiv,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Estimate (2.64)**: `‖f ℱ g ℱ*‖_p ≤ ‖E_{f,g}‖_p`, by the Hölder-type inequality
`‖X U‖_p ≤ ‖X‖_p ‖U‖` with `U = ℱ*`. With the corrected identity
`EnhancedAreaLaws.fourierSandwich_eq_smul_comp` the estimate holds as printed, since
`(2π) ^ (-1/2) ≤ 1`. -/
theorem eSchattenNorm_fourierSandwich_le {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (p : ℝ≥0∞) :
    (fourierSandwich hf hg).eSchattenNorm p ≤
      (integralOperator ((memLp_oscillatoryKernel hf hg).toLp
        (oscillatoryKernel f g))).eSchattenNorm p := by
  have hc : (2 * π) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hF : ‖(ℱ†)‖ₑ ≤ 1 := by
    rw [adjoint_angularFourierₗᵢ, eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
    exact ContinuousLinearMap.nnNorm_coe_linearIsometryEquiv_le _
  rw [fourierSandwich_eq_smul_comp, ContinuousLinearMap.eSchattenNorm_smul, ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ENNReal.ofReal ((2 * π) ^ (-(1 / 2 : ℝ))) *
        (integralOperator ((memLp_oscillatoryKernel hf hg).toLp
          (oscillatoryKernel f g)) ∘L ℱ†).eSchattenNorm p
      ≤ 1 * (integralOperator ((memLp_oscillatoryKernel hf hg).toLp
          (oscillatoryKernel f g))).eSchattenNorm p := by
        gcongr
        · exact ENNReal.ofReal_le_one.2 hc
        · exact (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ p).trans
            (mul_le_of_le_one_right' hF)
    _ = _ := one_mul _

/-- The corrected identity `f ℱ g ℱ* = (2π) ^ (-1/2) E_{f,g} ℱ*` implies the comparison
`X X† = (2π)⁻¹ • E E†` of `EnhancedAreaLaws.leftConvolutionOperator_comp_adjoint_of_fourier_eq`,
by which the project replaces Lemma 2.2.4. -/
theorem fourierSandwich_comp_adjoint {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    fourierSandwich hf hg ∘L (fourierSandwich hf hg)† =
      (((2 * π)⁻¹ : ℝ) : ℂ) •
        (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)) ∘L
          (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)))†) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hc : (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * conj (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((2 * π)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add h2π]
    norm_num [Real.rpow_neg_one]
  have hU : ℱ† ∘L ℱ = ContinuousLinearMap.id ℂ L² := by
    ext1 φ
    rw [adjoint_angularFourierₗᵢ]
    exact angularFourierₗᵢ.symm_apply_apply φ
  rw [fourierSandwich_eq_smul_comp, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smulₛₗ, smul_smul, RingHom.id_apply, hc,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (ℱ†) ℱ, hU,
    ContinuousLinearMap.id_comp]

namespace BirmanSolomyakLatticeBound

/-- **Lemma 2.2.4**, estimate (2.61), given the estimate (2.63) of Birman and Solomyak: for every
`0 < δ < 2` there is a constant `C` such that `‖f ℱ g ℱ*‖_δ ≤ C ‖f‖_{2,δ} ‖g‖_{2,δ}` for all
`f, g ∈ L²(ℝ)`. -/
theorem exists_forall_eSchattenNorm_fourierSandwich_le
    (h : BirmanSolomyakLatticeBound) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2) :
    ∃ C : ℝ≥0, ∀ (f g : ℝ → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume),
      (fourierSandwich hf hg).eSchattenNorm (ENNReal.ofReal δ) ≤
        C * latticeNorm δ f * latticeNorm δ g := by
  obtain ⟨C, hC⟩ := h δ hδ hδ'
  exact ⟨C, fun f g hf hg ↦ (eSchattenNorm_fourierSandwich_le hf hg _).trans (hC f g hf hg)⟩

/-- **Lemma 2.2.4**, given the estimate (2.63): if `f, g ∈ L²(ℝ)` have finite lattice quasi-norms
`‖f‖_{2,δ}`, `‖g‖_{2,δ}`, `0 < δ < 2`, then the operator `f ℱ g ℱ*` is in the Schatten class
`𝔖_δ`. -/
theorem eSchattenNorm_fourierSandwich_ne_top
    (h : BirmanSolomyakLatticeBound) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2) {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hf' : latticeNorm δ f ≠ ∞)
    (hg' : latticeNorm δ g ≠ ∞) :
    (fourierSandwich hf hg).eSchattenNorm (ENNReal.ofReal δ) ≠ ∞ := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_fourierSandwich_le hδ hδ'
  exact ((hC f g hf hg).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf'.lt_top) hg'.lt_top)).ne

end BirmanSolomyakLatticeBound

/-! ### `f ℱ g ℱ*` as an integral operator -/

/-- Let `g ∈ L¹ ∩ L²` and let `w = (2π) ^ (-1/2) ℱ g`, that is, `w` is mathlib's Fourier integral
of `ξ ↦ g (2π ξ)`. Then for every `φ ∈ L²(ℝ)` and every `x`,
`ℱ (g · ℱ* φ)(x) = ∫ w (x - y) φ (y) dy`. This is Parseval's identity for `ℱ`. -/
theorem angularFourierIntegral_mul_adjoint_eq_integral {g w : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hg' : Integrable g) (hwg : ∀ q, 𝓕 (fun ξ : ℝ ↦ g (2 * π * ξ)) q = w q) (φ : L²) (x : ℝ) :
    angularFourierIntegral (fun y ↦ g y * ((ℱ†) φ) y) x = ∫ y, w (x - y) * φ y := by
  -- the function `h t = conj (g t) * exp (i x t)` is in `L¹ ∩ L²`
  set h : ℝ → ℂ := fun t ↦ conj (g t) * cexp (I * x * t) with hh
  have hnorm : ∀ t, ‖h t‖ = ‖g t‖ := fun t ↦ by
    have : ‖cexp (I * x * t)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [hh, norm_mul, this, mul_one, RCLike.norm_conj]
  have hmeas : AEStronglyMeasurable h volume :=
    hg.aestronglyMeasurable.star.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hh₂ : MemLp h 2 volume := hg.mono hmeas (.of_forall fun t ↦ (hnorm t).le)
  have hh₁ : Integrable h := hg'.mono hmeas (.of_forall fun t ↦ (hnorm t).le)
  -- the complex conjugate of `ℱ h` is a translate of `ℱ g`
  have hFh : ∀ y, conj (angularFourierIntegral h y) = angularFourierIntegral g (x - y) := by
    intro y
    rw [angularFourierIntegral, angularFourierIntegral, map_mul, Complex.conj_ofReal,
      ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have e : cexp (-(I * ↑(x - y) * ↑t)) =
        conj (cexp (-(I * y * t))) * conj (cexp (I * x * t)) := by
      rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    simp only [hh, map_mul, Complex.conj_conj, e]
    ring
  calc angularFourierIntegral (fun y ↦ g y * ((ℱ†) φ) y) x
    _ = (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪hh₂.toLp h, (ℱ†) φ⟫_ℂ := by
      rw [angularFourierIntegral, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hh₂.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply', hh, map_mul, Complex.conj_conj, ← Complex.exp_conj]
      have e : conj (I * ↑x * ↑t) = -(I * x * t) := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [e]
      ring
    _ = (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪ℱ (hh₂.toLp h), φ⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ y, conj (angularFourierIntegral h y) * φ y := by
      rw [L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [coeFn_angularFourierₗᵢ_toLp hh₂ hh₁] with y hy
      rw [RCLike.inner_apply']
      change conj ((angularFourierₗᵢ (hh₂.toLp h)) y) * φ y = _
      rw [hy]
    _ = ∫ y, w (x - y) * φ y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [hFh, ← mul_assoc, two_pi_rpow_neg_half_mul_angularFourierIntegral, hwg]

/-- For `f ∈ L²` and `g ∈ L¹ ∩ L²`, the operator `f ℱ g ℱ*` of Lemma 2.2.4 is the integral operator
`EnhancedAreaLaws.leftConvolutionOperator` with the kernel `f (x) w (x - y)`, where
`w = (2π) ^ (-1/2) ℱ g` is mathlib's Fourier integral of `ξ ↦ g (2π ξ)`. -/
theorem fourierSandwich_eq_leftConvolutionOperator {f g w : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hg' : Integrable g) (hw : MemLp w 2 volume)
    (hwg : ∀ q, 𝓕 (fun ξ : ℝ ↦ g (2 * π * ξ)) q = w q) :
    fourierSandwich hf hg = leftConvolutionOperator hf hw := by
  ext1 φ
  refine Lp.ext ?_
  filter_upwards [fourierSandwich_ae_eq hf hg φ,
    integralOperator_toLp_ae_eq (memLp_mul_comp_sub hf hw) φ] with x h₁ h₂
  rw [h₁, leftConvolutionOperator, h₂, angularFourierIntegral_mul_adjoint_eq_integral hg hg' hwg,
    ← integral_const_mul]
  congr 1 with y
  ring

/-! ### Step (ii) of the proof of Theorem 4.3.1, (4.138)-(4.145) -/

/-- **Equation (4.138)**: `s_l (x) = (2π) ^ (-1/2) (ℱ f_l)(x)` for every `x`, where `ℱ f_l` is the
Fourier integral of `f_l`. -/
theorem gaussSineKernel_eq_angularFourierIntegral {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    ((gaussSineKernel l x : ℝ) : ℂ) = (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      angularFourierIntegral (fun k ↦ ((smoothedIndicator l k : ℝ) : ℂ)) x := by
  rw [two_pi_rpow_neg_half_mul_angularFourierIntegral, fourier_smoothedIndicator_two_pi_mul hl]

/-- **Equation (4.139)**: the kernel (4.94) of `T_l'` is
`f_l (x) s_l (x - y) = (2π) ^ (-1/2) f_l (x) (ℱ f_l)(x - y)`. -/
theorem smoothedIndicator_mul_gaussSineKernel_eq {l : ℝ} (hl : 0 ≤ l) (x y : ℝ) :
    ((smoothedIndicator l x : ℝ) : ℂ) * ((gaussSineKernel l (x - y) : ℝ) : ℂ) =
      (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((smoothedIndicator l x : ℝ) : ℂ) *
        angularFourierIntegral (fun k ↦ ((smoothedIndicator l k : ℝ) : ℂ)) (x - y) := by
  rw [gaussSineKernel_eq_angularFourierIntegral hl]
  ring

/-- The sine kernel is `k_l (x) = (2π) ^ (-1/2) (ℱ 1_{[-l,l]})(x)` for every `x`, where
`ℱ 1_{[-l,l]}` is the Fourier integral of `1_{[-l,l]}`. -/
theorem sineKernel_eq_angularFourierIntegral {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    ((sineKernel l x : ℝ) : ℂ) = (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      angularFourierIntegral ((Icc (-l) l).indicator 1) x := by
  rw [two_pi_rpow_neg_half_mul_angularFourierIntegral, fourier_indicator_two_pi_mul hl]

/-- **Equation (4.140)**: the kernel (4.95) of `T_l''` is
`f_l (x) k_l (x - y) = (2π) ^ (-1/2) f_l (x) (ℱ 1_{[-l,l]})(x - y)`. -/
theorem smoothedIndicator_mul_sineKernel_eq {l : ℝ} (hl : 0 ≤ l) (x y : ℝ) :
    ((smoothedIndicator l x : ℝ) : ℂ) * ((sineKernel l (x - y) : ℝ) : ℂ) =
      (((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((smoothedIndicator l x : ℝ) : ℂ) *
        angularFourierIntegral ((Icc (-l) l).indicator 1) (x - y) := by
  rw [sineKernel_eq_angularFourierIntegral hl]
  ring

/-- **Equation (4.141)**: `T_l' - T_l'' = f_l ℱ (f_l - 1_{[-l,l]}) ℱ*` as bounded operators on
`L²(ℝ)`, where `T_l'` and `T_l''` are the operators with the kernels (4.94) and (4.95). -/
theorem leftGaussOperator_sub_leftSineOperator_eq_fourierSandwich {l : ℝ} (hl : 0 ≤ l) :
    leftGaussOperator l - leftSineOperator l =
      fourierSandwich (memLp_smoothedIndicator l).ofReal
        (memLp_smoothedIndicator_sub_indicator l).ofReal := by
  rw [fourierSandwich_eq_leftConvolutionOperator _ _
    (integrable_smoothedIndicator_sub_indicator l).ofReal
    ((memLp_gaussSineKernel l).ofReal.sub (memLp_sineKernel l).ofReal)
    (fourier_smoothedIndicator_sub_indicator_two_pi_mul hl), leftGaussOperator, leftSineOperator,
    leftConvolutionOperator, leftConvolutionOperator, leftConvolutionOperator,
    ← integralOperator_sub, ← MemLp.toLp_sub]
  exact integralOperator_toLp_congr _ _ (.of_forall fun p ↦ by simp [mul_sub])

namespace BirmanSolomyakLatticeBound

/-- **Estimate (4.142)**, given the estimate (2.63): by (4.141) and Lemma 2.2.4,
`‖T_l' - T_l''‖_q ^ q ≤ C ‖f_l‖_{2,q} ^ q ‖f_l - 1_{[-l,l]}‖_{2,q} ^ q` for `0 < q < 2`. -/
theorem exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_latticeNorm
    (h : BirmanSolomyakLatticeBound) {q : ℝ} (hq : 0 < q) (hq2 : q < 2) :
    ∃ C : ℝ≥0, ∀ l : ℝ, 0 ≤ l →
      (leftGaussOperator l - leftSineOperator l).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
        C * latticeNorm q (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ^ q *
          latticeNorm q
            (fun x ↦ ((smoothedIndicator l x - (Icc (-l) l).indicator 1 x : ℝ) : ℂ)) ^ q := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_fourierSandwich_le hq hq2
  refine ⟨C ^ q, fun l hl ↦ ?_⟩
  rw [leftGaussOperator_sub_leftSineOperator_eq_fourierSandwich hl,
    ENNReal.coe_rpow_of_nonneg _ hq.le, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact ENNReal.rpow_le_rpow (hC _ _ _ _) hq.le

/-- **Estimate (4.145)**, second inequality, given the estimate (2.63): `‖T_l' - T_l''‖_q ^ q ≤ C l`
for `0 < q < 2` and `l ≥ 1`, along the printed route (4.141), (4.142), with the estimates (4.143)
and (4.144) of the lattice quasi-norms. -/
theorem exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_mul
    (h : BirmanSolomyakLatticeBound) {q : ℝ} (hq : 0 < q) (hq2 : q < 2) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      (leftGaussOperator l - leftSineOperator l).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C₀, hC₀⟩ := h.exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_latticeNorm hq hq2
  obtain ⟨C₁, hC₁⟩ := exists_forall_latticeNorm_smoothedIndicator_rpow_le hq
  obtain ⟨C₂, hC₂⟩ := exists_forall_latticeNorm_smoothedIndicator_sub_indicator_rpow_le hq hq2.le
  refine ⟨C₀ * |C₁| * |C₂|, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have h₁ : latticeNorm q (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ^ q ≤
      ENNReal.ofReal (|C₁| * l) :=
    (hC₁ l hl).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
  have h₂ : latticeNorm q (fun x ↦ ((smoothedIndicator l x - (Icc (-l) l).indicator 1 x : ℝ) :
      ℂ)) ^ q ≤ ENNReal.ofReal |C₂| :=
    (hC₂ l hl₀).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  calc (leftGaussOperator l - leftSineOperator l).eSchattenNorm (ENNReal.ofReal q) ^ q
    _ ≤ C₀ * ENNReal.ofReal (|C₁| * l) * ENNReal.ofReal |C₂| :=
      (hC₀ l hl₀).trans (by gcongr)
    _ = ENNReal.ofReal (C₀ * |C₁| * |C₂| * l) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₀.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- **Estimate (4.145)**, given the estimate (2.63): for `0 < q ≤ 1`, `l ≥ 1` and every measurable
set `Γ`, `‖1_Γ T_l' 1_{Γᶜ}‖_q ^ q ≤ 2 ‖1_Γ T_l'' 1_{Γᶜ}‖_q ^ q + C l`. The thesis has the factor `1`
instead of `2`, by the `q`-triangle inequality (2.44); the project has the `q`-triangle inequality
for two arbitrary operators only with the constant `2`. -/
theorem exists_forall_eSchattenNorm_rpow_indicatorCLM_comp_leftGaussOperator_le
    (h : BirmanSolomyakLatticeBound) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l → ∀ {Γ : Set ℝ} (hΓ : MeasurableSet Γ),
      (Lp.indicatorCLM ℂ 2 volume hΓ ∘L leftGaussOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume hΓ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
        2 * (Lp.indicatorCLM ℂ 2 volume hΓ ∘L leftSineOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume hΓ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q +
          ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_rpow_leftGaussOperator_sub_le_mul hq
    (by linarith)
  refine ⟨2 * C, fun l hl Γ hΓ ↦ ?_⟩
  set P : L² →L[ℂ] L² := Lp.indicatorCLM ℂ 2 volume hΓ
  set Q : L² →L[ℂ] L² := Lp.indicatorCLM ℂ 2 volume hΓ.compl
  have hdec : P ∘L leftGaussOperator l ∘L Q =
      P ∘L leftSineOperator l ∘L Q + P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have h₂ := ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul
    (P ∘L leftSineOperator l ∘L Q) (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q)
    (ENNReal.ofReal_pos.2 hq).ne' (ENNReal.ofReal_le_one.2 hq1)
  rw [ENNReal.toReal_ofReal hq.le] at h₂
  have h₃ : (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q).eSchattenNorm
      (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (C * l) :=
    (ENNReal.rpow_le_rpow (Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le _ _ _ _)
      hq.le).trans (hC l hl)
  rw [hdec]
  refine h₂.trans ?_
  rw [mul_add]
  gcongr
  calc 2 * (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q).eSchattenNorm
        (ENNReal.ofReal q) ^ q
    _ ≤ 2 * ENNReal.ofReal (C * l) := by gcongr
    _ = ENNReal.ofReal (2 * C * l) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, mul_assoc]

end BirmanSolomyakLatticeBound

end EnhancedAreaLaws
