/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.SmulComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.PlancherelL1L2

/-!
# Multiplication operators and Fourier multipliers on `L²`

For an essentially bounded function `g` on a measure space `(α, μ)`, the multiplication by `g` is
a bounded operator `M_g` on `L²(μ)`. On `L²(ℝ)`, the conjugation of `M_m` with the unitary Fourier
transform `𝓕` gives the *Fourier multiplier* `T_m = 𝓕⁻ M_m 𝓕` with symbol `m`. The operators
`S_l = F* f_l F` and `K_l = F* 1_{[-l,l]} F` of Remark 4.2.10 of the thesis, the
pseudo-differential operators `Op_l(ψ ⊗ χ) = ψ(x) F* χ(·/l) F` with product symbols and the
projections `P_{Ω,l} = Op_l(1_Ω)` of Lemma 4.3.3 are built from these operators. This file
contains the general theory of these operators on `L²(ℝ)`.

The Fourier transform is mathlib's unitary Fourier transform on `L²(ℝ)`, which is normalized by
`𝓕 f ξ = ∫ x, exp (-2πi x ξ) f x`. The inverse Fourier integral of an integrable function is
`𝓕⁻ m z = ∫ ξ, exp (2πi z ξ) m ξ`.

## Main definitions

* `MeasureTheory.Lp.mulCLM g hg`: the multiplication by `g`, where `hg : MemLp g ∞ μ`, as a
  continuous linear map on `L²(μ)`.
* `MeasureTheory.Lp.mulₗᵢ g hg h`: the multiplication by a function `g` of modulus one, as a
  linear isometric equivalence of `L²(μ)`.
* `MeasureTheory.Lp.fourierMultiplierCLM m hm`: the Fourier multiplier `𝓕⁻ M_m 𝓕` on `L²(ℝ)`.
* `MeasureTheory.Lp.translateₗᵢ a`, `MeasureTheory.Lp.modulateₗᵢ η`,
  `MeasureTheory.Lp.dilateₗᵢ c hc`: the translation `f ↦ f (· - a)`, the modulation
  `f ↦ exp (2πi η ·) f` and the dilation `f ↦ √|c| f (c ·)`, as linear isometric equivalences of
  `L²(ℝ)`.

## Main statements

* Multiplication operators: `MeasureTheory.Lp.coeFn_mulCLM`, `MeasureTheory.Lp.norm_mulCLM_le`,
  `MeasureTheory.Lp.norm_mulCLM_le_of_ae_bound`, `MeasureTheory.Lp.mulCLM_comp_mulCLM`
  (`M_{g₁} M_{g₂} = M_{g₁ g₂}`), `MeasureTheory.Lp.adjoint_mulCLM` (`M_g† = M_{conj g}`),
  `MeasureTheory.Lp.isSelfAdjoint_mulCLM`, `MeasureTheory.Lp.isPositive_mulCLM_ofReal`,
  `MeasureTheory.Lp.mulCLM_indicator` (`M_{1_s} = Lp.indicatorCLM`),
  `MeasureTheory.Lp.mulCLM_congr_ae`, `MeasureTheory.Lp.mulCLM_one` and linearity in `g`.
* Fourier multipliers: `MeasureTheory.Lp.fourierMultiplierCLM_comp_fourierMultiplierCLM`
  (`T_{m₁} T_{m₂} = T_{m₁ m₂}`), `MeasureTheory.Lp.adjoint_fourierMultiplierCLM`
  (`T_m† = T_{conj m}`), `MeasureTheory.Lp.norm_fourierMultiplierCLM_le` (`‖T_m‖ ≤ ‖m‖_∞`),
  `MeasureTheory.Lp.isSelfAdjoint_fourierMultiplierCLM`,
  `MeasureTheory.Lp.isPositive_fourierMultiplierCLM_ofReal`,
  `MeasureTheory.Lp.isStarProjection_fourierMultiplierCLM_indicator`,
  `MeasureTheory.Lp.fourierMultiplierCLM_one`, `MeasureTheory.Lp.fourierMultiplierCLM_congr_ae`
  and linearity in `m`.
* `MeasureTheory.MemLp.coeFn_fourierInv_toLp`: for `f ∈ L¹ ∩ L²`, the inverse `L²` Fourier
  transform of `f` is almost everywhere equal to the inverse Fourier integral `𝓕⁻ f`.
* The kernel formula: if `m ∈ L¹ ∩ L^∞`, then `𝓕⁻ m ∈ L²`
  (`MeasureTheory.MemLp.memLp_fourierInv_of_integrable`) and
  `(T_m φ) (x) = ∫ y, 𝓕⁻ m (x - y) * φ y` for almost every `x`, for every `φ ∈ L²`
  (`MeasureTheory.Lp.fourierMultiplierCLM_ae_eq`; first for `φ ∈ L¹ ∩ L²` in
  `MeasureTheory.Lp.fourierMultiplierCLM_toLp_ae_eq`). The integral converges absolutely for every
  `x` (`MeasureTheory.Lp.integrable_fourierInv_sub_mul`).
* `MeasureTheory.Lp.fourierMultiplierCLM_ae_eq_of_memLp_two`: the kernel formula for symbols
  `m ∈ L² ∩ L^∞`, with the inverse `L²` Fourier transform of `m` as kernel.
* `MeasureTheory.Lp.fourierMultiplierCLM_comp_indicatorCLM`,
  `MeasureTheory.Lp.indicatorCLM_comp_fourierMultiplierCLM_comp_indicatorCLM`: next to the
  indicator function of a set `I` of finite measure, `T_m` is the integral operator with the
  square-integrable kernel `(x, y) ↦ 𝓕⁻ m (x - y) * 1_I (y)`, and `1_J T_m 1_I` is the integral
  operator with kernel `(x, y) ↦ 1_{J × I} (x, y) * 𝓕⁻ m (x - y)`.
* `MeasureTheory.Lp.fourier_translateₗᵢ`, `MeasureTheory.Lp.fourier_modulateₗᵢ`,
  `MeasureTheory.Lp.fourier_dilateₗᵢ`: `𝓕 τ_a = e_{-a} 𝓕`, `𝓕 e_η = τ_η 𝓕` and
  `𝓕 δ_c = δ_{c⁻¹} 𝓕` on `L²(ℝ)`.
* Symmetries: `MeasureTheory.Lp.translateₗᵢ_comp_fourierMultiplierCLM` (`τ_a T_m = T_m τ_a`),
  `MeasureTheory.Lp.translateₗᵢ_symm_comp_mulCLM_comp_translateₗᵢ`
  (`τ_a⁻¹ M_g τ_a = M_{g (· + a)}`),
  `MeasureTheory.Lp.modulateₗᵢ_symm_comp_fourierMultiplierCLM_comp_modulateₗᵢ`
  (`e_η⁻¹ T_m e_η = T_{m (· + η)}`),
  `MeasureTheory.Lp.dilateₗᵢ_comp_fourierMultiplierCLM_comp_dilateₗᵢ_symm`
  (`δ_c T_m δ_c⁻¹ = T_{m (· / c)}`) and
  `MeasureTheory.Lp.dilateₗᵢ_symm_comp_fourierMultiplierCLM_comp_dilateₗᵢ`
  (`δ_c⁻¹ T_m δ_c = T_{m (c ·)}`), together with the corresponding statements for elements of
  `L²`.

## Implementation notes

* The operator `mulCLM g hg` is the continuous bilinear map `ContinuousLinearMap.holderL`
  for the multiplication `𝕜 × 𝕜 → 𝕜` and the Hölder triple `(∞, 2, 2)`, applied to the class of
  `g` in `L^∞`. The essential boundedness of `g` is an explicit hypothesis of `mulCLM`; by
  `MeasureTheory.Lp.mulCLM_congr_ae`, the operator does not depend on the proof.
* The Fourier multiplier `fourierMultiplierCLM m hm` is the image of `mulCLM m hm` under the
  isomorphism of star algebras `LinearIsometryEquiv.conjStarAlgEquiv` induced by the Fourier
  transform. Its algebraic properties are therefore inherited from those of the multiplication
  operators.
* The hypotheses `MemLp m ∞ volume` of the statements on Fourier multipliers mention the measure
  `volume` explicitly. With the default value of the measure, the elaboration of statements in
  which `mulCLM m hm` is applied to a Fourier transform fails.
* The kernel formula on `L¹ ∩ L²` follows from Fubini's theorem. For general `φ ∈ L²`, we
  approximate `φ` by Schwartz functions. By the Cauchy-Schwarz inequality, the convolution with
  `𝓕⁻ m ∈ L²` converges for every `x`, and a subsequence of the images under `T_m` converges
  almost everywhere. For symbols in `L² ∩ L^∞`, we approximate `m` by the truncations
  `1_{[-n,n]} m ∈ L¹ ∩ L^∞` in the same way.
* The identities for the Fourier transforms of translations, modulations and dilations are first
  proved for Schwartz functions, by computing Fourier integrals, and then extended to `L²` by
  density. The conjugation identities for Fourier multipliers follow from them and from the
  corresponding identities for multiplication operators.
* The translations and dilations are special cases of the weighted composition operators
  `MeasureTheory.Lp.smulCompₗᵢ`. For `r > 0`, the dilation `dilateₗᵢ r` is the dilation
  `MeasureTheory.Lp.dilation₁` (`MeasureTheory.Lp.dilateₗᵢ_eq_dilation₁`).
-/

@[expose] public section

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal ComplexConjugate InnerProductSpace InnerProduct Real Topology SchwartzMap

namespace MeasureTheory

/-! ### The inverse Fourier transform on `L¹ ∩ L²` -/

section InverseFourier

open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For a function `f` in `L¹ ∩ L²`, the inverse `L²` Fourier transform of `f` is almost
everywhere equal to the inverse Fourier integral `𝓕⁻ f`. -/
theorem MemLp.coeFn_fourierInv_toLp {f : V → F} (hf : MemLp f 2) (hf' : Integrable f) :
    (𝓕⁻ (hf.toLp f) : Lp F 2 (volume : Measure V)) =ᵐ[volume] 𝓕⁻ f := by
  have hL : Continuous fun p : V × V ↦ (-innerₗ V) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    exact (continuous_inner (𝕜 := ℝ) (E := V)).neg
  have hcont : Continuous (𝓕⁻ f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hf'
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hcont.locallyIntegrable fun g hg hgc ↦ ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set u : 𝓢(V, ℂ) := hg₁.toSchwartzMap hg₂
  have hu' : ∀ x, u x = (g x : ℂ) := fun x ↦ rfl
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    simp [real_inner_comm]
  calc ∫ x, g x • (𝓕⁻ (hf.toLp f) : Lp F 2 (volume : Measure V)) x
      = ∫ x, u x • (𝓕⁻ (hf.toLp f) : Lp F 2 (volume : Measure V)) x := by
        simp [hu']
    _ = ∫ x, 𝓕⁻ u x • (hf.toLp f) x := by
        rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
          TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    _ = ∫ x, 𝓕⁻ u x • f x := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]
    _ = ∫ x, u x • 𝓕⁻ f x := by
        have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ V)
          (μ := volume) (ν := volume) Real.continuous_fourierChar hL u.integrable hf'
        rw [hflip] at h
        simp only [SchwartzMap.fourierInv_coe]
        exact h
    _ = ∫ x, g x • 𝓕⁻ f x := by
        simp [hu']

/-- The inverse Fourier integral of a function in `L¹ ∩ L²` is in `L²`. -/
theorem MemLp.memLp_fourierInv {f : V → F} (hf : MemLp f 2) (hf' : Integrable f) :
    MemLp (𝓕⁻ f) 2 volume :=
  (memLp_congr_ae (hf.coeFn_fourierInv_toLp hf')).1 (Lp.memLp _)

end InverseFourier

/-- A function in `L¹ ∩ L^∞` is in `L²`. -/
private theorem memLp_two_of_memLp_top_of_integrable {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f ∞ μ) (hf₁ : Integrable f μ) : MemLp f 2 μ := by
  set C := (eLpNorm f ∞ μ).toReal
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    exact (ENNReal.toReal_mono hf.eLpNorm_ne_top hx).trans_eq' (toReal_eNorm _).symm
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 ?_
  refine (hf₁.norm.const_mul C).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- If `m` is integrable and essentially bounded, then its inverse Fourier integral is in `L²`. -/
theorem MemLp.memLp_fourierInv_of_integrable {m : ℝ → ℂ} (hm : MemLp m ∞) (hm₁ : Integrable m) :
    MemLp (𝓕⁻ m) 2 :=
  (memLp_two_of_memLp_top_of_integrable hm hm₁).memLp_fourierInv hm₁

/-- Composition with the dilation `x ↦ c * x`, `c ≠ 0`, preserves `ℒp` on the real line. -/
theorem MemLp.comp_mul_left_of_ne_zero {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {g : ℝ → E} (hg : MemLp g p) {c : ℝ} (hc : c ≠ 0) : MemLp (fun x ↦ g (c * x)) p := by
  have h : MemLp g p ((volume : Measure ℝ).map (c * ·)) := by
    rw [Real.map_volume_mul_left hc]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (measurable_const_mul c).aemeasurable

/-- Composition with the dilation `x ↦ x / c`, `c ≠ 0`, preserves `ℒp` on the real line. -/
theorem MemLp.comp_div_of_ne_zero {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {g : ℝ → E} (hg : MemLp g p) {c : ℝ} (hc : c ≠ 0) : MemLp (fun x ↦ g (x / c)) p := by
  simpa only [div_eq_inv_mul] using hg.comp_mul_left_of_ne_zero (inv_ne_zero hc)

end MeasureTheory

namespace MeasureTheory.Lp

/-! ### Multiplication operators on `L²` -/

section Mul

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α} {g g₁ g₂ : α → 𝕜}

/-- Multiplication by an essentially bounded function `g`, as a continuous linear map on
`L²(μ)`. -/
noncomputable def mulCLM (g : α → 𝕜) (hg : MemLp g ∞ μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2 (hg.toLp g)

/-- The function `mulCLM g hg f` is almost everywhere equal to `x ↦ g x * f x`. -/
theorem coeFn_mulCLM (hg : MemLp g ∞ μ) (f : Lp 𝕜 2 μ) :
    mulCLM g hg f =ᵐ[μ] fun x ↦ g x * f x := by
  filter_upwards [(ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (r := 2) (hg.toLp g) f,
    hg.coeFn_toLp] with x h₁ h₂
  rw [mulCLM, ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
  rfl

/-- Multiplication by `g` of a function `f` which is given as an element of `L²`. -/
theorem mulCLM_toLp (hg : MemLp g ∞ μ) {f : α → 𝕜} (hf : MemLp f 2 μ) :
    mulCLM g hg (hf.toLp f) = (hg.mul (r := 2) hf).toLp (g * f) := by
  refine Lp.ext ((coeFn_mulCLM hg _).trans ?_)
  filter_upwards [hf.coeFn_toLp, (hg.mul (r := 2) hf).coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, Pi.mul_apply]

/-- The operator `mulCLM g hg` only depends on `g` up to a null set. -/
theorem mulCLM_congr_ae (hg₁ : MemLp g₁ ∞ μ) (hg₂ : MemLp g₂ ∞ μ) (h : g₁ =ᵐ[μ] g₂) :
    mulCLM g₁ hg₁ = mulCLM g₂ hg₂ := by
  rw [mulCLM, mulCLM, MemLp.toLp_congr hg₁ hg₂ h]

/-- Multiplication by `g` changes the `L²` norm at most by the factor `‖g‖_∞`. -/
theorem norm_mulCLM_apply_le (hg : MemLp g ∞ μ) (f : Lp 𝕜 2 μ) :
    ‖mulCLM g hg f‖ ≤ (eLpNorm g ∞ μ).toReal * ‖f‖ := by
  calc ‖mulCLM g hg f‖
    _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖hg.toLp g‖ * ‖f‖ :=
      (ContinuousLinearMap.mul 𝕜 𝕜).norm_holder_apply_apply_le (hg.toLp g) f
    _ ≤ 1 * ‖hg.toLp g‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
    _ = (eLpNorm g ∞ μ).toReal * ‖f‖ := by
      rw [one_mul, Lp.norm_toLp]

/-- The operator norm of `mulCLM g hg` is at most the `L^∞` norm of `g`. -/
theorem norm_mulCLM_le (hg : MemLp g ∞ μ) : ‖mulCLM g hg‖ ≤ (eLpNorm g ∞ μ).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (norm_mulCLM_apply_le hg)

/-- If `‖g x‖ ≤ C` for almost every `x`, then the operator norm of `mulCLM g hg` is at most
`C`. -/
theorem norm_mulCLM_le_of_ae_bound (hg : MemLp g ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) : ‖mulCLM g hg‖ ≤ C := by
  refine (norm_mulCLM_le hg).trans (ENNReal.toReal_le_of_le_ofReal hC ?_)
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound h

/-! #### Algebraic properties -/

/-- Multiplication by the zero function is the zero operator. -/
@[simp]
theorem mulCLM_zero : mulCLM (0 : α → 𝕜) (MemLp.zero : MemLp (0 : α → 𝕜) ∞ μ) = 0 := by
  rw [mulCLM, MemLp.toLp_zero, map_zero]

/-- The multiplication operator depends additively on the multiplier. -/
theorem mulCLM_add (hg₁ : MemLp g₁ ∞ μ) (hg₂ : MemLp g₂ ∞ μ) :
    mulCLM (g₁ + g₂) (hg₁.add hg₂) = mulCLM g₁ hg₁ + mulCLM g₂ hg₂ := by
  rw [mulCLM, mulCLM, mulCLM, MemLp.toLp_add, map_add]

/-- The multiplication operator is homogeneous in the multiplier. -/
theorem mulCLM_smul (c : 𝕜) (hg : MemLp g ∞ μ) :
    mulCLM (c • g) (hg.const_smul c) = c • mulCLM g hg := by
  rw [mulCLM, mulCLM, MemLp.toLp_const_smul, map_smul]

/-- Multiplication by `-g` is the negative of the multiplication by `g`. -/
theorem mulCLM_neg (hg : MemLp g ∞ μ) : mulCLM (-g) hg.neg = -mulCLM g hg := by
  rw [mulCLM, mulCLM, MemLp.toLp_neg, map_neg]

/-- The multiplication operator by `g₁ - g₂` is the difference of the multiplication
operators. -/
theorem mulCLM_sub (hg₁ : MemLp g₁ ∞ μ) (hg₂ : MemLp g₂ ∞ μ) :
    mulCLM (g₁ - g₂) (hg₁.sub hg₂) = mulCLM g₁ hg₁ - mulCLM g₂ hg₂ := by
  rw [mulCLM, mulCLM, mulCLM, MemLp.toLp_sub, map_sub]

/-- The composition of the multiplication operators by `g₁` and `g₂` is the multiplication
operator by `g₁ * g₂`. -/
theorem mulCLM_comp_mulCLM (hg₁ : MemLp g₁ ∞ μ) (hg₂ : MemLp g₂ ∞ μ) :
    mulCLM g₁ hg₁ ∘L mulCLM g₂ hg₂ = mulCLM (g₁ * g₂) (hg₁.mul hg₂) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCLM hg₁ (mulCLM g₂ hg₂ f), coeFn_mulCLM hg₂ f,
    coeFn_mulCLM (hg₁.mul hg₂) f] with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, Pi.mul_apply, mul_assoc]

/-- In the ring of continuous linear maps, the multiplication operator by `g₁ * g₂` is the
product of the multiplication operators. -/
theorem mulCLM_mul (hg₁ : MemLp g₁ ∞ μ) (hg₂ : MemLp g₂ ∞ μ) :
    mulCLM (g₁ * g₂) (hg₁.mul hg₂) = mulCLM g₁ hg₁ * mulCLM g₂ hg₂ :=
  (mulCLM_comp_mulCLM hg₁ hg₂).symm

/-- Multiplication operators commute. -/
theorem commute_mulCLM (hg₁ : MemLp g₁ ∞ μ) (hg₂ : MemLp g₂ ∞ μ) :
    Commute (mulCLM g₁ hg₁) (mulCLM g₂ hg₂) := by
  rw [Commute, SemiconjBy, ← mulCLM_mul, ← mulCLM_mul]
  exact mulCLM_congr_ae _ _ (.of_forall fun x ↦ mul_comm (g₁ x) (g₂ x))

/-- Multiplication by the constant function `c` is `c` times the identity. -/
theorem mulCLM_const (c : 𝕜) :
    mulCLM (fun _ ↦ c) (memLp_top_const c : MemLp (fun _ ↦ c) ∞ μ) = c • 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCLM (memLp_top_const c : MemLp (fun _ ↦ c) ∞ μ) f,
    Lp.coeFn_smul c f] with x h₁ h₂
  rw [h₁, _root_.smul_apply, one_apply_eq_self, h₂, Pi.smul_apply, smul_eq_mul]

/-- Multiplication by the constant function `1` is the identity. -/
@[simp]
theorem mulCLM_one :
    mulCLM (1 : α → 𝕜) (memLp_top_const 1 : MemLp (fun _ ↦ (1 : 𝕜)) ∞ μ) = 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCLM (g := 1) (memLp_top_const 1 : MemLp (fun _ ↦ (1 : 𝕜)) ∞ μ) f]
    with x hx
  rw [hx, Pi.one_apply, one_mul, one_apply_eq_self]

/-- Multiplication by the indicator function of a measurable set `s` is the operator
`Lp.indicatorCLM 𝕜 2 μ hs`. -/
theorem mulCLM_indicator {s : Set α} (hs : MeasurableSet s) :
    mulCLM (s.indicator 1) ((memLp_top_const (1 : 𝕜)).indicator hs.nullMeasurableSet) =
      indicatorCLM 𝕜 2 μ hs := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCLM (g := s.indicator 1)
      ((memLp_top_const (1 : 𝕜)).indicator hs.nullMeasurableSet) f,
    coeFn_indicatorCLM 𝕜 hs f] with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx : x ∈ s <;> simp [hx]

/-! #### Adjoints -/

/-- The adjoint of the multiplication operator by `g` is the multiplication operator by the
complex conjugate of `g`. -/
theorem adjoint_mulCLM (hg : MemLp g ∞ μ) :
    (mulCLM g hg)† = mulCLM (fun x ↦ conj (g x)) hg.star := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f₁ f₂
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCLM (g := fun x ↦ conj (g x)) hg.star f₁, coeFn_mulCLM hg f₂]
    with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, RCLike.inner_apply, map_mul, RCLike.conj_conj]
  ring

/-- The star of the multiplication operator by `g` is the multiplication operator by the complex
conjugate of `g`. -/
theorem star_mulCLM (hg : MemLp g ∞ μ) :
    star (mulCLM g hg) = mulCLM (fun x ↦ conj (g x)) hg.star :=
  adjoint_mulCLM hg

/-- Multiplication by an almost everywhere real-valued function is self-adjoint. -/
theorem isSelfAdjoint_mulCLM (hg : MemLp g ∞ μ) (h : ∀ᵐ x ∂μ, conj (g x) = g x) :
    IsSelfAdjoint (mulCLM g hg) :=
  (star_mulCLM hg).trans (mulCLM_congr_ae _ _ h)

/-- Multiplication by a real-valued function is self-adjoint. -/
theorem isSelfAdjoint_mulCLM_ofReal {r : α → ℝ} (hr : MemLp r ∞ μ) :
    IsSelfAdjoint (mulCLM (fun x ↦ (r x : 𝕜)) hr.ofReal) :=
  isSelfAdjoint_mulCLM _ (.of_forall fun _ ↦ RCLike.conj_ofReal _)

/-- Multiplication by an almost everywhere nonnegative real function is a positive operator. -/
theorem isPositive_mulCLM_ofReal {r : α → ℝ} (hr : MemLp r ∞ μ) (h : ∀ᵐ x ∂μ, 0 ≤ r x) :
    (mulCLM (fun x ↦ (r x : 𝕜)) hr.ofReal).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.2 ⟨isSelfAdjoint_mulCLM_ofReal hr, fun f ↦ ?_⟩
  have h₁ : ⟪mulCLM (fun x ↦ (r x : 𝕜)) hr.ofReal f, f⟫_𝕜 =
      ((∫ x, r x * ‖f x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [L2.inner_def, ← integral_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulCLM (g := fun x ↦ (r x : 𝕜)) hr.ofReal f] with x hx
    rw [hx, RCLike.inner_apply, map_mul, RCLike.conj_ofReal, RCLike.ofReal_mul,
      RCLike.ofReal_pow, ← RCLike.mul_conj]
    ring
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, h₁, RCLike.ofReal_re]
  exact integral_nonneg_of_ae (h.mono fun x hx ↦ mul_nonneg hx (sq_nonneg _))

/-! #### Multiplication by functions of modulus one -/

private theorem conj_mul_self_ae_eq_one (h : ∀ᵐ x ∂μ, ‖g x‖ = 1) :
    (fun x ↦ conj (g x)) * g =ᵐ[μ] 1 := by
  filter_upwards [h] with x hx
  rw [Pi.mul_apply, RCLike.conj_mul, hx, Pi.one_apply]
  simp

private theorem mul_conj_self_ae_eq_one (h : ∀ᵐ x ∂μ, ‖g x‖ = 1) :
    g * (fun x ↦ conj (g x)) =ᵐ[μ] 1 := by
  filter_upwards [h] with x hx
  rw [Pi.mul_apply, RCLike.mul_conj, hx, Pi.one_apply]
  simp

/-- Multiplication by a function `g` with `‖g x‖ = 1` for almost every `x`, as a linear isometric
equivalence of `L²(μ)`. Its inverse is the multiplication by the complex conjugate of `g`. -/
noncomputable def mulₗᵢ (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, ‖g x‖ = 1) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toLinearMap :=
    (mulCLM g (memLp_top_of_bound hg 1 (h.mono fun _ hx ↦ hx.le)) : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ)
  invFun := mulCLM (fun x ↦ conj (g x)) (memLp_top_of_bound hg 1 (h.mono fun _ hx ↦ hx.le)).star
  left_inv f := by
    change mulCLM _ _ (mulCLM g _ f) = f
    rw [← ContinuousLinearMap.comp_apply, mulCLM_comp_mulCLM,
      mulCLM_congr_ae _ (memLp_top_const 1) (conj_mul_self_ae_eq_one h), mulCLM_one,
      one_apply_eq_self]
  right_inv f := by
    change mulCLM g _ (mulCLM _ _ f) = f
    rw [← ContinuousLinearMap.comp_apply, mulCLM_comp_mulCLM,
      mulCLM_congr_ae _ (memLp_top_const 1) (mul_conj_self_ae_eq_one h), mulCLM_one,
      one_apply_eq_self]
  norm_map' f := by
    have hae : ∀ᵐ x ∂μ, ‖(mulCLM g (memLp_top_of_bound hg 1 (h.mono fun _ hx ↦ hx.le)) f) x‖ =
        ‖f x‖ := by
      filter_upwards [coeFn_mulCLM (memLp_top_of_bound hg 1 (h.mono fun _ hx ↦ hx.le)) f, h]
        with x h₁ h₂
      rw [h₁, norm_mul, h₂, one_mul]
    change ‖mulCLM g _ f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae]

/-- The operator `mulₗᵢ g hg h` is the multiplication operator by `g`. -/
theorem mulₗᵢ_apply (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, ‖g x‖ = 1)
    (hg' : MemLp g ∞ μ) (f : Lp 𝕜 2 μ) : mulₗᵢ g hg h f = mulCLM g hg' f :=
  rfl

/-- The inverse of `mulₗᵢ g hg h` is the multiplication operator by the complex conjugate of
`g`. -/
theorem mulₗᵢ_symm_apply (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, ‖g x‖ = 1)
    (hg' : MemLp (fun x ↦ conj (g x)) ∞ μ) (f : Lp 𝕜 2 μ) :
    (mulₗᵢ g hg h).symm f = mulCLM (fun x ↦ conj (g x)) hg' f :=
  rfl

/-- The function `mulₗᵢ g hg h f` is almost everywhere equal to `x ↦ g x * f x`. -/
theorem coeFn_mulₗᵢ (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, ‖g x‖ = 1)
    (f : Lp 𝕜 2 μ) : mulₗᵢ g hg h f =ᵐ[μ] fun x ↦ g x * f x :=
  coeFn_mulCLM _ f

/-- The function `(mulₗᵢ g hg h).symm f` is almost everywhere equal to
`x ↦ conj (g x) * f x`. -/
theorem coeFn_mulₗᵢ_symm (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, ‖g x‖ = 1)
    (f : Lp 𝕜 2 μ) : (mulₗᵢ g hg h).symm f =ᵐ[μ] fun x ↦ conj (g x) * f x :=
  coeFn_mulCLM (g := fun x ↦ conj (g x)) _ f

end Mul

/-! ### Fourier multipliers on `L²(ℝ)` -/

section FourierMultiplier

variable {m m₁ m₂ : ℝ → ℂ}

/-- The Fourier multiplier with the essentially bounded symbol `m`: the operator `𝓕⁻ M_m 𝓕` on
`L²(ℝ)`, where `M_m` is the multiplication by `m` and `𝓕` is the unitary Fourier transform on
`L²(ℝ)`. The Fourier transform is normalized by `𝓕 f ξ = ∫ x, exp (-2πi x ξ) f x`. -/
noncomputable def fourierMultiplierCLM (m : ℝ → ℂ) (hm : MemLp m ∞) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((fourierTransformₗᵢ ℝ ℂ).symm :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
    mulCLM m hm ∘L
    (fourierTransformₗᵢ ℝ ℂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

/-- The Fourier multiplier with symbol `m` applied to `f` is `𝓕⁻ (m * 𝓕 f)`. -/
theorem fourierMultiplierCLM_apply (hm : MemLp m ∞ volume) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierMultiplierCLM m hm f = 𝓕⁻ (mulCLM m hm (𝓕 f)) :=
  rfl

/-- The Fourier transform of `fourierMultiplierCLM m hm f` is `m` times the Fourier transform of
`f`. -/
theorem fourier_fourierMultiplierCLM (hm : MemLp m ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (fourierMultiplierCLM m hm f) = mulCLM m hm (𝓕 f) :=
  fourier_fourierInv_eq _

/-- The Fourier transform of `fourierMultiplierCLM m hm f` is almost everywhere equal to
`ξ ↦ m ξ * 𝓕 f ξ`. -/
theorem coeFn_fourier_fourierMultiplierCLM (hm : MemLp m ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (fourierMultiplierCLM m hm f) =ᵐ[volume] fun ξ ↦ m ξ * 𝓕 f ξ := by
  rw [fourier_fourierMultiplierCLM]
  exact coeFn_mulCLM hm _

/-- The Fourier multiplier with symbol `m` is the image of the multiplication operator by `m`
under the conjugation with the Fourier transform. -/
theorem fourierMultiplierCLM_eq_conjStarAlgEquiv (hm : MemLp m ∞ volume) :
    fourierMultiplierCLM m hm = (fourierTransformₗᵢ ℝ ℂ).symm.conjStarAlgEquiv (mulCLM m hm) :=
  rfl

/-- The operator `fourierMultiplierCLM m hm` only depends on `m` up to a null set. -/
theorem fourierMultiplierCLM_congr_ae (hm₁ : MemLp m₁ ∞ volume) (hm₂ : MemLp m₂ ∞ volume)
    (h : m₁ =ᵐ[volume] m₂) : fourierMultiplierCLM m₁ hm₁ = fourierMultiplierCLM m₂ hm₂ := by
  rw [fourierMultiplierCLM, fourierMultiplierCLM, mulCLM_congr_ae hm₁ hm₂ h]

/-- The Fourier multiplier with symbol `0` is the zero operator. -/
@[simp]
theorem fourierMultiplierCLM_zero :
    fourierMultiplierCLM (0 : ℝ → ℂ) (MemLp.zero : MemLp (0 : ℝ → ℂ) ∞ volume) = 0 := by
  rw [fourierMultiplierCLM_eq_conjStarAlgEquiv, mulCLM_zero, map_zero]

/-- The Fourier multiplier depends additively on the symbol. -/
theorem fourierMultiplierCLM_add (hm₁ : MemLp m₁ ∞ volume) (hm₂ : MemLp m₂ ∞ volume) :
    fourierMultiplierCLM (m₁ + m₂) (hm₁.add hm₂) =
      fourierMultiplierCLM m₁ hm₁ + fourierMultiplierCLM m₂ hm₂ := by
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  rw [mulCLM_add hm₁ hm₂, map_add]

/-- The Fourier multiplier is homogeneous in the symbol. -/
theorem fourierMultiplierCLM_smul (c : ℂ) (hm : MemLp m ∞ volume) :
    fourierMultiplierCLM (c • m) (hm.const_smul c) = c • fourierMultiplierCLM m hm := by
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  rw [mulCLM_smul c hm, map_smul]

/-- The Fourier multiplier with symbol `-m` is the negative of the Fourier multiplier with symbol
`m`. -/
theorem fourierMultiplierCLM_neg (hm : MemLp m ∞ volume) :
    fourierMultiplierCLM (-m) hm.neg = -fourierMultiplierCLM m hm := by
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  rw [mulCLM_neg hm, map_neg]

/-- The Fourier multiplier with symbol `m₁ - m₂` is the difference of the Fourier
multipliers. -/
theorem fourierMultiplierCLM_sub (hm₁ : MemLp m₁ ∞ volume) (hm₂ : MemLp m₂ ∞ volume) :
    fourierMultiplierCLM (m₁ - m₂) (hm₁.sub hm₂) =
      fourierMultiplierCLM m₁ hm₁ - fourierMultiplierCLM m₂ hm₂ := by
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  rw [mulCLM_sub hm₁ hm₂, map_sub]

/-- The composition of the Fourier multipliers with symbols `m₁` and `m₂` is the Fourier
multiplier with symbol `m₁ * m₂`. -/
theorem fourierMultiplierCLM_comp_fourierMultiplierCLM (hm₁ : MemLp m₁ ∞ volume)
    (hm₂ : MemLp m₂ ∞ volume) :
    fourierMultiplierCLM m₁ hm₁ ∘L fourierMultiplierCLM m₂ hm₂ =
      fourierMultiplierCLM (m₁ * m₂) (hm₁.mul hm₂) := by
  rw [← ContinuousLinearMap.mul_def]
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  rw [mulCLM_mul hm₁ hm₂, map_mul]

/-- In the ring of continuous linear maps, the Fourier multiplier with symbol `m₁ * m₂` is the
product of the Fourier multipliers. -/
theorem fourierMultiplierCLM_mul (hm₁ : MemLp m₁ ∞ volume) (hm₂ : MemLp m₂ ∞ volume) :
    fourierMultiplierCLM (m₁ * m₂) (hm₁.mul hm₂) =
      fourierMultiplierCLM m₁ hm₁ * fourierMultiplierCLM m₂ hm₂ :=
  (fourierMultiplierCLM_comp_fourierMultiplierCLM hm₁ hm₂).symm

/-- Fourier multipliers commute. -/
theorem commute_fourierMultiplierCLM (hm₁ : MemLp m₁ ∞ volume) (hm₂ : MemLp m₂ ∞ volume) :
    Commute (fourierMultiplierCLM m₁ hm₁) (fourierMultiplierCLM m₂ hm₂) := by
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  exact (commute_mulCLM hm₁ hm₂).map _

/-- The Fourier multiplier with symbol `1` is the identity. -/
@[simp]
theorem fourierMultiplierCLM_one :
    fourierMultiplierCLM (1 : ℝ → ℂ)
      (memLp_top_const 1 : MemLp (fun _ : ℝ ↦ (1 : ℂ)) ∞ volume) = 1 := by
  rw [fourierMultiplierCLM_eq_conjStarAlgEquiv, mulCLM_one, map_one]

/-- The Fourier multiplier with the constant symbol `c` is `c` times the identity. -/
theorem fourierMultiplierCLM_const (c : ℂ) :
    fourierMultiplierCLM (fun _ ↦ c) (memLp_top_const c : MemLp (fun _ : ℝ ↦ c) ∞ volume) =
      c • 1 := by
  rw [fourierMultiplierCLM_eq_conjStarAlgEquiv, mulCLM_const, map_smul, map_one]

/-- The adjoint of the Fourier multiplier with symbol `m` is the Fourier multiplier with the
complex conjugate symbol. -/
theorem adjoint_fourierMultiplierCLM (hm : MemLp m ∞ volume) :
    (fourierMultiplierCLM m hm)† = fourierMultiplierCLM (fun ξ ↦ conj (m ξ)) hm.star := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  simp only [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  rw [← map_star, star_mulCLM hm]

/-- The star of the Fourier multiplier with symbol `m` is the Fourier multiplier with the complex
conjugate symbol. -/
theorem star_fourierMultiplierCLM (hm : MemLp m ∞ volume) :
    star (fourierMultiplierCLM m hm) = fourierMultiplierCLM (fun ξ ↦ conj (m ξ)) hm.star :=
  adjoint_fourierMultiplierCLM hm

/-- The Fourier multiplier with an almost everywhere real symbol is self-adjoint. -/
theorem isSelfAdjoint_fourierMultiplierCLM (hm : MemLp m ∞ volume)
    (h : ∀ᵐ ξ, conj (m ξ) = m ξ) :
    IsSelfAdjoint (fourierMultiplierCLM m hm) := by
  rw [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  exact (isSelfAdjoint_mulCLM hm h).map _

/-- The Fourier multiplier with a real symbol is self-adjoint. -/
theorem isSelfAdjoint_fourierMultiplierCLM_ofReal {r : ℝ → ℝ} (hr : MemLp r ∞ volume) :
    IsSelfAdjoint (fourierMultiplierCLM (fun ξ ↦ (r ξ : ℂ)) hr.ofReal) := by
  rw [fourierMultiplierCLM_eq_conjStarAlgEquiv]
  exact (isSelfAdjoint_mulCLM_ofReal hr).map _

/-- The Fourier multiplier with an almost everywhere nonnegative real symbol is a positive
operator. -/
theorem isPositive_fourierMultiplierCLM_ofReal {r : ℝ → ℝ} (hr : MemLp r ∞ volume)
    (h : ∀ᵐ ξ, 0 ≤ r ξ) : (fourierMultiplierCLM (fun ξ ↦ (r ξ : ℂ)) hr.ofReal).IsPositive := by
  have h₁ := (isPositive_mulCLM_ofReal (𝕜 := ℂ) hr h).conj_adjoint
    ((fourierTransformₗᵢ ℝ ℂ).symm :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
  rwa [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm] at h₁

/-- The Fourier multiplier with the indicator function of a measurable set as symbol is a star
projection, i.e. an orthogonal projection. -/
theorem isStarProjection_fourierMultiplierCLM_indicator {s : Set ℝ} (hs : MeasurableSet s) :
    IsStarProjection (fourierMultiplierCLM (s.indicator 1)
      ((memLp_top_const (1 : ℂ)).indicator hs.nullMeasurableSet)) := by
  rw [fourierMultiplierCLM_eq_conjStarAlgEquiv, mulCLM_indicator]
  exact (isStarProjection_indicatorCLM ℂ hs).map _

/-- The Fourier multiplier with symbol `m` changes the `L²` norm at most by the factor
`‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_apply_le (hm : MemLp m ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖fourierMultiplierCLM m hm f‖ ≤ (eLpNorm m ∞ volume).toReal * ‖f‖ := by
  change ‖(fourierTransformₗᵢ ℝ ℂ).symm (mulCLM m hm (fourierTransformₗᵢ ℝ ℂ f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_mulCLM_apply_le hm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- The operator norm of the Fourier multiplier with symbol `m` is at most `‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_le (hm : MemLp m ∞ volume) :
    ‖fourierMultiplierCLM m hm‖ ≤ (eLpNorm m ∞ volume).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
    (norm_fourierMultiplierCLM_apply_le hm)

/-- If `‖m ξ‖ ≤ C` for almost every `ξ`, then the operator norm of the Fourier multiplier with
symbol `m` is at most `C`. -/
theorem norm_fourierMultiplierCLM_le_of_ae_bound (hm : MemLp m ∞ volume) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ξ, ‖m ξ‖ ≤ C) : ‖fourierMultiplierCLM m hm‖ ≤ C := by
  refine (norm_fourierMultiplierCLM_le hm).trans (ENNReal.toReal_le_of_le_ofReal hC ?_)
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound h

end FourierMultiplier

/-! ### The convolution kernel of a Fourier multiplier -/

section Kernel

variable {m : ℝ → ℂ}

/-- The inverse Fourier integral on the real line, with the character written as a complex
number. -/
private theorem fourierInv_real_eq_integral_mul (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ ξ, (𝐞 (ξ * x) : ℂ) * f ξ := by
  rw [Real.fourierInv_eq]
  simp [Circle.smul_def, mul_comm x]

/-- The Fourier integral on the real line, with the character written as a complex number. -/
private theorem fourier_real_eq_integral_mul (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x, (𝐞 (-(x * ξ)) : ℂ) * f x := by
  rw [Real.fourier_real_eq]
  simp only [Circle.smul_def, smul_eq_mul]

private theorem continuous_coe_fourierChar_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ (𝐞 (f x) : ℂ) :=
  continuous_subtypeVal.comp (Real.continuous_fourierChar.comp hf)

/-- Fubini's theorem for the inverse Fourier integral of `m * 𝓕 φ`: it is the convolution of
`φ` with the inverse Fourier integral of `m`. -/
private theorem fourierInv_mul_fourier_eq_integral {φ : ℝ → ℂ} (hm : Integrable m)
    (hφ : Integrable φ) (x : ℝ) :
    𝓕⁻ (fun ξ ↦ m ξ * 𝓕 φ ξ) x = ∫ y, 𝓕⁻ m (x - y) * φ y := by
  set G : ℝ → ℝ → ℂ := fun ξ y ↦ (𝐞 (ξ * x) : ℂ) * m ξ * ((𝐞 (-(y * ξ)) : ℂ) * φ y)
  have hint : Integrable (Function.uncurry G) ((volume : Measure ℝ).prod volume) := by
    refine (hm.mul_prod hφ).mono ?_ (.of_forall fun p ↦ ?_)
    · have h₁ : Continuous fun p : ℝ × ℝ ↦ (𝐞 (p.1 * x) : ℂ) :=
        continuous_coe_fourierChar_comp (by fun_prop)
      have h₂ : Continuous fun p : ℝ × ℝ ↦ (𝐞 (-(p.2 * p.1)) : ℂ) :=
        continuous_coe_fourierChar_comp (by fun_prop)
      exact (h₁.aestronglyMeasurable.mul hm.aestronglyMeasurable.comp_fst).mul
        (h₂.aestronglyMeasurable.mul hφ.aestronglyMeasurable.comp_snd)
    · simp [G, Function.uncurry]
  calc 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 φ ξ) x
    _ = ∫ ξ, ∫ y, G ξ y := by
      rw [fourierInv_real_eq_integral_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [G, fourier_real_eq_integral_mul, ← mul_assoc, ← integral_const_mul]
    _ = ∫ y, ∫ ξ, G ξ y := integral_integral_swap hint
    _ = ∫ y, 𝓕⁻ m (x - y) * φ y := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [fourierInv_real_eq_integral_mul, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      have h : (𝐞 (ξ * (x - y)) : ℂ) = 𝐞 (ξ * x) * 𝐞 (-(y * ξ)) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      simp only [G, h]
      ring

/-- **Kernel formula** on `L¹ ∩ L²`: if `m ∈ L¹ ∩ L^∞` and `φ ∈ L¹ ∩ L²`, then the Fourier
multiplier with symbol `m` maps `φ` to the convolution of `φ` with `𝓕⁻ m`. -/
theorem fourierMultiplierCLM_toLp_ae_eq (hm : MemLp m ∞ volume) (hm₁ : Integrable m)
    {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (hφ₁ : Integrable φ) :
    fourierMultiplierCLM m hm (hφ.toLp φ) =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ m (x - y) * φ y := by
  have hcont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hφ₁
  have hψ₂ : MemLp (fun ξ ↦ m ξ * 𝓕 φ ξ) 2 volume := hm.mul (r := 2) (hφ.memLp_fourier hφ₁)
  have hψ₁ : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) :=
    hm₁.mul_bdd hcont.aestronglyMeasurable
      (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm φ ξ)
  have h : mulCLM m hm (𝓕 (hφ.toLp φ)) = hψ₂.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_mulCLM hm (𝓕 (hφ.toLp φ)), hφ.coeFn_fourier_toLp hφ₁,
      hψ₂.coeFn_toLp] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [fourierMultiplierCLM_apply, h]
  filter_upwards [hψ₂.coeFn_fourierInv_toLp hψ₁] with x hx
  rw [hx, fourierInv_mul_fourier_eq_integral hm₁ hφ₁ x]

/-- If `m ∈ L¹ ∩ L^∞` and `φ ∈ L²`, then the integral `∫ y, 𝓕⁻ m (x - y) * φ y` converges
absolutely for every `x`, by the Cauchy-Schwarz inequality. -/
theorem integrable_fourierInv_sub_mul (hm : MemLp m ∞ volume) (hm₁ : Integrable m) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) (x : ℝ) : Integrable fun y ↦ 𝓕⁻ m (x - y) * φ y := by
  have h : MemLp (fun y ↦ 𝓕⁻ m (x - y)) 2 volume :=
    (hm.memLp_fourierInv_of_integrable hm₁).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact h.integrable_mul hφ

/-- The convolution with `𝓕⁻ m` is uniformly Lipschitz continuous on `L²`. -/
private theorem norm_integral_fourierInv_sub_mul_sub_le (hm : MemLp m ∞ volume)
    (hm₁ : Integrable m) (ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    ‖(∫ y, 𝓕⁻ m (x - y) * ψ₁ y) - ∫ y, 𝓕⁻ m (x - y) * ψ₂ y‖ ≤
      (eLpNorm (𝓕⁻ m) 2 volume).toReal * ‖ψ₁ - ψ₂‖ := by
  have hk := hm.memLp_fourierInv_of_integrable hm₁
  rw [← integral_sub (integrable_fourierInv_sub_mul hm hm₁ (Lp.memLp ψ₁) x)
    (integrable_fourierInv_sub_mul hm hm₁ (Lp.memLp ψ₂) x)]
  have h₁ : ∫ y, (𝓕⁻ m (x - y) * ψ₁ y - 𝓕⁻ m (x - y) * ψ₂ y) =
      ∫ y, 𝓕⁻ m (x - y) * (ψ₁ - ψ₂ : Lp ℂ 2 (volume : Measure ℝ)) y := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ψ₁ ψ₂] with y hy
    rw [hy, Pi.sub_apply, mul_sub]
  have h₂ : eLpNorm (fun y ↦ 𝓕⁻ m (x - y)) 2 volume = eLpNorm (𝓕⁻ m) 2 volume :=
    eLpNorm_comp_measurePreserving (f := fun y ↦ x - y) hk.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have h₃ := eNorm_integral_mul_le_eLpNorm_mul_eLpNorm (ν := volume) (fun y ↦ 𝓕⁻ m (x - y))
    ⇑(ψ₁ - ψ₂)
  rw [h₂, ← Lp.eNorm_def] at h₃
  rw [h₁, ← toReal_eNorm, Lp.norm_def, ← Lp.eNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top eNorm_ne_top) h₃

/-- **Kernel formula**: if `m ∈ L¹ ∩ L^∞`, then the Fourier multiplier with symbol `m` is the
convolution with the inverse Fourier integral `𝓕⁻ m` on all of `L²`. The integral converges
absolutely for every `x` by `MeasureTheory.Lp.integrable_fourierInv_sub_mul`. -/
theorem fourierMultiplierCLM_ae_eq (hm : MemLp m ∞ volume) (hm₁ : Integrable m)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierMultiplierCLM m hm φ =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ m (x - y) * φ y := by
  -- approximation of `φ` by Schwartz functions
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(ℝ, ℂ),
      Tendsto (fun n ↦ (u n).toLp 2 (volume : Measure ℝ)) atTop (𝓝 φ) := by
    have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      (μ := volume)
    obtain ⟨v, hv, hvφ⟩ := mem_closure_iff_seq_limit.1 (hd φ)
    choose u hu using hv
    refine ⟨u, ?_⟩
    convert hvφ using 1
    ext1 n
    exact hu n
  set T := fourierMultiplierCLM m hm
  have hT : ∀ n, T ((u n).toLp 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun x ↦ ∫ y, 𝓕⁻ m (x - y) * ((u n).toLp 2 (volume : Measure ℝ)) y := by
    intro n
    refine (fourierMultiplierCLM_toLp_ae_eq hm hm₁ ((u n).memLp 2 volume)
      (u n).integrable).trans (.of_forall fun x ↦ integral_congr_ae ?_)
    filter_upwards [(u n).coeFn_toLp 2 volume] with y hy
    rw [hy]
  have hTlim : Tendsto (fun n ↦ T ((u n).toLp 2 (volume : Measure ℝ))) atTop (𝓝 (T φ)) :=
    (T.continuous.tendsto φ).comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTlim).exists_seq_tendsto_ae
  have hconv : ∀ x, Tendsto (fun n ↦ ∫ y, 𝓕⁻ m (x - y) * ((u n).toLp 2 (volume : Measure ℝ)) y)
      atTop (𝓝 (∫ y, 𝓕⁻ m (x - y) * φ y)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ norm_integral_fourierInv_sub_mul_sub_le hm hm₁ _ _ x) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul
      (eLpNorm (𝓕⁻ m) 2 volume).toReal
  filter_upwards [hae, ae_all_iff.2 hT] with x hx₁ hx₂
  refine tendsto_nhds_unique hx₁ ?_
  simp only [hx₂]
  exact (hconv x).comp hns.tendsto_atTop

/-- If `m ∈ L¹ ∩ L^∞` and `I` is a measurable set of finite measure, then the function
`(x, y) ↦ 𝓕⁻ m (x - y) * 1_I (y)` is square integrable on `ℝ × ℝ`. -/
theorem memLp_fourierInv_sub_mul_indicator (hm : MemLp m ∞ volume) (hm₁ : Integrable m)
    {I : Set ℝ} (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
    MemLp (fun p : ℝ × ℝ ↦ 𝓕⁻ m (p.1 - p.2) * I.indicator 1 p.2) 2
      ((volume : Measure ℝ).prod volume) := by
  have h₁ := hm.memLp_fourierInv_of_integrable hm₁
  have h₂ : MemLp (I.indicator (1 : ℝ → ℂ)) 2 volume :=
    memLp_indicator_const 2 hI.nullMeasurableSet (1 : ℂ) (.inr hI')
  have h := (h₁.mul_prod h₂).comp_measurePreserving (measurePreserving_sub_prod volume volume)
  exact h

/-- If `m ∈ L¹ ∩ L^∞` and `I` is a measurable set of finite measure, then the Fourier
multiplier with symbol `m`, after the multiplication by `1_I`, is the integral operator with the
square-integrable kernel `(x, y) ↦ 𝓕⁻ m (x - y) * 1_I (y)`. -/
theorem fourierMultiplierCLM_comp_indicatorCLM (hm : MemLp m ∞ volume) (hm₁ : Integrable m)
    {I : Set ℝ} (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
    fourierMultiplierCLM m hm ∘L indicatorCLM ℂ 2 volume hI =
      integralOperator ((memLp_fourierInv_sub_mul_indicator hm hm₁ hI hI').toLp _) := by
  ext1 φ
  refine Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [fourierMultiplierCLM_ae_eq hm hm₁ (indicatorCLM ℂ 2 volume hI φ),
    integralOperator_toLp_ae_eq (memLp_fourierInv_sub_mul_indicator hm hm₁ hI hI') φ]
    with x h₁ h₂
  rw [h₁, h₂]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorCLM ℂ hI φ] with y hy
  rw [hy]
  by_cases hyI : y ∈ I <;> simp [hyI]

/-- If `m ∈ L¹ ∩ L^∞`, `J` is measurable and `I` is a measurable set of finite measure, then the
function `(x, y) ↦ 1_{J × I} (x, y) * 𝓕⁻ m (x - y)` is square integrable on `ℝ × ℝ`. -/
theorem memLp_indicator_prod_fourierInv_sub (hm : MemLp m ∞ volume) (hm₁ : Integrable m)
    {J I : Set ℝ} (hJ : MeasurableSet J) (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
    MemLp ((J ×ˢ I).indicator fun p : ℝ × ℝ ↦ 𝓕⁻ m (p.1 - p.2)) 2
      ((volume : Measure ℝ).prod volume) := by
  convert (memLp_fourierInv_sub_mul_indicator hm hm₁ hI hI').indicator
    (hJ.prod MeasurableSet.univ).nullMeasurableSet using 1
  ext p
  by_cases h₁ : p.1 ∈ J <;> by_cases h₂ : p.2 ∈ I <;> simp [Set.indicator, h₁, h₂]

/-- If `m ∈ L¹ ∩ L^∞`, `J` is measurable and `I` is a measurable set of finite measure, then the
operator `1_J T_m 1_I`, where `T_m` is the Fourier multiplier with symbol `m`, is the integral
operator with the square-integrable kernel `(x, y) ↦ 1_{J × I} (x, y) * 𝓕⁻ m (x - y)`. -/
theorem indicatorCLM_comp_fourierMultiplierCLM_comp_indicatorCLM (hm : MemLp m ∞ volume)
    (hm₁ : Integrable m) {J I : Set ℝ} (hJ : MeasurableSet J) (hI : MeasurableSet I)
    (hI' : volume I ≠ ∞) :
    indicatorCLM ℂ 2 volume hJ ∘L fourierMultiplierCLM m hm ∘L indicatorCLM ℂ 2 volume hI =
      integralOperator ((memLp_indicator_prod_fourierInv_sub hm hm₁ hJ hI hI').toLp _) := by
  rw [fourierMultiplierCLM_comp_indicatorCLM hm hm₁ hI hI', indicatorCLM_comp_integralOperator,
    Lp.indicatorCLM_toLp]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  by_cases h₁ : p.1 ∈ J <;> by_cases h₂ : p.2 ∈ I <;> simp [Set.indicator, h₁, h₂]

/-! #### Symbols in `L² ∩ L^∞` -/

/-- If `k` and `φ` are in `L²(ℝ)`, then `y ↦ k (x - y) * φ y` is integrable for every `x`. -/
theorem integrable_comp_sub_mul (k φ : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    Integrable fun y ↦ k (x - y) * φ y := by
  have h : MemLp (fun y ↦ k (x - y)) 2 volume :=
    (Lp.memLp k).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact h.integrable_mul (Lp.memLp φ)

/-- The difference of the convolution integrals of `φ` with `k₁` and with `k₂` is bounded by
`‖k₁ - k₂‖ * ‖φ‖`, uniformly in `x`. -/
private theorem norm_integral_comp_sub_mul_sub_le (k₁ k₂ φ : Lp ℂ 2 (volume : Measure ℝ))
    (x : ℝ) :
    ‖(∫ y, k₁ (x - y) * φ y) - ∫ y, k₂ (x - y) * φ y‖ ≤ ‖k₁ - k₂‖ * ‖φ‖ := by
  have hq := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
  rw [← integral_sub (integrable_comp_sub_mul k₁ φ x) (integrable_comp_sub_mul k₂ φ x)]
  have h₁ : ∫ y, (k₁ (x - y) * φ y - k₂ (x - y) * φ y) =
      ∫ y, (k₁ - k₂ : Lp ℂ 2 (volume : Measure ℝ)) (x - y) * φ y := by
    refine integral_congr_ae ?_
    filter_upwards [hq.ae_eq_comp (Lp.coeFn_sub k₁ k₂)] with y hy
    simp only [Function.comp_apply, Pi.sub_apply] at hy
    rw [hy, sub_mul]
  have h₂ : eLpNorm (fun y ↦ (k₁ - k₂ : Lp ℂ 2 (volume : Measure ℝ)) (x - y)) 2 volume =
      ‖k₁ - k₂‖ₑ :=
    (eLpNorm_comp_measurePreserving (f := fun y ↦ x - y) (Lp.aestronglyMeasurable _)
      (Measure.measurePreserving_sub_left volume x)).trans (Lp.eNorm_def _).symm
  have h₃ := eNorm_integral_mul_le_eLpNorm_mul_eLpNorm (ν := volume)
    (fun y ↦ (k₁ - k₂ : Lp ℂ 2 (volume : Measure ℝ)) (x - y)) ⇑φ
  rw [h₂, ← Lp.eNorm_def] at h₃
  rw [h₁, ← toReal_eNorm, ← toReal_eNorm (k₁ - k₂), ← toReal_eNorm φ, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) h₃

private theorem iUnion_Icc_neg_natCast : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨⌈|x|⌉₊, abs_le.1 (Nat.le_ceil |x|)⟩

/-- For `F ∈ L²(ℝ)`, the truncations `1_{[-n, n]} F` converge to `F` in `L²`. -/
private theorem tendsto_indicatorCLM_Icc (F : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦ indicatorCLM ℂ 2 volume
      (measurableSet_Icc : MeasurableSet (Icc (-(n : ℝ)) n)) F) atTop (𝓝 F) := by
  have hint : Integrable fun x ↦ ‖F x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  have hmono : Monotone fun n : ℕ ↦ Icc (-(n : ℝ)) n := fun a b hab ↦
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hab)) (Nat.cast_le.2 hab)
  have h₁ := tendsto_setIntegral_of_monotone (fun n : ℕ ↦ measurableSet_Icc) hmono
    hint.integrableOn
  rw [iUnion_Icc_neg_natCast, setIntegral_univ] at h₁
  have h₂ : ∀ n : ℕ, ‖indicatorCLM ℂ 2 volume
      (measurableSet_Icc : MeasurableSet (Icc (-(n : ℝ)) n)) F - F‖ ^ 2 =
      (∫ x, ‖F x‖ ^ 2) - ∫ x in Icc (-(n : ℝ)) n, ‖F x‖ ^ 2 := by
    intro n
    have hs : MeasurableSet (Icc (-(n : ℝ)) n) := measurableSet_Icc
    have h : F - indicatorCLM ℂ 2 volume hs F = indicatorCLM ℂ 2 volume hs.compl F := by
      rw [indicatorCLM_compl]
      rfl
    rw [norm_sub_rev, h, norm_sq_indicatorCLM_apply, ← integral_add_compl hs hint]
    ring
  have h₃ : Tendsto (fun n : ℕ ↦ ‖indicatorCLM ℂ 2 volume
      (measurableSet_Icc : MeasurableSet (Icc (-(n : ℝ)) n)) F - F‖ ^ 2) atTop (𝓝 0) := by
    simp only [h₂]
    have h := h₁.const_sub (∫ x, ‖F x‖ ^ 2)
    rwa [sub_self] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using h₃.sqrt

/-- **Kernel formula** for symbols in `L² ∩ L^∞`: if `m ∈ L² ∩ L^∞`, then the Fourier multiplier
with symbol `m` is the convolution with the inverse `L²` Fourier transform `𝓕⁻ m` of `m` on all of
`L²`. The integral converges absolutely for every `x` by
`MeasureTheory.Lp.integrable_comp_sub_mul`. -/
theorem fourierMultiplierCLM_ae_eq_of_memLp_two (hm : MemLp m ∞ volume) (hm₂ : MemLp m 2 volume)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierMultiplierCLM m hm φ =ᵐ[volume]
      fun x ↦ ∫ y, (𝓕⁻ (hm₂.toLp m) : Lp ℂ 2 (volume : Measure ℝ)) (x - y) * φ y := by
  set k : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hm₂.toLp m)
  -- the truncated symbols `m_n = 1_{[-n, n]} m`
  set I : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) n
  have hI : ∀ n, MeasurableSet (I n) := fun n ↦ measurableSet_Icc
  have hmn : ∀ n, MemLp ((I n).indicator m) ∞ volume := fun n ↦
    hm.indicator (hI n).nullMeasurableSet
  have hmn₂ : ∀ n, MemLp ((I n).indicator m) 2 volume := fun n ↦
    hm₂.indicator (hI n).nullMeasurableSet
  have hmn₁ : ∀ n, Integrable ((I n).indicator m) := fun n ↦
    (integrable_indicator_iff (hI n)).2
      ((hm₂.restrict (I n)).integrable (by norm_num))
  -- the kernels converge in `L²`
  set k' : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    𝓕⁻ (indicatorCLM ℂ 2 volume (hI n) (hm₂.toLp m))
  have hk' : Tendsto k' atTop (𝓝 k) :=
    ((fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp
      (tendsto_indicatorCLM_Icc (hm₂.toLp m))
  have hkk' : ∀ n, 𝓕⁻ ((I n).indicator m) =ᵐ[volume] k' n := by
    intro n
    simp only [k', Lp.indicatorCLM_toLp]
    exact ((hmn₂ n).coeFn_fourierInv_toLp (hmn₁ n)).symm
  -- the Fourier multipliers converge in `L²`
  have hT : ∀ n, fourierMultiplierCLM ((I n).indicator m) (hmn n) φ =
      𝓕⁻ (indicatorCLM ℂ 2 volume (hI n) (mulCLM m hm (𝓕 φ))) := by
    intro n
    rw [fourierMultiplierCLM_apply]
    congr 1
    refine Lp.ext ?_
    filter_upwards [coeFn_mulCLM (hmn n) (𝓕 φ),
      coeFn_indicatorCLM ℂ (hI n) (mulCLM m hm (𝓕 φ)), coeFn_mulCLM hm (𝓕 φ)]
      with ξ h₁ h₂ h₃
    rw [h₁, h₂]
    by_cases hξ : ξ ∈ I n
    · rw [indicator_of_mem hξ, indicator_of_mem hξ, h₃]
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, zero_mul]
  have hTlim : Tendsto (fun n ↦ fourierMultiplierCLM ((I n).indicator m) (hmn n) φ) atTop
      (𝓝 (fourierMultiplierCLM m hm φ)) := by
    simp only [hT]
    exact ((fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp
      (tendsto_indicatorCLM_Icc (mulCLM m hm (𝓕 φ)))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTlim).exists_seq_tendsto_ae
  -- the kernel formula for the truncated symbols
  have hK : ∀ n, fourierMultiplierCLM ((I n).indicator m) (hmn n) φ =ᵐ[volume]
      fun x ↦ ∫ y, k' n (x - y) * φ y := by
    intro n
    filter_upwards [fourierMultiplierCLM_ae_eq (hmn n) (hmn₁ n) φ] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
      x).quasiMeasurePreserving.ae_eq_comp (hkk' n)] with y hy
    simp only [Function.comp_apply] at hy
    rw [hy]
  have hconv : ∀ x, Tendsto (fun n ↦ ∫ y, k' n (x - y) * φ y) atTop
      (𝓝 (∫ y, k (x - y) * φ y)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ norm_integral_comp_sub_mul_sub_le _ _ φ x) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hk').mul_const ‖φ‖
  filter_upwards [hae, ae_all_iff.2 hK] with x hx₁ hx₂
  refine tendsto_nhds_unique hx₁ ?_
  simp only [hx₂]
  exact (hconv x).comp hns.tendsto_atTop

end Kernel

/-! ### Translations, modulations and dilations -/

section Symmetries

variable {m g : ℝ → ℂ}

/-- The translation `(τ_a f) (x) = f (x - a)` on `L²(ℝ)`, as a linear isometric equivalence. -/
noncomputable def translateₗᵢ (a : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  smulCompₗᵢ (MeasurableEquiv.subRight a) (1 : ℂ) one_ne_zero (by
    rw [eNorm_one, one_pow, one_smul]
    exact map_sub_right_eq_self volume a)

/-- The function `translateₗᵢ a f` is almost everywhere equal to `x ↦ f (x - a)`. -/
theorem coeFn_translateₗᵢ (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateₗᵢ a f =ᵐ[volume] fun x ↦ f (x - a) := by
  refine (coeFn_smulCompₗᵢ (e := MeasurableEquiv.subRight a) (one_ne_zero : (1 : ℂ) ≠ 0) _
    f).trans (Eventually.of_forall fun x ↦ ?_)
  change (1 : ℂ) • f (x - a) = f (x - a)
  rw [one_smul]

/-- The translation by `a` of a function `f` which is given as an element of `L²`. -/
theorem translateₗᵢ_toLp (a : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    translateₗᵢ a (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_sub_right volume a)).toLp
        fun x ↦ f (x - a) := by
  refine Lp.ext ((coeFn_translateₗᵢ a _).trans ?_)
  filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
    hf.coeFn_toLp, MemLp.coeFn_toLp (f := fun x ↦ f (x - a))
      (hf.comp_measurePreserving (measurePreserving_sub_right volume a))] with x h₁ h₂
  rw [h₂]
  exact h₁

/-- The inverse of the translation by `a` is the translation by `-a`. -/
theorem translateₗᵢ_symm (a : ℝ) : (translateₗᵢ a).symm = translateₗᵢ (-a) := by
  ext1 f
  refine Lp.ext ((coeFn_smulCompₗᵢ_symm (e := MeasurableEquiv.subRight a)
    (one_ne_zero : (1 : ℂ) ≠ 0) _ f).trans ?_)
  filter_upwards [coeFn_translateₗᵢ (-a) f] with x hx
  rw [hx]
  change (1 : ℂ)⁻¹ • f (x + a) = f (x - -a)
  rw [inv_one, one_smul, sub_neg_eq_add]

/-- The modulation `(e_η f) (x) = 𝐞 (η * x) * f x = exp (2πi η x) f x` on `L²(ℝ)`, as a linear
isometric equivalence. -/
noncomputable def modulateₗᵢ (η : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  mulₗᵢ (fun x ↦ (𝐞 (η * x) : ℂ))
    (continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_const_mul η))).aestronglyMeasurable
    (.of_forall fun _ ↦ Circle.norm_coe _)

/-- The function `modulateₗᵢ η f` is almost everywhere equal to `x ↦ 𝐞 (η * x) * f x`. -/
theorem coeFn_modulateₗᵢ (η : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateₗᵢ η f =ᵐ[volume] fun x ↦ (𝐞 (η * x) : ℂ) * f x :=
  coeFn_mulₗᵢ _ _ f

/-- The modulation `modulateₗᵢ η` is the multiplication operator by `x ↦ 𝐞 (η * x)`. -/
theorem modulateₗᵢ_apply (η : ℝ) (hη : MemLp (fun x ↦ (𝐞 (η * x) : ℂ)) ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : modulateₗᵢ η f = mulCLM _ hη f :=
  rfl

/-- The inverse of the modulation by `η` is the modulation by `-η`. -/
theorem modulateₗᵢ_symm (η : ℝ) : (modulateₗᵢ η).symm = modulateₗᵢ (-η) := by
  ext1 f
  refine Lp.ext ((coeFn_mulₗᵢ_symm _ _ f).trans ?_)
  filter_upwards [coeFn_modulateₗᵢ (-η) f] with x hx
  rw [hx, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_mul]

/-- The dilation `x ↦ c * x` of the real line, `c ≠ 0`, scales the Lebesgue measure by the
factor `|c|⁻¹`. -/
theorem eNorm_sqrt_abs_sq_smul_map_mulLeft₀_volume {c : ℝ} (hc : c ≠ 0) :
    ‖(√|c| : ℂ)‖ₑ ^ 2 • (volume : Measure ℝ).map (MeasurableEquiv.mulLeft₀ c hc) = volume := by
  rw [MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left hc, smul_smul, ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg c),
    ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 hc),
    ENNReal.ofReal_one, one_smul]

/-- The dilation `(δ_c f) (x) = √|c| f (c x)` on `L²(ℝ)`, for `c ≠ 0`, as a linear isometric
equivalence. -/
noncomputable def dilateₗᵢ (c : ℝ) (hc : c ≠ 0) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  smulCompₗᵢ (MeasurableEquiv.mulLeft₀ c hc) (√|c| : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 hc)))
    (eNorm_sqrt_abs_sq_smul_map_mulLeft₀_volume hc)

/-- The function `dilateₗᵢ c hc f` is almost everywhere equal to `x ↦ √|c| * f (c * x)`. -/
theorem coeFn_dilateₗᵢ (c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilateₗᵢ c hc f =ᵐ[volume] fun x ↦ (√|c| : ℂ) * f (c * x) :=
  coeFn_smulCompₗᵢ _ _ f

/-- The inverse of the dilation by `c` is the dilation by `c⁻¹`. -/
theorem dilateₗᵢ_symm (c : ℝ) (hc : c ≠ 0) :
    (dilateₗᵢ c hc).symm = dilateₗᵢ c⁻¹ (inv_ne_zero hc) := by
  ext1 f
  refine Lp.ext ((coeFn_smulCompₗᵢ_symm _ _ f).trans ?_)
  filter_upwards [coeFn_dilateₗᵢ c⁻¹ (inv_ne_zero hc) f] with x hx
  rw [hx]
  change (√|c| : ℂ)⁻¹ • f (c⁻¹ * x) = (√|c⁻¹| : ℂ) * f (c⁻¹ * x)
  rw [smul_eq_mul, abs_inv, Real.sqrt_inv, Complex.ofReal_inv]

/-- Dilations by equal factors are equal. -/
theorem dilateₗᵢ_congr {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : c = c') :
    dilateₗᵢ c hc = dilateₗᵢ c' hc' := by
  subst h
  rfl

/-- For `r > 0`, the dilation `dilateₗᵢ r` is the dilation `MeasureTheory.Lp.dilation₁`. -/
theorem dilateₗᵢ_eq_dilation₁ {r : ℝ} (hr : 0 < r) :
    dilateₗᵢ r hr.ne' = MeasureTheory.Lp.dilation₁ hr := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateₗᵢ r hr.ne' f, MeasureTheory.Lp.dilation₁_ae_eq hr f]
    with x h₁ h₂
  rw [h₁, h₂, abs_of_pos hr]

/-! #### The Fourier transform of translations, modulations and dilations -/

/-- Two continuous linear maps on `L²(ℝ)` which agree on all Schwartz functions are equal. -/
private theorem ext_schwartz
    {A B : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ u : 𝓢(ℝ, ℂ), A (u.toLp 2 volume) = B (u.toLp 2 volume)) : A = B := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
    (μ := volume)
  exact ContinuousLinearMap.ext
    (congrFun (hd.equalizer A.continuous B.continuous (funext fun u ↦ h u)))

private theorem fourier_comp_sub_right (f : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun x ↦ f (x - a)) ξ = (𝐞 (-(a * ξ)) : ℂ) * 𝓕 f ξ := by
  rw [fourier_real_eq_integral_mul, fourier_real_eq_integral_mul, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x ↦ (𝐞 (-(x * ξ)) : ℂ) * f (x - a)) a]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  ring

private theorem fourier_fourierChar_mul (f : ℝ → ℂ) (η ξ : ℝ) :
    𝓕 (fun x ↦ (𝐞 (η * x) : ℂ) * f x) ξ = 𝓕 f (ξ - η) := by
  rw [fourier_real_eq_integral_mul, fourier_real_eq_integral_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  ring

private theorem fourier_const_mul_comp_mul_left (f : ℝ → ℂ) (b : ℂ) {c : ℝ} (hc : c ≠ 0)
    (ξ : ℝ) : 𝓕 (fun x ↦ b * f (c * x)) ξ = b * |c⁻¹| * 𝓕 f (c⁻¹ * ξ) := by
  have h := Measure.integral_comp_mul_left (fun y ↦ (𝐞 (-(c⁻¹ * y * ξ)) : ℂ) * f y) c
  simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h
  rw [fourier_real_eq_integral_mul, fourier_real_eq_integral_mul]
  calc ∫ x, (𝐞 (-(x * ξ)) : ℂ) * (b * f (c * x))
    _ = b * ∫ x, (𝐞 (-(x * ξ)) : ℂ) * f (c * x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      ring
    _ = b * (|c⁻¹| • ∫ y, (𝐞 (-(c⁻¹ * y * ξ)) : ℂ) * f y) := by rw [h]
    _ = b * |c⁻¹| * ∫ x, (𝐞 (-(x * (c⁻¹ * ξ))) : ℂ) * f x := by
      rw [Complex.real_smul, ← mul_assoc]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      congr 4
      ring

/-- The Fourier transform maps the translation by `a` to the modulation by `-a`:
`𝓕 (f (· - a)) ξ = exp (-2πi a ξ) 𝓕 f ξ`. -/
theorem fourier_translateₗᵢ (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (translateₗᵢ a f) = modulateₗᵢ (-a) (𝓕 f) := by
  have key : (fourierTransformₗᵢ ℝ ℂ :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
      (translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      (modulateₗᵢ (-a) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        (fourierTransformₗᵢ ℝ ℂ :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
    refine ext_schwartz fun u ↦ ?_
    have hu := u.memLp 2 (volume : Measure ℝ)
    have hτ : MemLp (fun x ↦ u (x - a)) 2 volume :=
      hu.comp_measurePreserving (measurePreserving_sub_right volume a)
    have hτ₁ : Integrable (fun x ↦ u (x - a)) := u.integrable.comp_sub_right a
    change 𝓕 (translateₗᵢ a (hu.toLp u)) = modulateₗᵢ (-a) (𝓕 (hu.toLp u))
    rw [translateₗᵢ_toLp]
    refine Lp.ext ?_
    filter_upwards [hτ.coeFn_fourier_toLp hτ₁, coeFn_modulateₗᵢ (-a) (𝓕 (hu.toLp u)),
      hu.coeFn_fourier_toLp u.integrable] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, fourier_comp_sub_right, neg_mul]
  exact DFunLike.congr_fun key f

/-- The Fourier transform maps the modulation by `η` to the translation by `η`:
`𝓕 (exp (2πi η ·) f) ξ = 𝓕 f (ξ - η)`. -/
theorem fourier_modulateₗᵢ (η : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (modulateₗᵢ η f) = translateₗᵢ η (𝓕 f) := by
  have key : (fourierTransformₗᵢ ℝ ℂ :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
      (modulateₗᵢ η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      (translateₗᵢ η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        (fourierTransformₗᵢ ℝ ℂ :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
    refine ext_schwartz fun u ↦ ?_
    have hu := u.memLp 2 (volume : Measure ℝ)
    have hcont : Continuous fun x ↦ (𝐞 (η * x) : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_const_mul η))
    have hb : ∀ x, ‖(𝐞 (η * x) : ℂ)‖ ≤ 1 := fun x ↦ (Circle.norm_coe _).le
    have he : MemLp (fun x ↦ (𝐞 (η * x) : ℂ) * u x) 2 volume :=
      (memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall hb)).mul (r := 2) hu
    have he₁ : Integrable (fun x ↦ (𝐞 (η * x) : ℂ) * u x) :=
      u.integrable.bdd_mul hcont.aestronglyMeasurable (.of_forall hb)
    have hmod : modulateₗᵢ η (hu.toLp u) = he.toLp _ := by
      refine Lp.ext ((coeFn_modulateₗᵢ η _).trans ?_)
      filter_upwards [hu.coeFn_toLp, he.coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂]
    change 𝓕 (modulateₗᵢ η (hu.toLp u)) = translateₗᵢ η (𝓕 (hu.toLp u))
    rw [hmod]
    refine Lp.ext ?_
    filter_upwards [he.coeFn_fourier_toLp he₁, coeFn_translateₗᵢ η (𝓕 (hu.toLp u)),
      (measurePreserving_sub_right volume η).quasiMeasurePreserving.ae_eq_comp
        (hu.coeFn_fourier_toLp u.integrable)] with ξ h₁ h₂ h₃
    rw [h₁, h₂, fourier_fourierChar_mul]
    exact h₃.symm
  exact DFunLike.congr_fun key f

private theorem sqrt_abs_mul_abs_inv {c : ℝ} (hc : c ≠ 0) : √|c| * |c⁻¹| = √|c⁻¹| := by
  have h : 0 < √|c| := Real.sqrt_pos.2 (abs_pos.2 hc)
  have h₂ : |c| = √|c| ^ 2 := (Real.sq_sqrt (abs_nonneg c)).symm
  rw [abs_inv, Real.sqrt_inv]
  calc √|c| * |c|⁻¹ = √|c| * (√|c| ^ 2)⁻¹ := by rw [← h₂]
    _ = (√|c|)⁻¹ := by field_simp

/-- The Fourier transform maps the dilation by `c` to the dilation by `c⁻¹`:
`𝓕 (√|c| f (c ·)) ξ = √|c⁻¹| 𝓕 f (c⁻¹ ξ)`. -/
theorem fourier_dilateₗᵢ (c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (dilateₗᵢ c hc f) = dilateₗᵢ c⁻¹ (inv_ne_zero hc) (𝓕 f) := by
  have key : (fourierTransformₗᵢ ℝ ℂ :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
      (dilateₗᵢ c hc : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      (dilateₗᵢ c⁻¹ (inv_ne_zero hc) :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        (fourierTransformₗᵢ ℝ ℂ :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
    refine ext_schwartz fun u ↦ ?_
    have hu := u.memLp 2 (volume : Measure ℝ)
    have hd : MemLp (fun x ↦ (√|c| : ℂ) * u (c * x)) 2 volume :=
      (hu.comp_mul_left_of_ne_zero hc).const_mul _
    have hd₁ : Integrable (fun x ↦ (√|c| : ℂ) * u (c * x)) :=
      (u.integrable.comp_mul_left' hc).const_mul _
    have hdil : dilateₗᵢ c hc (hu.toLp u) = hd.toLp _ := by
      refine Lp.ext ((coeFn_dilateₗᵢ c hc _).trans ?_)
      filter_upwards [(Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp hu.coeFn_toLp,
        hd.coeFn_toLp] with x h₁ h₂
      rw [h₂]
      simp only [Function.comp_apply, smul_eq_mul] at h₁
      rw [h₁]
    change 𝓕 (dilateₗᵢ c hc (hu.toLp u)) = dilateₗᵢ c⁻¹ (inv_ne_zero hc) (𝓕 (hu.toLp u))
    rw [hdil]
    refine Lp.ext ?_
    filter_upwards [hd.coeFn_fourier_toLp hd₁, coeFn_dilateₗᵢ c⁻¹ (inv_ne_zero hc) (𝓕 (hu.toLp u)),
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)).ae_eq_comp
        (hu.coeFn_fourier_toLp u.integrable)] with ξ h₁ h₂ h₃
    simp only [Function.comp_apply, smul_eq_mul] at h₃
    rw [h₁, h₂, h₃, fourier_const_mul_comp_mul_left _ _ hc, ← Complex.ofReal_mul,
      sqrt_abs_mul_abs_inv hc]
  exact DFunLike.congr_fun key f

/-- The Fourier transform maps the inverse of the dilation by `c` to the inverse of the dilation
by `c⁻¹`. -/
theorem fourier_dilateₗᵢ_symm (c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 ((dilateₗᵢ c hc).symm f) = (dilateₗᵢ c⁻¹ (inv_ne_zero hc)).symm (𝓕 f) := by
  rw [LinearIsometryEquiv.eq_symm_apply, ← fourier_dilateₗᵢ c hc,
    LinearIsometryEquiv.apply_symm_apply]

/-! #### Conjugation of multiplication operators and Fourier multipliers -/

/-- Conjugation with the translation by `a` maps the multiplication operator by `g` to the
multiplication operator by `g (· + a)`: `τ_a⁻¹ M_g τ_a = M_{g (· + a)}`. -/
theorem translateₗᵢ_symm_mulCLM_translateₗᵢ (a : ℝ) (hg : MemLp g ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (translateₗᵢ a).symm (mulCLM g hg (translateₗᵢ a f)) =
      mulCLM (fun x ↦ g (x + a))
        (hg.comp_measurePreserving (measurePreserving_add_right volume a)) f := by
  rw [translateₗᵢ_symm]
  refine Lp.ext ?_
  have hq := (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving
  filter_upwards [coeFn_translateₗᵢ (-a) (mulCLM g hg (translateₗᵢ a f)),
    hq.ae_eq_comp (coeFn_mulCLM hg (translateₗᵢ a f)),
    hq.ae_eq_comp (coeFn_translateₗᵢ a f),
    coeFn_mulCLM (g := fun x ↦ g (x + a))
      (hg.comp_measurePreserving (measurePreserving_add_right volume a)) f] with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₃
  rw [h₁, h₂, h₃, h₄, sub_neg_eq_add, add_sub_cancel_right]

/-- Operator form of `MeasureTheory.Lp.translateₗᵢ_symm_mulCLM_translateₗᵢ`:
`τ_a⁻¹ M_g τ_a = M_{g (· + a)}`. -/
theorem translateₗᵢ_symm_comp_mulCLM_comp_translateₗᵢ (a : ℝ) (hg : MemLp g ∞ volume) :
    ((translateₗᵢ a).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        mulCLM g hg ∘L
        (translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      mulCLM (fun x ↦ g (x + a))
        (hg.comp_measurePreserving (measurePreserving_add_right volume a)) :=
  ContinuousLinearMap.ext (translateₗᵢ_symm_mulCLM_translateₗᵢ a hg)

/-- Translations commute with Fourier multipliers. -/
theorem translateₗᵢ_fourierMultiplierCLM (a : ℝ) (hm : MemLp m ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateₗᵢ a (fourierMultiplierCLM m hm f) = fourierMultiplierCLM m hm (translateₗᵢ a f) := by
  apply (fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (translateₗᵢ a (fourierMultiplierCLM m hm f)) =
    𝓕 (fourierMultiplierCLM m hm (translateₗᵢ a f))
  have he : MemLp (fun x ↦ (𝐞 (-a * x) : ℂ)) ∞ volume :=
    memLp_top_of_bound (continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_const_mul (-a)))).aestronglyMeasurable 1
      (.of_forall fun _ ↦ (Circle.norm_coe _).le)
  rw [fourier_translateₗᵢ, fourier_fourierMultiplierCLM, fourier_fourierMultiplierCLM,
    fourier_translateₗᵢ, modulateₗᵢ_apply _ he, modulateₗᵢ_apply _ he]
  exact DFunLike.congr_fun (commute_mulCLM he hm).eq (𝓕 f)

/-- Operator form of `MeasureTheory.Lp.translateₗᵢ_fourierMultiplierCLM`: `τ_a T_m = T_m τ_a`. -/
theorem translateₗᵢ_comp_fourierMultiplierCLM (a : ℝ) (hm : MemLp m ∞ volume) :
    (translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        fourierMultiplierCLM m hm =
      fourierMultiplierCLM m hm ∘L
        (translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  ContinuousLinearMap.ext (translateₗᵢ_fourierMultiplierCLM a hm)

/-- Conjugation with the modulation by `η` maps the Fourier multiplier with symbol `m` to the
Fourier multiplier with symbol `m (· + η)`: `e_η⁻¹ T_m e_η = T_{m (· + η)}`. -/
theorem modulateₗᵢ_symm_fourierMultiplierCLM_modulateₗᵢ (η : ℝ) (hm : MemLp m ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (modulateₗᵢ η).symm (fourierMultiplierCLM m hm (modulateₗᵢ η f)) =
      fourierMultiplierCLM (fun ξ ↦ m (ξ + η))
        (hm.comp_measurePreserving (measurePreserving_add_right volume η)) f := by
  apply (fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 ((modulateₗᵢ η).symm (fourierMultiplierCLM m hm (modulateₗᵢ η f))) =
    𝓕 (fourierMultiplierCLM (fun ξ ↦ m (ξ + η))
      (hm.comp_measurePreserving (measurePreserving_add_right volume η)) f)
  rw [modulateₗᵢ_symm, fourier_modulateₗᵢ, fourier_fourierMultiplierCLM,
    fourier_fourierMultiplierCLM, fourier_modulateₗᵢ, ← translateₗᵢ_symm]
  exact translateₗᵢ_symm_mulCLM_translateₗᵢ η hm (𝓕 f)

/-- Operator form of `MeasureTheory.Lp.modulateₗᵢ_symm_fourierMultiplierCLM_modulateₗᵢ`:
`e_η⁻¹ T_m e_η = T_{m (· + η)}`. -/
theorem modulateₗᵢ_symm_comp_fourierMultiplierCLM_comp_modulateₗᵢ (η : ℝ)
    (hm : MemLp m ∞ volume) :
    ((modulateₗᵢ η).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        fourierMultiplierCLM m hm ∘L
        (modulateₗᵢ η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      fourierMultiplierCLM (fun ξ ↦ m (ξ + η))
        (hm.comp_measurePreserving (measurePreserving_add_right volume η)) :=
  ContinuousLinearMap.ext (modulateₗᵢ_symm_fourierMultiplierCLM_modulateₗᵢ η hm)

private theorem sqrt_abs_mul_sqrt_abs_inv {c : ℝ} (hc : c ≠ 0) :
    (√|c| : ℂ) * (√|c⁻¹| : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (abs_nonneg c), ← abs_mul, mul_inv_cancel₀ hc,
    abs_one, Real.sqrt_one, Complex.ofReal_one]

/-- Conjugation with the dilation by `c` maps the multiplication operator by `g` to the
multiplication operator by `g (c ·)`: `δ_c M_g δ_c⁻¹ = M_{g (c ·)}`. -/
theorem dilateₗᵢ_mulCLM_dilateₗᵢ_symm (c : ℝ) (hc : c ≠ 0) (hg : MemLp g ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilateₗᵢ c hc (mulCLM g hg ((dilateₗᵢ c hc).symm f)) =
      mulCLM (fun x ↦ g (c * x)) (hg.comp_mul_left_of_ne_zero hc) f := by
  rw [dilateₗᵢ_symm]
  refine Lp.ext ?_
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
  filter_upwards [coeFn_dilateₗᵢ c hc (mulCLM g hg (dilateₗᵢ c⁻¹ (inv_ne_zero hc) f)),
    hq.ae_eq_comp (coeFn_mulCLM hg (dilateₗᵢ c⁻¹ (inv_ne_zero hc) f)),
    hq.ae_eq_comp (coeFn_dilateₗᵢ c⁻¹ (inv_ne_zero hc) f),
    coeFn_mulCLM (g := fun x ↦ g (c * x)) (hg.comp_mul_left_of_ne_zero hc) f]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, smul_eq_mul] at h₂ h₃
  rw [h₁, h₂, h₃, h₄, inv_mul_cancel_left₀ hc]
  linear_combination (g (c * x) * f x) * sqrt_abs_mul_sqrt_abs_inv hc

/-- Operator form of `MeasureTheory.Lp.dilateₗᵢ_mulCLM_dilateₗᵢ_symm`:
`δ_c M_g δ_c⁻¹ = M_{g (c ·)}`. -/
theorem dilateₗᵢ_comp_mulCLM_comp_dilateₗᵢ_symm (c : ℝ) (hc : c ≠ 0) (hg : MemLp g ∞ volume) :
    (dilateₗᵢ c hc : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        mulCLM g hg ∘L
        ((dilateₗᵢ c hc).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      mulCLM (fun x ↦ g (c * x)) (hg.comp_mul_left_of_ne_zero hc) :=
  ContinuousLinearMap.ext (dilateₗᵢ_mulCLM_dilateₗᵢ_symm c hc hg)

/-- Conjugation with the dilation by `c` maps the Fourier multiplier with symbol `m` to the
Fourier multiplier with symbol `m (· / c)`: `δ_c T_m δ_c⁻¹ = T_{m (· / c)}`. -/
theorem dilateₗᵢ_fourierMultiplierCLM_dilateₗᵢ_symm (c : ℝ) (hc : c ≠ 0)
    (hm : MemLp m ∞ volume) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilateₗᵢ c hc (fourierMultiplierCLM m hm ((dilateₗᵢ c hc).symm f)) =
      fourierMultiplierCLM (fun ξ ↦ m (ξ / c)) (hm.comp_div_of_ne_zero hc) f := by
  apply (fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (dilateₗᵢ c hc (fourierMultiplierCLM m hm ((dilateₗᵢ c hc).symm f))) =
    𝓕 (fourierMultiplierCLM (fun ξ ↦ m (ξ / c)) (hm.comp_div_of_ne_zero hc) f)
  rw [fourier_dilateₗᵢ, fourier_fourierMultiplierCLM, fourier_fourierMultiplierCLM,
    fourier_dilateₗᵢ_symm, dilateₗᵢ_mulCLM_dilateₗᵢ_symm c⁻¹ (inv_ne_zero hc) hm,
    mulCLM_congr_ae _ (hm.comp_div_of_ne_zero hc)
      (.of_forall fun ξ ↦ by simp only [div_eq_inv_mul])]

/-- Operator form of `MeasureTheory.Lp.dilateₗᵢ_fourierMultiplierCLM_dilateₗᵢ_symm`:
`δ_c T_m δ_c⁻¹ = T_{m (· / c)}`. -/
theorem dilateₗᵢ_comp_fourierMultiplierCLM_comp_dilateₗᵢ_symm (c : ℝ) (hc : c ≠ 0)
    (hm : MemLp m ∞ volume) :
    (dilateₗᵢ c hc : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        fourierMultiplierCLM m hm ∘L
        ((dilateₗᵢ c hc).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      fourierMultiplierCLM (fun ξ ↦ m (ξ / c)) (hm.comp_div_of_ne_zero hc) :=
  ContinuousLinearMap.ext (dilateₗᵢ_fourierMultiplierCLM_dilateₗᵢ_symm c hc hm)

/-- Conjugation with the inverse of the dilation by `c` maps the Fourier multiplier with symbol
`m` to the Fourier multiplier with symbol `m (c ·)`: `δ_c⁻¹ T_m δ_c = T_{m (c ·)}`. -/
theorem dilateₗᵢ_symm_fourierMultiplierCLM_dilateₗᵢ (c : ℝ) (hc : c ≠ 0)
    (hm : MemLp m ∞ volume) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (dilateₗᵢ c hc).symm (fourierMultiplierCLM m hm (dilateₗᵢ c hc f)) =
      fourierMultiplierCLM (fun ξ ↦ m (c * ξ)) (hm.comp_mul_left_of_ne_zero hc) f := by
  have h : dilateₗᵢ c hc = (dilateₗᵢ c⁻¹ (inv_ne_zero hc)).symm := by
    rw [dilateₗᵢ_symm, dilateₗᵢ_congr _ _ (inv_inv c)]
  rw [dilateₗᵢ_symm, h, dilateₗᵢ_fourierMultiplierCLM_dilateₗᵢ_symm,
    fourierMultiplierCLM_congr_ae _ (hm.comp_mul_left_of_ne_zero hc)
      (.of_forall fun ξ ↦ by rw [div_inv_eq_mul, mul_comm])]

/-- Operator form of `MeasureTheory.Lp.dilateₗᵢ_symm_fourierMultiplierCLM_dilateₗᵢ`:
`δ_c⁻¹ T_m δ_c = T_{m (c ·)}`. -/
theorem dilateₗᵢ_symm_comp_fourierMultiplierCLM_comp_dilateₗᵢ (c : ℝ) (hc : c ≠ 0)
    (hm : MemLp m ∞ volume) :
    ((dilateₗᵢ c hc).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        fourierMultiplierCLM m hm ∘L
        (dilateₗᵢ c hc : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      fourierMultiplierCLM (fun ξ ↦ m (c * ξ)) (hm.comp_mul_left_of_ne_zero hc) :=
  ContinuousLinearMap.ext (dilateₗᵢ_symm_fourierMultiplierCLM_dilateₗᵢ c hc hm)

end Symmetries

end MeasureTheory.Lp
