/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.L2Multiplier
public import EnhancedAreaLaws.FirstMainResult.SobolevApplication

/-!
# Lemma 4.3.3 with pseudo-differential operators (thesis, (4.124)-(4.136))

The printed proof of Lemma 4.3.3 of the thesis works with the pseudo-differential operators
`(Op_l(a) u) (x) = (l / 2π) ∫ ∫ exp (i l (x - y) ξ) a (x, ξ) u (y) dy dξ` of (4.124), with the
projections `P_{Ω,l} = Op_l(1_Ω)`, and with [Sob14, Theorem 4.6] for the operators
`1_Λ Op_l(a) P_{Ω,l} 1_{Λᶜ}`. The proof in `EnhancedAreaLaws.FirstMainResult.SobolevApplication`
replaces these operators by the integral operators `leftConvolutionOperator` with the kernels
`F (x) G (x - y)`, and the theorem of Sobolev enters there as the hypothesis
`EnhancedAreaLaws.SobolevSchattenBound`, which is stated for these integral operators. This file
formalizes the printed route and connects it with the existing one.

For a symbol of product form `a (x, ξ) = φ (x) χ (ξ)` with essentially bounded `φ` and `χ`, the
operator `Op_l(φ ⊗ χ)` is defined as the multiplication by `φ` after the Fourier multiplier with
the symbol `ξ ↦ χ (2π ξ / l)`; the Fourier transform of mathlib is normalized by
`𝓕 u (ξ) = ∫ exp (-2πi x ξ) u (x) dx`. For `l > 0`, integrable `χ` and `u ∈ L¹ ∩ L²` (in particular
for Schwartz functions `u`), this operator is given by the formula (4.124).

The steps of the printed proof are the following.

* (4.126): `Op_l(a_l) = T_l''` for `a_l (x, ξ) = f_l (x) 1_{[-1,1]} (ξ)`.
* (4.127)-(4.128): the translation `U_n f = f (· - n)` turns `1_{[n,n+1]} Op_l(a_l) 1_{[n,n+1]ᶜ}`
  into `1_{[0,1]} Op_l(a_l^{(n)}) 1_{[0,1]ᶜ}` with `a_l^{(n)} (x, ξ) = a_l (x + n, ξ)`.
* (4.129)-(4.130): cut-off functions `ψ` and `χ` with `ψ = 1` on `[0, 1]` and `χ = 1` on `[-1, 1]`
  give `1_{[0,1]} Op_l(a_l^{(n)}) 1_{[0,1]ᶜ} = 1_{[0,1]} Op_l(b_l^{(n)}) P_{(-1,1),l} 1_{[0,1]ᶜ}`
  with `b_l^{(n)} (x, ξ) = ψ (x) f_l (x + n) χ (ξ)`.
* (4.131)-(4.132): the `q`-triangle inequality for the decompositions
  `1_{[0,1]ᶜ} = 1_{(-∞,0)} + 1_{(1,∞)}` and `1_{(-1,1)} = 1_{(-∞,1)} - 1_{(-∞,-1]}`.
* (4.133)-(4.135): conjugation with the modulation `Ũ_l` shifts the symbol in `ξ` by `1`.
* (4.136): application of the theorem of Sobolev with `ℓ = 1` and `ρ = 3`, and the Leibniz rule.

## Main definitions

* `EnhancedAreaLaws.pseudoDiffOp l hφ hχ`: the operator `Op_l(φ ⊗ χ)` on `L²(ℝ)`.
* `EnhancedAreaLaws.pseudoDiffProj l hΩ`: the projection `P_{Ω,l} = Op_l(1 ⊗ 1_Ω)`.
* `EnhancedAreaLaws.SobolevSchattenBoundOp`: [Sob14, Theorem 4.6] in the operator form in which it
  is used in (4.136), with the same hypotheses and the same right-hand side as
  `EnhancedAreaLaws.SobolevSchattenBound`.

## Main statements

* `EnhancedAreaLaws.pseudoDiffOp_toLp_ae_eq`, `EnhancedAreaLaws.pseudoDiffOp_schwartz_ae_eq`: the
  formula (4.124).
* `EnhancedAreaLaws.isStarProjection_pseudoDiffProj`: `P_{Ω,l}` is an orthogonal projection.
* `EnhancedAreaLaws.pseudoDiffOp_comp_pseudoDiffProj_eq_leftConvolutionOperator`:
  `Op_α(φ ⊗ χ) P_{Ω,α}` is the integral operator with the kernel `φ (x) h_{α,Ω,χ} (x - y)`.
* `EnhancedAreaLaws.sobolevSchattenBound_iff_sobolevSchattenBoundOp`: the hypothesis
  `SobolevSchattenBound` is equivalent to its operator form `SobolevSchattenBoundOp`.
* `EnhancedAreaLaws.pseudoDiffOp_smoothedIndicator_eq_leftSineOperator`: (4.126).
* `EnhancedAreaLaws.translateₗᵢ_symm_comp_indicatorCLM_comp_pseudoDiffOp_comp_translateₗᵢ`,
  `EnhancedAreaLaws.eSchattenNorm_indicatorCLM_comp_pseudoDiffOp_translate`: (4.127)-(4.128).
* `EnhancedAreaLaws.indicatorCLM_comp_pseudoDiffOp_eq_comp_pseudoDiffProj_Ioo`: (4.129).
* `EnhancedAreaLaws.eSchattenNorm_rpow_indicatorCLM_Icc_zero_one_comp_comp_compl_le`: (4.131).
* `EnhancedAreaLaws.pseudoDiffProj_Ioo_eq_sub`,
  `EnhancedAreaLaws.eSchattenNorm_rpow_indicatorCLM_comp_pseudoDiffProj_Ioo_le`: (4.132).
* `EnhancedAreaLaws.modulationUnitary_symm_comp_pseudoDiffOp_comp_pseudoDiffProj_Iio`: (4.134).
* `EnhancedAreaLaws.SobolevSchattenBoundOp.exists_forall_eSchattenNorm_rpow_shifted_symbol_le`:
  (4.136).
* `SobolevSchattenBoundOp.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le` and
  `SobolevSchattenBoundOp.exists_forall_eSchattenNorm_leftSineOperator_le_closedBall` (in the
  namespace `EnhancedAreaLaws`): Lemma 4.3.3, inequality (4.123), derived from
  `SobolevSchattenBoundOp` along the printed route.

## Implementation notes

* Only symbols of product form with essentially bounded factors are considered; these are the
  symbols which occur in the proof. The symbols `a_l` and `1_Ω` are discontinuous, so that (4.124)
  is used beyond the class `C(ℝ × ℝ)` of symbols for which it is introduced in the thesis. The
  identities (4.126), (4.128), (4.129) and (4.134) are identities of bounded operators on `L²(ℝ)`.
* The `q`-triangle inequality of the thesis, (2.44), is replaced by
  `ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul`, which holds with an additional factor
  `2`. This only changes the constants.
* `SobolevSchattenBoundOp` asks for supports in open balls, as in [Sob14]. The thesis writes the
  supports of the cut-off functions as the closed balls `[-1/2, 3/2]` and `[-2, 2]`. The cut-off
  functions are therefore chosen with the smaller supports `[-1/4, 5/4]` and `[-3/2, 3/2]`; the
  parameters `ℓ = 1`, `ρ = 2` before and `ρ = 3` after the frequency shift are those of the thesis.
* The operator on the left-hand side of (4.136) is printed with the right factor `1_{(-∞,0]ᶜ}`; as
  in the erratum, the right factor is `1_{(-∞,0)}`. The first line of (4.132) is printed with
  `P_{[-1,1],l}`; this is the same operator as the projection `P_{(-1,1),l}` of (4.131).
* The terms which the thesis treats "in the same way" are treated with the translation `U_1`
  (second term of (4.131)) and with the modulation `Ũ_{-l}` (second term of (4.132)).
* Lemma 4.3.3 is proved for all real `n`, first with the supremum over
  `[n - 1/2, n + 3/2] = n + B_1(1/2)`, the set which occurs in (4.136), and then with the supremum
  over `B_{3/2}(n)` as in (4.123).

## References

* [Sob14] A. V. Sobolev, *On the Schatten-von Neumann properties of some pseudo-differential
  operators*, J. Funct. Anal. 266 (2014), 5886-5911, Theorem 4.6.
-/

@[expose] public section

open MeasureTheory Set Filter
open Complex (I)
open scoped ENNReal NNReal Real Complex ComplexConjugate FourierTransform SchwartzMap

namespace EnhancedAreaLaws

variable {φ φ' χ χ' : ℝ → ℂ}

/-! ### The operators `Op_l(φ ⊗ χ)` and the projections `P_{Ω,l}` -/

/-- Composition with the dilation `ξ ↦ 2π ξ / l` preserves essential boundedness, for every
real `l`. -/
theorem memLp_top_comp_two_pi_div_mul (l : ℝ) (hχ : MemLp χ ∞ volume) :
    MemLp (fun ξ ↦ χ (2 * π / l * ξ)) ∞ volume := by
  rcases eq_or_ne (2 * π / l) 0 with h | h
  · simp only [h, zero_mul]
    exact memLp_top_const _
  · exact hχ.comp_mul_left_of_ne_zero h

/-- The pseudo-differential operator `Op_l(φ ⊗ χ)` of (4.124) with the symbol of product form
`a (x, ξ) = φ (x) χ (ξ)`, for essentially bounded `φ` and `χ`: the multiplication by `φ` after the
Fourier multiplier with the symbol `ξ ↦ χ (2π ξ / l)`. For `l > 0` it is given by the formula
(4.124), see `EnhancedAreaLaws.pseudoDiffOp_toLp_ae_eq`. -/
noncomputable def pseudoDiffOp (l : ℝ) (hφ : MemLp φ ∞ volume) (hχ : MemLp χ ∞ volume) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.mulCLM φ hφ ∘L
    Lp.fourierMultiplierCLM (fun ξ ↦ χ (2 * π / l * ξ)) (memLp_top_comp_two_pi_div_mul l hχ)

/-- The projection `P_{Ω,l} = Op_l(1 ⊗ 1_Ω)` of (4.129), for a measurable set `Ω`. -/
noncomputable def pseudoDiffProj (l : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  pseudoDiffOp (φ := 1) (χ := Ω.indicator 1) l (memLp_top_const (1 : ℂ))
    ((memLp_top_const (1 : ℂ)).indicator hΩ.nullMeasurableSet)

/-- The definition of `Op_l(φ ⊗ χ)`. -/
theorem pseudoDiffOp_def (l : ℝ) (hφ : MemLp φ ∞ volume) (hχ : MemLp χ ∞ volume) :
    pseudoDiffOp l hφ hχ = Lp.mulCLM φ hφ ∘L
      Lp.fourierMultiplierCLM (fun ξ ↦ χ (2 * π / l * ξ)) (memLp_top_comp_two_pi_div_mul l hχ) :=
  rfl

/-- The projection `P_{Ω,l}` is the Fourier multiplier with the symbol `ξ ↦ 1_Ω (2π ξ / l)`. -/
theorem pseudoDiffProj_eq_fourierMultiplierCLM (l : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    pseudoDiffProj l hΩ = Lp.fourierMultiplierCLM (fun ξ ↦ Ω.indicator 1 (2 * π / l * ξ))
      (memLp_top_comp_two_pi_div_mul l
        ((memLp_top_const (1 : ℂ)).indicator hΩ.nullMeasurableSet)) := by
  rw [pseudoDiffProj, pseudoDiffOp, Lp.mulCLM_one]
  exact ContinuousLinearMap.id_comp _

/-- The indicator function of a measurable set is essentially bounded. -/
private theorem memLp_top_indicator_one {s : Set ℝ} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : ℝ → ℂ)) ∞ volume :=
  (memLp_top_const (1 : ℂ)).indicator hs.nullMeasurableSet

/-- The projection `P_{Ω,l}` is a star projection, i.e. an orthogonal projection. -/
theorem isStarProjection_pseudoDiffProj (l : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    IsStarProjection (pseudoDiffProj l hΩ) := by
  have hS : MeasurableSet ((fun ξ : ℝ ↦ 2 * π / l * ξ) ⁻¹' Ω) := measurable_const_mul _ hΩ
  rw [pseudoDiffProj_eq_fourierMultiplierCLM,
    Lp.fourierMultiplierCLM_congr_ae _ (memLp_top_indicator_one hS) (.of_forall fun ξ ↦ ?_)]
  · exact Lp.isStarProjection_fourierMultiplierCLM_indicator hS
  · by_cases h : 2 * π / l * ξ ∈ Ω
    · simp [h]
    · simp [h]

/-- The product of `Op_l(φ ⊗ χ)` and `P_{Ω,l}` is the operator `Op_l(φ ⊗ χ 1_Ω)`. -/
theorem pseudoDiffOp_comp_pseudoDiffProj (l : ℝ) (hφ : MemLp φ ∞ volume)
    (hχ : MemLp χ ∞ volume) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) :
    pseudoDiffOp l hφ hχ ∘L pseudoDiffProj l hΩ =
      pseudoDiffOp l hφ (hχ.indicator hΩ.nullMeasurableSet) := by
  rw [pseudoDiffProj_eq_fourierMultiplierCLM, pseudoDiffOp, pseudoDiffOp,
    ContinuousLinearMap.comp_assoc, Lp.fourierMultiplierCLM_comp_fourierMultiplierCLM]
  congr 1
  refine Lp.fourierMultiplierCLM_congr_ae _ _ (.of_forall fun ξ ↦ ?_)
  by_cases h : 2 * π / l * ξ ∈ Ω <;> simp [h]

/-- For `l ≠ 0`, the operator `Op_l(φ ⊗ χ)` only depends on `φ` and `χ` up to null sets. -/
theorem pseudoDiffOp_congr_ae {l : ℝ} (hl : l ≠ 0) (hφ : MemLp φ ∞ volume)
    (hφ' : MemLp φ' ∞ volume) (hχ : MemLp χ ∞ volume) (hχ' : MemLp χ' ∞ volume)
    (h₁ : φ =ᵐ[volume] φ') (h₂ : χ =ᵐ[volume] χ') :
    pseudoDiffOp l hφ hχ = pseudoDiffOp l hφ' hχ' := by
  have hc : 2 * π / l ≠ 0 := div_ne_zero (by positivity) hl
  rw [pseudoDiffOp, pseudoDiffOp, Lp.mulCLM_congr_ae hφ hφ' h₁]
  congr 1
  refine Lp.fourierMultiplierCLM_congr_ae _ _ ?_
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae_eq_comp h₂
  filter_upwards [h] with ξ hξ
  simpa only [Function.comp_apply, smul_eq_mul] using hξ

/-- For `l ≠ 0`, the projection `P_{Ω,l}` only depends on `Ω` up to a null set. -/
theorem pseudoDiffProj_congr_ae {l : ℝ} (hl : l ≠ 0) {Ω Ω' : Set ℝ} (hΩ : MeasurableSet Ω)
    (hΩ' : MeasurableSet Ω') (h : Ω =ᵐ[volume] Ω') : pseudoDiffProj l hΩ = pseudoDiffProj l hΩ' :=
  pseudoDiffOp_congr_ae hl _ _ _ _ (.refl _ _) (indicator_ae_eq_of_ae_eq_set h)

/-! ### The kernel of `Op_l(φ ⊗ χ) P_{Ω,l}` and the formula (4.124) -/

/-- The "simple calculation" behind (4.124) and (4.126): for `l > 0`, the inverse Fourier
integral of the dilated function `ν ↦ g (2π ν / l)` is
`t ↦ (l / 2π) ∫ g (ξ) exp (i l t ξ) dξ`. -/
theorem fourierInv_comp_two_pi_div_mul {l : ℝ} (hl : 0 < l) (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ (fun ν ↦ g (2 * π / l * ν)) t =
      ((l / (2 * π) : ℝ) : ℂ) * ∫ ξ, g ξ * cexp (I * (l * t * ξ)) := by
  have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  calc 𝓕⁻ (fun ν ↦ g (2 * π / l * ν)) t
    _ = ∫ ν, (fun y ↦ g y * cexp (I * (l * t * y))) (2 * π / l * ν) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (.of_forall fun ν ↦ ?_)
      simp only [Real.inner_apply, smul_eq_mul]
      rw [mul_comm]
      congr 2
      push_cast
      field_simp
    _ = |(2 * π / l)⁻¹| • ∫ y, g y * cexp (I * (l * t * y)) :=
      Measure.integral_comp_mul_left (fun y ↦ g y * cexp (I * (l * t * y))) (2 * π / l)
    _ = ((l / (2 * π) : ℝ) : ℂ) * ∫ ξ, g ξ * cexp (I * (l * t * ξ)) := by
      rw [inv_div, abs_of_pos (by positivity), Complex.real_smul]

/-- The integral which defines the multiplier kernel `h_{α,Ω,χ}`, written with an indicator
function. -/
theorem multiplierKernel_eq_integral_indicator (α : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (χ : ℝ → ℂ) (t : ℝ) :
    multiplierKernel α Ω χ t =
      ((α / (2 * π) : ℝ) : ℂ) * ∫ ξ, Ω.indicator χ ξ * cexp (I * (α * t * ξ)) := by
  rw [multiplierKernel, ← integral_indicator hΩ]
  congr 2 with ξ
  by_cases h : ξ ∈ Ω <;> simp [h]

/-- For `l > 0`, square-integrable `φ` and integrable `χ`, the operator `Op_l(φ ⊗ χ)` is the
integral operator with the kernel `φ (x) G (x - y)`, where
`G (t) = (l / 2π) ∫ χ (ξ) exp (i l t ξ) dξ`. -/
theorem pseudoDiffOp_eq_leftConvolutionOperator {l : ℝ} (hl : 0 < l) (hφ : MemLp φ ∞ volume)
    (hφ₂ : MemLp φ 2 volume) (hχ : MemLp χ ∞ volume) (hχ₁ : Integrable χ) {G : ℝ → ℂ}
    (hG : MemLp G 2 volume)
    (hGχ : ∀ t, G t = ((l / (2 * π) : ℝ) : ℂ) * ∫ ξ, χ ξ * cexp (I * (l * t * ξ))) :
    pseudoDiffOp l hφ hχ = leftConvolutionOperator hφ₂ hG := by
  have hc : 2 * π / l ≠ 0 := by positivity
  have hm₁ : Integrable (fun ν ↦ χ (2 * π / l * ν)) := hχ₁.comp_mul_left' hc
  ext1 ψ
  refine Lp.ext ?_
  rw [pseudoDiffOp_def, ContinuousLinearMap.comp_apply, leftConvolutionOperator]
  filter_upwards [Lp.coeFn_mulCLM hφ (Lp.fourierMultiplierCLM (fun ξ ↦ χ (2 * π / l * ξ))
      (memLp_top_comp_two_pi_div_mul l hχ) ψ),
    Lp.fourierMultiplierCLM_ae_eq (memLp_top_comp_two_pi_div_mul l hχ) hm₁ ψ,
    integralOperator_toLp_ae_eq (memLp_mul_comp_sub hφ₂ hG) ψ] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [fourierInv_comp_two_pi_div_mul hl, hGχ]
  ring

/-- **The operator `Op_α(φ ⊗ χ) P_{Ω,α}` is an integral operator**: for `α > 0`,
square-integrable `φ` and `χ` integrable on `Ω`, it is the integral operator with the kernel
`φ (x) h_{α,Ω,χ} (x - y)`, where `h_{α,Ω,χ} = multiplierKernel α Ω χ`. This identity connects
the operator form `SobolevSchattenBoundOp` of [Sob14, Theorem 4.6] with
`SobolevSchattenBound`. -/
theorem pseudoDiffOp_comp_pseudoDiffProj_eq_leftConvolutionOperator {l : ℝ} (hl : 0 < l)
    (hφ : MemLp φ ∞ volume) (hφ₂ : MemLp φ 2 volume) (hχ : MemLp χ ∞ volume) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hχ₁ : IntegrableOn χ Ω)
    (hh : MemLp (multiplierKernel l Ω χ) 2 volume) :
    pseudoDiffOp l hφ hχ ∘L pseudoDiffProj l hΩ = leftConvolutionOperator hφ₂ hh := by
  rw [pseudoDiffOp_comp_pseudoDiffProj]
  exact pseudoDiffOp_eq_leftConvolutionOperator hl hφ hφ₂ _
    ((integrable_indicator_iff hΩ).2 hχ₁) hh (multiplierKernel_eq_integral_indicator l hΩ χ)

/-- **Formula (4.124)** for the symbol `a (x, ξ) = φ (x) χ (ξ)`: if `l > 0` and `χ` is
integrable, then for every `ψ ∈ L¹ ∩ L²` and almost every `x`,
`(Op_l(a) ψ) (x) = (l / 2π) ∫ ∫ exp (i l (x - y) ξ) a (x, ξ) ψ (y) dy dξ`. -/
theorem pseudoDiffOp_toLp_ae_eq {l : ℝ} (hl : 0 < l) (hφ : MemLp φ ∞ volume)
    (hχ : MemLp χ ∞ volume) (hχ₁ : Integrable χ) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    (hψ₁ : Integrable ψ) :
    pseudoDiffOp l hφ hχ (hψ.toLp ψ) =ᵐ[volume] fun x ↦ ((l / (2 * π) : ℝ) : ℂ) *
      ∫ ξ : ℝ, ∫ y : ℝ, cexp (I * (l * (x - y) * ξ)) * (φ x * χ ξ) * ψ y := by
  have hc : 2 * π / l ≠ 0 := by positivity
  have hm₁ : Integrable (fun ν ↦ χ (2 * π / l * ν)) := hχ₁.comp_mul_left' hc
  rw [pseudoDiffOp_def, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_mulCLM hφ (Lp.fourierMultiplierCLM (fun ξ ↦ χ (2 * π / l * ξ))
      (memLp_top_comp_two_pi_div_mul l hχ) (hψ.toLp ψ)),
    Lp.fourierMultiplierCLM_toLp_ae_eq (memLp_top_comp_two_pi_div_mul l hχ) hm₁ hψ hψ₁]
    with x h₁ h₂
  rw [h₁, h₂]
  simp only [fourierInv_comp_two_pi_div_mul hl, Complex.ofReal_sub]
  have hint : Integrable (Function.uncurry fun (y ξ : ℝ) ↦
      χ ξ * cexp (I * (l * (x - y) * ξ)) * ψ y) ((volume : Measure ℝ).prod volume) := by
    refine (hψ₁.mul_prod hχ₁).mono ?_ (.of_forall fun p ↦ ?_)
    · have hEc : Continuous fun p : ℝ × ℝ ↦ cexp (I * (l * (x - p.1) * p.2)) := by fun_prop
      exact (hχ₁.aestronglyMeasurable.comp_snd.mul hEc.aestronglyMeasurable).mul
        hψ₁.aestronglyMeasurable.comp_fst
    · have hE : ‖cexp (I * (l * (x - p.1) * p.2))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      refine le_of_eq ?_
      simp only [Function.uncurry, norm_mul, hE]
      ring
  calc φ x * ∫ y : ℝ, (((l / (2 * π) : ℝ) : ℂ) *
        ∫ ξ : ℝ, χ ξ * cexp (I * (l * (x - y) * ξ))) * ψ y
    _ = φ x * ∫ y : ℝ, ((l / (2 * π) : ℝ) : ℂ) *
        ∫ ξ : ℝ, χ ξ * cexp (I * (l * (x - y) * ξ)) * ψ y := by
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_assoc, ← integral_mul_const (ψ y)]
    _ = φ x * (((l / (2 * π) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ y : ℝ, χ ξ * cexp (I * (l * (x - y) * ξ)) * ψ y) := by
      rw [integral_const_mul, integral_integral_swap hint]
    _ = ((l / (2 * π) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ y : ℝ, cexp (I * (l * (x - y) * ξ)) * (φ x * χ ξ) * ψ y := by
      rw [mul_left_comm, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      ring

/-- **Formula (4.124)** for Schwartz functions, as printed: if `l > 0` and `χ` is integrable,
then `(Op_l(φ ⊗ χ) u) (x) = (l / 2π) ∫ ∫ exp (i l (x - y) ξ) φ (x) χ (ξ) u (y) dy dξ` for every
Schwartz function `u` and almost every `x`. -/
theorem pseudoDiffOp_schwartz_ae_eq {l : ℝ} (hl : 0 < l) (hφ : MemLp φ ∞ volume)
    (hχ : MemLp χ ∞ volume) (hχ₁ : Integrable χ) (u : 𝓢(ℝ, ℂ)) :
    pseudoDiffOp l hφ hχ (u.toLp 2 volume) =ᵐ[volume] fun x ↦ ((l / (2 * π) : ℝ) : ℂ) *
      ∫ ξ : ℝ, ∫ y : ℝ, cexp (I * (l * (x - y) * ξ)) * (φ x * χ ξ) * u y :=
  pseudoDiffOp_toLp_ae_eq hl hφ hχ hχ₁ (u.memLp 2 volume) u.integrable

/-! ### Equation (4.126) -/

/-- The function `f_l`, as a complex-valued function, is essentially bounded. -/
private theorem memLp_top_ofReal_smoothedIndicator (l : ℝ) :
    MemLp (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ∞ volume :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_smoothedIndicator l)).aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_smoothedIndicator_lt_one l x).le)

/-- The indicator function of a measurable set of finite measure is integrable. -/
private theorem integrable_indicator_one {s : Set ℝ} (hs : MeasurableSet s)
    (hs' : volume s ≠ ∞) : Integrable (s.indicator (1 : ℝ → ℂ)) volume :=
  (integrable_indicator_iff hs).2 (integrableOn_const hs')

/-- **Equation (4.126)**: for `l > 0` and the symbol `a_l (x, ξ) = f_l (x) 1_{[-1,1]} (ξ)` of
(4.125), the operator `Op_l(a_l)` is the operator `T_l''` with the kernel `f_l (x) k_l (x - y)`. -/
theorem pseudoDiffOp_smoothedIndicator_eq_leftSineOperator {l : ℝ} (hl : 0 < l)
    (ha : MemLp (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ∞ volume)
    (h₁ : MemLp ((Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) ∞ volume) :
    pseudoDiffOp l ha h₁ = leftSineOperator l := by
  rw [leftSineOperator]
  refine pseudoDiffOp_eq_leftConvolutionOperator hl _ _ _
    (integrable_indicator_one measurableSet_Icc measure_Icc_lt_top.ne) _ fun t ↦ ?_
  change ((sineKernel l t : ℝ) : ℂ) = _
  rw [sineKernel_eq_integral_Ico, ← integral_Icc_eq_integral_Ico,
    ← integral_indicator measurableSet_Icc]
  congr 2 with ξ
  by_cases h : ξ ∈ Icc (-1 : ℝ) 1 <;> simp [h]

/-! ### Conjugation with unitary operators -/

/-- Conjugation with a linear isometric equivalence is multiplicative (three factors). -/
private theorem conj_comp_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (A B C : E →L[ℂ] E) :
    (U.symm : E →L[ℂ] E) ∘L (A ∘L B ∘L C) ∘L (U : E →L[ℂ] E) =
      ((U.symm : E →L[ℂ] E) ∘L A ∘L (U : E →L[ℂ] E)) ∘L
        ((U.symm : E →L[ℂ] E) ∘L B ∘L (U : E →L[ℂ] E)) ∘L
          ((U.symm : E →L[ℂ] E) ∘L C ∘L (U : E →L[ℂ] E)) := by
  ext1 f
  simp

/-- Conjugation with a linear isometric equivalence is multiplicative (two factors). -/
private theorem conj_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (A B : E →L[ℂ] E) :
    (U.symm : E →L[ℂ] E) ∘L (A ∘L B) ∘L (U : E →L[ℂ] E) =
      ((U.symm : E →L[ℂ] E) ∘L A ∘L (U : E →L[ℂ] E)) ∘L
        ((U.symm : E →L[ℂ] E) ∘L B ∘L (U : E →L[ℂ] E)) := by
  ext1 f
  simp

/-- Conjugation with a linear isometric equivalence does not change the Schatten norms. -/
private theorem eSchattenNorm_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (X : E →L[ℂ] E) (p : ℝ≥0∞) :
    ((U.symm : E →L[ℂ] E) ∘L X ∘L (U : E →L[ℂ] E)).eSchattenNorm p = X.eSchattenNorm p := by
  rw [ContinuousLinearMap.eSchattenNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.eSchattenNorm_comp_linearIsometryEquiv]

/-! ### Translations: (4.127)-(4.128) -/

/-- Conjugation with the translation `U_a f = f (· - a)` maps `Op_l(φ ⊗ χ)` to
`Op_l(φ (· + a) ⊗ χ)`: `U_a* Op_l(φ ⊗ χ) U_a = Op_l(φ (· + a) ⊗ χ)`. -/
theorem translateₗᵢ_symm_comp_pseudoDiffOp_comp_translateₗᵢ (a l : ℝ) (hφ : MemLp φ ∞ volume)
    (hχ : MemLp χ ∞ volume) (hφ' : MemLp (fun x ↦ φ (x + a)) ∞ volume) :
    ((Lp.translateₗᵢ a).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        pseudoDiffOp l hφ hχ ∘L
        (Lp.translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      pseudoDiffOp l hφ' hχ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change (Lp.translateₗᵢ a).symm (Lp.mulCLM φ hφ (Lp.fourierMultiplierCLM _ _
    (Lp.translateₗᵢ a f))) = Lp.mulCLM _ hφ' (Lp.fourierMultiplierCLM _ _ f)
  rw [← Lp.translateₗᵢ_fourierMultiplierCLM, Lp.translateₗᵢ_symm_mulCLM_translateₗᵢ]

/-- Conjugation with a translation does not change the projections `P_{Ω,l}`. -/
theorem translateₗᵢ_symm_comp_pseudoDiffProj_comp_translateₗᵢ (a l : ℝ) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) :
    ((Lp.translateₗᵢ a).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        pseudoDiffProj l hΩ ∘L
        (Lp.translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      pseudoDiffProj l hΩ :=
  translateₗᵢ_symm_comp_pseudoDiffOp_comp_translateₗᵢ a l _ _ (memLp_top_const 1)

/-- Conjugation with the translation `U_a` maps the multiplication by `1_S` to the
multiplication by `1_T`, where `T = S - a`. -/
private theorem translateₗᵢ_symm_comp_indicatorCLM_comp_translateₗᵢ (a : ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : ∀ x, x + a ∈ S ↔ x ∈ T) :
    ((Lp.translateₗᵢ a).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        Lp.indicatorCLM ℂ 2 volume hS ∘L
        (Lp.translateₗᵢ a : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume hT := by
  rw [← Lp.mulCLM_indicator hS, ← Lp.mulCLM_indicator hT,
    Lp.translateₗᵢ_symm_comp_mulCLM_comp_translateₗᵢ]
  refine Lp.mulCLM_congr_ae _ _ (.of_forall fun x ↦ ?_)
  by_cases h : x ∈ T
  · simp [h, (hST x).2 h]
  · simp [h, mt (hST x).1 h]

/-- **(4.127)-(4.128)**: conjugation with the translation `U_n f = f (· - n)` maps the operator
`1_{[n,n+1]} Op_l(a_l) 1_{[n,n+1]ᶜ}` of (4.127) to the operator
`1_{[0,1]} Op_l(a_l^{(n)}) 1_{[0,1]ᶜ}` of (4.128), where
`a_l^{(n)} (x, ξ) = a_l (x + n, ξ) = f_l (x + n) 1_{[-1,1]} (ξ)`. -/
theorem translateₗᵢ_symm_comp_indicatorCLM_comp_pseudoDiffOp_comp_translateₗᵢ (l n : ℝ)
    (ha : MemLp (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ∞ volume)
    (han : MemLp (fun x ↦ ((smoothedIndicator l (x + n) : ℝ) : ℂ)) ∞ volume)
    (h₁ : MemLp ((Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) ∞ volume) :
    ((Lp.translateₗᵢ n).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc n (n + 1))) ∘L
          pseudoDiffOp l ha h₁ ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Icc : MeasurableSet (Icc n (n + 1))).compl) ∘L
        (Lp.translateₗᵢ n : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) ∘L
        pseudoDiffOp l han h₁ ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).compl := by
  have hS₁ : ∀ x : ℝ, x + n ∈ Icc n (n + 1) ↔ x ∈ Icc 0 1 := fun x ↦ by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hS₂ : ∀ x : ℝ, x + n ∈ (Icc n (n + 1))ᶜ ↔ x ∈ (Icc 0 1)ᶜ := fun x ↦ by
    rw [mem_compl_iff, mem_compl_iff, hS₁]
  rw [conj_comp_comp, translateₗᵢ_symm_comp_indicatorCLM_comp_translateₗᵢ n _ _ hS₁,
    translateₗᵢ_symm_comp_pseudoDiffOp_comp_translateₗᵢ n l _ _ han,
    translateₗᵢ_symm_comp_indicatorCLM_comp_translateₗᵢ n _ _ hS₂]

/-- **(4.127)-(4.128)**: the operators `1_{[n,n+1]} Op_l(a_l) 1_{[n,n+1]ᶜ}` and
`1_{[0,1]} Op_l(a_l^{(n)}) 1_{[0,1]ᶜ}` are unitarily equivalent, hence have the same Schatten
norms. -/
theorem eSchattenNorm_indicatorCLM_comp_pseudoDiffOp_translate (l n : ℝ)
    (ha : MemLp (fun x ↦ ((smoothedIndicator l x : ℝ) : ℂ)) ∞ volume)
    (han : MemLp (fun x ↦ ((smoothedIndicator l (x + n) : ℝ) : ℂ)) ∞ volume)
    (h₁ : MemLp ((Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) ∞ volume) (p : ℝ≥0∞) :
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc n (n + 1))) ∘L
        pseudoDiffOp l ha h₁ ∘L
        Lp.indicatorCLM ℂ 2 volume
          (measurableSet_Icc : MeasurableSet (Icc n (n + 1))).compl).eSchattenNorm p =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) ∘L
        pseudoDiffOp l han h₁ ∘L
        Lp.indicatorCLM ℂ 2 volume
          (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).compl).eSchattenNorm p := by
  rw [← translateₗᵢ_symm_comp_indicatorCLM_comp_pseudoDiffOp_comp_translateₗᵢ l n ha han h₁,
    eSchattenNorm_conj]

/-! ### Localization in space: (4.129)-(4.130) -/

/-- The operator `1_S Op_l(φ ⊗ χ)` only depends on the values of `φ` on `S`. -/
theorem indicatorCLM_comp_pseudoDiffOp_congr (l : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hφ : MemLp φ ∞ volume) (hφ' : MemLp φ' ∞ volume) (hχ : MemLp χ ∞ volume)
    (h : ∀ x ∈ S, φ x = φ' x) :
    Lp.indicatorCLM ℂ 2 volume hS ∘L pseudoDiffOp l hφ hχ =
      Lp.indicatorCLM ℂ 2 volume hS ∘L pseudoDiffOp l hφ' hχ := by
  rw [pseudoDiffOp, pseudoDiffOp, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, ← Lp.mulCLM_indicator hS, Lp.mulCLM_comp_mulCLM,
    Lp.mulCLM_comp_mulCLM]
  congr 1
  refine Lp.mulCLM_congr_ae _ _ (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp [hx, h x hx]
  · simp [hx]

/-- **Equation (4.129)**: if `l > 0`, `ψ = 1` on `[0, 1]` and `χ = 1` on `[-1, 1]`, then
`1_{[0,1]} Op_l(a_l^{(n)}) 1_{[0,1]ᶜ} = 1_{[0,1]} Op_l(b_l^{(n)}) P_{(-1,1),l} 1_{[0,1]ᶜ}`, where
`b_l^{(n)} (x, ξ) = ψ (x) f_l (x + n) χ (ξ)` is the symbol (4.130). -/
theorem indicatorCLM_comp_pseudoDiffOp_eq_comp_pseudoDiffProj_Ioo {l : ℝ} (hl : 0 < l) (n : ℝ)
    {ψ : ℝ → ℝ} (hψ₁ : ∀ x ∈ Icc (0 : ℝ) 1, ψ x = 1) (hχ : MemLp χ ∞ volume)
    (hχ₁ : ∀ ξ ∈ Icc (-1 : ℝ) 1, χ ξ = 1)
    (han : MemLp (fun x ↦ ((smoothedIndicator l (x + n) : ℝ) : ℂ)) ∞ volume)
    (hb : MemLp (fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ)) ∞ volume)
    (h₁ : MemLp ((Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ)) ∞ volume) :
    Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) ∘L
        pseudoDiffOp l han h₁ ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).compl =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) ∘L
        (pseudoDiffOp l hb hχ ∘L
          pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).compl := by
  have hae : (Ioo (-1 : ℝ) 1).indicator χ =ᵐ[volume] (Icc (-1 : ℝ) 1).indicator 1 := by
    filter_upwards [(Ioo_ae_eq_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)).mem_iff] with ξ hξ
    by_cases h : ξ ∈ Icc (-1 : ℝ) 1
    · simp [h, hξ.2 h, hχ₁ ξ h]
    · simp [h, mt hξ.1 h]
  rw [pseudoDiffOp_comp_pseudoDiffProj, pseudoDiffOp_congr_ae hl.ne' hb hb _ h₁ (.refl _ _) hae,
    ← ContinuousLinearMap.comp_assoc,
    indicatorCLM_comp_pseudoDiffOp_congr l measurableSet_Icc han hb _ fun x hx ↦ ?_,
    ContinuousLinearMap.comp_assoc]
  rw [hψ₁ x hx, one_mul]

/-! ### The decompositions (4.131)-(4.132) -/

/-- **Estimate (4.131)**, with the factor `2` of the `q`-triangle inequality for two arbitrary
operators: the quasi-norm of `1_{[0,1]} W 1_{[0,1]ᶜ}` is controlled by the quasi-norms of
`1_{[0,∞)} W 1_{(-∞,0)}` and `1_{(-∞,1]} W 1_{(1,∞)}`. -/
theorem eSchattenNorm_rpow_indicatorCLM_Icc_zero_one_comp_comp_compl_le
    (W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) ∘L W ∘L
        Lp.indicatorCLM ℂ 2 volume
          (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).compl).eSchattenNorm p ^ p.toReal ≤
      2 * ((Lp.indicatorCLM ℂ 2 volume (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) ∘L W ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))).eSchattenNorm p ^ p.toReal +
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ))) ∘L W ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))).eSchattenNorm p ^ p.toReal) := by
  have h := eSchattenNorm_rpow_indicatorCLM_Icc_comp_comp_compl_le W zero_le_one hp₀ hp
  have e₁ : (Lp.indicatorCLM ℂ 2 volume (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) :=
    Lp.indicatorCLM_congr_set ℂ _ _ Ioi_ae_eq_Ici
  have e₂ : (Lp.indicatorCLM ℂ 2 volume
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))).compl :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) := by
    refine Lp.indicatorCLM_congr_set ℂ _ _ ?_
    rw [compl_Ioi]
    exact Iio_ae_eq_Iic.symm
  have e₃ : (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iio : MeasurableSet (Iio (1 : ℝ))) :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ))) :=
    Lp.indicatorCLM_congr_set ℂ _ _ Iio_ae_eq_Iic
  have e₄ : (Lp.indicatorCLM ℂ 2 volume
      (measurableSet_Iio : MeasurableSet (Iio (1 : ℝ))).compl :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ))) := by
    refine Lp.indicatorCLM_congr_set ℂ _ _ ?_
    rw [compl_Iio]
    exact Ioi_ae_eq_Ici.symm
  rwa [e₁, e₂, e₃, e₄] at h

/-- The decomposition `1_{(-1,1)} = 1_{(-∞,1)} - 1_{(-∞,-1]}` of (4.132). -/
private theorem indicator_Ioo_eq_sub (t : ℝ) :
    (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) t =
      (Iio (1 : ℝ)).indicator 1 t - (Iic (-1 : ℝ)).indicator 1 t := by
  rcases le_or_gt t (-1) with h | h
  · have h₁ : t ∉ Ioo (-1 : ℝ) 1 := fun h' ↦ (not_lt.2 h) h'.1
    have h₂ : t ∈ Iio (1 : ℝ) := by
      rw [mem_Iio]
      linarith
    have h₃ : t ∈ Iic (-1 : ℝ) := h
    rw [indicator_of_notMem h₁, indicator_of_mem h₂, indicator_of_mem h₃, sub_self]
  · rcases lt_or_ge t 1 with h' | h'
    · have h₃ : t ∉ Iic (-1 : ℝ) := not_le.2 h
      rw [indicator_of_mem (⟨h, h'⟩ : t ∈ Ioo (-1 : ℝ) 1),
        indicator_of_mem (h' : t ∈ Iio (1 : ℝ)), indicator_of_notMem h₃, sub_zero]
    · have h₁ : t ∉ Ioo (-1 : ℝ) 1 := fun h'' ↦ (not_lt.2 h') h''.2
      have h₂ : t ∉ Iio (1 : ℝ) := not_lt.2 h'
      have h₃ : t ∉ Iic (-1 : ℝ) := not_le.2 h
      rw [indicator_of_notMem h₁, indicator_of_notMem h₂, indicator_of_notMem h₃, sub_zero]

/-- The decomposition `1_{(-1,1)} = 1_{(-∞,1)} - 1_{(-∞,-1]}` used in (4.132), for the
projections: `P_{(-1,1),l} = P_{(-∞,1),l} - P_{(-∞,-1],l}`. -/
theorem pseudoDiffProj_Ioo_eq_sub (l : ℝ) :
    pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1)) =
      pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (1 : ℝ))) -
        pseudoDiffProj l (measurableSet_Iic : MeasurableSet (Iic (-1 : ℝ))) := by
  rw [pseudoDiffProj_eq_fourierMultiplierCLM, pseudoDiffProj_eq_fourierMultiplierCLM,
    pseudoDiffProj_eq_fourierMultiplierCLM, ← Lp.fourierMultiplierCLM_sub]
  exact Lp.fourierMultiplierCLM_congr_ae _ _
    (.of_forall fun ξ ↦ indicator_Ioo_eq_sub (2 * π / l * ξ))

/-- **Estimate (4.132)**, with the factor `2` of the `q`-triangle inequality for two arbitrary
operators: `‖1_S A P_{(-1,1),l} 1_T‖_p^p ≤
2 (‖1_S A P_{(-∞,1),l} 1_T‖_p^p + ‖1_S A P_{(-∞,-1],l} 1_T‖_p^p)`. -/
theorem eSchattenNorm_rpow_indicatorCLM_comp_pseudoDiffProj_Ioo_le
    (A : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (l : ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L
        (A ∘L pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
        Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p ^ p.toReal ≤
      2 * ((Lp.indicatorCLM ℂ 2 volume hS ∘L
          (A ∘L pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (1 : ℝ)))) ∘L
          Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p ^ p.toReal +
        (Lp.indicatorCLM ℂ 2 volume hS ∘L
          (A ∘L pseudoDiffProj l (measurableSet_Iic : MeasurableSet (Iic (-1 : ℝ)))) ∘L
          Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p ^ p.toReal) := by
  rw [pseudoDiffProj_Ioo_eq_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, sub_eq_add_neg]
  refine (ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul _ _ hp₀ hp).trans ?_
  rw [ContinuousLinearMap.eSchattenNorm_neg]

/-! ### Modulations: (4.133)-(4.135) -/

/-- The operator `Ũ_η` of (4.133), the multiplication by `x ↦ exp (i η x)`, is the modulation
`modulateₗᵢ (η / 2π)` in the normalization of mathlib. -/
theorem modulationUnitary_eq_modulateₗᵢ (η : ℝ) :
    modulationUnitary η = Lp.modulateₗᵢ (η / (2 * π)) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [modulationUnitary_ae_eq η f, Lp.coeFn_modulateₗᵢ (η / (2 * π)) f] with x h₁ h₂
  rw [h₁, h₂, Real.fourierChar_apply]
  congr 2
  push_cast
  field_simp

/-- The modulations `Ũ_η` commute with the multiplication operators by indicator functions. -/
private theorem modulationUnitary_symm_comp_indicatorCLM_comp_modulationUnitary (η : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ((modulationUnitary η).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        Lp.indicatorCLM ℂ 2 volume hS ∘L
        (modulationUnitary η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume hS := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change (modulationUnitary η).symm (Lp.indicatorCLM ℂ 2 volume hS (modulationUnitary η f)) = _
  rw [← modulationUnitary_indicatorCLM, LinearIsometryEquiv.symm_apply_apply]

/-- **Conjugation with `Ũ_η`**, see (4.133)-(4.135): if `l ≠ 0` and `η = l s`, then
`Ũ_η* Op_l(φ ⊗ χ) Ũ_η = Op_l(φ ⊗ χ (· + s))`. -/
theorem modulationUnitary_symm_comp_pseudoDiffOp_comp_modulationUnitary {l : ℝ} (hl : l ≠ 0)
    {η s : ℝ} (hs : η = l * s) (hφ : MemLp φ ∞ volume) (hχ : MemLp χ ∞ volume)
    (hχ' : MemLp (fun ξ ↦ χ (ξ + s)) ∞ volume) :
    ((modulationUnitary η).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        pseudoDiffOp l hφ hχ ∘L
        (modulationUnitary η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      pseudoDiffOp l hφ hχ' := by
  rw [modulationUnitary_eq_modulateₗᵢ]
  set ν : ℝ := η / (2 * π) with hν
  have he : MemLp (fun x ↦ (𝐞 (-ν * x) : ℂ)) ∞ volume :=
    memLp_top_of_bound (continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_const_mul (-ν)))).aestronglyMeasurable 1
      (.of_forall fun _ ↦ (Circle.norm_coe _).le)
  have hcomm : ∀ g, (Lp.modulateₗᵢ ν).symm (Lp.mulCLM φ hφ g) =
      Lp.mulCLM φ hφ ((Lp.modulateₗᵢ ν).symm g) := fun g ↦ by
    rw [Lp.modulateₗᵢ_symm, Lp.modulateₗᵢ_apply _ he, Lp.modulateₗᵢ_apply _ he]
    exact DFunLike.congr_fun (Lp.commute_mulCLM he hφ).eq g
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change (Lp.modulateₗᵢ ν).symm (Lp.mulCLM φ hφ (Lp.fourierMultiplierCLM _ _
    (Lp.modulateₗᵢ ν f))) = Lp.mulCLM φ hφ (Lp.fourierMultiplierCLM _ _ f)
  rw [hcomm, Lp.modulateₗᵢ_symm_fourierMultiplierCLM_modulateₗᵢ]
  congr 2
  refine Lp.fourierMultiplierCLM_congr_ae _ _ (.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1
  rw [hν, hs]
  field_simp

/-- **Conjugation of the projections with `Ũ_η`**: if `l ≠ 0` and `η = l s`, then
`Ũ_η* P_{Ω,l} Ũ_η = P_{Ω',l}` for `Ω' = Ω - s`. -/
theorem modulationUnitary_symm_comp_pseudoDiffProj_comp_modulationUnitary {l : ℝ} (hl : l ≠ 0)
    {η s : ℝ} (hs : η = l * s) {Ω Ω' : Set ℝ} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω')
    (hΩΩ' : ∀ ξ, ξ + s ∈ Ω ↔ ξ ∈ Ω') :
    ((modulationUnitary η).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        pseudoDiffProj l hΩ ∘L
        (modulationUnitary η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      pseudoDiffProj l hΩ' := by
  rw [pseudoDiffProj, modulationUnitary_symm_comp_pseudoDiffOp_comp_modulationUnitary hl hs _ _
    ((memLp_top_indicator_one hΩ).comp_measurePreserving (measurePreserving_add_right volume s)),
    pseudoDiffProj]
  refine pseudoDiffOp_congr_ae hl _ _ _ _ (.refl _ _) (.of_forall fun ξ ↦ ?_)
  by_cases h : ξ ∈ Ω'
  · simp [h, (hΩΩ' ξ).2 h]
  · simp [h, mt (hΩΩ' ξ).1 h]

/-- **Equation (4.134)**: for `l ≠ 0`, conjugation with `Ũ_l` maps `Op_l(φ ⊗ χ) P_{(-∞,1),l}` to
`Op_l(φ ⊗ χ (· + 1)) P_{(-∞,0),l}`. For the symbol `b_l^{(n)}` of (4.130) this is
`Ũ_l* Op_l(b_l^{(n)}) P_{(-∞,1),l} Ũ_l = Op_l(c_l^{(n)}) P_{(-∞,0),l}` with the symbol
`c_l^{(n)} (x, ξ) = b_l^{(n)} (x, ξ + 1)` of (4.135). -/
theorem modulationUnitary_symm_comp_pseudoDiffOp_comp_pseudoDiffProj_Iio {l : ℝ} (hl : l ≠ 0)
    (hφ : MemLp φ ∞ volume) (hχ : MemLp χ ∞ volume)
    (hχ' : MemLp (fun ξ ↦ χ (ξ + 1)) ∞ volume) :
    ((modulationUnitary l).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        (pseudoDiffOp l hφ hχ ∘L
          pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (1 : ℝ)))) ∘L
        (modulationUnitary l : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      pseudoDiffOp l hφ hχ' ∘L
        pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) := by
  rw [conj_comp, modulationUnitary_symm_comp_pseudoDiffOp_comp_modulationUnitary hl
    (mul_one l).symm hφ hχ hχ', modulationUnitary_symm_comp_pseudoDiffProj_comp_modulationUnitary
    hl (mul_one l).symm _ _ fun ξ ↦ ?_]
  simp only [mem_Iio]
  constructor <;> intro h <;> linarith

/-- The conjugation for the second term of (4.132): for `l ≠ 0`, conjugation with `Ũ_{-l}` maps
`Op_l(φ ⊗ χ) P_{(-∞,-1],l}` to `Op_l(φ ⊗ χ (· - 1)) P_{(-∞,0],l}`. -/
theorem modulationUnitary_symm_comp_pseudoDiffOp_comp_pseudoDiffProj_Iic {l : ℝ} (hl : l ≠ 0)
    (hφ : MemLp φ ∞ volume) (hχ : MemLp χ ∞ volume)
    (hχ' : MemLp (fun ξ ↦ χ (ξ + -1)) ∞ volume) :
    ((modulationUnitary (-l)).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        (pseudoDiffOp l hφ hχ ∘L
          pseudoDiffProj l (measurableSet_Iic : MeasurableSet (Iic (-1 : ℝ)))) ∘L
        (modulationUnitary (-l) :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      pseudoDiffOp l hφ hχ' ∘L
        pseudoDiffProj l (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) := by
  have hs : -l = l * -1 := by ring
  rw [conj_comp, modulationUnitary_symm_comp_pseudoDiffOp_comp_modulationUnitary hl hs hφ hχ hχ',
    modulationUnitary_symm_comp_pseudoDiffProj_comp_modulationUnitary hl hs _ _ fun ξ ↦ ?_]
  simp only [mem_Iic]
  constructor <;> intro h <;> linarith

/-- The modulations `Ũ_η` do not change the Schatten norms of the operators `1_S W 1_T`: if
`Ũ_η* W Ũ_η = W'`, then `‖1_S W' 1_T‖_p = ‖1_S W 1_T‖_p`. -/
theorem eSchattenNorm_indicatorCLM_comp_comp_of_modulation (η : ℝ)
    {W W' : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hW : ((modulationUnitary η).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L W ∘L
        (modulationUnitary η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      W')
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (p : ℝ≥0∞) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L W' ∘L Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p =
      (Lp.indicatorCLM ℂ 2 volume hS ∘L W ∘L Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p := by
  rw [← hW, ← eSchattenNorm_conj (modulationUnitary η)
      (Lp.indicatorCLM ℂ 2 volume hS ∘L W ∘L Lp.indicatorCLM ℂ 2 volume hT), conj_comp_comp,
    modulationUnitary_symm_comp_indicatorCLM_comp_modulationUnitary,
    modulationUnitary_symm_comp_indicatorCLM_comp_modulationUnitary]

/-! ### The theorem of Sobolev in operator form -/

/-- **[Sob14, Theorem 4.6]** (statement) in the operator form in which it is used in (4.136): in
dimension `d = 1`, for symbols of product form `a (x, ξ) = φ (x) χ (ξ)`, for every `q ∈ (0, 1]`
there is a constant `C` such that
`‖1_Λ Op_α(φ ⊗ χ) P_{Ω,α} 1_{Λᶜ}‖_q ≤ C (log (α ℓ ρ)) ^ (1 / q) N(φ; ℓ) N(χ; ρ)` whenever `Λ` and
`Ω` are half-lines `(-∞, 0)` or `(0, ∞)`, the supports of `φ` and `χ` are contained in open balls
of radii `ℓ` and `ρ`, and `α ℓ ρ ≥ 2`. The hypotheses and the right-hand side are those of
`EnhancedAreaLaws.SobolevSchattenBound`, to which this proposition is equivalent, see
`EnhancedAreaLaws.sobolevSchattenBound_iff_sobolevSchattenBoundOp`. -/
def SobolevSchattenBoundOp : Prop :=
  ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ C : ℝ≥0, ∀ (α ℓ ρ u μ : ℝ) (φ χ : ℝ → ℂ), 0 < ℓ → 0 < ρ →
    2 ≤ α * ℓ * ρ → ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) φ → ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) χ →
    tsupport φ ⊆ Metric.ball u ℓ → tsupport χ ⊆ Metric.ball μ ρ →
    ∀ (Λ Ω : Set ℝ) (hΛ : MeasurableSet Λ) (hΩ : MeasurableSet Ω), (Λ = Iio 0 ∨ Λ = Ioi 0) →
    (Ω = Iio 0 ∨ Ω = Ioi 0) → ∀ (hφ : MemLp φ ∞ volume) (hχ : MemLp χ ∞ volume),
      (Lp.indicatorCLM ℂ 2 volume hΛ ∘L (pseudoDiffOp α hφ hχ ∘L pseudoDiffProj α hΩ) ∘L
          Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ≤
        C * ENNReal.ofReal (Real.log (α * ℓ * ρ)) ^ (1 / q) * symbolNorm (⌈1 / q⌉₊ + 1) ℓ φ *
          symbolNorm (⌈2 / q⌉₊ + 1) ρ χ

/-- A function whose support is contained in a ball has compact support. -/
private theorem hasCompactSupport_of_tsupport_subset_ball {f : ℝ → ℂ} {u r : ℝ}
    (h : tsupport f ⊆ Metric.ball u r) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_closedBall u r) (isClosed_tsupport f)
    (h.trans Metric.ball_subset_closedBall)

private theorem pos_of_two_le_mul {α ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 < ρ) (h : 2 ≤ α * ℓ * ρ) :
    0 < α := by
  nlinarith [mul_pos hℓ hρ]

/-- The hypothesis `SobolevSchattenBound`, which is stated for the integral operators with the
kernels `φ (x) h_{α,Ω,χ} (x - y)`, is equivalent to its operator form `SobolevSchattenBoundOp`,
which is stated for the operators `Op_α(φ ⊗ χ) P_{Ω,α}`. -/
theorem sobolevSchattenBound_iff_sobolevSchattenBoundOp :
    SobolevSchattenBound ↔ SobolevSchattenBoundOp := by
  constructor
  · intro h q hq hq1
    obtain ⟨C, hC⟩ := h q hq hq1
    refine ⟨C, fun α ℓ ρ u μ φ χ hℓ hρ hαℓρ hφc hχc hφs hχs Λ Ω hΛ hΩ hΛ' hΩ' hφ hχ ↦ ?_⟩
    have hα := pos_of_two_le_mul hℓ hρ hαℓρ
    have hφcs := hasCompactSupport_of_tsupport_subset_ball hφs
    have hχcs := hasCompactSupport_of_tsupport_subset_ball hχs
    have hφ₂ : MemLp φ 2 volume := hφc.continuous.memLp_of_hasCompactSupport hφcs
    have hh : MemLp (multiplierKernel α Ω χ) 2 volume :=
      memLp_multiplierKernel_of_hasCompactSupport hα.ne' hΩ hχc.continuous hχcs
    rw [pseudoDiffOp_comp_pseudoDiffProj_eq_leftConvolutionOperator hα hφ hφ₂ hχ hΩ
      (hχc.continuous.integrable_of_hasCompactSupport hχcs).integrableOn hh]
    exact hC α ℓ ρ u μ φ χ hℓ hρ hαℓρ hφc hχc hφs hχs Λ Ω hΛ hΛ' hΩ' hφ₂ hh
  · intro h q hq hq1
    obtain ⟨C, hC⟩ := h q hq hq1
    refine ⟨C, fun α ℓ ρ u μ φ χ hℓ hρ hαℓρ hφc hχc hφs hχs Λ Ω hΛ hΛ' hΩ' hφ₂ hh ↦ ?_⟩
    have hα := pos_of_two_le_mul hℓ hρ hαℓρ
    have hφcs := hasCompactSupport_of_tsupport_subset_ball hφs
    have hχcs := hasCompactSupport_of_tsupport_subset_ball hχs
    have hΩ : MeasurableSet Ω := by
      rcases hΩ' with rfl | rfl
      · exact measurableSet_Iio
      · exact measurableSet_Ioi
    have hφ : MemLp φ ∞ volume := hφc.continuous.memLp_top_of_hasCompactSupport hφcs volume
    have hχ : MemLp χ ∞ volume := hχc.continuous.memLp_top_of_hasCompactSupport hχcs volume
    rw [← pseudoDiffOp_comp_pseudoDiffProj_eq_leftConvolutionOperator hα hφ hφ₂ hχ hΩ
      (hχc.continuous.integrable_of_hasCompactSupport hχcs).integrableOn hh]
    exact hC α ℓ ρ u μ φ χ hℓ hρ hαℓρ hφc hχc hφs hχs Λ Ω hΛ hΩ hΛ' hΩ' hφ hχ

/-! ### Application of the theorem of Sobolev: (4.132)-(4.136) -/

/-- The operators `1_S W 1_T` only depend on the sets `S` and `T` up to null sets. -/
private theorem indicatorCLM_comp_comp_congr_ae {S T S' T' : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hS' : MeasurableSet S') (hT' : MeasurableSet T')
    (hSS' : S =ᵐ[volume] S') (hTT' : T =ᵐ[volume] T')
    (W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.indicatorCLM ℂ 2 volume hS ∘L W ∘L Lp.indicatorCLM ℂ 2 volume hT =
      Lp.indicatorCLM ℂ 2 volume hS' ∘L W ∘L Lp.indicatorCLM ℂ 2 volume hT' := by
  rw [Lp.indicatorCLM_congr_set ℂ hS hS' hSS', Lp.indicatorCLM_congr_set ℂ hT hT' hTT']

/-- Application of `SobolevSchattenBoundOp` with the parameters `α = l`, `ℓ = 1` and `ρ = 3`, the
first inequality of (4.136): for a fixed function `χ` with support in `(-3, 3)` there is a
constant `C` such that `‖1_S Op_l(φ ⊗ χ) P_{Ω,l} 1_T‖_q^q ≤ C log l N(φ; 1)^q` for all `l ≥ 2`,
all functions `φ` with support in a ball of radius `1`, and all sets `S`, `T`, `Ω` which are, up
to null sets, the half-lines `S = (0, ∞)`, `T = (-∞, 0)` or `S = (-∞, 0)`, `T = (0, ∞)`, and
`Ω = (-∞, 0)`. -/
theorem SobolevSchattenBoundOp.exists_forall_eSchattenNorm_rpow_le (h : SobolevSchattenBoundOp)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {χ : ℝ → ℂ} (hχ : ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 3) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (l u : ℝ) (φ : ℝ → ℂ), 2 ≤ l → ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) φ →
      tsupport φ ⊆ Metric.ball u 1 →
      ∀ (S T Ω : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω),
      ((S =ᵐ[volume] Ioi 0 ∧ T =ᵐ[volume] Iio 0) ∨ (S =ᵐ[volume] Iio 0 ∧ T =ᵐ[volume] Ioi 0)) →
      Ω =ᵐ[volume] Iio 0 → ∀ (hφ : MemLp φ ∞ volume) (hχ' : MemLp χ ∞ volume),
        (Lp.indicatorCLM ℂ 2 volume hS ∘L (pseudoDiffOp l hφ hχ' ∘L pseudoDiffProj l hΩ) ∘L
            Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
          C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q := by
  obtain ⟨C₀, hC₀⟩ := h q hq hq1
  have hK : symbolNorm (⌈2 / q⌉₊ + 1) 3 χ < ∞ :=
    symbolNorm_lt_top hχ (hasCompactSupport_of_tsupport_subset_ball hχs)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set c : ℝ := 1 + Real.log 3 / Real.log 2 with hc
  have hc₀ : 0 ≤ c := by positivity
  refine ⟨C₀ ^ q * ENNReal.ofReal c * symbolNorm (⌈2 / q⌉₊ + 1) 3 χ ^ q,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg hq.le hK.ne),
    fun l u φ hl hφc hφs S T Ω hS hT hΩ hST hΩ' hφ hχ' ↦ ?_⟩
  rw [pseudoDiffProj_congr_ae (by linarith) hΩ measurableSet_Iio hΩ']
  obtain ⟨Λ, hΛ, hΛ', hSΛ, hTΛ⟩ : ∃ Λ : Set ℝ, MeasurableSet Λ ∧ (Λ = Iio 0 ∨ Λ = Ioi 0) ∧
      S =ᵐ[volume] Λ ∧ T =ᵐ[volume] Λᶜ := by
    rcases hST with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨Ioi 0, measurableSet_Ioi, Or.inr rfl, h₁, h₂.trans ?_⟩
      rw [compl_Ioi]
      exact Iio_ae_eq_Iic
    · refine ⟨Iio 0, measurableSet_Iio, Or.inl rfl, h₁, h₂.trans ?_⟩
      rw [compl_Iio]
      exact Ioi_ae_eq_Ici
  rw [indicatorCLM_comp_comp_congr_ae hS hT hΛ hΛ.compl hSΛ hTΛ]
  have key := hC₀ l 1 3 u 0 φ χ one_pos three_pos (by linarith) hφc hχ hφs hχs Λ (Iio 0) hΛ
    measurableSet_Iio hΛ' (Or.inl rfl) hφ hχ'
  have hlog : Real.log (l * 1 * 3) ≤ c * Real.log l := by
    rw [mul_one, Real.log_mul (by linarith) (by norm_num), hc, add_mul, one_mul,
      div_mul_eq_mul_div, add_le_add_iff_left, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hl) hlog3
  calc (Lp.indicatorCLM ℂ 2 volume hΛ ∘L (pseudoDiffOp l hφ hχ' ∘L
        pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))) ∘L
        Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q
    _ ≤ (C₀ * ENNReal.ofReal (Real.log (l * 1 * 3)) ^ (1 / q) *
          symbolNorm (⌈1 / q⌉₊ + 1) 1 φ * symbolNorm (⌈2 / q⌉₊ + 1) 3 χ) ^ q :=
      ENNReal.rpow_le_rpow key hq.le
    _ = C₀ ^ q * ENNReal.ofReal (Real.log (l * 1 * 3)) *
          symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q * symbolNorm (⌈2 / q⌉₊ + 1) 3 χ ^ q := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
        ENNReal.rpow_one]
    _ ≤ C₀ ^ q * ENNReal.ofReal (c * Real.log l) *
          symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q * symbolNorm (⌈2 / q⌉₊ + 1) 3 χ ^ q := by
      gcongr
    _ = C₀ ^ q * ENNReal.ofReal c * symbolNorm (⌈2 / q⌉₊ + 1) 3 χ ^ q *
          ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q := by
      rw [ENNReal.ofReal_mul hc₀]
      ring

/-- The support of the translate `χ (· + s)` of a function `χ` with support in `B_r(0)` is
contained in `B_{r + |s|}(0)`. -/
private theorem tsupport_comp_add_right_subset {χ : ℝ → ℂ} {r : ℝ}
    (hχs : tsupport χ ⊆ Metric.ball 0 r) (s : ℝ) :
    tsupport (fun ξ ↦ χ (ξ + s)) ⊆ Metric.ball 0 (r + |s|) := fun ξ hξ ↦ by
  have h₁ : ξ + s ∈ tsupport χ :=
    Set.ext_iff.1 (tsupport_comp_eq_preimage χ (Homeomorph.addRight s)) ξ |>.1 hξ
  have h₂ := hχs h₁
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h₂ ⊢
  calc |ξ| = |(ξ + s) - s| := by rw [add_sub_cancel_right]
    _ ≤ |ξ + s| + |s| := abs_sub _ _
    _ < r + |s| := by linarith

/-- **(4.132)-(4.136)**: application of `SobolevSchattenBoundOp` to the operators
`1_S Op_l(φ ⊗ χ) P_{(-1,1),l} 1_T`, for a fixed function `χ` with support in `(-2, 2)` (`ρ = 2`
before the frequency shifts by `±1`, `ρ = 3` after them), all `l ≥ 2`, all functions `φ` with
support in a ball of radius `1`, and the half-lines `S`, `T` as in
`EnhancedAreaLaws.SobolevSchattenBoundOp.exists_forall_eSchattenNorm_rpow_le`. -/
theorem SobolevSchattenBoundOp.exists_forall_eSchattenNorm_rpow_pseudoDiffProj_Ioo_le
    (h : SobolevSchattenBoundOp) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) χ) (hχs : tsupport χ ⊆ Metric.ball 0 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (l u : ℝ) (φ : ℝ → ℂ), 2 ≤ l → ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) φ →
      tsupport φ ⊆ Metric.ball u 1 →
      ∀ (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T),
      ((S =ᵐ[volume] Ioi 0 ∧ T =ᵐ[volume] Iio 0) ∨ (S =ᵐ[volume] Iio 0 ∧ T =ᵐ[volume] Ioi 0)) →
      ∀ (hφ : MemLp φ ∞ volume) (hχ' : MemLp χ ∞ volume),
        (Lp.indicatorCLM ℂ 2 volume hS ∘L (pseudoDiffOp l hφ hχ' ∘L
            pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
            Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
          C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q := by
  have hshift : ∀ s : ℝ, |s| = 1 → ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) (fun ξ ↦ χ (ξ + s)) ∧
      tsupport (fun ξ ↦ χ (ξ + s)) ⊆ Metric.ball 0 3 := fun s hs ↦ by
    refine ⟨hχ.comp (contDiff_id.add contDiff_const), ?_⟩
    have h' := tsupport_comp_add_right_subset hχs s
    rwa [hs, show (2 : ℝ) + 1 = 3 by norm_num] at h'
  have hone : |(1 : ℝ)| = 1 := abs_one
  have hneg : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  obtain ⟨C₁, hC₁, hC₁'⟩ :=
    h.exists_forall_eSchattenNorm_rpow_le hq hq1 (hshift 1 hone).1 (hshift 1 hone).2
  obtain ⟨C₂, hC₂, hC₂'⟩ :=
    h.exists_forall_eSchattenNorm_rpow_le hq hq1 (hshift (-1) hneg).1 (hshift (-1) hneg).2
  refine ⟨2 * (C₁ + C₂), ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩),
    fun l u φ hl hφc hφs S T hS hT hST hφ hχ' ↦ ?_⟩
  have hl₀ : l ≠ 0 := (show (0 : ℝ) < l by linarith).ne'
  have hχp : MemLp (fun ξ ↦ χ (ξ + 1)) ∞ volume :=
    hχ'.comp_measurePreserving (measurePreserving_add_right volume 1)
  have hχm : MemLp (fun ξ ↦ χ (ξ + -1)) ∞ volume :=
    hχ'.comp_measurePreserving (measurePreserving_add_right volume (-1))
  have h132 := eSchattenNorm_rpow_indicatorCLM_comp_pseudoDiffProj_Ioo_le (pseudoDiffOp l hφ hχ')
    l hS hT (ENNReal.ofReal_pos.2 hq).ne' (ENNReal.ofReal_le_one.2 hq1)
  rw [ENNReal.toReal_ofReal hq.le,
    ← eSchattenNorm_indicatorCLM_comp_comp_of_modulation l
      (modulationUnitary_symm_comp_pseudoDiffOp_comp_pseudoDiffProj_Iio hl₀ hφ hχ' hχp) hS hT,
    ← eSchattenNorm_indicatorCLM_comp_comp_of_modulation (-l)
      (modulationUnitary_symm_comp_pseudoDiffOp_comp_pseudoDiffProj_Iic hl₀ hφ hχ' hχm)
      hS hT] at h132
  refine h132.trans ?_
  have b₁ := hC₁' l u φ hl hφc hφs S T (Iio 0) hS hT measurableSet_Iio hST (.refl _ _) hφ hχp
  have b₂ := hC₂' l u φ hl hφc hφs S T (Iic 0) hS hT measurableSet_Iic hST Iio_ae_eq_Iic.symm
    hφ hχm
  calc 2 * ((Lp.indicatorCLM ℂ 2 volume hS ∘L (pseudoDiffOp l hφ hχp ∘L
          pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))) ∘L
          Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm (ENNReal.ofReal q) ^ q +
        (Lp.indicatorCLM ℂ 2 volume hS ∘L (pseudoDiffOp l hφ hχm ∘L
          pseudoDiffProj l (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))) ∘L
          Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm (ENNReal.ofReal q) ^ q)
    _ ≤ 2 * (C₁ * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q +
          C₂ * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q) := by
      gcongr
    _ = 2 * (C₁ + C₂) * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q := by
      ring

/-! ### Cut-off functions and the Leibniz rule -/

/-- A smooth cut-off function which is equal to `1` on `[c - r, c + r]` and vanishes outside of
`[c - R, c + R]`. -/
private theorem exists_contDiff_cutoff_ball (c : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ ψ : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k ψ) ∧ HasCompactSupport ψ ∧
      (∀ x, |x - c| ≤ r → ψ x = 1) ∧ tsupport ψ ⊆ Metric.closedBall c R := by
  let ψ : ContDiffBump c := ⟨r, R, hr, hR⟩
  refine ⟨ψ, fun k ↦ ψ.contDiff, ψ.hasCompactSupport, fun x hx ↦ ?_, ψ.tsupport_eq.subset⟩
  refine ψ.one_of_mem_closedBall ?_
  rwa [Metric.mem_closedBall, Real.dist_eq]

/-- The iterated derivatives of a function with compact support have compact support. -/
private theorem hasCompactSupport_iteratedDeriv_of_hasCompactSupport {g : ℝ → ℝ}
    (hg : HasCompactSupport g) (k : ℕ) : HasCompactSupport (iteratedDeriv k g) := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- The derivatives up to order `N` of a function of class `C^N` with compact support are
bounded by a common constant. -/
private theorem exists_forall_abs_iteratedDeriv_le {N : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ N g)
    (hc : HasCompactSupport g) : ∃ A : ℝ, ∀ k ≤ N, ∀ x, |iteratedDeriv k g x| ≤ A := by
  have h : ∀ k, ∃ A : ℝ, k ≤ N → ∀ x, |iteratedDeriv k g x| ≤ A := fun k ↦ by
    by_cases hk : k ≤ N
    · obtain ⟨A, hA⟩ := (hg.continuous_iteratedDeriv k
        (by exact_mod_cast hk)).bounded_above_of_compact_support
          (hasCompactSupport_iteratedDeriv_of_hasCompactSupport hc k)
      exact ⟨A, fun _ x ↦ by simpa only [Real.norm_eq_abs] using hA x⟩
    · exact ⟨0, fun h ↦ (hk h).elim⟩
  choose A hA using h
  refine ⟨∑ k ∈ Finset.range (N + 1), |A k|, fun k hk x ↦ (hA k hk x).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |A k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.2 hk))

/-- The support of a translate of a function. -/
private theorem mem_tsupport_comp_add_right {g : ℝ → ℂ} {s x : ℝ} :
    x ∈ tsupport (fun y ↦ g (y + s)) ↔ x + s ∈ tsupport g :=
  Set.ext_iff.1 (tsupport_comp_eq_preimage g (Homeomorph.addRight s)) x

/-- **Leibniz rule** in the form used in (4.136): the symbol norm of `x ↦ ψ (x) f_l (x + n)` with
`ℓ = 1` is bounded by a constant, which only depends on the derivatives of `ψ`, times the maximum
of the derivatives of `f_l` at the points `x + n`, `x ∈ B_1(1/2) ⊇ supp ψ`. -/
private theorem symbolNorm_cutoff_mul_le {N : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ N ψ) {A : ℝ}
    (hA : ∀ k ≤ N, ∀ x, |iteratedDeriv k ψ x| ≤ A)
    (hψs : tsupport ψ ⊆ Metric.closedBall (1 / 2) 1) (l n : ℝ) :
    symbolNorm N 1 (fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ)) ≤
      ENNReal.ofReal ((N + 1) * A * ∑ k ∈ Finset.range (N + 1), (2 * 1 : ℝ) ^ k) *
        ⨆ k ∈ Finset.range (N + 1), ⨆ x ∈ Metric.closedBall (1 / 2 : ℝ) 1,
          ‖iteratedDeriv k (smoothedIndicator l) (x + n)‖ₑ := by
  have hf : ContDiff ℝ N (fun x ↦ smoothedIndicator l (x + n)) :=
    (contDiff_smoothedIndicator l).comp (contDiff_id.add contDiff_const)
  have h := symbolNorm_ofReal_mul_le zero_le_one hψ hf hA hψs
  simp only [iteratedDeriv_comp_add_const] at h
  exact h

/-! ### Estimate (4.136) and Lemma 4.3.3 -/

/-- **Estimate (4.136)**, with the right factor `1_{(-∞,0)}` of the erratum: for cut-off
functions `ψ` with support in `B_1(1/2)` and `χ` with support in `B_2(0)` there is a constant `C`
such that, with the symbol `c_l^{(n)} (x, ξ) = ψ (x) f_l (x + n) χ (ξ + 1)` of (4.135),
`‖1_{[0,∞)} Op_l(c_l^{(n)}) P_{(-∞,0),l} 1_{(-∞,0)}‖_q^q ≤
C log l (max_{k ≤ ⌈1/q⌉ + 1} sup_{x ∈ B_1(1/2)} |f_l^(k) (x + n)|)^q` for all `l ≥ 2` and all real
`n`. -/
theorem SobolevSchattenBoundOp.exists_forall_eSchattenNorm_rpow_shifted_symbol_le
    (h : SobolevSchattenBoundOp) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) ψ) (hψs : tsupport ψ ⊆ Metric.ball (1 / 2) 1)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) χ) (hχs : tsupport χ ⊆ Metric.ball 0 2) :
    ∃ C : ℝ, ∀ l n : ℝ, 2 ≤ l →
      ∀ (hc : MemLp (fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ)) ∞ volume)
        (hχ' : MemLp (fun ξ ↦ χ (ξ + 1)) ∞ volume),
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) ∘L
            (pseudoDiffOp l hc hχ' ∘L
              pseudoDiffProj l (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))) ∘L
            Lp.indicatorCLM ℂ 2 volume
              (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))).eSchattenNorm
            (ENNReal.ofReal q) ^ q ≤
          ENNReal.ofReal (C * Real.log l) *
            (⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ x ∈ Metric.closedBall (1 / 2 : ℝ) 1,
              ‖iteratedDeriv k (smoothedIndicator l) (x + n)‖ₑ) ^ q := by
  have hχp := tsupport_comp_add_right_subset hχs 1
  rw [abs_one, show (2 : ℝ) + 1 = 3 by norm_num] at hχp
  obtain ⟨C₀, hC₀, hC₀'⟩ := h.exists_forall_eSchattenNorm_rpow_le hq hq1
    (hχ.comp (contDiff_id.add contDiff_const)) hχp
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (1 / 2 : ℝ) 1) (isClosed_tsupport ψ)
      (hψs.trans Metric.ball_subset_closedBall)
  obtain ⟨A, hA⟩ := exists_forall_abs_iteratedDeriv_le hψ hψc
  set D : ℝ := ((⌈1 / q⌉₊ + 1 : ℕ) + 1) * A *
    ∑ k ∈ Finset.range (⌈1 / q⌉₊ + 1 + 1), (2 * 1 : ℝ) ^ k
  have hfin : C₀ * ENNReal.ofReal D ^ q ≠ ∞ :=
    ENNReal.mul_ne_top hC₀ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
  refine ⟨(C₀ * ENNReal.ofReal D ^ q).toReal, fun l n hl hc hχ' ↦ ?_⟩
  have hφc : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ)
      (fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (hψ.mul ((contDiff_smoothedIndicator l).comp (contDiff_id.add contDiff_const)))
  have hφψ : tsupport (fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ)) ⊆ tsupport ψ :=
    closure_mono fun x hx hx' ↦ hx (by simp only [hx', zero_mul, Complex.ofReal_zero])
  have hN := symbolNorm_cutoff_mul_le hψ hA (hψs.trans Metric.ball_subset_closedBall) l n
  have key := hC₀' l (1 / 2) _ hl hφc (hφψ.trans hψs) (Ici 0) (Iio 0) (Iio 0) measurableSet_Ici
    measurableSet_Iio measurableSet_Iio (Or.inl ⟨Ioi_ae_eq_Ici.symm, .refl _ _⟩) (.refl _ _) hc hχ'
  refine key.trans ?_
  calc C₀ * ENNReal.ofReal (Real.log l) *
        symbolNorm (⌈1 / q⌉₊ + 1) 1 (fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ)) ^ q
    _ ≤ C₀ * ENNReal.ofReal (Real.log l) * (ENNReal.ofReal D *
          ⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ x ∈ Metric.closedBall (1 / 2 : ℝ) 1,
            ‖iteratedDeriv k (smoothedIndicator l) (x + n)‖ₑ) ^ q := by
      gcongr
    _ = ENNReal.ofReal ((C₀ * ENNReal.ofReal D ^ q).toReal * Real.log l) *
          (⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ x ∈ Metric.closedBall (1 / 2 : ℝ) 1,
            ‖iteratedDeriv k (smoothedIndicator l) (x + n)‖ₑ) ^ q := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      ring

/-- **Lemma 4.3.3** along the printed route (4.124)-(4.136), derived from the operator form
`SobolevSchattenBoundOp` of [Sob14, Theorem 4.6]: for `0 < q ≤ 1` there is a constant `C` such
that `‖1_{[n,n+1]} T_l'' 1_{[n,n+1]ᶜ}‖_q^q ≤ C log l (max_{k ≤ ⌈1/q⌉ + 1} sup_w |f_l^(k) (w)|)^q`
for all `l ≥ 2` and all real `n`, where the supremum is taken over
`w ∈ [n - 1/2, n + 3/2] = n + B_1(1/2)`. -/
theorem SobolevSchattenBoundOp.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le
    (h : SobolevSchattenBoundOp) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∀ l n : ℝ, 2 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc n (n + 1))) ∘L
          leftSineOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Icc : MeasurableSet (Icc n (n + 1))).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * Real.log l) *
          (⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ w ∈ Icc (n - 1 / 2) (n + 3 / 2),
            ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ) ^ q := by
  -- the cut-off functions `ψ` and `χ` of (4.129)
  obtain ⟨ψ, hψ, hψc, hψ₁, hψs⟩ :=
    exists_contDiff_cutoff_ball (1 / 2) (r := 1 / 2) (R := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀₁, hχ₀s⟩ :=
    exists_contDiff_cutoff_ball 0 (r := 1) (R := 3 / 2) one_pos (by norm_num)
  set χ : ℝ → ℂ := fun ξ ↦ ((χ₀ ξ : ℝ) : ℂ) with hχdef
  have hχ : ∀ k : ℕ, ContDiff ℝ k χ := fun k ↦ Complex.ofRealCLM.contDiff.comp (hχ₀ k)
  have hχc : HasCompactSupport χ := hχ₀c.comp_left Complex.ofReal_zero
  have hχ₁ : ∀ ξ ∈ Icc (-1 : ℝ) 1, χ ξ = 1 := fun ξ hξ ↦ by
    simp only [hχdef, hχ₀₁ ξ (by rw [sub_zero]; exact abs_le.2 hξ), Complex.ofReal_one]
  have hχs : tsupport χ ⊆ Metric.ball 0 2 :=
    (tsupport_comp_subset Complex.ofReal_zero χ₀).trans
      (hχ₀s.trans (Metric.closedBall_subset_ball (by norm_num)))
  have hχt : MemLp χ ∞ volume := (hχ 0).continuous.memLp_top_of_hasCompactSupport hχc volume
  obtain ⟨C₁, hC₁, hC₁'⟩ :=
    h.exists_forall_eSchattenNorm_rpow_pseudoDiffProj_Ioo_le hq hq1 (hχ _) hχs
  obtain ⟨A, hA⟩ := exists_forall_abs_iteratedDeriv_le (hψ (⌈1 / q⌉₊ + 1)) hψc
  set D : ℝ := ((⌈1 / q⌉₊ + 1 : ℕ) + 1) * A *
    ∑ k ∈ Finset.range (⌈1 / q⌉₊ + 1 + 1), (2 * 1 : ℝ) ^ k
  have hfin : 4 * C₁ * ENNReal.ofReal D ^ q ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₁)
      (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
  refine ⟨(4 * C₁ * ENNReal.ofReal D ^ q).toReal, fun l n hl ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  set B : ℝ≥0∞ := ⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ w ∈ Icc (n - 1 / 2) (n + 3 / 2),
    ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ
  -- the first factor `φ (x) = ψ (x) f_l (x + n)` of the symbol `b_l^{(n)}` of (4.130)
  set φ : ℝ → ℂ := fun x ↦ ((ψ x * smoothedIndicator l (x + n) : ℝ) : ℂ) with hφdef
  have hφc : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) φ :=
    Complex.ofRealCLM.contDiff.comp
      ((hψ _).mul ((contDiff_smoothedIndicator l).comp (contDiff_id.add contDiff_const)))
  have hφψ : tsupport φ ⊆ tsupport ψ :=
    closure_mono fun x hx hx' ↦ hx (by simp only [hφdef, hx', zero_mul, Complex.ofReal_zero])
  have hφs : tsupport φ ⊆ Metric.ball (1 / 2) 1 :=
    hφψ.trans (hψs.trans (Metric.closedBall_subset_ball (by norm_num)))
  have hφt : MemLp φ ∞ volume := hφc.continuous.memLp_top_of_hasCompactSupport
    (hasCompactSupport_of_tsupport_subset_ball hφs) volume
  have han : MemLp (fun x ↦ ((smoothedIndicator l (x + n) : ℝ) : ℂ)) ∞ volume :=
    (memLp_top_ofReal_smoothedIndicator l).comp_measurePreserving
      (measurePreserving_add_right volume n)
  -- the translate `φ (· + 1)`, for the second term of (4.131)
  have hφc' : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) (fun x ↦ φ (x + 1)) :=
    hφc.comp (contDiff_id.add contDiff_const)
  have hφs' : tsupport (fun x ↦ φ (x + 1)) ⊆ Metric.ball (-1 / 2) 1 := fun x hx ↦ by
    have h₁ := hφs (mem_tsupport_comp_add_right.1 hx)
    rw [Metric.mem_ball, Real.dist_eq] at h₁ ⊢
    rwa [show x - -1 / 2 = x + 1 - 1 / 2 by ring]
  have hφt' : MemLp (fun x ↦ φ (x + 1)) ∞ volume :=
    hφt.comp_measurePreserving (measurePreserving_add_right volume 1)
  have hN' : symbolNorm (⌈1 / q⌉₊ + 1) 1 (fun x ↦ φ (x + 1)) =
      symbolNorm (⌈1 / q⌉₊ + 1) 1 φ := by
    rw [← symbolNorm_comp_const_add _ _ φ 1]
    congr 1
    ext x
    rw [add_comm]
  -- the Leibniz rule, see (4.136)
  have hN : symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ≤ ENNReal.ofReal D * B := by
    refine (symbolNorm_cutoff_mul_le (hψ _) hA
      (hψs.trans (Metric.closedBall_subset_closedBall (by norm_num))) l n).trans
      (mul_le_mul_right ?_ _)
    refine iSup₂_mono fun k _ ↦ iSup₂_le fun x hx ↦ le_iSup₂_of_le (x + n) ?_ le_rfl
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- (4.126), (4.127)-(4.128), (4.129) and (4.131)
  rw [← pseudoDiffOp_smoothedIndicator_eq_leftSineOperator hl₀
      (memLp_top_ofReal_smoothedIndicator l) (memLp_top_indicator_one measurableSet_Icc),
    eSchattenNorm_indicatorCLM_comp_pseudoDiffOp_translate l n _ han,
    indicatorCLM_comp_pseudoDiffOp_eq_comp_pseudoDiffProj_Ioo hl₀ n
      (fun x hx ↦ hψ₁ x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)) hχt hχ₁ han hφt]
  have h131 := eSchattenNorm_rpow_indicatorCLM_Icc_zero_one_comp_comp_compl_le
    (pseudoDiffOp l hφt hχt ∘L
      pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1)))
    (ENNReal.ofReal_pos.2 hq).ne' (ENNReal.ofReal_le_one.2 hq1)
  rw [ENNReal.toReal_ofReal hq.le] at h131
  refine h131.trans ?_
  -- the second term of (4.131), after the translation `U_1`
  have hS₁ : ∀ x : ℝ, x + 1 ∈ Iic (1 : ℝ) ↔ x ∈ Iic 0 := fun x ↦ by
    simp only [mem_Iic]
    constructor <;> intro h <;> linarith
  have hS₂ : ∀ x : ℝ, x + 1 ∈ Ioi (1 : ℝ) ↔ x ∈ Ioi 0 := fun x ↦ by
    simp only [mem_Ioi]
    constructor <;> intro h <;> linarith
  have e₂ : (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ))) ∘L
      (pseudoDiffOp l hφt hχt ∘L
        pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))).eSchattenNorm
        (ENNReal.ofReal q) =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) ∘L
      (pseudoDiffOp l hφt' hχt ∘L
        pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).eSchattenNorm
        (ENNReal.ofReal q) := by
    rw [← eSchattenNorm_conj (Lp.translateₗᵢ 1), conj_comp_comp, conj_comp,
      translateₗᵢ_symm_comp_indicatorCLM_comp_translateₗᵢ 1 _ _ hS₁,
      translateₗᵢ_symm_comp_pseudoDiffOp_comp_translateₗᵢ 1 l _ _ hφt',
      translateₗᵢ_symm_comp_pseudoDiffProj_comp_translateₗᵢ,
      translateₗᵢ_symm_comp_indicatorCLM_comp_translateₗᵢ 1 _ _ hS₂]
  rw [e₂]
  have t₁ := hC₁' l (1 / 2) φ hl hφc hφs (Ici 0) (Iio 0) measurableSet_Ici measurableSet_Iio
    (Or.inl ⟨Ioi_ae_eq_Ici.symm, .refl _ _⟩) hφt hχt
  have t₂ := hC₁' l (-1 / 2) (fun x ↦ φ (x + 1)) hl hφc' hφs' (Iic 0) (Ioi 0) measurableSet_Iic
    measurableSet_Ioi (Or.inr ⟨Iio_ae_eq_Iic.symm, .refl _ _⟩) hφt' hχt
  rw [hN'] at t₂
  calc 2 * ((Lp.indicatorCLM ℂ 2 volume (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) ∘L
          (pseudoDiffOp l hφt hχt ∘L
            pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))).eSchattenNorm
          (ENNReal.ofReal q) ^ q +
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) ∘L
          (pseudoDiffOp l hφt' hχt ∘L
            pseudoDiffProj l (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))) ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).eSchattenNorm
          (ENNReal.ofReal q) ^ q)
    _ ≤ 2 * (C₁ * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q +
          C₁ * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) 1 φ ^ q) := by
      gcongr
    _ ≤ 2 * (C₁ * ENNReal.ofReal (Real.log l) * (ENNReal.ofReal D * B) ^ q +
          C₁ * ENNReal.ofReal (Real.log l) * (ENNReal.ofReal D * B) ^ q) := by
      gcongr
    _ = ENNReal.ofReal ((4 * C₁ * ENNReal.ofReal D ^ q).toReal * Real.log l) * B ^ q := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      ring

/-- **Lemma 4.3.3**, inequality (4.123) as printed, derived from `SobolevSchattenBoundOp`: the
supremum is taken over the ball `B_{3/2}(n) = [n - 3/2, n + 3/2]`. -/
theorem SobolevSchattenBoundOp.exists_forall_eSchattenNorm_leftSineOperator_le_closedBall
    (h : SobolevSchattenBoundOp) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∀ l n : ℝ, 2 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc n (n + 1))) ∘L
          leftSineOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Icc : MeasurableSet (Icc n (n + 1))).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * Real.log l) *
          (⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ w ∈ Metric.closedBall n (3 / 2),
            ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ) ^ q := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le hq hq1
  refine ⟨C, fun l n hl ↦
    (hC l n hl).trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hq.le) _)⟩
  refine iSup₂_mono fun k _ ↦ biSup_mono fun w hw ↦ ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

end EnhancedAreaLaws

