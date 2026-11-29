/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.KernelDifference
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Isometry
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.QuasiTriangle
public import EnhancedAreaLaws.Literature.Sobolev

/-!
# Application of Sobolev's theorem to the operator `T_l''` (thesis, Lemma 4.3.3)

Let `T_l''` be the operator on `L²(ℝ)` with the kernel `f_l (x) * k_l (x - y)` of equation (4.95)
of the thesis, where `k_l` is the sine kernel and `f_l = smoothedIndicator l`. Lemma 4.3.3 of the
thesis bounds the Schatten quasi-norm of `1_I T_l'' 1_{Iᶜ}` for an interval `I` of length one. In
this file we prove it for an interval `I = [a, a + β]` of arbitrary length `β > 0`: for
`0 < q ≤ 1` there is a constant `C`, which depends only on `β` and `q`, such that for all `l ≥ 2`
and all real `a`

`‖1_I T_l'' 1_{Iᶜ}‖_q ^ q ≤ C * log l * (max_{k ≤ ⌈1/q⌉ + 1} sup_w |f_l^(k) (w)|) ^ q`,

where the supremum is taken over `w ∈ [a - β / 2, a + 3 β / 2]`.

The lemma is a consequence of an estimate of A. V. Sobolev for pseudo-differential operators with
discontinuous symbols, [Sob14, Theorem 4.6]. This estimate is not proved here: it enters as the
hypothesis `EnhancedAreaLaws.SobolevSchattenBound`. The derivation follows equations (4.124) to
(4.136) of the thesis.

* The sine kernel is an integral of plane waves, `k_l (q) = (l / 2π) ∫ ξ in [-1, 1), exp (i l q ξ)`.
  If `χ` is a smooth function with compact support which is equal to `1` on `[-1, 1]`, then `k_l`
  is the difference of the functions `q ↦ (l / 2π) ∫ ξ in (-∞, ±1), χ ξ * exp (i l q ξ)`. These
  are the frequency shifts `q ↦ exp (± i l q) * h_± (q)` of the multiplier kernels `h_±` of the
  functions `χ (· ± 1)` for the half-line `(-∞, 0)`.
* A frequency shift of `G` does not change the Schatten norms of `1_S (F * (G ⋆ ·)) 1_T`, since
  it is a conjugation with the unitary operator of multiplication by a plane wave, which commutes
  with the multiplication by indicator functions. Similarly, a translation of `S`, `T` and `F`
  does not change these norms.
* On `I`, the function `f_l` agrees with `φ = ψ * f_l`, where `ψ` is a smooth cut-off function
  which is equal to `1` on `I` and whose support is contained in `[a - β / 4, a + 5 β / 4]`.
* The complement of `I` is the union of the half-lines `(-∞, a)` and `(a + β, ∞)`, and `I` is
  contained in the half-lines `[a, ∞)` and `(-∞, a + β]`. Hence the quasi-norm of
  `1_I W 1_{Iᶜ}` is controlled by the quasi-norms of `1_Λ W 1_{Λᶜ}` for the half-lines
  `Λ = (a, ∞)` and `Λ = (-∞, a + β)`, to which Sobolev's estimate applies after a translation.
* The symbol norm of `φ` is estimated by the Leibniz rule.

## Main definitions

* `MeasureTheory.Lp.unimodularMulₗᵢ m hm hm₁`: multiplication by a function `m` of modulus one,
  as a linear isometric equivalence of `L²(μ)`.
* `EnhancedAreaLaws.modulationUnitary η`: multiplication by `x ↦ exp (i η x)` on `L²(ℝ)`, the
  operator `Ũ_η` of equation (4.133).

## Main statements

* `MeasureTheory.Lp.unimodularMulₗᵢ_comp_integralOperator_toLp_comp_symm`: conjugation of an
  integral operator with multiplication operators by functions of modulus one.
* `ContinuousLinearMap.eSchattenNorm_comp_comp_eq_of_conj`: Schatten norms of a product
  `P ∘ W ∘ Q` under conjugation with a surjective linear isometry.
* `EnhancedAreaLaws.modulationUnitary_comp_leftConvolutionOperator_comp_symm`,
  `EnhancedAreaLaws.affineUnitary_comp_leftConvolutionOperator_comp_symm`: frequency shifts and
  translations of the operators `u ↦ F * (G ⋆ u)`.
* `EnhancedAreaLaws.sineKernel_eq_sub_multiplierKernel`: the decomposition of the sine kernel.
* `EnhancedAreaLaws.memLp_multiplierKernel`: the multiplier kernel of a function in `L¹ ∩ L²`
  is square-integrable.
* `EnhancedAreaLaws.symbolNorm_ofReal_mul_le`: the Leibniz rule for symbol norms.
* `EnhancedAreaLaws.SobolevSchattenBound.exists_forall_eSchattenNorm_halfLine_translate_le`:
  Sobolev's estimate for `1_Λ (F * (k_l ⋆ ·)) 1_{Λᶜ}` and the half-lines `Λ = (-∞, c)` and
  `Λ = (c, ∞)`.
* `SobolevSchattenBound.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le` (in
  the namespace `EnhancedAreaLaws`): Lemma 4.3.3.

## Implementation notes

* The thesis treats an interval of length one and applies Sobolev's estimate with the parameters
  `ℓ = 1` and `ρ = 3`. For an interval of length `β` we use `ℓ = β` and `ρ = 3 + 1 / β`. Then
  `α ℓ ρ = l (3 β + 1) ≥ 2`, as required, and `log (α ℓ ρ) ≤ (1 + log (3 β + 1) / log 2) log l`
  for `l ≥ 2`.
* In `EnhancedAreaLaws.SobolevSchattenBound` the supports of the two factors of the symbol are
  contained in open balls. Therefore the cut-off functions are chosen with supports in closed
  balls of smaller radii: `3 β / 4` instead of `β` in the space variable and `3 / 2` instead of
  `2` in the frequency variable.
* The `q`-triangle inequality of the thesis is replaced by
  `ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul`, which holds with an additional
  factor `2`. This only changes the constant.
* The operator on the left-hand side of (4.136) is printed with the factor `1_{(-∞,0]ᶜ}` on the
  right. The operator which is estimated there is the first one on the right-hand side of
  (4.132), conjugated with `Ũ_l`, and its right factor is `1_{(-∞,0)}`. This is the operator
  `1_Λ ∘ W ∘ 1_{Λᶜ}` for `Λ = (0, ∞)`, up to a null set.
* The operators `1_Λ ∘ W ∘ 1_{Λᶜ}` are written with the measurability proofs `hΛ` and
  `hΛ.compl`, as in `EnhancedAreaLaws.SobolevSchattenBound`. The kernel `G` of the intermediate
  statements is an arbitrary function with `G x = k_l (x)` for all `x`, so that they apply to
  every proof of its square-integrability.

## References

* [Sob14] A. V. Sobolev, *On the Schatten-von Neumann properties of some pseudo-differential
  operators*, J. Funct. Anal. 266 (2014), 5886-5911, Theorem 4.6.
-/

@[expose] public section

open MeasureTheory Set Filter
open Complex (I)
open scoped ENNReal Real Complex ComplexConjugate FourierTransform

/-! ### Multiplication by a function of modulus one -/

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {𝕜 : Type*} [RCLike 𝕜] {m : α → 𝕜} {m' : β → 𝕜}

/-- Multiplication by a function of modulus one preserves the class `ℒp`. -/
theorem MemLp.unimodular_mul {p : ℝ≥0∞} {g : α → 𝕜} (hg : MemLp g p μ)
    (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1) : MemLp (fun x ↦ m x * g x) p μ :=
  hg.mono (hm.mul hg.aestronglyMeasurable) (.of_forall fun x ↦ by rw [norm_mul, hm₁, one_mul])

/-- If `K` is an `ℒp` function on a product space and `m`, `m'` are functions of modulus one,
then `(x, y) ↦ m x * K (x, y) * conj (m' y)` is an `ℒp` function. -/
theorem MemLp.unimodular_mul_mul_conj {p : ℝ≥0∞} {K : α × β → 𝕜}
    (hK : MemLp K p (μ.prod ν)) (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1)
    (hm' : AEStronglyMeasurable m' ν) (hm'₁ : ∀ y, ‖m' y‖ = 1) :
    MemLp (fun z : α × β ↦ m z.1 * K z * conj (m' z.2)) p (μ.prod ν) :=
  hK.mono ((hm.comp_fst.mul hK.aestronglyMeasurable).mul
    (RCLike.continuous_conj.comp_aestronglyMeasurable hm'.comp_snd))
    (.of_forall fun z ↦ by rw [norm_mul, norm_mul, hm₁, one_mul, RCLike.norm_conj, hm'₁, mul_one])

namespace Lp

/-- Multiplication by a function `m` of modulus one on `L²(μ)`, as a linear map. It is a linear
isometric equivalence, see `MeasureTheory.Lp.unimodularMulₗᵢ`. -/
noncomputable def unimodularMulₗ (m : α → 𝕜) (hm : AEStronglyMeasurable m μ)
    (hm₁ : ∀ x, ‖m x‖ = 1) : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun g := ((Lp.memLp g).unimodular_mul hm hm₁).toLp _
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' b g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul b g] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The function `unimodularMulₗ m hm hm₁ g` is almost everywhere equal to `m * g`. -/
theorem coeFn_unimodularMulₗ (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1)
    (g : Lp 𝕜 2 μ) : unimodularMulₗ m hm hm₁ g =ᵐ[μ] fun x ↦ m x * g x :=
  ((Lp.memLp g).unimodular_mul hm hm₁).coeFn_toLp

/-- Multiplication by a function of modulus one preserves the norm of `L²(μ)`. -/
theorem norm_unimodularMulₗ (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1)
    (g : Lp 𝕜 2 μ) : ‖unimodularMulₗ m hm hm₁ g‖ = ‖g‖ := by
  have h : ∀ᵐ x ∂μ, ‖unimodularMulₗ m hm hm₁ g x‖ = ‖g x‖ := by
    filter_upwards [coeFn_unimodularMulₗ hm hm₁ g] with x hx
    rw [hx, norm_mul, hm₁, one_mul]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) h]

/-- The composition of the multiplication operators by `m₂` and `m₁` is the identity if
`m₂ * m₁ = 1`. -/
theorem unimodularMulₗ_unimodularMulₗ {m₁ m₂ : α → 𝕜} (hm₁ : AEStronglyMeasurable m₁ μ)
    (hm₁' : ∀ x, ‖m₁ x‖ = 1) (hm₂ : AEStronglyMeasurable m₂ μ) (hm₂' : ∀ x, ‖m₂ x‖ = 1)
    (h : ∀ x, m₂ x * m₁ x = 1) (g : Lp 𝕜 2 μ) :
    unimodularMulₗ m₂ hm₂ hm₂' (unimodularMulₗ m₁ hm₁ hm₁' g) = g := by
  ext1
  filter_upwards [coeFn_unimodularMulₗ hm₂ hm₂' (unimodularMulₗ m₁ hm₁ hm₁' g),
    coeFn_unimodularMulₗ hm₁ hm₁' g] with x hx₁ hx₂
  rw [hx₁, hx₂, ← mul_assoc, h, one_mul]

/-- Multiplication by a function `m` of modulus one, as a linear isometric equivalence of
`L²(μ)`. Its inverse is the multiplication by the complex conjugate of `m`. -/
noncomputable def unimodularMulₗᵢ (m : α → 𝕜) (hm : AEStronglyMeasurable m μ)
    (hm₁ : ∀ x, ‖m x‖ = 1) : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toLinearMap := unimodularMulₗ m hm hm₁
  invFun := unimodularMulₗ (fun x ↦ conj (m x))
    (RCLike.continuous_conj.comp_aestronglyMeasurable hm) fun x ↦
      (RCLike.norm_conj _).trans (hm₁ x)
  left_inv := unimodularMulₗ_unimodularMulₗ _ _ _ _ fun x ↦ by simp [RCLike.conj_mul, hm₁]
  right_inv := unimodularMulₗ_unimodularMulₗ _ _ _ _ fun x ↦ by simp [RCLike.mul_conj, hm₁]
  norm_map' := norm_unimodularMulₗ hm hm₁

/-- The function `unimodularMulₗᵢ m hm hm₁ g` is almost everywhere equal to `m * g`. -/
theorem coeFn_unimodularMulₗᵢ (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1)
    (g : Lp 𝕜 2 μ) : unimodularMulₗᵢ m hm hm₁ g =ᵐ[μ] fun x ↦ m x * g x :=
  coeFn_unimodularMulₗ hm hm₁ g

/-- The inverse of the multiplication by `m` is the multiplication by the complex conjugate
of `m`. -/
theorem coeFn_unimodularMulₗᵢ_symm (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1)
    (g : Lp 𝕜 2 μ) : (unimodularMulₗᵢ m hm hm₁).symm g =ᵐ[μ] fun x ↦ conj (m x) * g x :=
  coeFn_unimodularMulₗ (RCLike.continuous_conj.comp_aestronglyMeasurable hm)
    (fun x ↦ (RCLike.norm_conj _).trans (hm₁ x)) g

/-- Multiplication by a function of modulus one commutes with multiplication by an indicator
function. -/
theorem unimodularMulₗᵢ_indicatorCLM (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1)
    {s : Set α} (hs : MeasurableSet s) (g : Lp 𝕜 2 μ) :
    unimodularMulₗᵢ m hm hm₁ (indicatorCLM 𝕜 2 μ hs g) =
      indicatorCLM 𝕜 2 μ hs (unimodularMulₗᵢ m hm hm₁ g) := by
  ext1
  filter_upwards [coeFn_unimodularMulₗᵢ hm hm₁ (indicatorCLM 𝕜 2 μ hs g),
    coeFn_indicatorCLM 𝕜 hs g, coeFn_indicatorCLM 𝕜 hs (unimodularMulₗᵢ m hm hm₁ g),
    coeFn_unimodularMulₗᵢ hm hm₁ g] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, h₄]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-- **Conjugation of an integral operator with multiplication operators**: let `T` be the
integral operator with the square-integrable kernel `K`, and let `M` and `M'` be the operators of
multiplication by the functions `m` and `m'` of modulus one. Then `M ∘ T ∘ M'⁻¹` is the integral
operator with kernel `(x, y) ↦ m x * K (x, y) * conj (m' y)`. -/
theorem unimodularMulₗᵢ_comp_integralOperator_toLp_comp_symm [SFinite ν]
    (hm : AEStronglyMeasurable m μ) (hm₁ : ∀ x, ‖m x‖ = 1) (hm' : AEStronglyMeasurable m' ν)
    (hm'₁ : ∀ y, ‖m' y‖ = 1) {K : α × β → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hK' : MemLp (fun z : α × β ↦ m z.1 * K z * conj (m' z.2)) 2 (μ.prod ν)) :
    (unimodularMulₗᵢ m hm hm₁ : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) ∘L integralOperator (hK.toLp K) ∘L
        ((unimodularMulₗᵢ m' hm' hm'₁).symm : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 ν) =
      integralOperator (hK'.toLp _) := by
  ext1 v
  refine Lp.ext ?_
  filter_upwards [coeFn_unimodularMulₗᵢ hm hm₁
      (integralOperator (hK.toLp K) ((unimodularMulₗᵢ m' hm' hm'₁).symm v)),
    integralOperator_toLp_ae_eq hK ((unimodularMulₗᵢ m' hm' hm'₁).symm v),
    integralOperator_toLp_ae_eq hK' v] with x hx₁ hx₂ hx₃
  change (unimodularMulₗᵢ m hm hm₁
    (integralOperator (hK.toLp K) ((unimodularMulₗᵢ m' hm' hm'₁).symm v))) x = _
  rw [hx₁, hx₂, hx₃, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_unimodularMulₗᵢ_symm hm' hm'₁ v] with y hy
  rw [hy]
  ring

end Lp

end MeasureTheory

/-! ### Monotonicity of the Schatten norms of cut-off operators -/

namespace MeasureTheory.Lp

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {𝕜 E : Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Schatten norms of the operators `1_S ∘ W ∘ 1_T` are monotone in the sets `S` and `T`,
up to null sets. -/
theorem eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_mono (W : Lp E 2 μ →L[𝕜] Lp E 2 μ)
    {S S' T T' : Set α} (hS : MeasurableSet S) (hS' : MeasurableSet S') (hT : MeasurableSet T)
    (hT' : MeasurableSet T') (hSS' : ∀ᵐ x ∂μ, x ∈ S → x ∈ S') (hTT' : ∀ᵐ x ∂μ, x ∈ T → x ∈ T')
    (p : ℝ≥0∞) :
    (indicatorCLM 𝕜 2 μ hS ∘L W ∘L indicatorCLM 𝕜 2 μ hT).eSchattenNorm p ≤
      (indicatorCLM 𝕜 2 μ hS' ∘L W ∘L indicatorCLM 𝕜 2 μ hT').eSchattenNorm p := by
  have h₁ : (indicatorCLM 𝕜 2 μ hS : Lp E 2 μ →L[𝕜] Lp E 2 μ) ∘L indicatorCLM 𝕜 2 μ hS' =
      indicatorCLM 𝕜 2 μ hS := by
    rw [indicatorCLM_comp_indicatorCLM]
    exact indicatorCLM_congr_set 𝕜 _ _ (inter_eventuallyEqSet_left.2 hSS')
  have h₂ : (indicatorCLM 𝕜 2 μ hT' : Lp E 2 μ →L[𝕜] Lp E 2 μ) ∘L indicatorCLM 𝕜 2 μ hT =
      indicatorCLM 𝕜 2 μ hT := by
    rw [indicatorCLM_comp_indicatorCLM]
    exact indicatorCLM_congr_set 𝕜 _ _ (inter_eventuallyEqSet_right.2 hTT')
  have h : indicatorCLM 𝕜 2 μ hS ∘L W ∘L indicatorCLM 𝕜 2 μ hT =
      indicatorCLM 𝕜 2 μ hS ∘L (indicatorCLM 𝕜 2 μ hS' ∘L W ∘L indicatorCLM 𝕜 2 μ hT') ∘L
        indicatorCLM 𝕜 2 μ hT :=
    calc indicatorCLM 𝕜 2 μ hS ∘L W ∘L indicatorCLM 𝕜 2 μ hT
      _ = (indicatorCLM 𝕜 2 μ hS ∘L indicatorCLM 𝕜 2 μ hS') ∘L W ∘L
          (indicatorCLM 𝕜 2 μ hT' ∘L indicatorCLM 𝕜 2 μ hT) := by rw [h₁, h₂]
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
  have hnorm {s : Set α} (hs : MeasurableSet s) :
      ‖(indicatorCLM 𝕜 2 μ hs : Lp E 2 μ →L[𝕜] Lp E 2 μ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact norm_indicatorCLM_le 𝕜 hs
  rw [h]
  calc (indicatorCLM 𝕜 2 μ hS ∘L (indicatorCLM 𝕜 2 μ hS' ∘L W ∘L indicatorCLM 𝕜 2 μ hT') ∘L
        indicatorCLM 𝕜 2 μ hT).eSchattenNorm p
    _ ≤ ‖(indicatorCLM 𝕜 2 μ hS : Lp E 2 μ →L[𝕜] Lp E 2 μ)‖ₑ *
        ((indicatorCLM 𝕜 2 μ hS' ∘L W ∘L indicatorCLM 𝕜 2 μ hT') ∘L
          indicatorCLM 𝕜 2 μ hT).eSchattenNorm p :=
      ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ p
    _ ≤ 1 * ((indicatorCLM 𝕜 2 μ hS' ∘L W ∘L indicatorCLM 𝕜 2 μ hT').eSchattenNorm p *
        ‖(indicatorCLM 𝕜 2 μ hT : Lp E 2 μ →L[𝕜] Lp E 2 μ)‖ₑ) := by
      gcongr
      · exact hnorm hS
      · exact ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ p
    _ ≤ 1 * ((indicatorCLM 𝕜 2 μ hS' ∘L W ∘L indicatorCLM 𝕜 2 μ hT').eSchattenNorm p * 1) := by
      gcongr
      exact hnorm hT
    _ = _ := by rw [one_mul, mul_one]

end MeasureTheory.Lp

/-! ### Schatten norms of conjugated operators -/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If a surjective linear isometry `U` intertwines `P` with `P'` and `Q` with `Q'`, and if
`W' = U ∘ W ∘ U⁻¹`, then `P' ∘ W' ∘ Q'` and `P ∘ W ∘ Q` have the same Schatten norms. -/
theorem eSchattenNorm_comp_comp_eq_of_conj (U : E ≃ₗᵢ[𝕜] E) {P P' Q Q' W W' : E →L[𝕜] E}
    (hP : ∀ g, U (P g) = P' (U g)) (hQ : ∀ g, U (Q g) = Q' (U g))
    (hW : (U : E →L[𝕜] E) ∘L W ∘L (U.symm : E →L[𝕜] E) = W') (p : ℝ≥0∞) :
    (P' ∘L W' ∘L Q').eSchattenNorm p = (P ∘L W ∘L Q).eSchattenNorm p := by
  have h : P' ∘L W' ∘L Q' = (U : E →L[𝕜] E) ∘L (P ∘L W ∘L Q) ∘L (U.symm : E →L[𝕜] E) := by
    rw [← hW]
    ext g
    have hg : U.symm (Q' g) = Q (U.symm g) := by
      rw [LinearIsometryEquiv.symm_apply_eq, hQ, LinearIsometryEquiv.apply_symm_apply]
    simp [hg, hP]
  rw [h, eSchattenNorm_linearIsometryEquiv_comp, eSchattenNorm_comp_linearIsometryEquiv]

end ContinuousLinearMap

namespace EnhancedAreaLaws

/-! ### The modulation operators and the operators `u ↦ F * (G ⋆ u)` -/

/-- The unitary operator `Ũ_η` of equation (4.133) of the thesis: multiplication by the plane
wave `x ↦ exp (i η x)` on `L²(ℝ)`. -/
noncomputable def modulationUnitary (η : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.unimodularMulₗᵢ (fun x : ℝ ↦ cexp (I * (η * x)))
    (Continuous.aestronglyMeasurable (by fun_prop)) fun x ↦ by
      rw [mul_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- The function `modulationUnitary η g` is almost everywhere equal to
`x ↦ exp (i η x) * g x`. -/
theorem modulationUnitary_ae_eq (η : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    modulationUnitary η g =ᵐ[volume] fun x ↦ cexp (I * (η * x)) * g x :=
  Lp.coeFn_unimodularMulₗᵢ _ _ g

/-- The modulation operators commute with multiplication by indicator functions. -/
theorem modulationUnitary_indicatorCLM (η : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    modulationUnitary η (Lp.indicatorCLM ℂ 2 volume hs g) =
      Lp.indicatorCLM ℂ 2 volume hs (modulationUnitary η g) :=
  Lp.unimodularMulₗᵢ_indicatorCLM _ _ hs g

/-- The translation `(U g) x = g (c + x)` intertwines the multiplication operators by the
indicator functions of `s` and of `t = {x | c + x ∈ s}`. -/
theorem affineUnitary_one_indicatorCLM (c : ℝ) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : ∀ x, c + x ∈ s ↔ x ∈ t) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    affineUnitary c one_pos (Lp.indicatorCLM ℂ 2 volume hs g) =
      Lp.indicatorCLM ℂ 2 volume ht (affineUnitary c one_pos g) := by
  rw [affineUnitary, Lp.smulCompₗᵢ_indicatorCLM]
  refine DFunLike.congr_fun (Lp.indicatorCLM_congr_set ℂ _ ht (.of_eq (Set.ext fun x ↦ ?_))) _
  rw [mem_preimage, affineMeasurableEquiv_apply, one_mul]
  exact hst x

section LeftConvolution

variable {F F' G G₁ G₂ H : ℝ → ℂ}

/-- The operator `1_S ∘ leftConvolutionOperator hF hG` only depends on the values of `F`
on `S`. -/
theorem indicatorCLM_comp_leftConvolutionOperator_congr (hF : MemLp F 2 volume)
    (hF' : MemLp F' 2 volume) (hG : MemLp G 2 volume) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, F x = F' x) :
    Lp.indicatorCLM ℂ 2 volume hS ∘L leftConvolutionOperator hF hG =
      Lp.indicatorCLM ℂ 2 volume hS ∘L leftConvolutionOperator hF' hG := by
  rw [leftConvolutionOperator, leftConvolutionOperator, indicatorCLM_comp_integralOperator,
    indicatorCLM_comp_integralOperator, Lp.indicatorCLM_toLp, Lp.indicatorCLM_toLp]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ S ×ˢ (univ : Set ℝ)
  · rw [indicator_of_mem hp, indicator_of_mem hp, h p.1 hp.1]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

/-- The operator `leftConvolutionOperator hF hG` is additive in the function `G`. -/
theorem leftConvolutionOperator_eq_sub (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hG₁ : MemLp G₁ 2 volume) (hG₂ : MemLp G₂ 2 volume) (h : ∀ q, G q = G₁ q - G₂ q) :
    leftConvolutionOperator hF hG =
      leftConvolutionOperator hF hG₁ - leftConvolutionOperator hF hG₂ := by
  rw [leftConvolutionOperator, leftConvolutionOperator, leftConvolutionOperator,
    ← integralOperator_sub, ← MemLp.toLp_sub]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  beta_reduce
  rw [Pi.sub_apply, h, mul_sub]

/-- **Frequency shift**: if `G q = exp (i η q) * H q`, then `leftConvolutionOperator hF hG` is
the conjugate of `leftConvolutionOperator hF hH` with the modulation operator `Ũ_η`, see
equation (4.134) of the thesis. -/
theorem modulationUnitary_comp_leftConvolutionOperator_comp_symm (η : ℝ)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (hH : MemLp H 2 volume)
    (h : ∀ q : ℝ, G q = cexp (I * (η * q)) * H q) :
    (modulationUnitary η : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        leftConvolutionOperator hF hH ∘L
        ((modulationUnitary η).symm :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      leftConvolutionOperator hF hG := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ cexp (I * (η * x))) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hm₁ : ∀ x : ℝ, ‖cexp (I * (η * x))‖ = 1 := fun x ↦ by
    rw [mul_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [leftConvolutionOperator, modulationUnitary,
    Lp.unimodularMulₗᵢ_comp_integralOperator_toLp_comp_symm hm hm₁ hm hm₁ _
      ((memLp_mul_comp_sub hF hH).unimodular_mul_mul_conj hm hm₁ hm hm₁)]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  have hexp : cexp (I * (η * p.1)) * conj (cexp (I * (η * p.2))) =
      cexp (I * (η * (p.1 - p.2 : ℝ))) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  beta_reduce
  rw [h, ← hexp]
  ring

/-- **Translation**: the conjugate of `leftConvolutionOperator hF hG` with the translation
`(U g) x = g (c + x)` is the operator `leftConvolutionOperator hF' hG` for the translated function
`F' x = F (c + x)`, see equations (4.127) and (4.128) of the thesis. -/
theorem affineUnitary_comp_leftConvolutionOperator_comp_symm (c : ℝ) (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) (hF' : MemLp (fun x ↦ F (c + x)) 2 volume) :
    (affineUnitary c one_pos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L
        leftConvolutionOperator hF hG ∘L
        ((affineUnitary c one_pos).symm :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      leftConvolutionOperator hF' hG := by
  rw [leftConvolutionOperator, affineUnitary_comp_integralOperator_toLp_comp_symm c one_pos _
    (memLp_const_mul_comp_affine c one_pos (memLp_mul_comp_sub hF hG))]
  refine integralOperator_toLp_congr _ _ (.of_forall fun p ↦ ?_)
  simp

/-- A frequency shift of `G` does not change the Schatten norms of the operators
`1_S ∘ leftConvolutionOperator hF hG ∘ 1_T`. -/
theorem eSchattenNorm_indicatorCLM_comp_leftConvolutionOperator_comp_of_modulation (η : ℝ)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (hH : MemLp H 2 volume)
    (h : ∀ q : ℝ, G q = cexp (I * (η * q)) * H q) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (p : ℝ≥0∞) :
    (Lp.indicatorCLM ℂ 2 volume hS ∘L leftConvolutionOperator hF hG ∘L
        Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p =
      (Lp.indicatorCLM ℂ 2 volume hS ∘L leftConvolutionOperator hF hH ∘L
        Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p :=
  ContinuousLinearMap.eSchattenNorm_comp_comp_eq_of_conj (modulationUnitary η)
    (modulationUnitary_indicatorCLM η hS) (modulationUnitary_indicatorCLM η hT)
    (modulationUnitary_comp_leftConvolutionOperator_comp_symm η hF hG hH h) p

/-- A translation does not change the Schatten norms of the operators
`1_S ∘ leftConvolutionOperator hF hG ∘ 1_T`: the sets `S` and `T` and the function `F` are
translated simultaneously. -/
theorem eSchattenNorm_indicatorCLM_comp_leftConvolutionOperator_comp_of_translation (c : ℝ)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (hF' : MemLp (fun x ↦ F (c + x)) 2 volume)
    {S S' T T' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S') (hT : MeasurableSet T)
    (hT' : MeasurableSet T') (hSS' : ∀ x, c + x ∈ S ↔ x ∈ S') (hTT' : ∀ x, c + x ∈ T ↔ x ∈ T')
    (p : ℝ≥0∞) :
    (Lp.indicatorCLM ℂ 2 volume hS' ∘L leftConvolutionOperator hF' hG ∘L
        Lp.indicatorCLM ℂ 2 volume hT').eSchattenNorm p =
      (Lp.indicatorCLM ℂ 2 volume hS ∘L leftConvolutionOperator hF hG ∘L
        Lp.indicatorCLM ℂ 2 volume hT).eSchattenNorm p :=
  ContinuousLinearMap.eSchattenNorm_comp_comp_eq_of_conj (affineUnitary c one_pos)
    (affineUnitary_one_indicatorCLM c hS hS' hSS') (affineUnitary_one_indicatorCLM c hT hT' hTT')
    (affineUnitary_comp_leftConvolutionOperator_comp_symm c hF hG hF') p

end LeftConvolution

/-! ### The multiplier kernels -/

/-- The function `multiplierKernel α Ω χ` is a rescaled Fourier integral of `χ * 1_Ω`. -/
theorem multiplierKernel_eq_fourier (α : ℝ) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (χ : ℝ → ℂ)
    (q : ℝ) :
    multiplierKernel α Ω χ q =
      ((α / (2 * π) : ℝ) : ℂ) * 𝓕 (Ω.indicator χ) (-(α / (2 * π)) * q) := by
  rw [multiplierKernel, Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hΩ]
  congr 2 with ξ
  by_cases hξ : ξ ∈ Ω
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, smul_zero]

/-- The function `multiplierKernel α Ω χ` is square-integrable if `χ` is integrable and
square-integrable and `α ≠ 0`, by Plancherel's theorem. -/
theorem memLp_multiplierKernel {α : ℝ} (hα : α ≠ 0) {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {χ : ℝ → ℂ} (hχ₁ : Integrable χ) (hχ₂ : MemLp χ 2 volume) :
    MemLp (multiplierKernel α Ω χ) 2 volume := by
  have hu₂ : MemLp (Ω.indicator χ) 2 volume := hχ₂.indicator hΩ.nullMeasurableSet
  have hu₁ : Integrable (Ω.indicator χ) := hχ₁.indicator hΩ
  have hc₀ : -(α / (2 * π)) ≠ 0 := neg_ne_zero.2 (div_ne_zero hα (by positivity))
  have hmp : MeasurePreserving (fun q : ℝ ↦ -(α / (2 * π)) * q) volume
      (ENNReal.ofReal |(-(α / (2 * π)))⁻¹| • volume) :=
    ⟨measurable_const_mul _, Real.map_volume_mul_left hc₀⟩
  have h := (((hu₂.memLp_fourier hu₁).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    hmp).const_mul ((α / (2 * π) : ℝ) : ℂ)
  rw [funext (multiplierKernel_eq_fourier α hΩ χ)]
  exact h

/-- The function `multiplierKernel α Ω χ` is square-integrable if `χ` is continuous with compact
support and `α ≠ 0`. -/
theorem memLp_multiplierKernel_of_hasCompactSupport {α : ℝ} (hα : α ≠ 0) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) {χ : ℝ → ℂ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    MemLp (multiplierKernel α Ω χ) 2 volume :=
  memLp_multiplierKernel hα hΩ (hχ.integrable_of_hasCompactSupport hc)
    (hχ.memLp_of_hasCompactSupport hc)

/-- The substitution `η = ξ + s` in the integral which defines the multiplier kernel of a
translated function. -/
theorem multiplierKernel_comp_add_const (α : ℝ) (χ : ℝ → ℂ) (s q : ℝ) :
    multiplierKernel α (Iio 0) (fun ξ ↦ χ (ξ + s)) q =
      cexp (-(I * (α * q * s))) *
        (((α / (2 * π) : ℝ) : ℂ) * ∫ η in Iio s, χ η * cexp (I * (α * q * η))) := by
  have h := (measurePreserving_add_right volume s).setIntegral_preimage_emb
    (measurableEmbedding_addRight s) (fun η : ℝ ↦ χ η * cexp (I * (α * q * η))) (Iio s)
  have hpre : (fun ξ : ℝ ↦ ξ + s) ⁻¹' Iio s = Iio 0 := by
    ext ξ
    simp
  rw [hpre] at h
  have h' : ∫ ξ in Iio (0 : ℝ), χ (ξ + s) * cexp (I * (α * q * ξ)) =
      cexp (-(I * (α * q * s))) * ∫ η in Iio s, χ η * cexp (I * (α * q * η)) := by
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have he : cexp (I * (α * q * ξ)) =
        cexp (-(I * (α * q * s))) * cexp (I * (α * q * (ξ + s : ℝ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    beta_reduce
    rw [he]
    ring
  rw [multiplierKernel, h']
  ring

/-- The sine kernel is an integral of plane waves over the interval `[-1, 1)`, see equations
(4.124) to (4.126) of the thesis. -/
theorem sineKernel_eq_integral_Ico (l q : ℝ) :
    ((sineKernel l q : ℝ) : ℂ) =
      ((l / (2 * π) : ℝ) : ℂ) * ∫ η in Ico (-1 : ℝ) 1, cexp (I * (l * q * η)) := by
  have h := integral_exp_I_mul_mul_eq_sinc 1 (l * q)
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo] at h
  simp only [Complex.ofReal_mul] at h
  rw [h, sineKernel]
  push_cast
  field_simp

/-- **Decomposition of the sine kernel**, see equations (4.129), (4.132) and (4.134) of the
thesis: if `χ` is a continuous function with compact support which is equal to `1` on `[-1, 1]`,
then `k_l (q) = exp (i l q) * h₊ (q) - exp (-i l q) * h₋ (q)`, where `h₊` and `h₋` are the
multiplier kernels of the functions `χ (· + 1)` and `χ (· - 1)` for the half-line `(-∞, 0)`. -/
theorem sineKernel_eq_sub_multiplierKernel {χ : ℝ → ℂ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (h₁ : ∀ η ∈ Icc (-1 : ℝ) 1, χ η = 1) (l q : ℝ) :
    ((sineKernel l q : ℝ) : ℂ) =
      cexp (I * (l * q)) * multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + 1)) q -
        cexp (I * ((-l : ℝ) * q)) * multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + -1)) q := by
  have hg : Integrable fun η : ℝ ↦ χ η * cexp (I * (l * q * η)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right
  have h₂ : cexp (I * (l * q)) * cexp (-(I * (l * q * (1 : ℝ)))) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_one, mul_one, add_neg_cancel, Complex.exp_zero]
  have h₃ : cexp (I * ((-l : ℝ) * q)) * cexp (-(I * (l * q * (-1 : ℝ)))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have e₁ : cexp (I * (l * q)) * multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + 1)) q =
      ((l / (2 * π) : ℝ) : ℂ) * ∫ η in Iio (1 : ℝ), χ η * cexp (I * (l * q * η)) := by
    rw [multiplierKernel_comp_add_const, ← mul_assoc, h₂, one_mul]
  have e₂ : cexp (I * ((-l : ℝ) * q)) * multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + -1)) q =
      ((l / (2 * π) : ℝ) : ℂ) * ∫ η in Iio (-1 : ℝ), χ η * cexp (I * (l * q * η)) := by
    rw [multiplierKernel_comp_add_const, ← mul_assoc, h₃, one_mul]
  have hd : Disjoint (Iio (-1 : ℝ)) (Ico (-1 : ℝ) 1) :=
    (Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self
  rw [e₁, e₂, ← mul_sub, sineKernel_eq_integral_Ico,
    ← Iio_union_Ico_eq_Iio (show (-1 : ℝ) ≤ 1 by norm_num),
    setIntegral_union hd measurableSet_Ico hg.integrableOn hg.integrableOn, add_sub_cancel_left]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun η hη ↦ ?_
  rw [h₁ η ⟨hη.1, hη.2.le⟩, one_mul]

/-! ### Iterated derivatives of functions with compact support -/

section IteratedDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}

/-- The iterated derivatives of a function with compact support have compact support. -/
private theorem hasCompactSupport_iteratedDeriv (hg : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- The iterated derivatives of a function vanish outside of its support. -/
private theorem iteratedDeriv_eq_zero_of_notMem_tsupport {x : ℝ} (hx : x ∉ tsupport g) (k : ℕ) :
    iteratedDeriv k g x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset k h),
    zero_apply]

/-- The derivatives up to order `n` of a function of class `C^n` with compact support are
bounded by a common constant. -/
private theorem exists_forall_norm_iteratedDeriv_le {n : ℕ} (hg : ContDiff ℝ n g)
    (hc : HasCompactSupport g) : ∃ A : ℝ, ∀ k ≤ n, ∀ x, ‖iteratedDeriv k g x‖ ≤ A := by
  have h : ∀ k, ∃ A : ℝ, k ≤ n → ∀ x, ‖iteratedDeriv k g x‖ ≤ A := fun k ↦ by
    by_cases hk : k ≤ n
    · obtain ⟨A, hA⟩ := (hg.continuous_iteratedDeriv k
        (by exact_mod_cast hk)).bounded_above_of_compact_support
          (hasCompactSupport_iteratedDeriv hc k)
      exact ⟨A, fun _ ↦ hA⟩
    · exact ⟨0, fun h ↦ (hk h).elim⟩
  choose A hA using h
  refine ⟨∑ k ∈ Finset.range (n + 1), |A k|, fun k hk x ↦ (hA k hk x).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |A k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.2 hk))

/-- The iterated derivatives of a real function, considered as a complex function. -/
private theorem iteratedDeriv_ofReal_comp {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) {k : ℕ}
    (hk : k ≤ n) :
    iteratedDeriv k (fun x ↦ ((f x : ℝ) : ℂ)) = fun x ↦ ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk), iteratedDeriv_succ]
    ext x
    have hd : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt
    exact hd.hasDerivAt.ofReal_comp.deriv

end IteratedDeriv

/-! ### Symbol norms -/

/-- The symbol norm is invariant under translations. -/
theorem symbolNorm_comp_const_add (n : ℕ) (ℓ : ℝ) (φ : ℝ → ℂ) (c : ℝ) :
    symbolNorm n ℓ (fun x ↦ φ (c + x)) = symbolNorm n ℓ φ := by
  simp only [symbolNorm, iteratedDeriv_comp_const_add]
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  exact (Equiv.addLeft c).iSup_comp
    (g := fun x ↦ ENNReal.ofReal (ℓ ^ k) * ‖iteratedDeriv k φ x‖ₑ)

/-- The symbol norm of a function of class `C^n` with compact support is finite. -/
theorem symbolNorm_lt_top {n : ℕ} {ℓ : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ n φ)
    (hc : HasCompactSupport φ) : symbolNorm n ℓ φ < ∞ := by
  obtain ⟨A, hA⟩ := exists_forall_norm_iteratedDeriv_le hφ hc
  have h : symbolNorm n ℓ φ ≤
      ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (ℓ ^ k) * ENNReal.ofReal A := by
    refine iSup₂_le fun k hk ↦ iSup_le fun x ↦ ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k ↦ ENNReal.ofReal (ℓ ^ k) * ENNReal.ofReal A) (fun _ _ ↦ zero_le) hk)
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hA k (Finset.mem_range_succ_iff.1 hk) x)
  exact h.trans_lt (ENNReal.sum_lt_top.2 fun k _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- **Leibniz rule for symbol norms**: the symbol norm of the product of a cut-off function `ψ`,
whose derivatives up to order `n` are bounded by `A`, and of a function `f` is bounded in terms
of the derivatives of `f` up to order `n` on a set `J` which contains the support of `ψ`. -/
theorem symbolNorm_ofReal_mul_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {ψ f : ℝ → ℝ}
    (hψ : ContDiff ℝ n ψ) (hf : ContDiff ℝ n f) {A : ℝ}
    (hA : ∀ k ≤ n, ∀ x, |iteratedDeriv k ψ x| ≤ A) {J : Set ℝ} (hJ : tsupport ψ ⊆ J) :
    symbolNorm n ℓ (fun x ↦ ((ψ x * f x : ℝ) : ℂ)) ≤
      ENNReal.ofReal ((n + 1) * A * ∑ k ∈ Finset.range (n + 1), (2 * ℓ) ^ k) *
        ⨆ k ∈ Finset.range (n + 1), ⨆ w ∈ J, ‖iteratedDeriv k f w‖ₑ := by
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA 0 n.zero_le 0)
  set B : ℝ≥0∞ := ⨆ k ∈ Finset.range (n + 1), ⨆ w ∈ J, ‖iteratedDeriv k f w‖ₑ
  refine iSup₂_le fun k hk ↦ iSup_le fun x ↦ ?_
  have hk' : k ≤ n := Finset.mem_range_succ_iff.1 hk
  have hkn : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk'
  rw [iteratedDeriv_ofReal_comp (hψ.mul hf) hk', ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport ψ
  · have hb : ∀ i ≤ k, |iteratedDeriv i f x| ≤
        ∑ j ∈ Finset.range (n + 1), |iteratedDeriv j f x| := fun i hi ↦
      Finset.single_le_sum (f := fun j ↦ |iteratedDeriv j f x|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range_succ_iff.2 (hi.trans hk'))
    have hL := abs_iteratedDeriv_fun_mul_le (hψ.contDiffAt.of_le hkn) (hf.contDiffAt.of_le hkn)
      (fun i hi ↦ hA i (hi.trans hk') x) hb
    have hsum : ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), |iteratedDeriv j f x|) ≤
        (n + 1 : ℕ) * B := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      calc ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal |iteratedDeriv j f x|
        _ ≤ ∑ _j ∈ Finset.range (n + 1), B := Finset.sum_le_sum fun j hj ↦ by
          rw [← Real.eNorm_eq_ofReal_abs]
          exact le_iSup₂_of_le j hj (le_iSup₂_of_le x (hJ hx) le_rfl)
        _ = (n + 1 : ℕ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ENNReal.ofReal (ℓ ^ k) * ENNReal.ofReal |iteratedDeriv k (fun x ↦ ψ x * f x) x|
      _ ≤ ENNReal.ofReal (ℓ ^ k) * ENNReal.ofReal
          (2 ^ k * A * ∑ j ∈ Finset.range (n + 1), |iteratedDeriv j f x|) := by gcongr
      _ = ENNReal.ofReal ((2 * ℓ) ^ k * A) *
          ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), |iteratedDeriv j f x|) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal ((2 * ℓ) ^ k * A) * ((n + 1 : ℕ) * B) := by gcongr
      _ = ENNReal.ofReal ((n + 1) * A * (2 * ℓ) ^ k) * B := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        push_cast
        ring
      _ ≤ ENNReal.ofReal ((n + 1) * A * ∑ k ∈ Finset.range (n + 1), (2 * ℓ) ^ k) * B := by
        gcongr
        exact Finset.single_le_sum (f := fun k ↦ (2 * ℓ) ^ k) (fun _ _ ↦ by positivity) hk
  · rw [iteratedDeriv_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_mul_subset_left h)) k]
    simp

/-! ### Cut-off functions and supports -/

/-- The support of the composition of a function with a homeomorphism. -/
private theorem mem_tsupport_comp_homeomorph {E : Type*} [Zero E] (g : ℝ → E) (e : ℝ ≃ₜ ℝ)
    {x : ℝ} : x ∈ tsupport (g ∘ e) ↔ e x ∈ tsupport g :=
  Set.ext_iff.1 (tsupport_comp_eq_preimage g e) x

/-- A smooth cut-off function which is equal to `1` on `[-r, r]` and vanishes outside of
`[-R, R]`. -/
private theorem exists_contDiff_cutoff {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ ψ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n ψ) ∧ HasCompactSupport ψ ∧ (∀ x, |x| ≤ r → ψ x = 1) ∧
      tsupport ψ ⊆ Metric.closedBall 0 R := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hR⟩
  refine ⟨ψ, fun n ↦ ψ.contDiff, ψ.hasCompactSupport, fun x hx ↦ ?_, ψ.tsupport_eq.subset⟩
  refine ψ.one_of_mem_closedBall ?_
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]

/-! ### Splitting the complement of an interval -/

/-- The operator `1_{[a,b]} W 1_{[a,b]ᶜ}` is the sum of the operators `1_{[a,b]} W 1_{(-∞,a)}`
and `1_{[a,b]} W 1_{(b,∞)}`, see estimate (4.131) of the thesis. Its Schatten quasi-norm is
therefore controlled by the quasi-norms of the operators `1_Λ W 1_{Λᶜ}` for the half-lines
`Λ = (a, ∞)` and `Λ = (-∞, b)`. -/
theorem eSchattenNorm_rpow_indicatorCLM_Icc_comp_comp_compl_le
    (W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L W ∘L
        Lp.indicatorCLM ℂ 2 volume
          (measurableSet_Icc : MeasurableSet (Icc a b)).compl).eSchattenNorm p ^ p.toReal ≤
      2 * ((Lp.indicatorCLM ℂ 2 volume (measurableSet_Ioi : MeasurableSet (Ioi a)) ∘L W ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Ioi : MeasurableSet (Ioi a)).compl).eSchattenNorm p ^ p.toReal +
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iio : MeasurableSet (Iio b)) ∘L W ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Iio : MeasurableSet (Iio b)).compl).eSchattenNorm p ^ p.toReal) := by
  have hset : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
    ext x
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hd : Disjoint (Iio a) (Ioi b) := (Iio_disjoint_Ici hab).mono_right Ioi_subset_Ici_self
  have hsum : Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)).compl =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Iio : MeasurableSet (Iio a)) :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) +
        Lp.indicatorCLM ℂ 2 volume (measurableSet_Ioi : MeasurableSet (Ioi b)) := by
    rw [← Lp.indicatorCLM_union ℂ measurableSet_Iio measurableSet_Ioi hd]
    exact Lp.indicatorCLM_congr_set ℂ _ _ (.of_eq hset)
  rw [hsum, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
  refine (ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul _ _ hp₀ hp).trans ?_
  gcongr
  · refine Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_mono W _ _ _ _ ?_
      (.of_forall fun x hx ↦ lt_asymm hx) p
    filter_upwards [(Ioc_ae_eq_Icc (μ := volume) (a := a) (b := b)).mem_iff] with x hx hxI
    exact (hx.2 hxI).1
  · refine Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_mono W _ _ _ _ ?_
      (.of_forall fun x hx ↦ lt_asymm hx) p
    filter_upwards [(Ico_ae_eq_Icc (μ := volume) (a := a) (b := b)).mem_iff] with x hx hxI
    exact (hx.2 hxI).2

/-! ### Application of Sobolev's theorem -/

/-- Sobolev's estimate for the operators `1_Λ ∘ leftConvolutionOperator hF hG ∘ 1_{Λᶜ}`, where
`G q = exp (i η q) * h (q)` is a frequency shift of the multiplier kernel `h` of a smooth function
`χ` with support in `(-3, 3)` for the half-line `(-∞, 0)`, where `Λ` is one of the half-lines
`(-∞, 0)` and `(0, ∞)`, and where the support of `F` is contained in an interval of length
`2 β`. -/
theorem SobolevSchattenBound.exists_forall_eSchattenNorm_modulation_le
    (h : SobolevSchattenBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) χ) (hχs : tsupport χ ⊆ Metric.ball 0 3) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (l η u : ℝ) (F G : ℝ → ℂ), 2 ≤ l →
      ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) F → tsupport F ⊆ Metric.ball u β →
      (∀ x : ℝ, G x = cexp (I * (η * x)) * multiplierKernel l (Iio 0) χ x) →
      ∀ (Λ : Set ℝ) (hΛ : MeasurableSet Λ), (Λ = Iio 0 ∨ Λ = Ioi 0) →
      ∀ (hF : MemLp F 2 volume) (hG : MemLp G 2 volume),
        (Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG ∘L
            Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
          C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) β F ^ q := by
  obtain ⟨C₀, hC₀⟩ := h q hq hq1
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 3)
      ((subset_tsupport χ).trans (hχs.trans Metric.ball_subset_closedBall))
  have hρ : (3 : ℝ) ≤ 3 + 1 / β := le_add_of_nonneg_right (one_div_pos.2 hβ).le
  have hK : symbolNorm (⌈2 / q⌉₊ + 1) (3 + 1 / β) χ < ∞ := symbolNorm_lt_top hχ hχc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogβ : 0 ≤ Real.log (3 * β + 1) := Real.log_nonneg (by linarith)
  set c : ℝ := 1 + Real.log (3 * β + 1) / Real.log 2 with hc
  have hc₀ : 0 ≤ c := by positivity
  refine ⟨C₀ ^ q * ENNReal.ofReal c * symbolNorm (⌈2 / q⌉₊ + 1) (3 + 1 / β) χ ^ q,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg hq.le hK.ne),
    fun l η u F G hl hFc hFs hGη Λ hΛ hΛ' hF hG ↦ ?_⟩
  have hmk : MemLp (multiplierKernel l (Iio 0) χ) 2 volume :=
    memLp_multiplierKernel_of_hasCompactSupport (by linarith) measurableSet_Iio hχ.continuous hχc
  rw [eSchattenNorm_indicatorCLM_comp_leftConvolutionOperator_comp_of_modulation η hF hG hmk hGη
    hΛ hΛ.compl]
  have hprod : l * β * (3 + 1 / β) = l * (3 * β + 1) := by field_simp
  have h2 : 2 ≤ l * β * (3 + 1 / β) := by
    rw [hprod]
    nlinarith
  have key := hC₀ l β (3 + 1 / β) u 0 F χ hβ (by positivity) h2 hFc hχ hFs
    (hχs.trans (Metric.ball_subset_ball hρ)) Λ (Iio 0) hΛ hΛ' (Or.inl rfl) hF hmk
  have hlog : Real.log (l * β * (3 + 1 / β)) ≤ c * Real.log l := by
    rw [hprod, Real.log_mul (by linarith) (by linarith), hc, add_mul, one_mul,
      div_mul_eq_mul_div, add_le_add_iff_left, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hl) hlogβ
  calc (Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hmk ∘L
        Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q
    _ ≤ (C₀ * ENNReal.ofReal (Real.log (l * β * (3 + 1 / β))) ^ (1 / q) *
          symbolNorm (⌈1 / q⌉₊ + 1) β F * symbolNorm (⌈2 / q⌉₊ + 1) (3 + 1 / β) χ) ^ q :=
      ENNReal.rpow_le_rpow key hq.le
    _ = C₀ ^ q * ENNReal.ofReal (Real.log (l * β * (3 + 1 / β))) *
          symbolNorm (⌈1 / q⌉₊ + 1) β F ^ q * symbolNorm (⌈2 / q⌉₊ + 1) (3 + 1 / β) χ ^ q := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
        ENNReal.rpow_one]
    _ ≤ C₀ ^ q * ENNReal.ofReal (c * Real.log l) *
          symbolNorm (⌈1 / q⌉₊ + 1) β F ^ q * symbolNorm (⌈2 / q⌉₊ + 1) (3 + 1 / β) χ ^ q := by
      gcongr
    _ = C₀ ^ q * ENNReal.ofReal c * symbolNorm (⌈2 / q⌉₊ + 1) (3 + 1 / β) χ ^ q *
          ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) β F ^ q := by
      rw [ENNReal.ofReal_mul hc₀]
      ring

/-- Sobolev's estimate for the operators `1_Λ ∘ leftConvolutionOperator hF hG ∘ 1_{Λᶜ}`, where
`G` is the sine kernel `k_l`, where `Λ` is one of the half-lines `(-∞, 0)` and `(0, ∞)`, and
where the support of `F` is contained in an interval of length `2 β`. The sine kernel is the
difference of two frequency shifts of multiplier kernels of smooth functions with compact support,
see estimate (4.132) and equation (4.134) of the thesis. -/
theorem SobolevSchattenBound.exists_forall_eSchattenNorm_halfLine_le
    (h : SobolevSchattenBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (l u : ℝ) (F G : ℝ → ℂ), 2 ≤ l →
      ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) F → tsupport F ⊆ Metric.ball u β →
      (∀ x : ℝ, G x = ((sineKernel l x : ℝ) : ℂ)) →
      ∀ (Λ : Set ℝ) (hΛ : MeasurableSet Λ), (Λ = Iio 0 ∨ Λ = Ioi 0) →
      ∀ (hF : MemLp F 2 volume) (hG : MemLp G 2 volume),
        (Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG ∘L
            Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
          C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) β F ^ q := by
  -- the cut-off function `χ` in the frequency variable and its translates by `±1`
  obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀₁, hχ₀s⟩ :=
    exists_contDiff_cutoff (r := 1) (R := 3 / 2) one_pos (by norm_num)
  set χ : ℝ → ℂ := fun ξ ↦ ((χ₀ ξ : ℝ) : ℂ) with hχdef
  have hχ : ∀ n : ℕ, ContDiff ℝ n χ := fun n ↦ Complex.ofRealCLM.contDiff.comp (hχ₀ n)
  have hχc : HasCompactSupport χ := hχ₀c.comp_left Complex.ofReal_zero
  have hχ₁ : ∀ η ∈ Icc (-1 : ℝ) 1, χ η = 1 := fun η hη ↦ by
    simp only [hχdef, hχ₀₁ η (abs_le.2 hη), Complex.ofReal_one]
  have hχs : tsupport χ ⊆ Metric.closedBall 0 (3 / 2) :=
    (tsupport_comp_subset Complex.ofReal_zero χ₀).trans hχ₀s
  have hshift : ∀ s : ℝ, |s| ≤ 1 → ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) (fun ξ ↦ χ (ξ + s)) ∧
      tsupport (fun ξ ↦ χ (ξ + s)) ⊆ Metric.ball 0 3 := fun s hs ↦ by
    refine ⟨(hχ _).comp (contDiff_id.add contDiff_const), fun ξ hξ ↦ ?_⟩
    have h₁ : ξ + s ∈ tsupport χ :=
      (mem_tsupport_comp_homeomorph χ (Homeomorph.addRight s)).1 hξ
    have h₂ := hχs h₁
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h₂
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    rw [abs_le] at hs
    constructor <;> linarith
  have hone : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have hneg : |(-1 : ℝ)| ≤ 1 := by rw [abs_neg, abs_one]
  obtain ⟨C₁, hC₁, hC₁'⟩ :=
    h.exists_forall_eSchattenNorm_modulation_le hβ hq hq1 (hshift 1 hone).1 (hshift 1 hone).2
  obtain ⟨C₂, hC₂, hC₂'⟩ :=
    h.exists_forall_eSchattenNorm_modulation_le hβ hq hq1 (hshift (-1) hneg).1 (hshift (-1) hneg).2
  refine ⟨2 * (C₁ + C₂), ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩),
    fun l u F G hl hFc hFs hGk Λ hΛ hΛ' hF hG ↦ ?_⟩
  -- the decomposition of the sine kernel
  have hl₀ : l ≠ 0 := by linarith
  have hmod : ∀ η : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ cexp (I * (η * x))) volume ∧
      ∀ x : ℝ, ‖cexp (I * (η * x))‖ = 1 := fun η ↦
    ⟨Continuous.aestronglyMeasurable (by fun_prop), fun x ↦ by
      rw [mul_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]⟩
  have hmk : ∀ s : ℝ, |s| ≤ 1 →
      MemLp (multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + s))) 2 volume := fun s hs ↦
    memLp_multiplierKernel_of_hasCompactSupport hl₀ measurableSet_Iio (hshift s hs).1.continuous
      (hχc.comp_homeomorph (Homeomorph.addRight s))
  have hG₁ : MemLp (fun x : ℝ ↦ cexp (I * (l * x)) *
      multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + 1)) x) 2 volume :=
    (hmk 1 hone).unimodular_mul (hmod l).1 (hmod l).2
  have hG₂ : MemLp (fun x : ℝ ↦ cexp (I * ((-l : ℝ) * x)) *
      multiplierKernel l (Iio 0) (fun ξ ↦ χ (ξ + -1)) x) 2 volume :=
    (hmk (-1) hneg).unimodular_mul (hmod (-l)).1 (hmod (-l)).2
  have hdec : leftConvolutionOperator hF hG =
      leftConvolutionOperator hF hG₁ - leftConvolutionOperator hF hG₂ :=
    leftConvolutionOperator_eq_sub hF hG hG₁ hG₂ fun x ↦ by
      rw [hGk, sineKernel_eq_sub_multiplierKernel (hχ 0).continuous hχc hχ₁]
  have hop : Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG ∘L
      Lp.indicatorCLM ℂ 2 volume hΛ.compl =
      Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG₁ ∘L
        Lp.indicatorCLM ℂ 2 volume hΛ.compl +
      -(Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG₂ ∘L
        Lp.indicatorCLM ℂ 2 volume hΛ.compl) := by
    rw [hdec, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_eq_add_neg]
  have htri := ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul
    (Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG₁ ∘L
      Lp.indicatorCLM ℂ 2 volume hΛ.compl)
    (-(Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG₂ ∘L
      Lp.indicatorCLM ℂ 2 volume hΛ.compl))
    (ENNReal.ofReal_pos.2 hq).ne' (ENNReal.ofReal_le_one.2 hq1)
  rw [ENNReal.toReal_ofReal hq.le, ContinuousLinearMap.eSchattenNorm_neg, ← hop] at htri
  refine htri.trans ?_
  rw [mul_assoc, mul_assoc, add_mul]
  gcongr
  · rw [← mul_assoc]
    exact hC₁' l l u F _ hl hFc hFs (fun x ↦ rfl) Λ hΛ hΛ' hF hG₁
  · rw [← mul_assoc]
    exact hC₂' l (-l) u F _ hl hFc hFs (fun x ↦ rfl) Λ hΛ hΛ' hF hG₂

/-- Sobolev's estimate for the operators `1_Λ ∘ leftConvolutionOperator hF hG ∘ 1_{Λᶜ}`, where
`G` is the sine kernel `k_l`, where `Λ` is one of the half-lines `(-∞, c)` and `(c, ∞)`, and
where the support of `F` is contained in an interval of length `2 β`. This follows from the case
`c = 0` by a translation. -/
theorem SobolevSchattenBound.exists_forall_eSchattenNorm_halfLine_translate_le
    (h : SobolevSchattenBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (l c u : ℝ) (F G : ℝ → ℂ), 2 ≤ l →
      ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) F → tsupport F ⊆ Metric.ball u β →
      (∀ x : ℝ, G x = ((sineKernel l x : ℝ) : ℂ)) →
      ∀ (Λ : Set ℝ) (hΛ : MeasurableSet Λ), (Λ = Iio c ∨ Λ = Ioi c) →
      ∀ (hF : MemLp F 2 volume) (hG : MemLp G 2 volume),
        (Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hF hG ∘L
            Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
          C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) β F ^ q := by
  obtain ⟨C, hC, hC'⟩ := h.exists_forall_eSchattenNorm_halfLine_le hβ hq hq1
  refine ⟨C, hC, fun l c u F G hl hFc hFs hGk Λ hΛ hΛ' hF hG ↦ ?_⟩
  have hF' : MemLp (fun x ↦ F (c + x)) 2 volume :=
    hF.comp_measurePreserving (measurePreserving_add_left volume c)
  have hFc' : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) (fun x ↦ F (c + x)) :=
    hFc.comp (contDiff_const.add contDiff_id)
  have hFs' : tsupport (fun x ↦ F (c + x)) ⊆ Metric.ball (u - c) β := fun x hx ↦ by
    have h₁ := hFs ((mem_tsupport_comp_homeomorph F (Homeomorph.addLeft c)).1 hx)
    rw [Metric.mem_ball, Real.dist_eq] at h₁ ⊢
    rwa [show x - (u - c) = c + x - u by ring]
  rw [← symbolNorm_comp_const_add _ _ F c]
  rcases hΛ' with rfl | rfl
  · have h₀ : MeasurableSet (Iio (0 : ℝ)) := measurableSet_Iio
    rw [← eSchattenNorm_indicatorCLM_comp_leftConvolutionOperator_comp_of_translation c hF hG hF'
      hΛ h₀ hΛ.compl h₀.compl (fun x ↦ by simp) (fun x ↦ by simp)]
    exact hC' l (u - c) _ G hl hFc' hFs' hGk (Iio 0) h₀ (Or.inl rfl) hF' hG
  · have h₀ : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    rw [← eSchattenNorm_indicatorCLM_comp_leftConvolutionOperator_comp_of_translation c hF hG hF'
      hΛ h₀ hΛ.compl h₀.compl (fun x ↦ by simp) (fun x ↦ by simp)]
    exact hC' l (u - c) _ G hl hFc' hFs' hGk (Ioi 0) h₀ (Or.inr rfl) hF' hG

/-- **Lemma 4.3.3** of the thesis for an interval `[a, a + β]`: Sobolev's estimate implies that
the `q`-th power of the Schatten quasi-norm of `1_{[a,a+β]} T_l'' 1_{[a,a+β]ᶜ}` is bounded by a
constant times `log l` times the `q`-th power of the maximum of the derivatives of `f_l` up to
order `⌈1 / q⌉ + 1` on the interval `[a - β / 2, a + 3 β / 2]`, for `0 < q ≤ 1` and `l ≥ 2`. The
constant depends only on `β` and `q`. -/
theorem SobolevSchattenBound.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le
    (h : SobolevSchattenBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∀ l a : ℝ, 2 ≤ l →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a (a + β))) ∘L
          leftSineOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Icc : MeasurableSet (Icc a (a + β))).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * Real.log l) *
          (⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ w ∈ Icc (a - β / 2) (a + 3 * β / 2),
            ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ) ^ q := by
  obtain ⟨C, hC, hC'⟩ := h.exists_forall_eSchattenNorm_halfLine_translate_le hβ hq hq1
  -- the cut-off function `ψ` in the space variable
  obtain ⟨ψ, hψ, hψc, hψ₁, hψs⟩ :=
    exists_contDiff_cutoff (r := β / 2) (R := 3 * β / 4) (by positivity) (by linarith)
  obtain ⟨A, hA⟩ := exists_forall_norm_iteratedDeriv_le (hψ (⌈1 / q⌉₊ + 1)) hψc
  set D : ℝ := ((⌈1 / q⌉₊ + 1 : ℕ) + 1) * A *
    ∑ k ∈ Finset.range (⌈1 / q⌉₊ + 1 + 1), (2 * β) ^ k
  have hfin : 4 * C * ENNReal.ofReal D ^ q ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC)
      (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
  refine ⟨(4 * C * ENNReal.ofReal D ^ q).toReal, fun l a hl ↦ ?_⟩
  set B : ℝ≥0∞ := ⨆ k ∈ Finset.range (⌈1 / q⌉₊ + 2), ⨆ w ∈ Icc (a - β / 2) (a + 3 * β / 2),
    ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ
  -- the function `φ = ψ (· - a - β / 2) * f_l`, which agrees with `f_l` on `[a, a + β]`
  set Ψ : ℝ → ℝ := fun x ↦ ψ (x - (a + β / 2)) with hΨ
  set φ : ℝ → ℂ := fun x ↦ ((Ψ x * smoothedIndicator l x : ℝ) : ℂ) with hφdef
  have hΨc : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) Ψ := (hψ _).comp (contDiff_id.sub contDiff_const)
  have hΨs : tsupport Ψ ⊆ Metric.closedBall (a + β / 2) (3 * β / 4) := fun x hx ↦ by
    have h₁ : x - (a + β / 2) ∈ tsupport ψ :=
      (mem_tsupport_comp_homeomorph ψ (Homeomorph.subRight (a + β / 2))).1 hx
    have h₂ := hψs h₁
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h₂
  have hφc : ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) φ :=
    Complex.ofRealCLM.contDiff.comp (hΨc.mul (contDiff_smoothedIndicator l))
  have hφΨ : tsupport φ ⊆ tsupport Ψ := closure_mono fun x hx hx' ↦ hx (by
    rw [hφdef]
    simp only [hx', zero_mul, Complex.ofReal_zero])
  have hφs : tsupport φ ⊆ Metric.ball (a + β / 2) β := fun x hx ↦
    Metric.closedBall_subset_ball (by linarith) (hΨs (hφΨ hx))
  have hφ : MemLp φ 2 volume := hφc.continuous.memLp_of_hasCompactSupport
    (IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
      (hφΨ.trans hΨs))
  -- the symbol norm of `φ`
  have hN : symbolNorm (⌈1 / q⌉₊ + 1) β φ ≤ ENNReal.ofReal D * B := by
    refine symbolNorm_ofReal_mul_le hβ.le hΨc (contDiff_smoothedIndicator l) (fun k hk x ↦ ?_)
      (hΨs.trans fun x hx ↦ ?_)
    · rw [hΨ, iteratedDeriv_comp_sub_const, ← Real.norm_eq_abs]
      exact hA k hk _
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      exact ⟨by linarith, by linarith⟩
  -- replace `f_l` by `φ`
  have hI : Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a (a + β))) ∘L
      leftSineOperator l ∘L Lp.indicatorCLM ℂ 2 volume
        (measurableSet_Icc : MeasurableSet (Icc a (a + β))).compl =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a (a + β))) ∘L
        leftConvolutionOperator hφ (memLp_sineKernel l).ofReal ∘L Lp.indicatorCLM ℂ 2 volume
          (measurableSet_Icc : MeasurableSet (Icc a (a + β))).compl := by
    rw [leftSineOperator, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      indicatorCLM_comp_leftConvolutionOperator_congr _ hφ _ measurableSet_Icc fun x hx ↦ ?_]
    have hx' : |x - (a + β / 2)| ≤ β / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hφdef, hΨ]
    simp only [hψ₁ _ hx', one_mul]
    rfl
  rw [hI]
  have hsplit := eSchattenNorm_rpow_indicatorCLM_Icc_comp_comp_compl_le
    (leftConvolutionOperator hφ (memLp_sineKernel l).ofReal)
    (le_add_of_nonneg_right hβ.le : a ≤ a + β) (ENNReal.ofReal_pos.2 hq).ne'
    (ENNReal.ofReal_le_one.2 hq1)
  rw [ENNReal.toReal_ofReal hq.le] at hsplit
  have h₁ := hC' l a (a + β / 2) φ _ hl hφc hφs (fun x ↦ rfl) (Ioi a) measurableSet_Ioi
    (Or.inr rfl) hφ (memLp_sineKernel l).ofReal
  have h₂ := hC' l (a + β) (a + β / 2) φ _ hl hφc hφs (fun x ↦ rfl) (Iio (a + β))
    measurableSet_Iio (Or.inl rfl) hφ (memLp_sineKernel l).ofReal
  calc (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a (a + β))) ∘L
          leftConvolutionOperator hφ (memLp_sineKernel l).ofReal ∘L Lp.indicatorCLM ℂ 2 volume
            (measurableSet_Icc : MeasurableSet (Icc a (a + β))).compl).eSchattenNorm
        (ENNReal.ofReal q) ^ q
    _ ≤ 2 * (C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) β φ ^ q +
          C * ENNReal.ofReal (Real.log l) * symbolNorm (⌈1 / q⌉₊ + 1) β φ ^ q) :=
      hsplit.trans (by gcongr)
    _ ≤ 2 * (C * ENNReal.ofReal (Real.log l) * (ENNReal.ofReal D * B) ^ q +
          C * ENNReal.ofReal (Real.log l) * (ENNReal.ofReal D * B) ^ q) := by
      gcongr
    _ = ENNReal.ofReal ((4 * C * ENNReal.ofReal D ^ q).toReal * Real.log l) * B ^ q := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      ring

end EnhancedAreaLaws
