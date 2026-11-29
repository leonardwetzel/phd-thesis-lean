/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLM

/-!
# Composition and restriction of integral operators with square-integrable kernels

Let `μ`, `ν` and `ρ` be measures on `X`, `Y` and `Z`, where `ν` and `ρ` are s-finite, and let `k`
and `j` be square-integrable functions on `X × Y` and `Y × Z`. The composition of the integral
operators with kernels `k` and `j` is again an integral operator with a square-integrable kernel,
namely with the kernel `(x, z) ↦ ∫ y, k (x, y) * j (y, z) ∂ν`. We also show that an integral
operator determines its kernel, and that the integral operator with kernel `k`, multiplied from
the left and from the right by the indicator functions of measurable sets `s` and `t`, is the
integral operator with kernel `(s ×ˢ t).indicator k`.

## Main definitions

* `MeasureTheory.Lp.compKernel k j`: the composition `(x, z) ↦ ∫ y, k (x, y) * j (y, z) ∂ν` of the
  kernels `k : Lp 𝕜 2 (μ.prod ν)` and `j : Lp 𝕜 2 (ν.prod ρ)`, as a term of `Lp 𝕜 2 (μ.prod ρ)`.

## Main statements

* `MeasureTheory.integralOperator_comp_integralOperator`: the composition of the integral
  operators with kernels `k` and `j` is the integral operator with kernel `Lp.compKernel k j`.
* `MeasureTheory.Lp.coeFn_compKernel`: for almost every `(x, z)`, the value of `Lp.compKernel k j`
  at `(x, z)` is `∫ y, k (x, y) * j (y, z) ∂ν`. The integral converges absolutely for almost every
  `(x, z)` by `MeasureTheory.MemLp.ae_integrable_prod_mul_prod`. The version for kernels which are
  given by functions is `MeasureTheory.Lp.coeFn_compKernel_toLp`.
* `MeasureTheory.Lp.norm_compKernel_le`: `‖Lp.compKernel k j‖ ≤ ‖k‖ * ‖j‖`.
* `MeasureTheory.adjoint_integralOperator_comp_integralOperator`: if `S` and `T` are the integral
  operators with kernels `k₁` and `k₂`, then `S† ∘ T` is the integral operator with kernel
  `(y₁, y₂) ↦ ∫ x, conj (k₁ (x, y₁)) * k₂ (x, y₂) ∂μ`, see
  `MeasureTheory.Lp.coeFn_compKernel_adjointKernel`.
* `MeasureTheory.integralOperator_injective`: an integral operator determines its kernel.
* `MeasureTheory.indicatorCLM_comp_integralOperator_comp_indicatorCLM`: the operator
  `1_s ∘ T ∘ 1_t`, where `T` is the integral operator with kernel `k` and `1_s` denotes
  multiplication by the indicator function of `s`, is the integral operator with kernel
  `(s ×ˢ t).indicator k`.
* `MeasureTheory.eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_comp_indicatorCLM`: the
  square of the Hilbert-Schmidt norm of `1_s ∘ T ∘ 1_t` is the integral of `‖k‖ ^ 2` over `s ×ˢ t`.

The file also contains auxiliary results which do not involve integral operators.

* `MeasureTheory.setLIntegral_prod_of_measurableSet`: Tonelli's theorem for the integral over a
  product of two measurable sets, where the first measure need not be s-finite.
* `MeasureTheory.Lp.eNorm_sq_indicatorCLM_apply`: the squared norm of `s.indicator f` in `L²` as a
  Lebesgue integral over `s`.
* `MeasureTheory.MemLp.integral_prod_mul_prod`: if `K` and `J` are square-integrable, then so is
  `(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν`.

## Implementation notes

As in the definition of `MeasureTheory.integralOperator`, the kernels are terms of `Lp` and not
functions. The versions of the results for kernels `hK.toLp K` which are given by a function `K`
have `toLp` in their names.

The composition of a kernel on `X × Y` with a kernel on `Y × Z` requires that `ν` and `ρ` are
s-finite, while `μ` is arbitrary. The results on `S† ∘ T` involve the adjoint kernel and require
that all three measures are s-finite. The uniqueness of the kernel and the results on indicator
functions only require that `ν` is s-finite, as does the definition of
`MeasureTheory.integralOperator`.

The proof that `(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν` is almost everywhere strongly measurable
replaces `K` and `J` by strongly measurable functions. This changes the integral only for `(x, z)`
in a null set, see `MeasureTheory.integral_prod_mul_prod_congr_ae`.
-/

@[expose] public section

open scoped ENNReal InnerProduct ComplexConjugate

namespace MeasureTheory

/-! ### Auxiliary results on Lebesgue integrals and `ℒ²` seminorms -/

section Aux

variable {α β ε : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β}

private theorem eLpNorm_two_sq [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_rpow_toReal_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hf

/-- **Tonelli's theorem** for the integral over a product of two measurable sets. In contrast to
`MeasureTheory.setLIntegral_prod`, the measure `μ` need not be s-finite, but the sets are assumed
to be measurable. -/
theorem setLIntegral_prod_of_measurableSet [SFinite ν] {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (f : α × β → ℝ≥0∞)
    (hf : AEMeasurable f ((μ.prod ν).restrict (s ×ˢ t))) :
    ∫⁻ z in s ×ˢ t, f z ∂μ.prod ν = ∫⁻ x in s, ∫⁻ y in t, f (x, y) ∂ν ∂μ := by
  rw [← lintegral_indicator (hs.prod ht),
    lintegral_prod _ ((aemeasurable_indicator_iff (hs.prod ht)).mpr hf), ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, ← lintegral_indicator ht]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ t <;> simp [hx, hy]
  · simp [hx]

/-- The squared norm of `indicatorCLM 𝕜 2 μ hs f` is the Lebesgue integral of `‖f x‖ₑ ^ 2` over
`s`. -/
theorem Lp.eNorm_sq_indicatorCLM_apply {E : Type*} [NormedAddCommGroup E] (𝕜 : Type*)
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {s : Set α} (hs : MeasurableSet s)
    (f : Lp E 2 μ) : ‖indicatorCLM 𝕜 2 μ hs f‖ₑ ^ 2 = ∫⁻ x in s, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [indicatorCLM_apply, eNorm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_two_sq (Lp.aestronglyMeasurable f).restrict]

end Aux

variable {X Y Z 𝕜 : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {mZ : MeasurableSpace Z} {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

/-! ### The composition of two square-integrable kernels -/

section Prod

variable [SFinite ν] [SFinite ρ] {K K' : X × Y → 𝕜} {J J' : Y × Z → 𝕜}

/-- If `K` and `J` are strongly measurable, then so is `(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν`. -/
theorem StronglyMeasurable.integral_prod_mul_prod (hK : StronglyMeasurable K)
    (hJ : StronglyMeasurable J) :
    StronglyMeasurable fun p : X × Z ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν := by
  have h : StronglyMeasurable fun q : (X × Z) × Y ↦ K (q.1.1, q.2) * J (q.2, q.1.2) :=
    (hK.comp_measurable (by fun_prop)).mul (hJ.comp_measurable (by fun_prop))
  exact h.integral_prod_right'

/-- Up to almost everywhere equality, the function `(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν` only
depends on the almost everywhere equivalence classes of `K` and `J`. -/
theorem integral_prod_mul_prod_congr_ae (hK : K =ᵐ[μ.prod ν] K') (hJ : J =ᵐ[ν.prod ρ] J') :
    (fun p : X × Z ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν) =ᵐ[μ.prod ρ]
      fun p ↦ ∫ y, K' (p.1, y) * J' (y, p.2) ∂ν := by
  have hK' : ∀ᵐ p ∂μ.prod ρ, ∀ᵐ y ∂ν, K (p.1, y) = K' (p.1, y) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hK)
  have hJ' : ∀ᵐ p ∂μ.prod ρ, ∀ᵐ y ∂ν, J (y, p.2) = J' (y, p.2) :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hJ))
  filter_upwards [hK', hJ'] with p hp₁ hp₂
  refine integral_congr_ae ?_
  filter_upwards [hp₁, hp₂] with y h₁ h₂
  rw [h₁, h₂]

/-- If `K` and `J` are almost everywhere strongly measurable, then so is
`(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν`. -/
theorem AEStronglyMeasurable.integral_prod_mul_prod (hK : AEStronglyMeasurable K (μ.prod ν))
    (hJ : AEStronglyMeasurable J (ν.prod ρ)) :
    AEStronglyMeasurable (fun p : X × Z ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν) (μ.prod ρ) :=
  ⟨_, hK.stronglyMeasurable_mk.integral_prod_mul_prod hJ.stronglyMeasurable_mk,
    integral_prod_mul_prod_congr_ae hK.ae_eq_mk hJ.ae_eq_mk⟩

/-- The `ℒ²` seminorm of `(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν` is bounded by the product of the
`ℒ²` seminorms of `K` and `J`. -/
theorem eLpNorm_integral_prod_mul_prod_le (hK : AEStronglyMeasurable K (μ.prod ν))
    (hJ : AEStronglyMeasurable J (ν.prod ρ)) :
    eLpNorm (fun p : X × Z ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν) 2 (μ.prod ρ) ≤
      eLpNorm K 2 (μ.prod ν) * eLpNorm J 2 (ν.prod ρ) := by
  have hK2 : AEMeasurable (fun z ↦ ‖K z‖ₑ ^ 2) (μ.prod ν) := hK.eNorm.pow_const 2
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_prod_sq (hK.integral_prod_mul_prod hJ), eLpNorm_two_sq hK, lintegral_prod _ hK2,
    ← lintegral_mul_const'' _ hK2.lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hK.prodMk_left] with x hx
  rw [← eLpNorm_two_sq hx, ← mul_pow]
  gcongr
  -- For fixed `x`, the function `z ↦ ∫ y, K (x, y) * J (y, z) ∂ν` is the image of `K (x, ·)`
  -- under the integral operator with kernel `(z, y) ↦ J (y, z)`.
  calc eLpNorm (fun z ↦ ∫ y, K (x, y) * J (y, z) ∂ν) 2 ρ
    _ = eLpNorm (fun z ↦ ∫ y, (J ∘ Prod.swap) (z, y) * K (x, y) ∂ν) 2 ρ := by
      simp only [Function.comp_apply, Prod.swap_prod_mk, mul_comm]
    _ ≤ eLpNorm (J ∘ Prod.swap) 2 (ρ.prod ν) * eLpNorm (fun y ↦ K (x, y)) 2 ν :=
      eLpNorm_integral_prod_mul_le hJ.prod_swap hx
    _ = eLpNorm (fun y ↦ K (x, y)) 2 ν * eLpNorm J 2 (ν.prod ρ) := by
      rw [eLpNorm_comp_measurePreserving hJ Measure.measurePreserving_swap, mul_comm]

/-- If `K` and `J` are square-integrable on `X × Y` and `Y × Z`, then the function
`(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν` is square-integrable on `X × Z`. -/
theorem MemLp.integral_prod_mul_prod (hK : MemLp K 2 (μ.prod ν)) (hJ : MemLp J 2 (ν.prod ρ)) :
    MemLp (fun p : X × Z ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν) 2 (μ.prod ρ) :=
  (eLpNorm_integral_prod_mul_prod_le hK.aestronglyMeasurable hJ.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hK.eLpNorm_lt_top hJ.eLpNorm_lt_top)

/-- If `K` and `J` are square-integrable on `X × Y` and `Y × Z`, then the function
`y ↦ K (x, y) * J (y, z)` is integrable for almost every `(x, z)`. -/
theorem MemLp.ae_integrable_prod_mul_prod (hK : MemLp K 2 (μ.prod ν)) (hJ : MemLp J 2 (ν.prod ρ)) :
    ∀ᵐ p ∂μ.prod ρ, Integrable (fun y ↦ K (p.1, y) * J (y, p.2)) ν := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hK.prodMk_left,
    Measure.quasiMeasurePreserving_snd.ae hJ.prodMk_right] with p hp₁ hp₂
  exact hp₁.integrable_mul hp₂

end Prod

section CompKernel

variable [SFinite ν] [SFinite ρ]

namespace Lp

/-- The composition `(x, z) ↦ ∫ y, k (x, y) * j (y, z) ∂ν` of two square-integrable kernels `k`
and `j`. This is the kernel of the composition of the integral operators with kernels `k` and
`j`, see `MeasureTheory.integralOperator_comp_integralOperator`. -/
noncomputable def compKernel (k : Lp 𝕜 2 (μ.prod ν)) (j : Lp 𝕜 2 (ν.prod ρ)) : Lp 𝕜 2 (μ.prod ρ) :=
  ((Lp.memLp k).integral_prod_mul_prod (Lp.memLp j)).toLp fun p ↦ ∫ y, k (p.1, y) * j (y, p.2) ∂ν

/-- The composition of the kernels `k` and `j` is almost everywhere given by
`(x, z) ↦ ∫ y, k (x, y) * j (y, z) ∂ν`. -/
theorem coeFn_compKernel (k : Lp 𝕜 2 (μ.prod ν)) (j : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel k j =ᵐ[μ.prod ρ] fun p ↦ ∫ y, k (p.1, y) * j (y, p.2) ∂ν :=
  MemLp.coeFn_toLp _

/-- The composition of the kernels given by square-integrable functions `K` and `J`. -/
theorem compKernel_toLp {K : X × Y → 𝕜} {J : Y × Z → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hJ : MemLp J 2 (ν.prod ρ)) :
    compKernel (hK.toLp K) (hJ.toLp J) =
      (hK.integral_prod_mul_prod hJ).toLp fun p ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν :=
  MemLp.toLp_congr _ _ (integral_prod_mul_prod_congr_ae hK.coeFn_toLp hJ.coeFn_toLp)

/-- The composition of the kernels given by square-integrable functions `K` and `J` is almost
everywhere given by `(x, z) ↦ ∫ y, K (x, y) * J (y, z) ∂ν`. -/
theorem coeFn_compKernel_toLp {K : X × Y → 𝕜} {J : Y × Z → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hJ : MemLp J 2 (ν.prod ρ)) :
    compKernel (hK.toLp K) (hJ.toLp J) =ᵐ[μ.prod ρ] fun p ↦ ∫ y, K (p.1, y) * J (y, p.2) ∂ν := by
  rw [compKernel_toLp]
  exact MemLp.coeFn_toLp _

/-- The `L²` norm of the composition of two kernels is bounded by the product of their `L²`
norms. -/
theorem norm_compKernel_le (k : Lp 𝕜 2 (μ.prod ν)) (j : Lp 𝕜 2 (ν.prod ρ)) :
    ‖compKernel k j‖ ≤ ‖k‖ * ‖j‖ := by
  rw [compKernel, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness)
    (eLpNorm_integral_prod_mul_prod_le (Lp.aestronglyMeasurable k) (Lp.aestronglyMeasurable j))

end Lp

/-! ### The composition of two integral operators -/

/-- The composition of the integral operators with square-integrable kernels `k` and `j` is the
integral operator with kernel `(x, z) ↦ ∫ y, k (x, y) * j (y, z) ∂ν`. -/
theorem integralOperator_comp_integralOperator (k : Lp 𝕜 2 (μ.prod ν)) (j : Lp 𝕜 2 (ν.prod ρ)) :
    integralOperator k ∘L integralOperator j = integralOperator (Lp.compKernel k j) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [integralOperator_ae_eq k (integralOperator j u),
    integralOperator_ae_eq (Lp.compKernel k j) u, (Lp.memLp k).prodMk_left,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_compKernel k j)] with x hx₁ hx₂ hkx hc
  rw [ContinuousLinearMap.comp_apply, hx₁, hx₂]
  calc ∫ y, k (x, y) * integralOperator j u y ∂ν
    _ = ∫ y, ∫ z, k (x, y) * j (y, z) * u z ∂ρ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [integralOperator_ae_eq j u] with y hy
      simp_rw [hy, mul_assoc, integral_const_mul]
    -- Fubini's theorem applies, since `(y, z) ↦ k (x, y) * j (y, z) * u z` is integrable.
    _ = ∫ z, ∫ y, k (x, y) * j (y, z) * u z ∂ν ∂ρ :=
      integral_integral_swap (hkx.integrable_mul_mul_prod (Lp.memLp j) (Lp.memLp u))
    _ = ∫ z, Lp.compKernel k j (x, z) * u z ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hc] with z hz
      rw [hz, integral_mul_const]

end CompKernel

/-! ### The adjoint of an integral operator times an integral operator -/

section AdjointComp

variable {Y₁ Y₂ : Type*} {mY₁ : MeasurableSpace Y₁} {mY₂ : MeasurableSpace Y₂}
  {ν₁ : Measure Y₁} {ν₂ : Measure Y₂} [SFinite μ] [SFinite ν₁] [SFinite ν₂]

/-- If `S` and `T` are the integral operators with square-integrable kernels `k₁` and `k₂`, then
`S† ∘ T` is the integral operator with kernel
`(y₁, y₂) ↦ ∫ x, conj (k₁ (x, y₁)) * k₂ (x, y₂) ∂μ`. -/
theorem adjoint_integralOperator_comp_integralOperator (k₁ : Lp 𝕜 2 (μ.prod ν₁))
    (k₂ : Lp 𝕜 2 (μ.prod ν₂)) :
    (integralOperator k₁)† ∘L integralOperator k₂ =
      integralOperator (Lp.compKernel (Lp.adjointKernel k₁) k₂) := by
  rw [adjoint_integralOperator, integralOperator_comp_integralOperator]

namespace Lp

/-- The composition of the adjoint kernel of the kernel given by a square-integrable function
`K₁` with the kernel given by a square-integrable function `K₂` is almost everywhere given by
`(y₁, y₂) ↦ ∫ x, conj (K₁ (x, y₁)) * K₂ (x, y₂) ∂μ`. -/
theorem coeFn_compKernel_adjointKernel_toLp {K₁ : X × Y₁ → 𝕜} {K₂ : X × Y₂ → 𝕜}
    (hK₁ : MemLp K₁ 2 (μ.prod ν₁)) (hK₂ : MemLp K₂ 2 (μ.prod ν₂)) :
    compKernel (adjointKernel (hK₁.toLp K₁)) (hK₂.toLp K₂) =ᵐ[ν₁.prod ν₂]
      fun p ↦ ∫ x, conj (K₁ (x, p.1)) * K₂ (x, p.2) ∂μ := by
  rw [adjointKernel_toLp]
  exact coeFn_compKernel_toLp hK₁.star.swap hK₂

/-- The composition of the adjoint kernel of `k₁` with the kernel `k₂` is almost everywhere given
by `(y₁, y₂) ↦ ∫ x, conj (k₁ (x, y₁)) * k₂ (x, y₂) ∂μ`. -/
theorem coeFn_compKernel_adjointKernel (k₁ : Lp 𝕜 2 (μ.prod ν₁)) (k₂ : Lp 𝕜 2 (μ.prod ν₂)) :
    compKernel (adjointKernel k₁) k₂ =ᵐ[ν₁.prod ν₂]
      fun p ↦ ∫ x, conj (k₁ (x, p.1)) * k₂ (x, p.2) ∂μ := by
  simpa only [Lp.toLp_coeFn] using
    coeFn_compKernel_adjointKernel_toLp (Lp.memLp k₁) (Lp.memLp k₂)

end Lp

end AdjointComp

/-! ### Uniqueness of the kernel -/

section Injective

variable [SFinite ν]

/-- An integral operator with square-integrable kernel determines its kernel. -/
theorem integralOperator_injective :
    Function.Injective (integralOperator : Lp 𝕜 2 (μ.prod ν) → Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) := by
  intro k k' h
  -- The Hilbert-Schmidt norm of `integralOperator (k - k')` is `‖k - k'‖ₑ`.
  have h0 : (integralOperator (k - k')).eSchattenNorm 2 = 0 := by
    rw [integralOperator_sub, h, sub_self, ContinuousLinearMap.eSchattenNorm_zero_map]
  rwa [eSchattenNorm_two_integralOperator, eNorm_eq_zero, sub_eq_zero] at h0

/-- Two integral operators with square-integrable kernels agree if and only if their kernels
agree. -/
@[simp]
theorem integralOperator_inj {k k' : Lp 𝕜 2 (μ.prod ν)} :
    integralOperator k = integralOperator k' ↔ k = k' :=
  integralOperator_injective.eq_iff

@[simp]
theorem integralOperator_eq_zero_iff {k : Lp 𝕜 2 (μ.prod ν)} : integralOperator k = 0 ↔ k = 0 := by
  rw [← integralOperator_zero, integralOperator_inj]

/-- The integral operators whose kernels are given by square-integrable functions `K` and `K'`
agree if and only if `K` and `K'` agree almost everywhere. -/
theorem integralOperator_toLp_eq_toLp_iff {K K' : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hK' : MemLp K' 2 (μ.prod ν)) :
    integralOperator (hK.toLp K) = integralOperator (hK'.toLp K') ↔ K =ᵐ[μ.prod ν] K' := by
  rw [integralOperator_inj, MemLp.toLp_eq_toLp_iff]

/-- The integral operators whose kernels are given by almost everywhere equal square-integrable
functions agree. -/
theorem integralOperator_toLp_congr {K K' : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hK' : MemLp K' 2 (μ.prod ν)) (h : K =ᵐ[μ.prod ν] K') :
    integralOperator (hK.toLp K) = integralOperator (hK'.toLp K') :=
  congr_arg integralOperator (MemLp.toLp_congr hK hK' h)

/-- If `T` is the integral operator whose kernel is given by a square-integrable function `K`,
and if `K'` agrees with `K` almost everywhere, then `T` is the integral operator whose kernel is
given by `K'`. -/
theorem eq_integralOperator_toLp_of_ae_eq {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {K K' : X × Y → 𝕜}
    {hK : MemLp K 2 (μ.prod ν)} (hT : T = integralOperator (hK.toLp K))
    (hK' : MemLp K' 2 (μ.prod ν)) (h : K =ᵐ[μ.prod ν] K') :
    T = integralOperator (hK'.toLp K') :=
  hT.trans (integralOperator_toLp_congr hK hK' h)

end Injective

/-! ### Restriction of an integral operator by indicator functions -/

section Indicator

variable [SFinite ν] {s : Set X} {t : Set Y}

/-- Multiplication by the indicator function of a measurable set `s`, after the integral operator
with kernel `k`, is the integral operator with kernel `(s ×ˢ univ).indicator k`. -/
theorem indicatorCLM_comp_integralOperator (hs : MeasurableSet s) (k : Lp 𝕜 2 (μ.prod ν)) :
    Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator k =
      integralOperator (Lp.indicatorCLM 𝕜 2 (μ.prod ν) (hs.prod .univ) k) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_indicatorCLM 𝕜 hs (integralOperator k u), integralOperator_ae_eq k u,
    integralOperator_ae_eq (Lp.indicatorCLM 𝕜 2 (μ.prod ν) (hs.prod .univ) k) u,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_indicatorCLM 𝕜 (hs.prod .univ) k)] with x h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, h₁, h₃]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, h₂]
    refine integral_congr_ae ?_
    filter_upwards [h₄] with y hy
    simp [hy, hx]
  · rw [Set.indicator_of_notMem hx]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [h₄] with y hy
    simp [hy, hx]

/-- The integral operator with kernel `k`, after multiplication by the indicator function of a
measurable set `t`, is the integral operator with kernel `(univ ×ˢ t).indicator k`. -/
theorem integralOperator_comp_indicatorCLM (ht : MeasurableSet t) (k : Lp 𝕜 2 (μ.prod ν)) :
    integralOperator k ∘L Lp.indicatorCLM 𝕜 2 ν ht =
      integralOperator (Lp.indicatorCLM 𝕜 2 (μ.prod ν) (MeasurableSet.univ.prod ht) k) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [integralOperator_ae_eq k (Lp.indicatorCLM 𝕜 2 ν ht u),
    integralOperator_ae_eq (Lp.indicatorCLM 𝕜 2 (μ.prod ν) (MeasurableSet.univ.prod ht) k) u,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_indicatorCLM 𝕜 (MeasurableSet.univ.prod ht) k)]
    with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂]
  refine integral_congr_ae ?_
  filter_upwards [h₃, Lp.coeFn_indicatorCLM 𝕜 ht u] with y hy₁ hy₂
  rw [hy₁, hy₂]
  by_cases hy : y ∈ t <;> simp [hy]

/-- The integral operator with kernel `k`, between the multiplications by the indicator functions
of measurable sets `s` and `t`, is the integral operator with kernel `(s ×ˢ t).indicator k`. -/
theorem indicatorCLM_comp_integralOperator_comp_indicatorCLM (hs : MeasurableSet s)
    (ht : MeasurableSet t) (k : Lp 𝕜 2 (μ.prod ν)) :
    Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator k ∘L Lp.indicatorCLM 𝕜 2 ν ht =
      integralOperator (Lp.indicatorCLM 𝕜 2 (μ.prod ν) (hs.prod ht) k) := by
  have h : (s ×ˢ Set.univ) ∩ (Set.univ ×ˢ t) = s ×ˢ t := by
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  rw [integralOperator_comp_indicatorCLM, indicatorCLM_comp_integralOperator,
    Lp.indicatorCLM_indicatorCLM, Lp.indicatorCLM_congr_set 𝕜 _ (hs.prod ht) (.of_eq h)]

/-- The square of the Hilbert-Schmidt norm of the integral operator with kernel `k`, between the
multiplications by the indicator functions of measurable sets `s` and `t`, is the integral of
`‖k‖ ^ 2` over `s ×ˢ t`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_comp_indicatorCLM
    (hs : MeasurableSet s) (ht : MeasurableSet t) (k : Lp 𝕜 2 (μ.prod ν)) :
    (Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator k ∘L
        Lp.indicatorCLM 𝕜 2 ν ht).eSchattenNorm 2 ^ 2 =
      ∫⁻ p in s ×ˢ t, ‖k p‖ₑ ^ 2 ∂μ.prod ν := by
  rw [indicatorCLM_comp_integralOperator_comp_indicatorCLM, eSchattenNorm_two_integralOperator,
    Lp.eNorm_sq_indicatorCLM_apply]

/-- The square of the Hilbert-Schmidt norm of the integral operator whose kernel is given by a
square-integrable function `K`, between the multiplications by the indicator functions of
measurable sets `s` and `t`, is the integral of `‖K‖ ^ 2` over `s ×ˢ t`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM
    (hs : MeasurableSet s) (ht : MeasurableSet t) {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    (Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator (hK.toLp K) ∘L
        Lp.indicatorCLM 𝕜 2 ν ht).eSchattenNorm 2 ^ 2 =
      ∫⁻ p in s ×ˢ t, ‖K p‖ₑ ^ 2 ∂μ.prod ν := by
  rw [eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_comp_indicatorCLM]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hK.coeFn_toLp] with p hp
  rw [hp]

/-- The square of the Hilbert-Schmidt norm of the integral operator whose kernel is given by a
square-integrable function `K`, between the multiplications by the indicator functions of
measurable sets `s` and `t`, as an iterated integral of `‖K‖ ^ 2` over `s` and `t`. -/
theorem eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM'
    (hs : MeasurableSet s) (ht : MeasurableSet t) {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    (Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator (hK.toLp K) ∘L
        Lp.indicatorCLM 𝕜 2 ν ht).eSchattenNorm 2 ^ 2 =
      ∫⁻ x in s, ∫⁻ y in t, ‖K (x, y)‖ₑ ^ 2 ∂ν ∂μ := by
  rw [eSchattenNorm_two_sq_indicatorCLM_comp_integralOperator_toLp_comp_indicatorCLM,
    setLIntegral_prod_of_measurableSet hs ht]
  exact (hK.aestronglyMeasurable.eNorm.pow_const 2).restrict

end Indicator

end MeasureTheory
