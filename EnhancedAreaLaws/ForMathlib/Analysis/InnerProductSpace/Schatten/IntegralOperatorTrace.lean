/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.RankOneIntegral

/-!
# The trace norm of `S† ∘ T` for integral operators `S` and `T`

Let `S : L²(ν₁) → L²(μ)` and `T : L²(ν₂) → L²(μ)` be the integral operators with
square-integrable kernels `k₁` and `k₂`. Then the trace norm of `S† ∘ T : L²(ν₂) → L²(ν₁)` is at
most the integral of the product of the `L²` norms of the rows of the kernels:
`‖S† ∘ T‖₁ ≤ ∫ z, ‖k₁ (z, ·)‖ * ‖k₂ (z, ·)‖ ∂μ`.

The proof applies the trace norm estimate for weak integrals of rank one operators,
`ContinuousLinearMap.eSchattenNorm_one_le_lintegral` (Lemma 4.2.3 of the thesis): the sesquilinear
form of `S† ∘ T` is `⟪v, (S† ∘ T) u⟫ = ⟪S v, T u⟫ = ∫ z, ⟪v, p z⟫ * ⟪q z, u⟫ ∂μ`, where `p z` and
`q z` are the complex conjugates of the rows `k₁ (z, ·)` and `k₂ (z, ·)`. This is how Lemma 4.2.3
is applied in (4.27) of the thesis. There `S` and `T` are both obtained from one integral operator
by multiplication with indicator functions from the left and from the right.

## Main statements

* `MeasureTheory.eSchattenNorm_one_adjoint_integralOperator_comp_integralOperator_le`: the trace
  norm estimate for kernels `k₁ : Lp 𝕜 2 (μ.prod ν₁)` and `k₂ : Lp 𝕜 2 (μ.prod ν₂)`.
* `MeasureTheory.eSchattenNorm_one_adjoint_integralOperator_toLp_comp_integralOperator_toLp_le`:
  the version for kernels which are given by square-integrable functions `K₁` and `K₂`.
* `MeasureTheory.eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le`:
  if `T` is the integral operator whose kernel is given by a square-integrable function `K`, and
  `1_P` denotes multiplication by the indicator function of `P`, then the trace norm of
  `(1_P ∘ T ∘ 1_S)† ∘ (1_P ∘ T ∘ 1_S')` is at most the integral over `z ∈ P` of the product of the
  `L²` norms of `K (z, ·)` on `S` and on `S'`. The primed version of this statement allows two
  different integral operators `T₁` and `T₂` in the two factors.

## Implementation notes

As in the definition of `MeasureTheory.integralOperator`, the measures on the domains of the
integral operators are s-finite. The measure `μ` on their common codomain is arbitrary.

The `L²` norm of a row is written as `(∫⁻ y, ‖k (z, y)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ)`, and the bounds are
Lebesgue integrals with values in `ℝ≥0∞`. For a kernel in `Lp` this expression depends on the
choice of the representative of the kernel only for `z` in a null set, which does not change the
integral over `z`.
-/

public section

open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

namespace MeasureTheory

variable {X 𝕜 : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {μ : Measure X}

/-! ### The rows of a square-integrable kernel -/

section Row

variable {Y : Type*} {mY : MeasurableSpace Y} {ν : Measure Y}

/-- The `ℒ²` seminorm as a Lebesgue integral. -/
private theorem eLpNorm_two_eq_lintegral_rpow {f : Y → 𝕜} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν = (∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf

/-- The integral of the squared row `(P ×ˢ S).indicator K (z, ·)` is the integral of the squared
row `K (z, ·)` over `S` if `z ∈ P`, and zero otherwise. -/
private theorem lintegral_eNorm_sq_indicator_prod {K : X × Y → 𝕜} (P : Set X) {S : Set Y}
    (hS : MeasurableSet S) (z : X) :
    ∫⁻ y, ‖(P ×ˢ S).indicator K (z, y)‖ₑ ^ 2 ∂ν =
      P.indicator (fun z ↦ ∫⁻ y in S, ‖K (z, y)‖ₑ ^ 2 ∂ν) z := by
  by_cases hz : z ∈ P
  · rw [Set.indicator_of_mem hz, ← lintegral_indicator hS]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ S <;> simp [hz, hy]
  · simp [hz]

variable [SFinite ν]

/-- Kernels which agree almost everywhere have, for almost every `z`, the same integral of the
squared row. -/
private theorem lintegral_eNorm_sq_prodMk_left_congr_ae {K K' : X × Y → 𝕜}
    (h : K =ᵐ[μ.prod ν] K') :
    ∀ᵐ z ∂μ, ∫⁻ y, ‖K (z, y)‖ₑ ^ 2 ∂ν = ∫⁻ y, ‖K' (z, y)‖ₑ ^ 2 ∂ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with z hz
  refine lintegral_congr_ae ?_
  filter_upwards [hz] with y hy
  rw [hy]

/-- For a square-integrable kernel `k` there is a family `q z` of functions in `L²(ν)`, namely the
complex conjugates of the rows `k (z, ·)`, such that the function `integralOperator k u` is almost
everywhere given by `z ↦ ⟪q z, u⟫`, and such that the norm of `q z` is the `L²` norm of the row
`k (z, ·)` for almost every `z`. -/
private theorem exists_forall_inner_ae_eq_integralOperator (k : Lp 𝕜 2 (μ.prod ν)) :
    ∃ q : X → Lp 𝕜 2 ν, (∀ u : Lp 𝕜 2 ν, (fun z ↦ ⟪q z, u⟫_𝕜) =ᵐ[μ] integralOperator k u) ∧
      ∀ᵐ z ∂μ, ‖q z‖ₑ = (∫⁻ y, ‖k (z, y)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  classical
  -- Almost every row of `k` is square-integrable. The other rows are replaced by zero.
  refine ⟨fun z ↦ if h : MemLp (fun y ↦ k (z, y)) 2 ν then h.star.toLp (star fun y ↦ k (z, y))
    else 0, fun u ↦ ?_, ?_⟩
  · filter_upwards [(Lp.memLp k).prodMk_left, integralOperator_ae_eq k u] with z hz hu
    rw [dite_eq_left hz, L2.inner_toLp_star hz u, hu]
  · filter_upwards [(Lp.memLp k).prodMk_left] with z hz
    rw [dite_eq_left hz, Lp.eNorm_toLp, eLpNorm_star,
      eLpNorm_two_eq_lintegral_rpow hz.aestronglyMeasurable]

end Row

/-! ### The trace norm estimate -/

section AdjointComp

variable {Y₁ Y₂ : Type*} {mY₁ : MeasurableSpace Y₁} {mY₂ : MeasurableSpace Y₂}
  {ν₁ : Measure Y₁} {ν₂ : Measure Y₂} [SFinite ν₁] [SFinite ν₂]

/-- If `S` and `T` are the integral operators with square-integrable kernels `k₁` and `k₂`, then
the trace norm of `S† ∘ T` is at most the integral over `z` of the product of the `L²` norms of
the rows `k₁ (z, ·)` and `k₂ (z, ·)`. -/
theorem eSchattenNorm_one_adjoint_integralOperator_comp_integralOperator_le
    (k₁ : Lp 𝕜 2 (μ.prod ν₁)) (k₂ : Lp 𝕜 2 (μ.prod ν₂)) :
    ((integralOperator k₁)† ∘L integralOperator k₂).eSchattenNorm 1 ≤
      ∫⁻ z, (∫⁻ y, ‖k₁ (z, y)‖ₑ ^ 2 ∂ν₁) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖k₂ (z, x)‖ₑ ^ 2 ∂ν₂) ^ (1 / 2 : ℝ) ∂μ := by
  obtain ⟨p, hp, hp'⟩ := exists_forall_inner_ae_eq_integralOperator k₁
  obtain ⟨q, hq, hq'⟩ := exists_forall_inner_ae_eq_integralOperator k₂
  have hp₁ : ∀ v : Lp 𝕜 2 ν₁,
      (fun z ↦ ⟪v, p z⟫_𝕜) =ᵐ[μ] fun z ↦ conj (integralOperator k₁ v z) := fun v ↦ by
    filter_upwards [hp v] with z hz
    rw [← hz, inner_conj_symm]
  have hpm : ∀ v : Lp 𝕜 2 ν₁, AEMeasurable (fun z ↦ ⟪v, p z⟫_𝕜) μ := fun v ↦
    (Lp.aestronglyMeasurable (integralOperator k₁ v)).star.aemeasurable.congr (hp₁ v).symm
  have hqm : ∀ u : Lp 𝕜 2 ν₂, AEMeasurable (fun z ↦ ⟪q z, u⟫_𝕜) μ := fun u ↦
    (Lp.aestronglyMeasurable (integralOperator k₂ u)).aemeasurable.congr (hq u).symm
  -- The operator `S† ∘ T` is the weak integral of the rank one operators `u ↦ ⟪q z, u⟫ • p z`.
  have hT : ∀ (v : Lp 𝕜 2 ν₁) (u : Lp 𝕜 2 ν₂),
      ⟪v, ((integralOperator k₁)† ∘L integralOperator k₂) u⟫_𝕜 =
        ∫ z, ⟪v, p z⟫_𝕜 * ⟪q z, u⟫_𝕜 ∂μ := fun v u ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp₁ v, hq u] with z hz₁ hz₂
    rw [hz₁, hz₂, RCLike.inner_apply']
  refine (ContinuousLinearMap.eSchattenNorm_one_le_lintegral hpm hqm hT).trans_eq
    (lintegral_congr_ae ?_)
  filter_upwards [hp', hq'] with z hz₁ hz₂
  rw [hz₁, hz₂]

/-- If `S` and `T` are the integral operators whose kernels are given by square-integrable
functions `K₁` and `K₂`, then the trace norm of `S† ∘ T` is at most the integral over `z` of the
product of the `L²` norms of the rows `K₁ (z, ·)` and `K₂ (z, ·)`. -/
theorem eSchattenNorm_one_adjoint_integralOperator_toLp_comp_integralOperator_toLp_le
    {K₁ : X × Y₁ → 𝕜} {K₂ : X × Y₂ → 𝕜} (hK₁ : MemLp K₁ 2 (μ.prod ν₁))
    (hK₂ : MemLp K₂ 2 (μ.prod ν₂)) :
    ((integralOperator (hK₁.toLp K₁))† ∘L integralOperator (hK₂.toLp K₂)).eSchattenNorm 1 ≤
      ∫⁻ z, (∫⁻ y, ‖K₁ (z, y)‖ₑ ^ 2 ∂ν₁) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖K₂ (z, x)‖ₑ ^ 2 ∂ν₂) ^ (1 / 2 : ℝ) ∂μ := by
  refine (eSchattenNorm_one_adjoint_integralOperator_comp_integralOperator_le _ _).trans_eq
    (lintegral_congr_ae ?_)
  filter_upwards [lintegral_eNorm_sq_prodMk_left_congr_ae hK₁.coeFn_toLp,
    lintegral_eNorm_sq_prodMk_left_congr_ae hK₂.coeFn_toLp] with z hz₁ hz₂
  rw [hz₁, hz₂]

/-- Let `T₁` and `T₂` be the integral operators whose kernels are given by square-integrable
functions `K₁` and `K₂`, and let `1_P`, `1_S₁` and `1_S₂` be the multiplications by the indicator
functions of measurable sets `P`, `S₁` and `S₂`. Then the trace norm of
`(1_P ∘ T₁ ∘ 1_S₁)† ∘ (1_P ∘ T₂ ∘ 1_S₂)` is at most the integral over `z ∈ P` of the product of the
`L²` norms of the row `K₁ (z, ·)` on `S₁` and of the row `K₂ (z, ·)` on `S₂`. -/
theorem eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le'
    {K₁ : X × Y₁ → 𝕜} {K₂ : X × Y₂ → 𝕜} (hK₁ : MemLp K₁ 2 (μ.prod ν₁))
    (hK₂ : MemLp K₂ 2 (μ.prod ν₂)) {P : Set X} {S₁ : Set Y₁} {S₂ : Set Y₂}
    (hP : MeasurableSet P) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    ((Lp.indicatorCLM 𝕜 2 μ hP ∘L integralOperator (hK₁.toLp K₁) ∘L
          Lp.indicatorCLM 𝕜 2 ν₁ hS₁)† ∘L
        (Lp.indicatorCLM 𝕜 2 μ hP ∘L integralOperator (hK₂.toLp K₂) ∘L
          Lp.indicatorCLM 𝕜 2 ν₂ hS₂)).eSchattenNorm 1 ≤
      ∫⁻ z in P, (∫⁻ y in S₁, ‖K₁ (z, y)‖ₑ ^ 2 ∂ν₁) ^ (1 / 2 : ℝ) *
        (∫⁻ x in S₂, ‖K₂ (z, x)‖ₑ ^ 2 ∂ν₂) ^ (1 / 2 : ℝ) ∂μ := by
  -- The operators `1_P ∘ T₁ ∘ 1_S₁` and `1_P ∘ T₂ ∘ 1_S₂` are the integral operators with kernels
  -- `(P ×ˢ S₁).indicator K₁` and `(P ×ˢ S₂).indicator K₂`.
  rw [indicatorCLM_comp_integralOperator_comp_indicatorCLM,
    indicatorCLM_comp_integralOperator_comp_indicatorCLM, Lp.indicatorCLM_toLp,
    Lp.indicatorCLM_toLp]
  refine (eSchattenNorm_one_adjoint_integralOperator_toLp_comp_integralOperator_toLp_le
    _ _).trans_eq ?_
  rw [← lintegral_indicator hP]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_eNorm_sq_indicator_prod P hS₁, lintegral_eNorm_sq_indicator_prod P hS₂]
  by_cases hz : z ∈ P
  · simp only [Set.indicator_of_mem hz]
  · simp [hz]

end AdjointComp

/-- Let `T` be the integral operator whose kernel is given by a square-integrable function `K`,
and let `1_P`, `1_S` and `1_S'` be the multiplications by the indicator functions of measurable
sets `P`, `S` and `S'`. Then the trace norm of `(1_P ∘ T ∘ 1_S)† ∘ (1_P ∘ T ∘ 1_S')` is at most the
integral over `z ∈ P` of the product of the `L²` norms of the row `K (z, ·)` on `S` and on `S'`.
This is the form in which Lemma 4.2.3 of the thesis is applied in (4.27). -/
theorem eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le
    {Y : Type*} {mY : MeasurableSpace Y} {ν : Measure Y} [SFinite ν] {K : X × Y → 𝕜}
    (hK : MemLp K 2 (μ.prod ν)) {P : Set X} {S S' : Set Y} (hP : MeasurableSet P)
    (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    ((Lp.indicatorCLM 𝕜 2 μ hP ∘L integralOperator (hK.toLp K) ∘L Lp.indicatorCLM 𝕜 2 ν hS)† ∘L
        (Lp.indicatorCLM 𝕜 2 μ hP ∘L integralOperator (hK.toLp K) ∘L
          Lp.indicatorCLM 𝕜 2 ν hS')).eSchattenNorm 1 ≤
      ∫⁻ z in P, (∫⁻ x in S, ‖K (z, x)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ x in S', ‖K (z, x)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ :=
  eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le' hK hK hP hS
    hS'

end MeasureTheory
