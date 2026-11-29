/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Isometry
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLM
public import EnhancedAreaLaws.Literature.BirmanSolomyak

/-!
# Lemma 2.2.3 for integral operators cut off by an indicator function

Lemma 2.2.3 of the thesis (`EnhancedAreaLaws.BirmanSolomyakSingularValueBound`) is an estimate of
the singular values of an integral operator `L²(ℝ) → L²(I)` with values in the `L²` space of an
interval `I = [a, b]`. In the proof of Lemma 4.3.2 it is applied to operators of the form `1_I ∘ Z`
on `L²(ℝ)`, where `Z` is an integral operator on `L²(ℝ)` and `1_I` denotes multiplication by the
indicator function of `I`. This file shows that `1_I ∘ Z` has the same singular values, and hence
the same Schatten norms, as the integral operator `L²(ℝ) → L²(I)` with the kernel of `Z`.

Let `μ` be a measure on `X` and let `s` be a measurable subset of `X`. The restriction map
`R : L²(μ) → L²(μ.restrict s)` sends a function to the same function, considered as an element of
`L²(μ.restrict s)`; this is `MeasureTheory.LpToLpRestrictCLM`. It is a contraction with
`R† ∘ R = 1_s` and `R ∘ 1_s = R`. Hence `1_s ∘ T = R† ∘ (R ∘ T)` and `R ∘ T = R ∘ (1_s ∘ T)` for
every operator `T` with values in `L²(μ)`, so that `R ∘ T` and `1_s ∘ T` have the same
approximation numbers. If `T` is the integral operator with a kernel `K` in `L²(μ.prod ν)`, then
`R ∘ T` is the integral operator `L²(ν) → L²(μ.restrict s)` with the same kernel `K`.

## Main statements

* `MeasureTheory.adjoint_LpToLpRestrictCLM_comp_self`: `R† ∘ R = 1_s`.
* `MeasureTheory.approxNumber_LpToLpRestrictCLM_comp`,
  `MeasureTheory.eSchattenNorm_LpToLpRestrictCLM_comp`: the operators `R ∘ T` and `1_s ∘ T` have
  the same approximation numbers and the same Schatten norms.
* `MeasureTheory.LpToLpRestrictCLM_comp_integralOperator`: the operator `R ∘ integralOperator k`
  is the integral operator with the kernel `k`, considered as a kernel on `s × Y`. The version for
  a kernel which is given by a function is
  `MeasureTheory.LpToLpRestrictCLM_comp_integralOperator_toLp`.
* `MeasureTheory.approxNumber_indicatorCLM_comp_integralOperator_toLp`,
  `MeasureTheory.eSchattenNorm_indicatorCLM_comp_integralOperator_toLp`: the operator
  `1_s ∘ T`, where `T` is the integral operator `L²(ν) → L²(μ)` with kernel `K`, has the same
  approximation numbers and the same Schatten norms as the integral operator
  `L²(ν) → L²(μ.restrict s)` with kernel `K`.
* `BirmanSolomyakSingularValueBound.exists_forall_approxNumber_indicatorCLM_comp_le` (in the
  namespace `EnhancedAreaLaws`): given Lemma 2.2.3, the singular value bound
  `s_k(1_I ∘ Z) ≤ C |I| ^ γ k ^ (-1/2 - γ) N_γ(z)`, where `Z` is the integral operator on `L²(ℝ)`
  with kernel `z`. This is the estimate (4.101) of the thesis for an operator on `L²(ℝ)`.
* `BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_indicatorCLM_comp_le` (in the
  namespace `EnhancedAreaLaws`): given Lemma 2.2.3, the Schatten norm bound
  `‖1_I ∘ Z‖_q ≤ C |I| ^ γ N_γ(z)` for `(1/2 + γ) q > 1`, where `Z` is the integral operator on
  `L²(ℝ)` with kernel `z`. This is the step from (4.101) to (4.102) in the thesis.

## Implementation notes

The measure `μ` is arbitrary, and `ν` is s-finite, as in the definition of
`MeasureTheory.integralOperator`. The set `s` is measurable whenever the multiplication operator
`MeasureTheory.Lp.indicatorCLM` occurs.

The equality of the Schatten norms of `R ∘ T` and `1_s ∘ T` holds for all exponents, including
`0` and `∞`, since it is derived from the equality of the approximation numbers.

The singular values `s_k`, `k ≥ 1`, of the thesis are the approximation numbers `approxNumber n`
with `n = k - 1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace MeasureTheory

/-! ### The restriction map `Lp E p μ → Lp E p (μ.restrict s)` -/

section Restrict

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E] {μ : Measure X}
  {s : Set X}

section NormedRing

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The restriction map sends `hf.toLp f` to the function `f`, considered as an element of
`Lp E p (μ.restrict s)`. -/
theorem LpToLpRestrictCLM_toLp (s : Set X) {f : X → E} (hf : MemLp f p μ) :
    LpToLpRestrictCLM X E 𝕜 μ p s (hf.toLp f) = (hf.restrict s).toLp f := by
  refine Lp.ext ?_
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 s (hf.toLp f), ae_restrict_of_ae hf.coeFn_toLp,
    (hf.restrict s).coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The functions `s.indicator f` and `f` have the same restriction to `s`. -/
theorem LpToLpRestrictCLM_indicatorCLM (hs : MeasurableSet s) (f : Lp E p μ) :
    LpToLpRestrictCLM X E 𝕜 μ p s (Lp.indicatorCLM 𝕜 p μ hs f) =
      LpToLpRestrictCLM X E 𝕜 μ p s f := by
  refine Lp.ext ?_
  calc ⇑(LpToLpRestrictCLM X E 𝕜 μ p s (Lp.indicatorCLM 𝕜 p μ hs f))
    _ =ᵐ[μ.restrict s] ⇑(Lp.indicatorCLM 𝕜 p μ hs f) := LpToLpRestrictCLM_coeFn 𝕜 s _
    _ =ᵐ[μ.restrict s] s.indicator f := ae_restrict_of_ae (Lp.coeFn_indicatorCLM 𝕜 hs f)
    _ =ᵐ[μ.restrict s] ⇑f := indicator_ae_eq_restrict hs.nullMeasurableSet
    _ =ᵐ[μ.restrict s] ⇑(LpToLpRestrictCLM X E 𝕜 μ p s f) :=
      (LpToLpRestrictCLM_coeFn 𝕜 s f).symm

/-- The restriction map `Lp E p μ → Lp E p (μ.restrict s)`, after multiplication by the indicator
function of `s`, is the restriction map. -/
theorem LpToLpRestrictCLM_comp_indicatorCLM (hs : MeasurableSet s) :
    LpToLpRestrictCLM X E 𝕜 μ p s ∘L Lp.indicatorCLM 𝕜 p μ hs =
      LpToLpRestrictCLM X E 𝕜 μ p s :=
  ContinuousLinearMap.ext (LpToLpRestrictCLM_indicatorCLM 𝕜 hs)

end NormedRing

section NormedField

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator norm of the restriction map `Lp E p μ → Lp E p (μ.restrict s)` is at most `1`. -/
theorem norm_LpToLpRestrictCLM_le (s : Set X) : ‖LpToLpRestrictCLM X E 𝕜 μ p s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s f)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)

end NormedField

/-! ### The restriction map `L²(μ) → L²(μ.restrict s)` and the indicator function of `s` -/

section InnerProductSpace

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E]

/-- The inner product in `L²(μ.restrict s)` of the restrictions of `f` and `g` is the integral
over `s` of the pointwise inner product of `f` and `g`. -/
theorem inner_LpToLpRestrictCLM (s : Set X) (f g : Lp E 2 μ) :
    ⟪LpToLpRestrictCLM X E 𝕜 μ 2 s f, LpToLpRestrictCLM X E 𝕜 μ 2 s g⟫_𝕜 =
      ∫ x in s, ⟪f x, g x⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 s f, LpToLpRestrictCLM_coeFn 𝕜 s g] with x hf hg
  rw [hf, hg]

variable [CompleteSpace E]

/-- For the restriction map `R : L²(μ) → L²(μ.restrict s)`, the operator `R† ∘ R` is
multiplication by the indicator function of `s`. -/
theorem adjoint_LpToLpRestrictCLM_comp_self (hs : MeasurableSet s) :
    (LpToLpRestrictCLM X E 𝕜 μ 2 s)† ∘L LpToLpRestrictCLM X E 𝕜 μ 2 s =
      Lp.indicatorCLM 𝕜 2 μ hs := by
  ext1 g
  refine ext_inner_left 𝕜 fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_LpToLpRestrictCLM, Lp.inner_indicatorCLM_right]

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Let `T` be an operator with values in `L²(μ)`. The operator `R ∘ T` with values in
`L²(μ.restrict s)`, where `R` is the restriction map, and the operator `1_s ∘ T` with values in
`L²(μ)`, where `1_s` denotes multiplication by the indicator function of `s`, have the same
approximation numbers. -/
theorem approxNumber_LpToLpRestrictCLM_comp (hs : MeasurableSet s) (T : H →L[𝕜] Lp E 2 μ)
    (n : ℕ) :
    (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L T).approxNumber n =
      (Lp.indicatorCLM 𝕜 2 μ hs ∘L T).approxNumber n := by
  have hR : ‖LpToLpRestrictCLM X E 𝕜 μ 2 s‖₊ ≤ 1 := norm_LpToLpRestrictCLM_le 𝕜 s
  have hR' : ‖(LpToLpRestrictCLM X E 𝕜 μ 2 s)†‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact norm_LpToLpRestrictCLM_le 𝕜 s
  refine le_antisymm ?_ ?_
  · calc (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L T).approxNumber n
      _ = (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L (Lp.indicatorCLM 𝕜 2 μ hs ∘L T)).approxNumber n := by
        rw [← ContinuousLinearMap.comp_assoc, LpToLpRestrictCLM_comp_indicatorCLM]
      _ ≤ ‖LpToLpRestrictCLM X E 𝕜 μ 2 s‖₊ * (Lp.indicatorCLM 𝕜 2 μ hs ∘L T).approxNumber n :=
        ContinuousLinearMap.approxNumber_comp_le_left _ _ n
      _ ≤ (Lp.indicatorCLM 𝕜 2 μ hs ∘L T).approxNumber n := mul_le_of_le_one_left' hR
  · calc (Lp.indicatorCLM 𝕜 2 μ hs ∘L T).approxNumber n
      _ = ((LpToLpRestrictCLM X E 𝕜 μ 2 s)† ∘L
            (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L T)).approxNumber n := by
        rw [← ContinuousLinearMap.comp_assoc, adjoint_LpToLpRestrictCLM_comp_self]
      _ ≤ ‖(LpToLpRestrictCLM X E 𝕜 μ 2 s)†‖₊ *
            (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L T).approxNumber n :=
        ContinuousLinearMap.approxNumber_comp_le_left _ _ n
      _ ≤ (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L T).approxNumber n := mul_le_of_le_one_left' hR'

/-- Let `T` be an operator with values in `L²(μ)`. The operator `R ∘ T` with values in
`L²(μ.restrict s)`, where `R` is the restriction map, and the operator `1_s ∘ T` with values in
`L²(μ)`, where `1_s` denotes multiplication by the indicator function of `s`, have the same
Schatten norms. -/
theorem eSchattenNorm_LpToLpRestrictCLM_comp (hs : MeasurableSet s) (T : H →L[𝕜] Lp E 2 μ)
    (p : ℝ≥0∞) :
    (LpToLpRestrictCLM X E 𝕜 μ 2 s ∘L T).eSchattenNorm p =
      (Lp.indicatorCLM 𝕜 2 μ hs ∘L T).eSchattenNorm p :=
  ContinuousLinearMap.eSchattenNorm_congr_of_approxNumber_eq
    (approxNumber_LpToLpRestrictCLM_comp 𝕜 hs T) p

end InnerProductSpace

end Restrict

/-! ### Integral operators with values in `L²(μ.restrict s)` -/

section IntegralOperator

variable {X Y 𝕜 : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ : Measure X} {ν : Measure Y} [SFinite ν] {s : Set X}

/-- An `ℒp` function on a product space is an `ℒp` function with respect to the product measure
in which the first measure is restricted to a set `s`. -/
theorem MemLp.restrict_prod {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {p : ℝ≥0∞}
    (s : Set X) {f : X × Y → ε} (hf : MemLp f p (μ.prod ν)) :
    MemLp f p ((μ.restrict s).prod ν) :=
  hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- The integral operator `L²(ν) → L²(μ)` whose kernel is given by a square-integrable function
`K`, followed by the restriction map `L²(μ) → L²(μ.restrict s)`, is the integral operator
`L²(ν) → L²(μ.restrict s)` whose kernel is given by `K`. -/
theorem LpToLpRestrictCLM_comp_integralOperator_toLp (s : Set X) {K : X × Y → 𝕜}
    (hK : MemLp K 2 (μ.prod ν)) (hK' : MemLp K 2 ((μ.restrict s).prod ν)) :
    LpToLpRestrictCLM X 𝕜 𝕜 μ 2 s ∘L integralOperator (hK.toLp K) =
      integralOperator (hK'.toLp K) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 s (integralOperator (hK.toLp K) u),
    ae_restrict_of_ae (integralOperator_toLp_ae_eq hK u), integralOperator_toLp_ae_eq hK' u]
    with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃]

/-- The integral operator `L²(ν) → L²(μ)` with kernel `k`, followed by the restriction map
`L²(μ) → L²(μ.restrict s)`, is the integral operator `L²(ν) → L²(μ.restrict s)` with the kernel
`k`, considered as a square-integrable function with respect to `(μ.restrict s).prod ν`. -/
theorem LpToLpRestrictCLM_comp_integralOperator (s : Set X) (k : Lp 𝕜 2 (μ.prod ν)) :
    LpToLpRestrictCLM X 𝕜 𝕜 μ 2 s ∘L integralOperator k =
      integralOperator (((Lp.memLp k).restrict_prod s).toLp k) := by
  have h := LpToLpRestrictCLM_comp_integralOperator_toLp s (Lp.memLp k)
    ((Lp.memLp k).restrict_prod s)
  rwa [Lp.toLp_coeFn] at h

/-- The integral operator `L²(ν) → L²(μ)` whose kernel is given by a square-integrable function
`K`, followed by multiplication by the indicator function of `s`, has the same approximation
numbers as the integral operator `L²(ν) → L²(μ.restrict s)` whose kernel is given by `K`. -/
theorem approxNumber_indicatorCLM_comp_integralOperator_toLp (hs : MeasurableSet s)
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) (hK' : MemLp K 2 ((μ.restrict s).prod ν))
    (n : ℕ) :
    (Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator (hK.toLp K)).approxNumber n =
      (integralOperator (hK'.toLp K)).approxNumber n := by
  rw [← approxNumber_LpToLpRestrictCLM_comp, LpToLpRestrictCLM_comp_integralOperator_toLp s hK hK']

/-- The integral operator `L²(ν) → L²(μ)` whose kernel is given by a square-integrable function
`K`, followed by multiplication by the indicator function of `s`, has the same Schatten norms as
the integral operator `L²(ν) → L²(μ.restrict s)` whose kernel is given by `K`. -/
theorem eSchattenNorm_indicatorCLM_comp_integralOperator_toLp (hs : MeasurableSet s)
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) (hK' : MemLp K 2 ((μ.restrict s).prod ν))
    (p : ℝ≥0∞) :
    (Lp.indicatorCLM 𝕜 2 μ hs ∘L integralOperator (hK.toLp K)).eSchattenNorm p =
      (integralOperator (hK'.toLp K)).eSchattenNorm p := by
  rw [← eSchattenNorm_LpToLpRestrictCLM_comp, LpToLpRestrictCLM_comp_integralOperator_toLp s hK hK']

end IntegralOperator

end MeasureTheory

/-! ### Lemma 2.2.3 for operators on `L²(ℝ)` -/

namespace EnhancedAreaLaws

/-- Lemma 2.2.3 for the operator `1_{[a,b]} Z` on `L²(ℝ)`. Given Lemma 2.2.3: for `γ > 1/2` there
is a constant `C` such that the singular values of `1_I Z` satisfy
`s_k(1_I Z) ≤ C |I| ^ γ k ^ (-1/2 - γ) N_γ(z)` for every interval `I = [a, b]` of length at least
`1` and every integral operator `Z` on `L²(ℝ)` whose kernel `z` is square-integrable and `⌊γ⌋`
times continuously differentiable in the first variable. Here `1_I` denotes multiplication by the
indicator function of `I`. This is the estimate (4.101) of the thesis for an operator on
`L²(ℝ)`. -/
theorem BirmanSolomyakSingularValueBound.exists_forall_approxNumber_indicatorCLM_comp_le
    (h : BirmanSolomyakSingularValueBound) {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∃ C : ℝ≥0, ∀ a b : ℝ, a + 1 ≤ b →
      ∀ (z : ℝ × ℝ → ℂ) (hz : MemLp z 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))),
        (∀ y, ContDiff ℝ ⌊γ⌋₊ fun x ↦ z (x, y)) → ∀ n : ℕ,
          ((Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L
            integralOperator (hz.toLp z)).approxNumber n : ℝ≥0∞) ≤
              C * ENNReal.ofReal (b - a) ^ γ * ((n : ℝ≥0∞) + 1) ^ (-(1 / 2) - γ) *
                kernelSobolevNorm γ (Icc a b) z := by
  obtain ⟨C, hC⟩ := h γ hγ
  refine ⟨C, fun a b hab z hz hzc n ↦ ?_⟩
  rw [approxNumber_indicatorCLM_comp_integralOperator_toLp measurableSet_Icc hz
    (hz.restrict_prod (Icc a b))]
  exact hC a b hab z _ hzc n

/-- Lemma 2.2.3 for the operator `1_{[a,b]} Z` on `L²(ℝ)`: the step from (4.101) to (4.102) in the
thesis. Given Lemma 2.2.3: for `γ > 1/2` and `q > 0` with `(1/2 + γ) q > 1` there is a constant
`C` such that `‖1_I Z‖_q ≤ C |I| ^ γ N_γ(z)` for every interval `I = [a, b]` of length at least `1`
and every integral operator `Z` on `L²(ℝ)` whose kernel `z` is square-integrable and `⌊γ⌋` times
continuously differentiable in the first variable. Here `1_I` denotes multiplication by the
indicator function of `I`. -/
theorem BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_indicatorCLM_comp_le
    (h : BirmanSolomyakSingularValueBound) {γ q : ℝ} (hγ : 1 / 2 < γ) (hq : 0 < q)
    (hγq : 1 < (1 / 2 + γ) * q) :
    ∃ C : ℝ≥0, ∀ a b : ℝ, a + 1 ≤ b →
      ∀ (z : ℝ × ℝ → ℂ) (hz : MemLp z 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))),
        (∀ y, ContDiff ℝ ⌊γ⌋₊ fun x ↦ z (x, y)) →
          (Lp.indicatorCLM ℂ 2 volume (measurableSet_Icc : MeasurableSet (Icc a b)) ∘L
            integralOperator (hz.toLp z)).eSchattenNorm (ENNReal.ofReal q) ≤
              C * ENNReal.ofReal (b - a) ^ γ * kernelSobolevNorm γ (Icc a b) z := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_le hγ hq hγq
  refine ⟨C, fun a b hab z hz hzc ↦ ?_⟩
  rw [eSchattenNorm_indicatorCLM_comp_integralOperator_toLp measurableSet_Icc hz
    (hz.restrict_prod (Icc a b))]
  exact hC a b hab z _ hzc

end EnhancedAreaLaws
