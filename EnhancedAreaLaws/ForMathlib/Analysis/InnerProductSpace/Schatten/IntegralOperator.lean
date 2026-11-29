/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidt

/-!
# Integral operators with square-integrable kernels

Let `μ` and `ν` be measures on `X` and `Y`, where `ν` is s-finite, and let `k` be a
square-integrable function on `X × Y`. The *integral operator* with kernel `k` is the bounded
linear operator `T : L²(ν) → L²(μ)` given by `(T u) x = ∫ y, k (x, y) * u y ∂ν`. It is a
Hilbert-Schmidt operator, and its Hilbert-Schmidt norm is the `L²` norm of the kernel.

## Main definitions

* `MeasureTheory.integralOperator k`: the integral operator with kernel `k : Lp 𝕜 2 (μ.prod ν)`,
  as a continuous linear map `Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ`.
* `MeasureTheory.integralOperatorL 𝕜 μ ν`: the map `k ↦ integralOperator k`, as a continuous linear
  map.
* `MeasureTheory.Lp.adjointKernel k`: the adjoint kernel `(y, x) ↦ conj (k (x, y))`.

## Main statements

* `MeasureTheory.integralOperator_ae_eq`: for almost every `x`, the value of `integralOperator k u`
  at `x` is `∫ y, k (x, y) * u y ∂ν`. The integral converges absolutely for almost every `x` by
  `MeasureTheory.integralOperator_ae_integrable`. The version for a kernel which is given by a
  function is `MeasureTheory.integralOperator_toLp_ae_eq`.
* `MeasureTheory.norm_integralOperator_le`: `‖integralOperator k‖ ≤ ‖k‖`.
* `MeasureTheory.eSchattenNorm_two_integralOperator`: the Hilbert-Schmidt norm of
  `integralOperator k` is `‖k‖`.
* `MeasureTheory.tsum_eNorm_integralOperator_apply_sq`: the Hilbert-Schmidt identity
  `∑ i, ‖integralOperator k (b i)‖ ^ 2 = ‖k‖ ^ 2` for every Hilbert basis `b` of `L²(ν)`.
* `MeasureTheory.isCompactOperator_integralOperator`: integral operators with square-integrable
  kernels are compact.
* `MeasureTheory.inner_integralOperator`: the sesquilinear form `⟪v, integralOperator k u⟫` is the
  integral of `conj (v x) * k (x, y) * u y` over the product space.
* `MeasureTheory.adjoint_integralOperator`: the adjoint of `integralOperator k` is the integral
  operator with the adjoint kernel.

The file also contains auxiliary results which do not involve integral operators.

* `Orthonormal.countable_of_separableSpace`: in a separable inner product space, every orthonormal
  family is countable.
* `Measurable.exists_countable_generateFrom_prodMk_left`: the slices of a measurable function on a
  product space are measurable with respect to one countably generated sub-σ-algebra.
* `MeasureTheory.MemLp.prodMk_left`: almost every slice of an `ℒp` function on a product space is
  an `ℒp` function.
* `MeasureTheory.eLpNorm_prod_rpow_toReal`: Tonelli's theorem for `ℒp` seminorms.
* `MeasureTheory.MemLp.mul_prod`: the function `(x, y) ↦ f x * g y` is in `ℒp` if `f` and `g` are.
* `MeasureTheory.separableSpace_lpMeas`: the `Lp` space over a countably generated sub-σ-algebra
  is separable.

## Implementation notes

The kernel is a term of `Lp 𝕜 2 (μ.prod ν)` and not a function, so that `integralOperator` is
linear and continuous in the kernel, see `MeasureTheory.integralOperatorL`. A function `K` with
`hK : MemLp K 2 (μ.prod ν)` gives the kernel `hK.toLp K`.

The product measure `μ.prod ν` is only well-behaved if `ν` is s-finite, hence this assumption on
`ν`. The measure `μ` is arbitrary, except in the statements on the adjoint and in
`MeasureTheory.inner_integralOperator`, where `μ` is s-finite as well.

The space `L²(ν)` need not be separable, and its Hilbert bases need not be countable. The proof
of the Hilbert-Schmidt identity interchanges a sum over an orthonormal family with an integral,
which is only possible for countable families. This is why it uses that all slices `k (x, ·)` of
the kernel are measurable with respect to one countably generated sub-σ-algebra of `Y`. The
functions in `L²(ν)` which are measurable with respect to this sub-σ-algebra form a separable
subspace, and a Hilbert basis of this subspace is countable.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

/-! ### Orthonormal families in separable spaces -/

section InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem eNorm_inner_symm (x y : E) : ‖⟪x, y⟫_𝕜‖ₑ = ‖⟪y, x⟫_𝕜‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- Two distinct members of an orthonormal family have distance `√2`. -/
theorem Orthonormal.dist_eq_sqrt_two {v : ι → E} (hv : Orthonormal 𝕜 v) {i j : ι} (hij : i ≠ j) :
    dist (v i) (v j) = √2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := 𝕜), hv.norm_eq_one,
    hv.norm_eq_one, hv.inner_eq_zero hij]
  norm_num

/-- In a separable inner product space, every orthonormal family is countable. -/
theorem Orthonormal.countable_of_separableSpace [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal 𝕜 v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (√2 / 2))
    (fun i j hij ↦ ?_) (fun i ↦ Metric.isOpen_ball) fun i ↦ Metric.nonempty_ball.mpr (by positivity)
  refine Metric.ball_disjoint_ball ?_
  rw [hv.dist_eq_sqrt_two hij]
  linarith

/-- In a separable Hilbert space, every Hilbert basis is countable. -/
theorem HilbertBasis.countable_of_separableSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι 𝕜 E) :
    Countable ι :=
  b.orthonormal.countable_of_separableSpace

end InnerProductSpace

/-! ### Slices of measurable sets and functions on product spaces -/

section Slice

open MeasurableSpace
open scoped MeasureTheory

variable {X Y β : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}

/-- The slices `{y | (x, y) ∈ A}` of a measurable subset `A` of a product space are measurable
with respect to a countably generated sub-σ-algebra which does not depend on `x`. -/
theorem MeasurableSet.exists_countable_generateFrom_prodMk_left {A : Set (X × Y)}
    (hA : MeasurableSet A) :
    ∃ C : Set (Set Y), C.Countable ∧ (∀ t ∈ C, MeasurableSet t) ∧
      ∀ x, MeasurableSet[generateFrom C] (Prod.mk x ⁻¹' A) := by
  rw [← generateFrom_prod] at hA
  induction A, hA using generateFrom_induction with
  | hC A hA _ =>
    obtain ⟨s, -, t, ht, rfl⟩ := hA
    refine ⟨{t}, Set.countable_singleton t, by simpa using ht, fun x ↦ ?_⟩
    by_cases hx : x ∈ s
    · rw [Set.mk_preimage_prod_right hx]
      exact measurableSet_generateFrom rfl
    · rw [Set.mk_preimage_prod_right_eq_empty hx]
      exact measurableSet_empty _
  | empty => exact ⟨∅, Set.countable_empty, by simp, fun x ↦ by simp⟩
  | compl A _ ih =>
    obtain ⟨C, hCc, hCm, h⟩ := ih
    exact ⟨C, hCc, hCm, fun x ↦ (h x).compl⟩
  | iUnion A _ ih =>
    choose C hCc hCm h using ih
    refine ⟨⋃ n, C n, Set.countable_iUnion hCc, fun t ht ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
      exact hCm n t hn
    · rw [Set.preimage_iUnion]
      exact MeasurableSet.iUnion fun n ↦ generateFrom_mono (Set.subset_iUnion C n) _ (h n x)

/-- The slices `y ↦ f (x, y)` of a measurable function `f` on a product space, with values in a
countably generated measurable space, are measurable with respect to a countably generated
sub-σ-algebra which does not depend on `x`. -/
theorem Measurable.exists_countable_generateFrom_prodMk_left [MeasurableSpace β]
    [CountablyGenerated β] {f : X × Y → β} (hf : Measurable f) :
    ∃ C : Set (Set Y), C.Countable ∧ (∀ t ∈ C, MeasurableSet t) ∧
      ∀ x, Measurable[generateFrom C] fun y ↦ f (x, y) := by
  choose C hCc hCm h using fun s : countableGeneratingSet β ↦
    (hf (measurableSet_countableGeneratingSet s.property)).exists_countable_generateFrom_prodMk_left
  have := (countable_countableGeneratingSet (α := β)).to_subtype
  refine ⟨⋃ s, C s, Set.countable_iUnion hCc, fun t ht ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ht
    exact hCm s t hs
  · have key : @Measurable Y β (generateFrom (⋃ s, C s)) (generateFrom (countableGeneratingSet β))
        fun y ↦ f (x, y) :=
      @measurable_generateFrom _ _ (generateFrom (⋃ s, C s)) _ _ fun s hs ↦
        generateFrom_mono (Set.subset_iUnion C ⟨s, hs⟩) _ (h ⟨s, hs⟩ x)
    rwa [generateFrom_countableGeneratingSet] at key

end Slice

namespace MeasureTheory

variable {X Y 𝕜 ι : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ : Measure X} {ν : Measure Y}

/-! ### `ℒp` functions on product spaces -/

section Prod

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {p : ℝ≥0∞}

/-- The `p`-th power of the `ℒp` seminorm as a Lebesgue integral. -/
theorem eLpNorm_rpow_toReal_eq_lintegral {f : X → ε} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) : eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem eLpNorm_two_sq {f : X → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_rpow_toReal_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hf

section

variable [SFinite ν] {f : X × Y → ε}

/-- **Tonelli's theorem** for `ℒp` seminorms: the `p`-th power of the `ℒp` seminorm of a function
on a product space is the integral of the `p`-th powers of the `ℒp` seminorms of its slices. -/
theorem eLpNorm_prod_rpow_toReal (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f p (μ.prod ν) ^ p.toReal = ∫⁻ x, eLpNorm (fun y ↦ f (x, y)) p ν ^ p.toReal ∂μ := by
  rw [eLpNorm_rpow_toReal_eq_lintegral hp₀ hp hf, lintegral_prod _ (hf.eNorm.pow_const _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.prodMk_left] with x hx
  rw [eLpNorm_rpow_toReal_eq_lintegral hp₀ hp hx]

/-- **Tonelli's theorem** for `ℒ²` seminorms: the square of the `ℒ²` seminorm of a function on a
product space is the integral of the squares of the `ℒ²` seminorms of its slices. -/
theorem eLpNorm_two_prod_sq (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f 2 (μ.prod ν) ^ 2 = ∫⁻ x, eLpNorm (fun y ↦ f (x, y)) 2 ν ^ 2 ∂μ := by
  simpa using eLpNorm_prod_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf

/-- Almost every slice `y ↦ f (x, y)` of an `ℒp` function `f` on a product space is an `ℒp`
function. -/
theorem MemLp.prodMk_left (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) p ν := by
  have hf' := hf.aestronglyMeasurable
  obtain rfl | hp₀ := eq_or_ne p 0
  · simpa using hf'.prodMk_left
  obtain rfl | hp := eq_or_ne p ∞
  · have h : ∀ᵐ z ∂μ.prod ν, ‖f z‖ₑ ≤ eLpNormEssSup f (μ.prod ν) := ae_le_eLpNormEssSup
    filter_upwards [Measure.ae_ae_of_ae_prod h, hf'.prodMk_left] with x hx hx'
    rw [memLp_iff, eLpNorm_exponent_top hx']
    exact (eLpNormEssSup_le_of_ae_eNorm_bound hx).trans_lt
      (by simpa [eLpNorm_exponent_top hf'] using hf.eLpNorm_lt_top)
  have h : ∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ^ p.toReal ∂ν ∂μ ≠ ∞ := by
    rw [← lintegral_prod _ (hf'.eNorm.pow_const _)]
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp hf).ne
  filter_upwards [ae_lt_top' (hf'.eNorm.pow_const _).lintegral_prod_right' h, hf'.prodMk_left]
    with x hx hx'
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hp hx').mpr hx

variable [SFinite μ]

/-- If `f` is an `ℒp` function on a product space, then so is `f ∘ Prod.swap`. -/
theorem MemLp.swap (hf : MemLp f p (μ.prod ν)) : MemLp (f ∘ Prod.swap) p (ν.prod μ) :=
  hf.comp_measurePreserving Measure.measurePreserving_swap

/-- Almost every slice `x ↦ f (x, y)` of an `ℒp` function `f` on a product space is an `ℒp`
function. -/
theorem MemLp.prodMk_right (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x ↦ f (x, y)) p μ :=
  hf.swap.prodMk_left

end

/-- The product `(x, y) ↦ f x * g y` of two `ℒp` functions is an `ℒp` function on the product
space. -/
theorem MemLp.mul_prod [SFinite ν] {f : X → 𝕜} {g : Y → 𝕜} (hf : MemLp f p μ)
    (hg : MemLp g p ν) : MemLp (fun z : X × Y ↦ f z.1 * g z.2) p (μ.prod ν) := by
  have hf' := hf.aestronglyMeasurable
  have hg' := hg.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun z : X × Y ↦ f z.1 * g z.2) (μ.prod ν) :=
    hf'.comp_fst.mul hg'.comp_snd
  obtain rfl | hp₀ := eq_or_ne p 0
  · simpa using hm
  obtain rfl | hp := eq_or_ne p ∞
  · have h₁ : ∀ᵐ z ∂μ.prod ν, ‖f z.1‖ₑ ≤ eLpNormEssSup f μ :=
      Measure.quasiMeasurePreserving_fst.ae ae_le_eLpNormEssSup
    have h₂ : ∀ᵐ z ∂μ.prod ν, ‖g z.2‖ₑ ≤ eLpNormEssSup g ν :=
      Measure.quasiMeasurePreserving_snd.ae ae_le_eLpNormEssSup
    rw [memLp_iff, eLpNorm_exponent_top hm]
    refine (eLpNormEssSup_le_of_ae_eNorm_bound (C := eLpNormEssSup f μ * eLpNormEssSup g ν)
      ?_).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · filter_upwards [h₁, h₂] with z hz₁ hz₂
      rw [eNorm_mul]
      gcongr
    · simpa [eLpNorm_exponent_top hf'] using hf.eLpNorm_lt_top
    · simpa [eLpNorm_exponent_top hg'] using hg.eLpNorm_lt_top
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hp hm]
  simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_prod_mul (hf'.eNorm.pow_const _) (hg'.eNorm.pow_const _)]
  exact ENNReal.mul_lt_top (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp hf)
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp hg)

end Prod

/-! ### `Lp` spaces over countably generated sub-σ-algebras -/

section SubSigmaAlgebra

variable {Z F : Type*} {m m0 : MeasurableSpace Z} {τ : Measure Z} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- If `m` is a countably generated sub-σ-algebra and `τ` is an s-finite measure, then the
subspace of `Lp` of the functions which are almost everywhere equal to an `m`-measurable function
is separable. -/
theorem separableSpace_lpMeas [TopologicalSpace.SeparableSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (p ≠ ∞)] [SFinite τ] (hm : m ≤ m0) (hc : @MeasurableSpace.CountablyGenerated Z m) :
    TopologicalSpace.SeparableSpace (lpMeas F 𝕜 m p τ) := by
  have : SFinite (τ.trim hm) := by
    rw [trim_eq_map]
    infer_instance
  exact (lpMeasToLpTrimLie F 𝕜 p τ hm).symm.surjective.denseRange.separableSpace
    (lpMeasToLpTrimLie F 𝕜 p τ hm).symm.continuous

end SubSigmaAlgebra

/-! ### The integral of a product of two `L²` functions -/

section Pairing

/-- The **Cauchy-Schwarz inequality** for the integral of a product. -/
theorem eNorm_integral_mul_le_eLpNorm_mul_eLpNorm (g u : Y → 𝕜) :
    ‖∫ y, g y * u y ∂ν‖ₑ ≤ eLpNorm g 2 ν * eLpNorm u 2 ν :=
  calc ‖∫ y, g y * u y ∂ν‖ₑ ≤ ∫⁻ y, ‖g y * u y‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm (g * u) 1 ν := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm g 2 ν * eLpNorm u 2 ν :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := g) (f := u) one_pos

/-- The integral `∫ y, g y * u y ∂ν` of a product of `L²` functions, as an inner product in
`L²(ν)`. -/
theorem L2.inner_toLp_star {g : Y → 𝕜} (hg : MemLp g 2 ν) (u : Lp 𝕜 2 ν) :
    ⟪hg.star.toLp (star g), u⟫_𝕜 = ∫ y, g y * u y ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.star.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply', Pi.star_apply, RCLike.star_def, RCLike.conj_conj]

/-- **Bessel's inequality** for the coefficients `∫ y, g y * v i y ∂ν` of an `L²` function `g`
with respect to an orthonormal family `v` in `L²(ν)`. -/
theorem _root_.Orthonormal.tsum_eNorm_integral_mul_sq_le {g : Y → 𝕜} (hg : MemLp g 2 ν)
    {v : ι → Lp 𝕜 2 ν} (hv : Orthonormal 𝕜 v) :
    ∑' i, ‖∫ y, g y * v i y ∂ν‖ₑ ^ 2 ≤ eLpNorm g 2 ν ^ 2 := by
  have h := hv.tsum_eNorm_inner_sq_le (hg.star.toLp (star g))
  rw [Lp.eNorm_toLp, eLpNorm_star] at h
  simpa only [eNorm_inner_symm (𝕜 := 𝕜) (v _), L2.inner_toLp_star hg] using h

/-- **Parseval's identity** for the coefficients `∫ y, g y * b i y ∂ν` of an `L²` function `g`
with respect to a Hilbert basis `b` of `L²(ν)`. -/
theorem _root_.HilbertBasis.tsum_eNorm_integral_mul_sq {g : Y → 𝕜} (hg : MemLp g 2 ν)
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) :
    ∑' i, ‖∫ y, g y * b i y ∂ν‖ₑ ^ 2 = eLpNorm g 2 ν ^ 2 := by
  have h := b.tsum_eNorm_inner_sq (hg.star.toLp (star g))
  rw [Lp.eNorm_toLp, eLpNorm_star] at h
  simpa only [eNorm_inner_symm (𝕜 := 𝕜) (b _), L2.inner_toLp_star hg] using h

/-- **Parseval's identity** for the coefficients `∫ y, g y * b i y ∂ν` of an `L²` function `g`
with respect to a Hilbert basis `b` of a subspace of `L²(ν)` which contains the complex conjugate
of `g`. -/
theorem _root_.HilbertBasis.tsum_eNorm_integral_mul_sq_of_mem {V : Submodule 𝕜 (Lp 𝕜 2 ν)}
    (b : HilbertBasis ι 𝕜 V) {g : Y → 𝕜} (hg : MemLp g 2 ν) (hV : hg.star.toLp (star g) ∈ V) :
    ∑' i, ‖∫ y, g y * (b i : Lp 𝕜 2 ν) y ∂ν‖ₑ ^ 2 = eLpNorm g 2 ν ^ 2 :=
  calc ∑' i, ‖∫ y, g y * (b i : Lp 𝕜 2 ν) y ∂ν‖ₑ ^ 2
    _ = ∑' i, ‖⟪b i, (⟨hg.star.toLp (star g), hV⟩ : V)⟫_𝕜‖ₑ ^ 2 := by
      simp only [Submodule.coe_inner, eNorm_inner_symm (𝕜 := 𝕜) (b _ : Lp 𝕜 2 ν),
        L2.inner_toLp_star hg]
    _ = ‖(⟨hg.star.toLp (star g), hV⟩ : V)‖ₑ ^ 2 := b.tsum_eNorm_inner_sq _
    _ = eLpNorm g 2 ν ^ 2 := by
      rw [← eLpNorm_star, ← Lp.eNorm_toLp hg.star]
      rfl

end Pairing

/-! ### Integral operators -/

section IntegralOperator

variable [SFinite ν]

/-- The `ℒ²` seminorm of `x ↦ ∫ y, k (x, y) * u y ∂ν` is bounded by the product of the `ℒ²`
seminorms of `k` and `u`. -/
theorem eLpNorm_integral_prod_mul_le {k : X × Y → 𝕜} {u : Y → 𝕜}
    (hk : AEStronglyMeasurable k (μ.prod ν)) (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun x ↦ ∫ y, k (x, y) * u y ∂ν) 2 μ ≤ eLpNorm k 2 (μ.prod ν) * eLpNorm u 2 ν := by
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y, k (x, y) * u y ∂ν) μ :=
    (hk.mul hu.comp_snd).integral_prod_right'
  have hk2 : AEMeasurable (fun z ↦ ‖k z‖ₑ ^ 2) (μ.prod ν) := hk.eNorm.pow_const 2
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq hm, eLpNorm_two_sq hk,
    lintegral_prod _ hk2, ← lintegral_mul_const'' _ hk2.lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hk.prodMk_left] with x hx
  rw [← eLpNorm_two_sq hx, ← mul_pow]
  gcongr
  exact eNorm_integral_mul_le_eLpNorm_mul_eLpNorm _ _

/-- If `k` is square-integrable on `X × Y` and `u` is square-integrable on `Y`, then the function
`x ↦ ∫ y, k (x, y) * u y ∂ν` is square-integrable on `X`. -/
theorem MemLp.integral_prod_mul {k : X × Y → 𝕜} {u : Y → 𝕜} (hk : MemLp k 2 (μ.prod ν))
    (hu : MemLp u 2 ν) : MemLp (fun x ↦ ∫ y, k (x, y) * u y ∂ν) 2 μ :=
  (eLpNorm_integral_prod_mul_le hk.aestronglyMeasurable hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hk.eLpNorm_lt_top hu.eLpNorm_lt_top)

/-- If `k` is square-integrable on `X × Y` and `u` is square-integrable on `Y`, then the function
`y ↦ k (x, y) * u y` is integrable for almost every `x`. -/
theorem MemLp.ae_integrable_prodMk_left_mul {k : X × Y → 𝕜} {u : Y → 𝕜}
    (hk : MemLp k 2 (μ.prod ν)) (hu : MemLp u 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x, y) * u y) ν := by
  filter_upwards [hk.prodMk_left] with x hx using hx.integrable_mul hu

/-- The integral operator `(T u) x = ∫ y, k (x, y) * u y ∂ν` with square-integrable kernel `k`, as
a continuous linear map `L²(ν) → L²(μ)`. -/
noncomputable def integralOperator (k : Lp 𝕜 2 (μ.prod ν)) : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  LinearMap.mkContinuous
    { toFun u := ((Lp.memLp k).integral_prod_mul (Lp.memLp u)).toLp _
      map_add' := by
        intro u v
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [(Lp.memLp k).ae_integrable_prodMk_left_mul (Lp.memLp u),
          (Lp.memLp k).ae_integrable_prodMk_left_mul (Lp.memLp v)] with x hxu hxv
        rw [Pi.add_apply, ← integral_add hxu hxv]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := by
        intro c u
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    ‖k‖ fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def, Lp.norm_def,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (by finiteness)
        (eLpNorm_integral_prod_mul_le (Lp.aestronglyMeasurable k) (Lp.aestronglyMeasurable u))

theorem integralOperator_apply (k : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    integralOperator k u = ((Lp.memLp k).integral_prod_mul (Lp.memLp u)).toLp _ :=
  rfl

/-- The function `integralOperator k u` is almost everywhere given by the integral
`∫ y, k (x, y) * u y ∂ν`. -/
theorem integralOperator_ae_eq (k : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    integralOperator k u =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * u y ∂ν := by
  rw [integralOperator_apply]
  exact MemLp.coeFn_toLp _

/-- The integral which defines `integralOperator k u` converges absolutely for almost every `x`. -/
theorem integralOperator_ae_integrable (k : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x, y) * u y) ν :=
  (Lp.memLp k).ae_integrable_prodMk_left_mul (Lp.memLp u)

/-- The integral operator whose kernel is given by a square-integrable function `K`. -/
theorem integralOperator_toLp_ae_eq {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (u : Lp 𝕜 2 ν) : integralOperator (hK.toLp K) u =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * u y ∂ν := by
  filter_upwards [integralOperator_ae_eq (hK.toLp K) u, Measure.ae_ae_of_ae_prod hK.coeFn_toLp]
    with x hx hK'
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hK'] with y hy
  rw [hy]

/-- The integral operator whose kernel is given by a square-integrable function `K`, applied to a
square-integrable function `u`. -/
theorem integralOperator_toLp_toLp_ae_eq {K : X × Y → 𝕜} {u : Y → 𝕜}
    (hK : MemLp K 2 (μ.prod ν)) (hu : MemLp u 2 ν) :
    integralOperator (hK.toLp K) (hu.toLp u) =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * u y ∂ν := by
  filter_upwards [integralOperator_toLp_ae_eq hK (hu.toLp u)] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with y hy
  rw [hy]

/-- The operator norm of an integral operator is bounded by the `L²` norm of its kernel. -/
theorem norm_integralOperator_le (k : Lp 𝕜 2 (μ.prod ν)) : ‖integralOperator k‖ ≤ ‖k‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg k) _

theorem norm_integralOperator_apply_le (k : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    ‖integralOperator k u‖ ≤ ‖k‖ * ‖u‖ :=
  (integralOperator k).le_of_opNorm_le (norm_integralOperator_le k) u

theorem integralOperator_add (k₁ k₂ : Lp 𝕜 2 (μ.prod ν)) :
    integralOperator (k₁ + k₂) = integralOperator k₁ + integralOperator k₂ := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [integralOperator_ae_eq (k₁ + k₂) u, integralOperator_ae_eq k₁ u,
    integralOperator_ae_eq k₂ u, Lp.coeFn_add (integralOperator k₁ u) (integralOperator k₂ u),
    integralOperator_ae_integrable k₁ u, integralOperator_ae_integrable k₂ u,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add k₁ k₂)] with x h h₁ h₂ hadd hi₁ hi₂ hk
  rw [add_apply, hadd, Pi.add_apply, h, h₁, h₂, ← integral_add hi₁ hi₂]
  refine integral_congr_ae ?_
  filter_upwards [hk] with y hy
  rw [hy, Pi.add_apply, add_mul]

theorem integralOperator_smul (c : 𝕜) (k : Lp 𝕜 2 (μ.prod ν)) :
    integralOperator (c • k) = c • integralOperator k := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [integralOperator_ae_eq (c • k) u, integralOperator_ae_eq k u,
    Lp.coeFn_smul c (integralOperator k u), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c k)]
    with x h h₁ hsmul hk
  rw [smul_apply, hsmul, Pi.smul_apply, h, h₁, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hk] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]

variable (𝕜 μ ν) in
/-- The map which sends a square-integrable kernel `k` to the integral operator
`integralOperator k`, as a continuous linear map. -/
noncomputable def integralOperatorL : Lp 𝕜 2 (μ.prod ν) →L[𝕜] Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  LinearMap.mkContinuous
    { toFun := integralOperator
      map_add' := integralOperator_add
      map_smul' := integralOperator_smul }
    1 fun k ↦ by simpa using norm_integralOperator_le k

@[simp]
theorem integralOperatorL_apply (k : Lp 𝕜 2 (μ.prod ν)) :
    integralOperatorL 𝕜 μ ν k = integralOperator k :=
  rfl

theorem norm_integralOperatorL_le : ‖integralOperatorL 𝕜 μ ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem integralOperator_zero : integralOperator (0 : Lp 𝕜 2 (μ.prod ν)) = 0 :=
  map_zero (integralOperatorL 𝕜 μ ν)

@[simp]
theorem integralOperator_neg (k : Lp 𝕜 2 (μ.prod ν)) :
    integralOperator (-k) = -integralOperator k :=
  map_neg (integralOperatorL 𝕜 μ ν) k

theorem integralOperator_sub (k₁ k₂ : Lp 𝕜 2 (μ.prod ν)) :
    integralOperator (k₁ - k₂) = integralOperator k₁ - integralOperator k₂ :=
  map_sub (integralOperatorL 𝕜 μ ν) k₁ k₂

end IntegralOperator

/-! ### The Hilbert-Schmidt norm of an integral operator -/

section HilbertSchmidt

variable [SFinite ν]

/-- The square of the norm of `integralOperator k u` as a Lebesgue integral. -/
theorem eNorm_integralOperator_apply_sq (k : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    ‖integralOperator k u‖ₑ ^ 2 = ∫⁻ x, ‖∫ y, k (x, y) * u y ∂ν‖ₑ ^ 2 ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [integralOperator_ae_eq k u] with x hx
  rw [hx]

/-- For a countable family `v` in `L²(ν)`, the sum of the squares of the norms
`‖integralOperator k (v i)‖` as a Lebesgue integral. -/
theorem tsum_eNorm_integralOperator_apply_sq_eq_lintegral [Countable ι]
    (k : Lp 𝕜 2 (μ.prod ν)) (v : ι → Lp 𝕜 2 ν) :
    ∑' i, ‖integralOperator k (v i)‖ₑ ^ 2 =
      ∫⁻ x, ∑' i, ‖∫ y, k (x, y) * v i y ∂ν‖ₑ ^ 2 ∂μ := by
  simp_rw [eNorm_integralOperator_apply_sq]
  rw [lintegral_tsum]
  exact fun i ↦
    ((Lp.memLp k).integral_prod_mul (Lp.memLp (v i))).aestronglyMeasurable.eNorm.pow_const 2

/-- **Bessel's inequality** for integral operators: for every orthonormal family `v` in `L²(ν)`,
the sum of the squares of the norms `‖integralOperator k (v i)‖` is at most the square of the `L²`
norm of the kernel `k`. -/
theorem tsum_eNorm_integralOperator_apply_sq_le (k : Lp 𝕜 2 (μ.prod ν)) {v : ι → Lp 𝕜 2 ν}
    (hv : Orthonormal 𝕜 v) : ∑' i, ‖integralOperator k (v i)‖ₑ ^ 2 ≤ ‖k‖ₑ ^ 2 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← Finset.tsum_subtype s fun i ↦ ‖integralOperator k (v i)‖ₑ ^ 2,
    tsum_eNorm_integralOperator_apply_sq_eq_lintegral k fun i : s ↦ v i, Lp.eNorm_def,
    eLpNorm_two_prod_sq (Lp.aestronglyMeasurable k)]
  refine lintegral_mono_ae ?_
  filter_upwards [(Lp.memLp k).prodMk_left] with x hx
  exact (hv.comp _ Subtype.val_injective).tsum_eNorm_integral_mul_sq_le hx

/-- The Hilbert-Schmidt norm of an integral operator is bounded by the `L²` norm of its kernel.
This is one half of `eSchattenNorm_two_integralOperator`. -/
theorem eSchattenNorm_two_integralOperator_le (k : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperator k).eSchattenNorm 2 ≤ ‖k‖ₑ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, (integralOperator k).eSchattenNorm_two_sq b]
  exact tsum_eNorm_integralOperator_apply_sq_le k b.orthonormal

/-- The Hilbert-Schmidt norm of an integral operator is the `L²` norm of its kernel. -/
theorem eSchattenNorm_two_integralOperator (k : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperator k).eSchattenNorm 2 = ‖k‖ₑ := by
  refine le_antisymm (eSchattenNorm_two_integralOperator_le k) ?_
  -- All slices of `k` are measurable with respect to a countably generated sub-σ-algebra of `Y`.
  -- The corresponding subspace of `L²(ν)` is separable and has a countable Hilbert basis `b`.
  obtain ⟨C, hCc, hCm, h⟩ := Measurable.exists_countable_generateFrom_prodMk_left
    (Lp.stronglyMeasurable k).measurable
  have hm : MeasurableSpace.generateFrom C ≤ mY := MeasurableSpace.generateFrom_le hCm
  have : Fact (MeasurableSpace.generateFrom C ≤ mY) := ⟨hm⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have := separableSpace_lpMeas (F := 𝕜) (𝕜 := 𝕜) (τ := ν) (p := 2) hm
    (@MeasurableSpace.CountablyGenerated.mk _ (MeasurableSpace.generateFrom C) ⟨C, hCc, rfl⟩)
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 (lpMeas 𝕜 𝕜 (MeasurableSpace.generateFrom C) 2 ν)
  have := b.countable_of_separableSpace
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
  refine le_trans (le_of_eq ?_) ((integralOperator k).tsum_eNorm_apply_sq_le
    (b.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)))
  rw [tsum_eNorm_integralOperator_apply_sq_eq_lintegral, Lp.eNorm_def,
    eLpNorm_two_prod_sq (Lp.aestronglyMeasurable k)]
  refine lintegral_congr_ae ?_
  filter_upwards [(Lp.memLp k).prodMk_left] with x hx
  refine (b.tsum_eNorm_integral_mul_sq_of_mem hx ?_).symm
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨star fun y ↦ k (x, y), continuous_star.comp_stronglyMeasurable (h x).stronglyMeasurable,
      hx.star.coeFn_toLp⟩

/-- The Hilbert-Schmidt norm of the integral operator whose kernel is given by a square-integrable
function `K` is the `ℒ²` seminorm of `K`. -/
theorem eSchattenNorm_two_integralOperator_toLp {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    (integralOperator (hK.toLp K)).eSchattenNorm 2 = eLpNorm K 2 (μ.prod ν) := by
  rw [eSchattenNorm_two_integralOperator, Lp.eNorm_toLp]

/-- The **Hilbert-Schmidt identity** for integral operators: for every Hilbert basis `b` of
`L²(ν)`, the sum of the squares of the norms `‖integralOperator k (b i)‖` is the square of the
`L²` norm of the kernel `k`. -/
theorem tsum_eNorm_integralOperator_apply_sq (k : Lp 𝕜 2 (μ.prod ν))
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) : ∑' i, ‖integralOperator k (b i)‖ₑ ^ 2 = ‖k‖ₑ ^ 2 := by
  rw [← (integralOperator k).eSchattenNorm_two_sq b, eSchattenNorm_two_integralOperator]

/-- Integral operators with square-integrable kernels are Hilbert-Schmidt operators. -/
theorem eSchattenNorm_two_integralOperator_lt_top (k : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperator k).eSchattenNorm 2 < ∞ :=
  (eSchattenNorm_two_integralOperator_le k).trans_lt eNorm_lt_top

/-- Integral operators with square-integrable kernels are compact. -/
theorem isCompactOperator_integralOperator (k : Lp 𝕜 2 (μ.prod ν)) :
    IsCompactOperator (integralOperator k) :=
  ContinuousLinearMap.isCompactOperator_of_eSchattenNorm_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (eSchattenNorm_two_integralOperator_lt_top k).ne

end HilbertSchmidt

/-! ### The adjoint of an integral operator -/

section Adjoint

variable [SFinite ν]

/-- If `f` and `g` are square-integrable on `X` and `Y`, and if `k` is square-integrable on
`X × Y`, then the function `(x, y) ↦ f x * k (x, y) * g y` is integrable. -/
theorem MemLp.integrable_mul_mul_prod {f : X → 𝕜} {k : X × Y → 𝕜} {g : Y → 𝕜} (hf : MemLp f 2 μ)
    (hk : MemLp k 2 (μ.prod ν)) (hg : MemLp g 2 ν) :
    Integrable (fun z : X × Y ↦ f z.1 * k z * g z.2) (μ.prod ν) := by
  refine (hk.integrable_mul (hf.mul_prod hg)).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply]
  ring

/-- The sesquilinear form of an integral operator as an iterated integral. -/
theorem inner_integralOperator_eq_integral_integral (k : Lp 𝕜 2 (μ.prod ν)) (v : Lp 𝕜 2 μ)
    (u : Lp 𝕜 2 ν) :
    ⟪v, integralOperator k u⟫_𝕜 = ∫ x, ∫ y, conj (v x) * k (x, y) * u y ∂ν ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [integralOperator_ae_eq k u] with x hx
  simp_rw [hx, RCLike.inner_apply', mul_assoc, integral_const_mul]

variable [SFinite μ]

/-- The sesquilinear form of an integral operator as an integral over the product space. -/
theorem inner_integralOperator (k : Lp 𝕜 2 (μ.prod ν)) (v : Lp 𝕜 2 μ) (u : Lp 𝕜 2 ν) :
    ⟪v, integralOperator k u⟫_𝕜 = ∫ z, conj (v z.1) * k z * u z.2 ∂μ.prod ν := by
  rw [inner_integralOperator_eq_integral_integral]
  exact (integral_prod _
    ((Lp.memLp v).star.integrable_mul_mul_prod (Lp.memLp k) (Lp.memLp u))).symm

namespace Lp

/-- The adjoint kernel `(y, x) ↦ conj (k (x, y))` of a square-integrable kernel `k`. -/
noncomputable def adjointKernel (k : Lp 𝕜 2 (μ.prod ν)) : Lp 𝕜 2 (ν.prod μ) :=
  star (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap k)

/-- The adjoint kernel of `k` is almost everywhere given by `(y, x) ↦ conj (k (x, y))`. -/
theorem coeFn_adjointKernel (k : Lp 𝕜 2 (μ.prod ν)) :
    adjointKernel k =ᵐ[ν.prod μ] fun z ↦ conj (k z.swap) := by
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Prod.swap
    Measure.measurePreserving_swap k),
    Lp.coeFn_compMeasurePreserving k Measure.measurePreserving_swap] with z h₁ h₂
  rw [adjointKernel, h₁, Pi.star_apply, h₂, Function.comp_apply, RCLike.star_def]

/-- The adjoint kernel of the kernel given by a square-integrable function `K`. -/
theorem adjointKernel_toLp {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    adjointKernel (hK.toLp K) = hK.star.swap.toLp fun z ↦ conj (K z.swap) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (hK.toLp K),
    MemLp.coeFn_toLp (f := fun z ↦ conj (K z.swap)) hK.star.swap,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hK.coeFn_toLp] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

@[simp]
theorem adjointKernel_adjointKernel (k : Lp 𝕜 2 (μ.prod ν)) :
    adjointKernel (adjointKernel k) = k := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (adjointKernel k),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (coeFn_adjointKernel k)] with z h₁ h₂
  rw [h₁, h₂, Prod.swap_swap, RCLike.conj_conj]

@[simp]
theorem norm_adjointKernel (k : Lp 𝕜 2 (μ.prod ν)) : ‖adjointKernel k‖ = ‖k‖ := by
  rw [adjointKernel, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star _), eLpNorm_star,
    ← Lp.norm_def, Lp.norm_compMeasurePreserving]

end Lp

/-- The adjoint of the integral operator with kernel `k` is the integral operator with the adjoint
kernel `(y, x) ↦ conj (k (x, y))`. -/
theorem adjoint_integralOperator (k : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperator k)† = integralOperator (Lp.adjointKernel k) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  rw [inner_integralOperator_eq_integral_integral, integral_integral_swap
    ((Lp.memLp v).star.integrable_mul_mul_prod (Lp.memLp k) (Lp.memLp u)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [integralOperator_ae_eq (Lp.adjointKernel k) v,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_adjointKernel k)] with y hy hk
  rw [hy, RCLike.inner_apply', ← integral_conj, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hk] with x hx
  rw [hx, map_mul, RCLike.conj_conj, Prod.swap_prod_mk, mul_comm (k (x, y))]

/-- An integral operator is self-adjoint if its kernel equals its adjoint kernel. -/
theorem isSelfAdjoint_integralOperator {k : Lp 𝕜 2 (μ.prod μ)} (hk : Lp.adjointKernel k = k) :
    IsSelfAdjoint (integralOperator k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_integralOperator, hk]

end Adjoint

end MeasureTheory
