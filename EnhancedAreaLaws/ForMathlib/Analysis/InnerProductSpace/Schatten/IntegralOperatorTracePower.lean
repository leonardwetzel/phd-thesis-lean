/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceSum
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Constructions.PiFin

/-!
# Traces of products of integral operators

Let `μ` and `ν` be σ-finite measures on `X` and `Y`, and let `K` and `M` be square-integrable
functions on `X × Y` and on `Y × X`. The trace of the composition of the integral operators with
kernels `K` and `M` is the integral of `K (x, y) * M (y, x)` over `X × Y`.

More generally, let `A`, `B` and `G` be the integral operators with square-integrable kernels `a`
on `X × Y` and `b`, `g` on `Y × X`. Then the trace of `(A ∘ B) ^ J ∘ A ∘ G` is the integral of the
cyclic product
`a (x₀, y₀) b (y₀, x₁) a (x₁, y₁) b (y₁, x₂) ⋯ a (x_J, y_J) g (y_J, x₀)`
over `X ^ (J + 1) × Y ^ (J + 1)`. This is the general fact behind equation (4.52) of the thesis.

## Main definitions

* `MeasureTheory.chainIntegrand a b g J`: the cyclic product above, as a function on
  `(Fin (J + 1) → X) × (Fin (J + 1) → Y)`.

## Main statements

* `ContinuousLinearMap.trace_adjoint_comp_eq_inner`: if a linear map `Φ` into the Hilbert-Schmidt
  operators preserves the norm, then `tr ((Φ u)† ∘ Φ v) = ⟪u, v⟫`.
* `MeasureTheory.trace_adjoint_integralOperator_comp_integralOperator`: `tr (S† ∘ T) = ⟪k₁, k₂⟫`
  for the integral operators `S` and `T` with kernels `k₁` and `k₂`.
* `MeasureTheory.trace_integralOperator_comp_integralOperator`: the trace of the composition of
  the integral operators with kernels `k` and `m` is `∫ k (x, y) * m (y, x)`.
* `MeasureTheory.trace_integralOperator_toLp_comp_integralOperator_toLp`: the same for kernels
  which are given by square-integrable functions.
* `MeasureTheory.trace_integralOperator_comp_integralOperator_comm`: the trace of the composition
  of two integral operators does not depend on the order of the factors.
* `MeasureTheory.lintegral_chain_le`: the Lebesgue integral of a cyclic product of nonnegative
  functions is bounded by a product of `L²` norms of the factors.
* `MeasureTheory.integrable_chainIntegrand`: the cyclic product of strongly measurable,
  square-integrable kernels is integrable.
* `MeasureTheory.trace_pow_comp_integralOperator_comp_integralOperator`: the trace of
  `(A ∘ B) ^ J ∘ A ∘ G` is the integral of `chainIntegrand a b g J`.

## Implementation notes

The formula for two factors follows by polarization from `tr (T† ∘ T) = ‖T‖₂ ^ 2`, where `‖T‖₂`
denotes the Hilbert-Schmidt norm, and from the fact that the Hilbert-Schmidt norm of an integral
operator is the `L²` norm of its kernel.

The formula for `(A ∘ B) ^ J ∘ A ∘ G` is proved by induction on `J`, for all closing kernels `g` at
once: `B ∘ A ∘ G` is the integral operator with kernel
`g' (y, x) = ∫ t, b (y, t) * ∫ s, a (t, s) * g (s, x) ∂ν ∂μ`, and integrating out the last two
variables of `chainIntegrand a b g (J + 1)` yields `chainIntegrand a b g' J`. The integrability
which is needed for Fubini's theorem follows from the same induction for Lebesgue integrals of
nonnegative functions, with the Cauchy-Schwarz inequality in place of the identities.

The kernels are assumed to be strongly measurable functions, and not only almost everywhere
strongly measurable, since they are composed with the maps `p ↦ (p.1 i, p.2 j)`, which are not
measure preserving.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

/-! ### Polarization -/

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- If `S` and `T` are Hilbert-Schmidt operators, then `S† ∘L T` is trace class. -/
private theorem eSchattenNorm_one_adjoint_comp_ne_top {S T : E →L[𝕜] F}
    (hS : S.eSchattenNorm 2 ≠ ∞) (hT : T.eSchattenNorm 2 ≠ ∞) : (S† ∘L T).eSchattenNorm 1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by rwa [eSchattenNorm_adjoint]) hT)
    (eSchattenNorm_one_comp_le _ _)

/-- A sesquilinear, hermitian form is determined by its quadratic form. -/
private theorem polarization_aux {V : Type*} [AddCommGroup V] [Module 𝕜 V] {B : V → V → 𝕜}
    (hadd : ∀ u v w, B u (v + w) = B u v + B u w) (hsmul : ∀ (c : 𝕜) u v, B u (c • v) = c * B u v)
    (hsymm : ∀ u v, B v u = conj (B u v)) (u v : V) :
    B u v = (B (u + v) (u + v) - B (u - v) (u - v) +
      (B (u - (RCLike.I : 𝕜) • v) (u - (RCLike.I : 𝕜) • v) -
        B (u + (RCLike.I : 𝕜) • v) (u + (RCLike.I : 𝕜) • v)) * RCLike.I) / 4 := by
  have key : ∀ c : 𝕜, B (u + c • v) (u + c • v) =
      B u u + c * B u v + conj c * conj (B u v) + conj c * c * B v v := fun c ↦ by
    have h1 : B (u + c • v) u = B u u + conj c * conj (B u v) := by
      rw [hsymm u (u + c • v), hadd, hsmul, map_add, map_mul, ← hsymm u u]
    have h2 : B (u + c • v) v = B u v + conj c * B v v := by
      rw [hsymm v (u + c • v), hadd, hsmul, map_add, map_mul, ← hsymm v u, ← hsymm v v]
    rw [hadd, hsmul, h1, h2]
    ring
  have h1 := key 1
  have h2 := key (-1)
  have h3 := key (-RCLike.I)
  have h4 := key RCLike.I
  rw [one_smul] at h1
  rw [neg_smul, one_smul, ← sub_eq_add_neg] at h2
  rw [neg_smul, ← sub_eq_add_neg] at h3
  rw [h1, h2, h3, h4]
  simp only [map_one, map_neg, RCLike.conj_I]
  obtain hI | hI := RCLike.I_mul_I (K := 𝕜)
  · have hc : conj (B u v) = B u v := by
      rw [RCLike.conj_eq_re_sub_im, hI, mul_zero, sub_zero]
      conv_rhs => rw [← RCLike.re_add_im (B u v), hI, mul_zero, add_zero]
    rw [hc, hI]
    ring
  · linear_combination ((B u v - conj (B u v)) / 2) * hI

/-- A linear map `Φ` from an inner product space into the Hilbert-Schmidt operators which
preserves the norm, in the sense that the Hilbert-Schmidt norm of `Φ v` is `‖v‖`, preserves the
inner product: the trace of `(Φ u)† ∘L Φ v` is `⟪u, v⟫`. -/
theorem trace_adjoint_comp_eq_inner {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {Φ : V → E →L[𝕜] F} (hadd : ∀ u v, Φ (u + v) = Φ u + Φ v)
    (hsmul : ∀ (c : 𝕜) v, Φ (c • v) = c • Φ v) (hnorm : ∀ v, (Φ v).eSchattenNorm 2 = ‖v‖ₑ)
    (u v : V) : ((Φ u)† ∘L Φ v).trace = ⟪u, v⟫_𝕜 := by
  have hfin : ∀ v, (Φ v).eSchattenNorm 2 ≠ ∞ := fun v ↦ by simp [hnorm]
  have hself : ∀ v, ((Φ v)† ∘L Φ v).trace = (‖v‖ : 𝕜) ^ 2 := fun v ↦ by
    rw [trace_adjoint_comp_self, hnorm]
    simp
  rw [inner_eq_sum_norm_sq_div_four, ← hself, ← hself, ← hself, ← hself]
  refine polarization_aux (B := fun u v ↦ ((Φ u)† ∘L Φ v).trace) (fun u v w ↦ ?_)
    (fun c u v ↦ ?_) (fun u v ↦ ?_) u v
  · rw [hadd, comp_add, trace_add (eSchattenNorm_one_adjoint_comp_ne_top (hfin u) (hfin v))
      (eSchattenNorm_one_adjoint_comp_ne_top (hfin u) (hfin w))]
  · rw [hsmul, comp_smul, trace_smul]
  · rw [← trace_adjoint, adjoint_comp, adjoint_adjoint]

end ContinuousLinearMap

namespace MeasureTheory

/-! ### Auxiliary results on integrals -/

section Aux

/-- The map `((a, b), (c, d)) ↦ ((a, c), (b, d))` is measure preserving. -/
private theorem measurePreserving_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β)
    (μc : Measure γ) (μd : Measure δ) [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun p : (α × β) × γ × δ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd)
  have h4 := measurePreserving_prodAssoc μc μb μd
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact h5.comp (((MeasurePreserving.id μa).prod (h4.comp (h3.comp h2))).comp h1)

/-- A change of variables along a measure preserving map, for an almost everywhere strongly
measurable integrand. -/
private theorem integral_comp_of_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μa : Measure α}
    {μb : Measure β} {f : α → β} (hf : MeasurePreserving f μa μb) {F : β → E}
    (hF : AEStronglyMeasurable F μb) : ∫ x, F (f x) ∂μa = ∫ y, F y ∂μb := by
  rw [← hf.map_eq] at hF ⊢
  exact (integral_map hf.measurable.aemeasurable hF).symm

/-- The square of the square root of `x : ℝ≥0∞` is `x`. -/
private theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The `ℒ²` seminorm as a Lebesgue integral. -/
private theorem eLpNorm_two_eq_rpow_half {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μa : Measure α} {f : α → 𝕜} (hf : AEStronglyMeasurable f μa) :
    eLpNorm f 2 μa = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μa) ^ (1 / 2 : ℝ) := by
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf

variable {Z : Type*} {mZ : MeasurableSpace Z}

/-- The Cauchy-Schwarz inequality for Lebesgue integrals. -/
private theorem lintegral_mul_le_rpow_half (ρ : Measure Z) {f g : Z → ℝ≥0∞}
    (hf : AEMeasurable f ρ) (hg : AEMeasurable g ρ) :
    ∫⁻ z, f z * g z ∂ρ ≤ (∫⁻ z, f z ^ 2 ∂ρ) ^ (1 / 2 : ℝ) * (∫⁻ z, g z ^ 2 ∂ρ) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two hf hg

/-- The Cauchy-Schwarz inequality for Lebesgue integrals, in squared form. -/
private theorem lintegral_mul_sq_le (ρ : Measure Z) {f g : Z → ℝ≥0∞} (hf : AEMeasurable f ρ)
    (hg : AEMeasurable g ρ) :
    (∫⁻ z, f z * g z ∂ρ) ^ 2 ≤ (∫⁻ z, f z ^ 2 ∂ρ) * ∫⁻ z, g z ^ 2 ∂ρ := by
  calc (∫⁻ z, f z * g z ∂ρ) ^ 2
      ≤ ((∫⁻ z, f z ^ 2 ∂ρ) ^ (1 / 2 : ℝ) * (∫⁻ z, g z ^ 2 ∂ρ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact lintegral_mul_le_rpow_half ρ hf hg
    _ = (∫⁻ z, f z ^ 2 ∂ρ) * ∫⁻ z, g z ^ 2 ∂ρ := by rw [mul_pow, rpow_half_sq, rpow_half_sq]

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ : Measure X}
  {ν : Measure Y} {ρ : Measure Z}

/-- The composition `(x, z) ↦ ∫⁻ y, K (x, y) * L (y, z) ∂ν` of measurable kernels is
measurable. -/
private theorem measurable_lintegral_mul_prod [SFinite ν] {K : X × Y → ℝ≥0∞}
    {L : Y × Z → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L) :
    Measurable fun p : X × Z ↦ ∫⁻ y, K (p.1, y) * L (y, p.2) ∂ν :=
  Measurable.lintegral_prod_right' (f := fun q : (X × Z) × Y ↦ K (q.1.1, q.2) * L (q.2, q.1.2))
    (by fun_prop)

/-- The `ℒ²` norm of the composition `(x, z) ↦ ∫⁻ y, K (x, y) * L (y, z) ∂ν` of two nonnegative
kernels is bounded by the product of their `ℒ²` norms, in squared form. -/
private theorem lintegral_lintegral_mul_sq_le [SFinite ν] [SFinite ρ] {K : X × Y → ℝ≥0∞}
    {L : Y × Z → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L) :
    ∫⁻ p, (∫⁻ y, K (p.1, y) * L (y, p.2) ∂ν) ^ 2 ∂μ.prod ρ ≤
      (∫⁻ p, K p ^ 2 ∂μ.prod ν) * ∫⁻ p, L p ^ 2 ∂ν.prod ρ := by
  have hK2 : Measurable fun p ↦ K p ^ 2 := hK.pow_const 2
  have hL2 : Measurable fun p ↦ L p ^ 2 := hL.pow_const 2
  calc ∫⁻ p, (∫⁻ y, K (p.1, y) * L (y, p.2) ∂ν) ^ 2 ∂μ.prod ρ
      ≤ ∫⁻ p, (∫⁻ y, K (p.1, y) ^ 2 ∂ν) * ∫⁻ y, L (y, p.2) ^ 2 ∂ν ∂μ.prod ρ :=
        lintegral_mono fun p ↦ lintegral_mul_sq_le ν (by fun_prop) (by fun_prop)
    _ = (∫⁻ x, ∫⁻ y, K (x, y) ^ 2 ∂ν ∂μ) * ∫⁻ z, ∫⁻ y, L (y, z) ^ 2 ∂ν ∂ρ :=
        lintegral_prod_mul hK2.lintegral_prod_right'.aemeasurable
          hL2.lintegral_prod_left'.aemeasurable
    _ = (∫⁻ p, K p ^ 2 ∂μ.prod ν) * ∫⁻ p, L p ^ 2 ∂ν.prod ρ := by
        rw [lintegral_prod _ hK2.aemeasurable, lintegral_prod_symm _ hL2.aemeasurable]

/-- The `ℒ²` norm of the composition `(x, z) ↦ ∫⁻ y, K (x, y) * L (y, z) ∂ν` of two nonnegative
kernels is bounded by the product of their `ℒ²` norms. -/
private theorem rpow_half_lintegral_lintegral_mul_le [SFinite ν] [SFinite ρ] {K : X × Y → ℝ≥0∞}
    {L : Y × Z → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L) :
    (∫⁻ p, (∫⁻ y, K (p.1, y) * L (y, p.2) ∂ν) ^ 2 ∂μ.prod ρ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ p, K p ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) * (∫⁻ p, L p ^ 2 ∂ν.prod ρ) ^ (1 / 2 : ℝ) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (lintegral_lintegral_mul_sq_le hK hL) (by norm_num)

end Aux

/-! ### Measure preserving maps between finite products -/

section MeasurePreserving

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

/-- The map `((x, y), (t, s)) ↦ (Fin.snoc x t, Fin.snoc y s)` is measure preserving. -/
theorem measurePreserving_finSnoc_prod (n : ℕ) :
    MeasurePreserving
      (fun q : ((Fin n → X) × (Fin n → Y)) × X × Y ↦
        ((Fin.snoc q.1.1 q.2.1 : Fin (n + 1) → X), (Fin.snoc q.1.2 q.2.2 : Fin (n + 1) → Y)))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod (μ.prod ν))
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin (n + 1) ↦ ν)) :=
  ((measurePreserving_finSnoc μ n).prod (measurePreserving_finSnoc ν n)).comp
    (measurePreserving_prodProdProdComm _ _ _ _)

/-- The map `(x, y) ↦ (x 0, y 0)` on `(Fin 1 → X) × (Fin 1 → Y)` is measure preserving. -/
private theorem measurePreserving_eval_zero_prod :
    MeasurePreserving (fun p : (Fin (0 + 1) → X) × (Fin (0 + 1) → Y) ↦ (p.1 0, p.2 0))
      ((Measure.pi fun _ : Fin (0 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (0 + 1) ↦ ν))
      (μ.prod ν) :=
  (measurePreserving_funUnique μ (Fin 1)).prod (measurePreserving_funUnique ν (Fin 1))

end MeasurePreserving

/-! ### Cyclic products -/

section ChainProd

variable {X Y M : Type*} [CommMonoid M]

/-- The cyclic product `a (x₀, y₀) b (y₀, x₁) ⋯ a (x_J, y_J) g (y_J, x₀)` with values in a
commutative monoid. -/
private def chainProd (a : X × Y → M) (b g : Y × X → M) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) : M :=
  (∏ j : Fin J, a (p.1 j.castSucc, p.2 j.castSucc) * b (p.2 j.castSucc, p.1 j.succ)) *
    (a (p.1 (Fin.last J), p.2 (Fin.last J)) * g (p.2 (Fin.last J), p.1 0))

variable (a : X × Y → M) (b g : Y × X → M)

/-- For `J = 0`, the cyclic product is `a (x₀, y₀) g (y₀, x₀)`. -/
private theorem chainProd_zero (p : (Fin (0 + 1) → X) × (Fin (0 + 1) → Y)) :
    chainProd a b g 0 p = a (p.1 0, p.2 0) * g (p.2 0, p.1 0) := by
  simp [chainProd]

/-- The cyclic product is the product of its open part and the closing factor `g (y_J, x₀)`. -/
private theorem chainProd_eq_mul (J : ℕ) (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) :
    chainProd a b g J p = chainProd a b 1 J p * g (p.2 (Fin.last J), p.1 0) := by
  simp only [chainProd, Pi.one_apply, mul_one, mul_assoc]

/-- Splitting off the last two variables `x_{J+1} = t` and `y_{J+1} = s` of the cyclic product of
length `J + 1`. -/
private theorem chainProd_snoc (J : ℕ) (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) (t : X)
    (s : Y) :
    chainProd a b g (J + 1) (Fin.snoc p.1 t, Fin.snoc p.2 s) =
      chainProd a b 1 J p * (b (p.2 (Fin.last J), t) * (a (t, s) * g (s, p.1 0))) := by
  simp only [chainProd, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.succ_castSucc, Fin.succ_last, Fin.snoc_apply_zero, Pi.one_apply, mul_one, mul_assoc]

/-- The cyclic product of measurable functions with values in `ℝ≥0∞` is measurable. -/
private theorem measurable_chainProd {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    {α : X × Y → ℝ≥0∞} {β γ : Y × X → ℝ≥0∞} (hα : Measurable α) (hβ : Measurable β)
    (hγ : Measurable γ) (J : ℕ) : Measurable (chainProd α β γ J) := by
  unfold chainProd
  fun_prop

end ChainProd

/-! ### The Lebesgue integral of a cyclic product -/

section LIntegral

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  {α : X × Y → ℝ≥0∞} {β γ : Y × X → ℝ≥0∞}

/-- The case `J = 0` of `MeasureTheory.lintegral_chain_le`: the Cauchy-Schwarz inequality. -/
private theorem lintegral_chainProd_zero_le (hα : Measurable α) (hγ : Measurable γ) :
    ∫⁻ p, chainProd α β γ 0 p
        ∂(Measure.pi fun _ : Fin (0 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (0 + 1) ↦ ν) ≤
      (∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) * (∫⁻ q, γ q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ) := by
  calc ∫⁻ p, chainProd α β γ 0 p
        ∂(Measure.pi fun _ : Fin (0 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (0 + 1) ↦ ν)
      = ∫⁻ q, α q * γ q.swap ∂μ.prod ν := by
        simp only [chainProd_zero]
        exact (measurePreserving_eval_zero_prod μ ν).lintegral_comp
          (f := fun q ↦ α q * γ q.swap) (by fun_prop)
    _ ≤ (∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) *
          (∫⁻ q, γ q.swap ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_rpow_half _ (by fun_prop) (by fun_prop)
    _ = (∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) * (∫⁻ q, γ q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ) := by
        rw [lintegral_prod_swap (fun q : Y × X ↦ γ q ^ 2)]

/-- Integrating out the last two variables of the cyclic product of length `J + 1` with closing
function `γ` yields the cyclic product of length `J` with closing function
`γ' (y, x) = ∫⁻ t, β (y, t) * ∫⁻ s, α (t, s) * γ (s, x) ∂ν ∂μ`. -/
private theorem lintegral_chainProd_succ (hα : Measurable α) (hβ : Measurable β)
    (hγ : Measurable γ) (J : ℕ) :
    ∫⁻ p, chainProd α β γ (J + 1) p
        ∂(Measure.pi fun _ : Fin (J + 1 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1 + 1) ↦ ν) =
      ∫⁻ p, chainProd α β (fun q ↦ ∫⁻ t, β (q.1, t) * ∫⁻ s, α (t, s) * γ (s, q.2) ∂ν ∂μ) J p
        ∂(Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1) ↦ ν) := by
  have hΦ := measurePreserving_finSnoc_prod μ ν (J + 1)
  have hm := measurable_chainProd hα hβ hγ (J + 1)
  rw [← hΦ.lintegral_comp hm]
  refine (lintegral_prod _ (hm.comp hΦ.measurable).aemeasurable).trans
    (lintegral_congr fun p ↦ ?_)
  simp only [Function.comp_apply, chainProd_snoc]
  calc ∫⁻ q, chainProd α β 1 J p * (β (p.2 (Fin.last J), q.1) * (α (q.1, q.2) * γ (q.2, p.1 0)))
        ∂μ.prod ν
      = chainProd α β 1 J p *
          ∫⁻ q, β (p.2 (Fin.last J), q.1) * (α (q.1, q.2) * γ (q.2, p.1 0)) ∂μ.prod ν :=
        lintegral_const_mul _ (by fun_prop)
    _ = chainProd α β 1 J p *
          ∫⁻ t, ∫⁻ s, β (p.2 (Fin.last J), t) * (α (t, s) * γ (s, p.1 0)) ∂ν ∂μ := by
        rw [lintegral_prod _ (by fun_prop)]
    _ = chainProd α β 1 J p *
          ∫⁻ t, β (p.2 (Fin.last J), t) * ∫⁻ s, α (t, s) * γ (s, p.1 0) ∂ν ∂μ := by
        congr 1
        exact lintegral_congr fun t ↦ lintegral_const_mul _ (by fun_prop)
    _ = _ := (chainProd_eq_mul α β
          (fun q ↦ ∫⁻ t, β (q.1, t) * ∫⁻ s, α (t, s) * γ (s, q.2) ∂ν ∂μ) J p).symm

/-- Let `α` be a measurable function on `X × Y` and let `β` and `γ` be measurable functions on
`Y × X`, with values in `ℝ≥0∞`. Then the integral of the cyclic product
`α (x₀, y₀) β (y₀, x₁) α (x₁, y₁) ⋯ α (x_J, y_J) γ (y_J, x₀)` over `X ^ (J + 1) × Y ^ (J + 1)` is
at most `(N α * N β) ^ J * (N α * N γ)`, where `N α = (∫⁻ q, α q ^ 2) ^ (1 / 2)` denotes the `L²`
norm. -/
theorem lintegral_chain_le (hα : Measurable α) (hβ : Measurable β) (hγ : Measurable γ) (J : ℕ) :
    ∫⁻ p, (∏ j : Fin J, α (p.1 j.castSucc, p.2 j.castSucc) * β (p.2 j.castSucc, p.1 j.succ)) *
        (α (p.1 (Fin.last J), p.2 (Fin.last J)) * γ (p.2 (Fin.last J), p.1 0))
        ∂(Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1) ↦ ν) ≤
      ((∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) * (∫⁻ q, β q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ)) ^ J *
        ((∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) * (∫⁻ q, γ q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ)) := by
  change ∫⁻ p, chainProd α β γ J p ∂_ ≤ _
  induction J generalizing γ with
  | zero =>
    rw [pow_zero, one_mul]
    exact lintegral_chainProd_zero_le hα hγ
  | succ J ih =>
    -- The closing function `γ'` of the cyclic product of length `J` is the composition of `β`
    -- with `δ (t, x) = ∫⁻ s, α (t, s) * γ (s, x) ∂ν`, and `N γ' ≤ N β * N δ ≤ N β * N α * N γ`.
    have hδ := measurable_lintegral_mul_prod (ν := ν) hα hγ
    have hγ' : Measurable fun q : Y × X ↦ ∫⁻ t, β (q.1, t) * ∫⁻ s, α (t, s) * γ (s, q.2) ∂ν ∂μ :=
      measurable_lintegral_mul_prod hβ hδ
    rw [lintegral_chainProd_succ hα hβ hγ J]
    refine (ih hγ').trans ?_
    calc _ ≤ ((∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) *
            (∫⁻ q, β q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ)) ^ J *
          ((∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) * ((∫⁻ q, β q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ) *
            ((∫⁻ q, α q ^ 2 ∂μ.prod ν) ^ (1 / 2 : ℝ) *
              (∫⁻ q, γ q ^ 2 ∂ν.prod μ) ^ (1 / 2 : ℝ)))) := by
          gcongr
          refine (rpow_half_lintegral_lintegral_mul_le hβ hδ).trans ?_
          gcongr
          exact rpow_half_lintegral_lintegral_mul_le hα hγ
      _ = _ := by ring

end LIntegral

variable {X Y 𝕜 : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ : Measure X} {ν : Measure Y}

/-! ### The trace of the composition of two integral operators -/

section SFinite

variable [SFinite ν]

/-- The trace of `S† ∘L T` for integral operators `S` and `T` with square-integrable kernels `k₁`
and `k₂` is the inner product `⟪k₁, k₂⟫` in `L²`. -/
theorem trace_adjoint_integralOperator_comp_integralOperator (k₁ k₂ : Lp 𝕜 2 (μ.prod ν)) :
    ((integralOperator k₁)† ∘L integralOperator k₂).trace = ⟪k₁, k₂⟫_𝕜 :=
  ContinuousLinearMap.trace_adjoint_comp_eq_inner (V := Lp 𝕜 2 (μ.prod ν)) (Φ := integralOperator)
    integralOperator_add integralOperator_smul eSchattenNorm_two_integralOperator k₁ k₂

end SFinite

variable [SigmaFinite μ] [SigmaFinite ν]

/-- The trace of the composition of two integral operators with square-integrable kernels `k`
and `m` is the integral of `k (x, y) * m (y, x)`. -/
theorem trace_integralOperator_comp_integralOperator (k : Lp 𝕜 2 (μ.prod ν))
    (m : Lp 𝕜 2 (ν.prod μ)) :
    (integralOperator k ∘L integralOperator m).trace = ∫ p : X × Y, k p * m p.swap ∂μ.prod ν := by
  have h := trace_adjoint_integralOperator_comp_integralOperator (Lp.adjointKernel k) m
  rw [adjoint_integralOperator, Lp.adjointKernel_adjointKernel, L2.inner_def] at h
  rw [h]
  refine (integral_congr_ae ?_).trans (integral_prod_swap fun p : X × Y ↦ k p * m p.swap)
  filter_upwards [Lp.coeFn_adjointKernel k] with q hq
  rw [hq, RCLike.inner_apply', RCLike.conj_conj, Prod.swap_swap]

/-- The trace of the composition of two integral operators with square-integrable kernels does
not depend on the order of the factors. -/
theorem trace_integralOperator_comp_integralOperator_comm (k : Lp 𝕜 2 (μ.prod ν))
    (m : Lp 𝕜 2 (ν.prod μ)) :
    (integralOperator k ∘L integralOperator m).trace =
      (integralOperator m ∘L integralOperator k).trace := by
  rw [trace_integralOperator_comp_integralOperator, trace_integralOperator_comp_integralOperator,
    ← integral_prod_swap]
  simp only [Prod.swap_swap, mul_comm]

/-- If `K` and `M` are square-integrable on `X × Y` and on `Y × X`, then
`(x, y) ↦ K (x, y) * M (y, x)` is integrable. -/
theorem integrable_mul_swap {K : X × Y → 𝕜} {M : Y × X → 𝕜}
    (hK : MemLp K 2 (μ.prod ν)) (hM : MemLp M 2 (ν.prod μ)) :
    Integrable (fun p : X × Y ↦ K p * M p.swap) (μ.prod ν) :=
  hK.integrable_mul hM.swap

/-- The trace of the composition of two integral operators whose kernels are given by
square-integrable functions `K` and `M` is the integral of `K (x, y) * M (y, x)`. -/
theorem trace_integralOperator_toLp_comp_integralOperator_toLp {K : X × Y → 𝕜} {M : Y × X → 𝕜}
    (hK : MemLp K 2 (μ.prod ν)) (hM : MemLp M 2 (ν.prod μ)) :
    (integralOperator (hK.toLp K) ∘L integralOperator (hM.toLp M)).trace =
      ∫ p : X × Y, K p * M p.swap ∂μ.prod ν := by
  rw [trace_integralOperator_comp_integralOperator]
  refine integral_congr_ae ?_
  filter_upwards [hK.coeFn_toLp,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hM.coeFn_toLp] with p hp₁ hp₂
  rw [hp₁, hp₂]

/-! ### The trace of `(A ∘ B) ^ J ∘ A ∘ G` -/

/-- A chain `x₀ → y₀ → x₁ → … → x_J → y_J` of `J` links `a b`, one more link `a`, closed by the
kernel `g` from `y_J` back to `x₀`. -/
def chainIntegrand (a : X × Y → 𝕜) (b g : Y × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) : 𝕜 :=
  (∏ j : Fin J, a (p.1 j.castSucc, p.2 j.castSucc) * b (p.2 j.castSucc, p.1 j.succ)) *
    (a (p.1 (Fin.last J), p.2 (Fin.last J)) * g (p.2 (Fin.last J), p.1 0))

/-- For `J = 0`, `chainIntegrand a b g 0` is `a (x₀, y₀) g (y₀, x₀)`. -/
private theorem chainIntegrand_zero (a : X × Y → 𝕜) (b g : Y × X → 𝕜)
    (p : (Fin (0 + 1) → X) × (Fin (0 + 1) → Y)) :
    chainIntegrand a b g 0 p = a (p.1 0, p.2 0) * g (p.2 0, p.1 0) :=
  chainProd_zero a b g p

/-- `chainIntegrand a b g J` is the product of its open part and the closing factor
`g (y_J, x₀)`. -/
private theorem chainIntegrand_eq_mul (a : X × Y → 𝕜) (b g : Y × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) :
    chainIntegrand a b g J p = chainIntegrand a b 1 J p * g (p.2 (Fin.last J), p.1 0) :=
  chainProd_eq_mul a b g J p

/-- Splitting off the last two variables `x_{J+1} = t` and `y_{J+1} = s` of
`chainIntegrand a b g (J + 1)`. -/
private theorem chainIntegrand_snoc (a : X × Y → 𝕜) (b g : Y × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) (t : X) (s : Y) :
    chainIntegrand a b g (J + 1) (Fin.snoc p.1 t, Fin.snoc p.2 s) =
      chainIntegrand a b 1 J p * (b (p.2 (Fin.last J), t) * (a (t, s) * g (s, p.1 0))) :=
  chainProd_snoc a b g J p t s

/-- The norm of `chainIntegrand a b g J` is the cyclic product of the norms of the kernels. -/
private theorem eNorm_chainIntegrand (a : X × Y → 𝕜) (b g : Y × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Y)) :
    ‖chainIntegrand a b g J p‖ₑ =
      chainProd (fun q ↦ ‖a q‖ₑ) (fun q ↦ ‖b q‖ₑ) (fun q ↦ ‖g q‖ₑ) J p := by
  simp [chainIntegrand, chainProd, eNorm_eq_nnNorm, nnNorm_prod]

/-- If the kernels `a`, `b` and `g` are strongly measurable, then so is `chainIntegrand a b g J`. -/
theorem stronglyMeasurable_chainIntegrand {a : X × Y → 𝕜} {b g : Y × X → 𝕜}
    (ha : StronglyMeasurable a) (hb : StronglyMeasurable b) (hg : StronglyMeasurable g) (J : ℕ) :
    StronglyMeasurable (chainIntegrand a b g J) := by
  unfold chainIntegrand
  refine (Finset.stronglyMeasurable_fun_prod _ fun j _ ↦ ?_).mul ?_
  · exact (ha.comp_measurable (by fun_prop)).mul (hb.comp_measurable (by fun_prop))
  · exact (ha.comp_measurable (by fun_prop)).mul (hg.comp_measurable (by fun_prop))

/-- If the kernels `a`, `b` and `g` are strongly measurable and square-integrable, then
`chainIntegrand a b g J` is integrable. -/
theorem integrable_chainIntegrand {a : X × Y → 𝕜} {b g : Y × X → 𝕜}
    (ha : StronglyMeasurable a) (hb : StronglyMeasurable b) (hg : StronglyMeasurable g)
    (ha2 : MemLp a 2 (μ.prod ν)) (hb2 : MemLp b 2 (ν.prod μ)) (hg2 : MemLp g 2 (ν.prod μ))
    (J : ℕ) :
    Integrable (chainIntegrand a b g J)
      ((Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1) ↦ ν)) := by
  refine ⟨(stronglyMeasurable_chainIntegrand ha hb hg J).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [eNorm_chainIntegrand]
  refine (lintegral_chain_le ha.eNorm hb.eNorm hg.eNorm J).trans_lt ?_
  rw [← eLpNorm_two_eq_rpow_half ha2.aestronglyMeasurable,
    ← eLpNorm_two_eq_rpow_half hb2.aestronglyMeasurable,
    ← eLpNorm_two_eq_rpow_half hg2.aestronglyMeasurable]
  exact ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (ENNReal.mul_lt_top ha2.eLpNorm_lt_top hb2.eLpNorm_lt_top))
    (ENNReal.mul_lt_top ha2.eLpNorm_lt_top hg2.eLpNorm_lt_top)

/-- The case `J = 0`: the integral of `chainIntegrand a b g 0` is `∫ a (x, y) * g (y, x)`. -/
private theorem integral_chainIntegrand_zero {a : X × Y → 𝕜} {b g : Y × X → 𝕜}
    (ha : StronglyMeasurable a) (hg : StronglyMeasurable g) :
    ∫ p, chainIntegrand a b g 0 p
        ∂(Measure.pi fun _ : Fin (0 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (0 + 1) ↦ ν) =
      ∫ q, a q * g q.swap ∂μ.prod ν := by
  simp only [chainIntegrand_zero]
  exact integral_comp_of_measurePreserving (measurePreserving_eval_zero_prod μ ν)
    (ha.mul (hg.comp_measurable measurable_swap)).aestronglyMeasurable

/-- Integrating out the last two variables of `chainIntegrand a b g (J + 1)` yields
`chainIntegrand a b g' J`, where `g' (y, x) = ∫ t, b (y, t) * ∫ s, a (t, s) * g (s, x) ∂ν ∂μ` is the
kernel of `B ∘ A ∘ G`. -/
private theorem integral_chainIntegrand_succ {a : X × Y → 𝕜} {b g : Y × X → 𝕜}
    (ha : StronglyMeasurable a) (hb : StronglyMeasurable b) (hg : StronglyMeasurable g)
    (ha2 : MemLp a 2 (μ.prod ν)) (hb2 : MemLp b 2 (ν.prod μ)) (hg2 : MemLp g 2 (ν.prod μ))
    (J : ℕ) :
    ∫ p, chainIntegrand a b g (J + 1) p
        ∂(Measure.pi fun _ : Fin (J + 1 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1 + 1) ↦ ν) =
      ∫ p, chainIntegrand a b (fun q ↦ ∫ t, b (q.1, t) * ∫ s, a (t, s) * g (s, q.2) ∂ν ∂μ) J p
        ∂(Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1) ↦ ν) := by
  have hΦ := measurePreserving_finSnoc_prod μ ν (J + 1)
  have hsm := stronglyMeasurable_chainIntegrand ha hb hg (J + 1)
  have hint : Integrable (fun q ↦ chainIntegrand a b g (J + 1)
      (Fin.snoc q.1.1 q.2.1, Fin.snoc q.1.2 q.2.2))
      (((Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1) ↦ ν)).prod
        (μ.prod ν)) :=
    (hΦ.integrable_comp hsm.aestronglyMeasurable).2
      (integrable_chainIntegrand ha hb hg ha2 hb2 hg2 (J + 1))
  -- Write the variables as `(Fin.snoc x t, Fin.snoc y s)` and integrate over `(t, s)` first.
  rw [← integral_comp_of_measurePreserving hΦ hsm.aestronglyMeasurable, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with p hp
  simp only [chainIntegrand_snoc] at hp ⊢
  rw [integral_const_mul]
  conv_rhs => rw [chainIntegrand_eq_mul]
  -- If the factor which does not depend on `(t, s)` vanishes, then both sides vanish. Otherwise
  -- the remaining function of `(t, s)` is integrable, and Fubini's theorem applies to it.
  by_cases hC : chainIntegrand a b 1 J p = 0
  · rw [hC, zero_mul, zero_mul]
  congr 1
  have hp' := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hC) _).1 hp
  rw [integral_prod _ hp']
  dsimp only
  exact integral_congr_ae (ae_of_all _ fun t ↦ integral_const_mul _ _)

/-- The composition of the integral operators with kernels `b`, `a` and `g` is the integral
operator with kernel `(y, x) ↦ ∫ t, b (y, t) * ∫ s, a (t, s) * g (s, x) ∂ν ∂μ`. -/
private theorem integralOperator_comp_integralOperator_comp_integralOperator_toLp
    {a : X × Y → 𝕜} {b g : Y × X → 𝕜}
    (ha2 : MemLp a 2 (μ.prod ν)) (hb2 : MemLp b 2 (ν.prod μ)) (hg2 : MemLp g 2 (ν.prod μ)) :
    integralOperator (hb2.toLp b) ∘L integralOperator (ha2.toLp a) ∘L
        integralOperator (hg2.toLp g) =
      integralOperator ((hb2.integral_prod_mul_prod (ha2.integral_prod_mul_prod hg2)).toLp
        fun q ↦ ∫ t, b (q.1, t) * ∫ s, a (t, s) * g (s, q.2) ∂ν ∂μ) := by
  rw [integralOperator_comp_integralOperator, Lp.compKernel_toLp,
    integralOperator_comp_integralOperator, Lp.compKernel_toLp]

/-- With `A`, `B`, `G` the integral operators with kernels `a`, `b`, `g`:
`tr ((A B)^J A G) = ∫ chainIntegrand a b g J`. -/
theorem trace_pow_comp_integralOperator_comp_integralOperator {a : X × Y → 𝕜} {b g : Y × X → 𝕜}
    (ha : StronglyMeasurable a) (hb : StronglyMeasurable b) (hg : StronglyMeasurable g)
    (ha2 : MemLp a 2 (μ.prod ν)) (hb2 : MemLp b 2 (ν.prod μ)) (hg2 : MemLp g 2 (ν.prod μ))
    (J : ℕ) :
    (((integralOperator (ha2.toLp a) ∘L integralOperator (hb2.toLp b)) ^ J) ∘L
        integralOperator (ha2.toLp a) ∘L integralOperator (hg2.toLp g)).trace =
      ∫ p, chainIntegrand a b g J p
        ∂(Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin (J + 1) ↦ ν) := by
  induction J generalizing g with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      trace_integralOperator_toLp_comp_integralOperator_toLp, integral_chainIntegrand_zero ha hg]
  | succ J ih =>
    -- `(A ∘ B) ^ (J + 1) ∘ A ∘ G = (A ∘ B) ^ J ∘ A ∘ (B ∘ A ∘ G)`, and `B ∘ A ∘ G` is the integral
    -- operator with kernel `g' (y, x) = ∫ t, b (y, t) * ∫ s, a (t, s) * g (s, x) ∂ν ∂μ`.
    have hg' : StronglyMeasurable fun q : Y × X ↦
        ∫ t, b (q.1, t) * ∫ s, a (t, s) * g (s, q.2) ∂ν ∂μ :=
      hb.integral_prod_mul_prod (ha.integral_prod_mul_prod hg)
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc,
      integralOperator_comp_integralOperator_comp_integralOperator_toLp ha2 hb2 hg2, ih hg',
      integral_chainIntegrand_succ ha hb hg ha2 hb2 hg2]

end MeasureTheory
