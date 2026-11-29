/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorTracePower
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.TraceSum
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Constructions.PiFin

/-!
# Traces of powers of `N† N` for an integral operator `N`

Let `N : L²(μ) → L²(ρ)` be the integral operator with a square-integrable kernel `K` on `Z × X`,
and let `G` be the integral operator on `L²(μ)` with a square-integrable kernel `g` on `X × X`.
For `J ≥ 1`, the traces of `(N† N) ^ J` and of `G (N† N) ^ J` are integrals of products of
kernels over finite product spaces:

* `tr (N† N) ^ J` is the integral of the cyclic product
  `∏ j, conj (K (z j, x j)) * K (z j, x (j + 1))` over `x : Fin J → X` and `z : Fin J → Z`, where
  the index `j + 1` is taken modulo `J`;
* `tr (G (N† N) ^ J)` is the integral of
  `g (x J, x 0) * ∏ j, conj (K (z j, x j)) * K (z j, x (j + 1))` over `x : Fin (J + 1) → X` and
  `z : Fin J → Z`.

These formulas are used for the computations (4.52)-(4.70) in the proof of Lemma 4.2.7 of the
thesis.

## Main definitions

* `MeasureTheory.cyclicIntegrand K J`: the cyclic product of the kernel `K`.
* `MeasureTheory.closedChainIntegrand g K J`: the product of the kernel `K` along a chain, closed
  by the kernel `g`.

## Main statements

* `MeasureTheory.trace_adjoint_integralOperator_comp_self_pow`: the formula for `tr (N† N) ^ J`.
* `MeasureTheory.trace_integralOperator_comp_adjoint_comp_self_pow`: the formula for
  `tr (G (N† N) ^ J)`.
* `MeasureTheory.integrable_cyclicIntegrand`, `MeasureTheory.integrable_closedChainIntegrand`: the
  two integrands are integrable.

## Implementation notes

Both formulas are deduced from the formula `tr ((A B) ^ J A G') = ∫ chainIntegrand a b g' J` for
integral operators `A`, `B` and `G'` with kernels `a`, `b` and `g'`, see
`MeasureTheory.trace_pow_comp_integralOperator_comp_integralOperator`. It is applied to `A = N†`,
whose kernel is `(x, z) ↦ conj (K (z, x))`, and `B = N`. For `tr (N† N) ^ J`, the closing kernel
is `g' = K`. For `tr (G (N† N) ^ J)`, the trace is cyclic, `tr (G (N† N) ^ J) = tr ((N† N) ^ J G)`,
and `N G` is the integral operator with kernel `g' (z, x) = ∫ t, K (z, t) * g (t, x) ∂μ`.
Integrating `closedChainIntegrand g K J` over the last coordinate `t = x J` gives the chain
integrand with this closing kernel.
-/

@[expose] public section

open scoped InnerProduct ComplexConjugate

namespace MeasureTheory

variable {X Z 𝕜 : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {mZ : MeasurableSpace Z}
  {μ : Measure X} {ρ : Measure Z} [SigmaFinite μ] [SigmaFinite ρ]

/-! ### The kernel of the adjoint operator -/

section Adjoint

variable {K : Z × X → 𝕜}

/-- The kernel `(x, z) ↦ conj (K (z, x))` of `N†` is strongly measurable. -/
private theorem stronglyMeasurable_conj_swap (hK : StronglyMeasurable K) :
    StronglyMeasurable fun q : X × Z ↦ conj (K q.swap) :=
  RCLike.continuous_conj.comp_stronglyMeasurable (hK.comp_measurable measurable_swap)

/-- The kernel `(x, z) ↦ conj (K (z, x))` of `N†` is square-integrable. -/
private theorem memLp_conj_swap (hK2 : MemLp K 2 (ρ.prod μ)) :
    MemLp (fun q : X × Z ↦ conj (K q.swap)) 2 (μ.prod ρ) :=
  hK2.star.swap

/-- The adjoint of the integral operator with kernel `K` is the integral operator with kernel
`(x, z) ↦ conj (K (z, x))`. -/
private theorem adjoint_integralOperator_toLp_eq (hK2 : MemLp K 2 (ρ.prod μ)) :
    (integralOperator (hK2.toLp K))† =
      integralOperator ((memLp_conj_swap hK2).toLp fun q ↦ conj (K q.swap)) := by
  rw [adjoint_integralOperator, Lp.adjointKernel_toLp]

end Adjoint

/-! ### The trace of `(N† N) ^ J` -/

section Cyclic

/-- The cyclic product of the kernel `K` of `N` along `x₀, z₀, x₁, z₁, …, z_{J-1}, x₀`. -/
def cyclicIntegrand (K : Z × X → 𝕜) (J : ℕ) (p : (Fin J → X) × (Fin J → Z)) : 𝕜 :=
  ∏ j : Fin J, conj (K (p.2 j, p.1 j)) * K (p.2 j, p.1 (finRotate J j))

/-- The chain of `N† N` with `m + 1` links, closed by the kernel `K` of `N`, is the cyclic
product of `K`. -/
private theorem chainIntegrand_conj_swap_self (K : Z × X → 𝕜) (m : ℕ)
    (p : (Fin (m + 1) → X) × (Fin (m + 1) → Z)) :
    chainIntegrand (fun q ↦ conj (K q.swap)) K K m p = cyclicIntegrand K (m + 1) p := by
  simp [chainIntegrand, cyclicIntegrand, Fin.prod_univ_castSucc]

/-- The cyclic product of a square-integrable kernel is integrable. -/
theorem integrable_cyclicIntegrand {K : Z × X → 𝕜} (hK : StronglyMeasurable K)
    (hK2 : MemLp K 2 (ρ.prod μ)) {J : ℕ} (hJ : J ≠ 0) :
    Integrable (cyclicIntegrand K J)
      ((Measure.pi fun _ : Fin J ↦ μ).prod (Measure.pi fun _ : Fin J ↦ ρ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  have h : chainIntegrand (fun q ↦ conj (K q.swap)) K K m = cyclicIntegrand K (m + 1) :=
    funext (chainIntegrand_conj_swap_self K m)
  rw [← h]
  exact integrable_chainIntegrand (stronglyMeasurable_conj_swap hK) hK hK (memLp_conj_swap hK2)
    hK2 hK2 m

/-- `tr (N† N)^J` for the integral operator `N : L²(μ) → L²(ρ)` with kernel `K`. -/
theorem trace_adjoint_integralOperator_comp_self_pow {K : Z × X → 𝕜} (hK : StronglyMeasurable K)
    (hK2 : MemLp K 2 (ρ.prod μ)) {J : ℕ} (hJ : J ≠ 0) :
    (((integralOperator (hK2.toLp K))† ∘L integralOperator (hK2.toLp K)) ^ J).trace =
      ∫ p, cyclicIntegrand K J p
        ∂(Measure.pi fun _ : Fin J ↦ μ).prod (Measure.pi fun _ : Fin J ↦ ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  have h : chainIntegrand (fun q ↦ conj (K q.swap)) K K m = cyclicIntegrand K (m + 1) :=
    funext (chainIntegrand_conj_swap_self K m)
  -- `(N† N) ^ (m + 1) = (N† N) ^ m ∘ N† ∘ N` is the chain of `m + 1` links closed by `N`.
  rw [adjoint_integralOperator_toLp_eq hK2, pow_succ, ContinuousLinearMap.mul_def,
    trace_pow_comp_integralOperator_comp_integralOperator (stronglyMeasurable_conj_swap hK) hK hK
      (memLp_conj_swap hK2) hK2 hK2 m, h]

end Cyclic

/-! ### The trace of `G (N† N) ^ J` -/

section ClosedChain

/-- The product of the kernel `K` of `N` along the chain `x₀, z₀, x₁, …, z_{J-1}, x_J`, closed by
the kernel `g` from `x_J` back to `x₀`. -/
def closedChainIntegrand (g : X × X → 𝕜) (K : Z × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin J → Z)) : 𝕜 :=
  g (p.1 (Fin.last J), p.1 0) *
    ∏ j : Fin J, conj (K (p.2 j, p.1 j.castSucc)) * K (p.2 j, p.1 j.succ)

/-- The closed chain of strongly measurable kernels is strongly measurable. -/
private theorem stronglyMeasurable_closedChainIntegrand {g : X × X → 𝕜} {K : Z × X → 𝕜}
    (hg : StronglyMeasurable g) (hK : StronglyMeasurable K) (J : ℕ) :
    StronglyMeasurable (closedChainIntegrand g K J) := by
  unfold closedChainIntegrand
  refine (hg.comp_measurable (by fun_prop)).mul (Finset.stronglyMeasurable_fun_prod _ fun j _ ↦ ?_)
  exact (RCLike.continuous_conj.comp_stronglyMeasurable (hK.comp_measurable (by fun_prop))).mul
    (hK.comp_measurable (by fun_prop))

/-- A chain integrand is the chain integrand with the closing kernel `1`, times the closing
kernel. -/
private theorem chainIntegrand_eq_one_mul (a : X × Z → 𝕜) (b g : Z × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Z)) :
    chainIntegrand a b g J p = chainIntegrand a b 1 J p * g (p.2 (Fin.last J), p.1 0) := by
  simp only [chainIntegrand, Pi.one_apply, mul_one, mul_assoc]

/-- The norm of a chain integrand with the closing kernel `1`. -/
private theorem norm_chainIntegrand_one (a : X × Z → 𝕜) (b : Z × X → 𝕜) (J : ℕ)
    (p : (Fin (J + 1) → X) × (Fin (J + 1) → Z)) :
    ‖chainIntegrand a b 1 J p‖ = chainIntegrand (fun q ↦ ‖a q‖) (fun q ↦ ‖b q‖) 1 J p := by
  simp only [chainIntegrand, norm_mul, norm_prod, Pi.one_apply, norm_one]

/-- The closed chain with the last point `t`: the chain of `N† N` with `m + 1` links, followed by
the kernel `K` from `z_m` to `t` and by the kernel `g` from `t` back to `x₀`. -/
private theorem closedChainIntegrand_snoc (g : X × X → 𝕜) (K : Z × X → 𝕜) (m : ℕ)
    (x : Fin (m + 1) → X) (t : X) (z : Fin (m + 1) → Z) :
    closedChainIntegrand g K (m + 1) (Fin.snoc x t, z) =
      chainIntegrand (fun q ↦ conj (K q.swap)) K 1 m (x, z) *
        (K (z (Fin.last m), t) * g (t, x 0)) := by
  simp only [closedChainIntegrand, chainIntegrand, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.succ_last, Fin.succ_castSucc, Fin.snoc_apply_zero, Prod.swap_prod_mk,
    Pi.one_apply, mul_one]
  ring

variable (μ ρ) in
/-- The map `((x, z), t) ↦ (Fin.snoc x t, z)` is measure preserving. -/
private theorem measurePreserving_snoc_fst (n : ℕ) :
    MeasurePreserving (fun q : ((Fin n → X) × (Fin n → Z)) × X ↦
        ((Fin.snoc q.1.1 q.2 : Fin (n + 1) → X), q.1.2))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ρ)).prod μ)
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ρ)) := by
  have h₁ := measurePreserving_prodAssoc (Measure.pi fun _ : Fin n ↦ μ)
    (Measure.pi fun _ : Fin n ↦ ρ) μ
  have h₂ := (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ μ)).prod
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n ↦ ρ) (ν := μ))
  have h₃ := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin n ↦ μ) μ
    (Measure.pi fun _ : Fin n ↦ ρ)).symm
  have h₄ := (measurePreserving_finSnoc μ n).prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ ρ))
  exact h₄.comp (h₃.comp (h₂.comp h₁))

/-- For almost every `(x, z)`, the function `t ↦ K (z_m, t) * g (t, x₀)` is integrable. -/
private theorem ae_integrable_mul_eval {g : X × X → 𝕜} {K : Z × X → 𝕜}
    (hg2 : MemLp g 2 (μ.prod μ)) (hK2 : MemLp K 2 (ρ.prod μ)) (m : ℕ) :
    ∀ᵐ q ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ ρ),
      Integrable (fun t ↦ K (q.2 (Fin.last m), t) * g (t, q.1 0)) μ := by
  have hφ : QuasiMeasurePreserving
      (fun q : (Fin (m + 1) → X) × (Fin (m + 1) → Z) ↦ (q.2 (Fin.last m), q.1 0))
      ((Measure.pi fun _ : Fin (m + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ ρ))
      (ρ.prod μ) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.comp
      ((Measure.quasiMeasurePreserving_eval _ 0).prodMap
        (Measure.quasiMeasurePreserving_eval _ (Fin.last m)))
  exact hφ.ae (hK2.ae_integrable_prod_mul_prod hg2)

/-- The product of a square-integrable kernel along a chain, closed by a square-integrable
kernel, is integrable. -/
theorem integrable_closedChainIntegrand {g : X × X → 𝕜} {K : Z × X → 𝕜}
    (hg : StronglyMeasurable g) (hg2 : MemLp g 2 (μ.prod μ)) (hK : StronglyMeasurable K)
    (hK2 : MemLp K 2 (ρ.prod μ)) {J : ℕ} (hJ : J ≠ 0) :
    Integrable (closedChainIntegrand g K J)
      ((Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin J ↦ ρ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  have hΦ := measurePreserving_snoc_fst μ ρ (m + 1)
  have hF := stronglyMeasurable_closedChainIntegrand hg hK (m + 1)
  rw [← hΦ.integrable_comp hF.aestronglyMeasurable,
    integrable_prod_iff (hF.comp_measurable hΦ.measurable).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_integrable_mul_eval hg2 hK2 m] with q hq
    simp only [Function.comp_apply, closedChainIntegrand_snoc, Prod.mk.eta]
    exact hq.const_mul _
  · -- The integral of the norm over the last point `t` is the chain integrand of the norms of
    -- the kernels, closed by the kernel `(z, x) ↦ ∫ t, ‖K (z, t)‖ * ‖g (t, x)‖ ∂μ`.
    have h := integrable_chainIntegrand (stronglyMeasurable_conj_swap hK).norm hK.norm
      (hK.norm.integral_prod_mul_prod (ν := μ) hg.norm) (memLp_conj_swap hK2).norm hK2.norm
      (hK2.norm.integral_prod_mul_prod hg2.norm) m
    refine h.congr (.of_forall fun q ↦ ?_)
    simp only [Function.comp_apply, closedChainIntegrand_snoc, Prod.mk.eta, norm_mul,
      integral_const_mul]
    rw [chainIntegrand_eq_one_mul, norm_chainIntegrand_one]

/-- Integrating the closed chain over its last point `t` gives the chain of `N† N` closed by the
kernel `(z, x) ↦ ∫ t, K (z, t) * g (t, x) ∂μ` of `N G`. -/
private theorem integral_closedChainIntegrand_succ {g : X × X → 𝕜} {K : Z × X → 𝕜}
    (hg : StronglyMeasurable g) (hg2 : MemLp g 2 (μ.prod μ)) (hK : StronglyMeasurable K)
    (hK2 : MemLp K 2 (ρ.prod μ)) (m : ℕ) :
    ∫ p, closedChainIntegrand g K (m + 1) p
        ∂(Measure.pi fun _ : Fin (m + 1 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ ρ) =
      ∫ q, chainIntegrand (fun q ↦ conj (K q.swap)) K
          (fun p ↦ ∫ t, K (p.1, t) * g (t, p.2) ∂μ) m q
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ ρ) := by
  have hΦ := measurePreserving_snoc_fst μ ρ (m + 1)
  have hF := stronglyMeasurable_closedChainIntegrand hg hK (m + 1)
  have hint := (hΦ.integrable_comp hF.aestronglyMeasurable).2
    (integrable_closedChainIntegrand hg hg2 hK hK2 m.succ_ne_zero)
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable hF.aestronglyMeasurable]
  refine (integral_prod _ hint).trans (integral_congr_ae (.of_forall fun q ↦ ?_))
  simp only [Function.comp_apply, closedChainIntegrand_snoc, Prod.mk.eta, integral_const_mul]
  rw [chainIntegrand_eq_one_mul _ _ (fun p ↦ ∫ t, K (p.1, t) * g (t, p.2) ∂μ)]

/-- The positive powers of an integral operator on `L²(μ)` are integral operators. -/
private theorem exists_integralOperator_pow_succ_eq (k : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    ∃ c : Lp 𝕜 2 (μ.prod μ), integralOperator k ^ (n + 1) = integralOperator c := by
  induction n with
  | zero => exact ⟨k, pow_one _⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨Lp.compKernel c k, by
      rw [pow_succ, hc, ContinuousLinearMap.mul_def, integralOperator_comp_integralOperator]⟩

/-- `tr (G (N† N)^J)` for the integral operators `G` on `L²(μ)` with kernel `g` and
`N : L²(μ) → L²(ρ)` with kernel `K`. -/
theorem trace_integralOperator_comp_adjoint_comp_self_pow {g : X × X → 𝕜} {K : Z × X → 𝕜}
    (hg : StronglyMeasurable g) (hg2 : MemLp g 2 (μ.prod μ)) (hK : StronglyMeasurable K)
    (hK2 : MemLp K 2 (ρ.prod μ)) {J : ℕ} (hJ : J ≠ 0) :
    (integralOperator (hg2.toLp g) ∘L
        ((integralOperator (hK2.toLp K))† ∘L integralOperator (hK2.toLp K)) ^ J).trace =
      ∫ p, closedChainIntegrand g K J p
        ∂(Measure.pi fun _ : Fin (J + 1) ↦ μ).prod (Measure.pi fun _ : Fin J ↦ ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  -- `(N† N) ^ (m + 1)` is an integral operator, so the trace is cyclic.
  obtain ⟨c, hc⟩ := exists_integralOperator_pow_succ_eq
    (Lp.compKernel ((memLp_conj_swap hK2).toLp fun q ↦ conj (K q.swap)) (hK2.toLp K)) m
  rw [← integralOperator_comp_integralOperator] at hc
  have hg' : StronglyMeasurable fun p : Z × X ↦ ∫ t, K (p.1, t) * g (t, p.2) ∂μ :=
    hK.integral_prod_mul_prod hg
  -- `(N† N) ^ (m + 1) ∘ G = (N† N) ^ m ∘ N† ∘ (N ∘ G)`, where `N ∘ G` is an integral operator.
  rw [adjoint_integralOperator_toLp_eq hK2, hc, trace_integralOperator_comp_integralOperator_comm,
    ← hc, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc,
    integralOperator_comp_integralOperator (hK2.toLp K) (hg2.toLp g), Lp.compKernel_toLp hK2 hg2,
    trace_pow_comp_integralOperator_comp_integralOperator (stronglyMeasurable_conj_swap hK) hK hg'
      (memLp_conj_swap hK2) hK2 (hK2.integral_prod_mul_prod hg2) m]
  exact (integral_closedChainIntegrand_succ hg hg2 hK hK2 m).symm

end ClosedChain

end MeasureTheory
