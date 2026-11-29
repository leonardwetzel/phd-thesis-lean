/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockChainIntegrand
public import EnhancedAreaLaws.FirstMainResult.BlockTraces
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorTraceCyclic

/-!
# The traces of the blocks as integrals (thesis, equations (4.52), (4.54), (4.64), (4.65))

Let `I_n = [2nβ, (2n + 1)β]` be the connected components of the set `βΓ`, let
`M_n = 1_{I_nᶜ} T_l 1_{I_n}` and `B_n = 1_{I_n} T_l 1_{I_n}`, and let
`X_l = 1_{[0,β]} S_l 1_{ℝ \ [0,β]} S_l 1_{[0,β]}`. The proof of Lemma 4.2.7 of the thesis writes the
traces of `(M_n† M_n) ^ J`, `B_n (M_n† M_n) ^ J`, `X_l ^ J` and `1_{[0,β]} S_l 1_{[0,β]} X_l ^ J` as
integrals over `ℝ ^ J × ℝ ^ J`, respectively `ℝ ^ (J + 1) × ℝ ^ J`, of a product of kernels along
a closed chain, equations (4.52), (4.64), (4.54) and (4.65). This file proves these formulas, with
all variables translated by `2nβ` so that the blocks are moved to the interval `[0, β]`.

## Main statements

* `EnhancedAreaLaws.trace_adjoint_boundaryBlock_comp_pow`: equation (4.52) for one block.
* `EnhancedAreaLaws.trace_bandBlock_comp_adjoint_boundaryBlock_comp_pow`: equation (4.64) for one
  block.
* `EnhancedAreaLaws.trace_gaussSineX_pow_eq_integral`: equation (4.54).
* `EnhancedAreaLaws.trace_gaussSineBlock_mul_gaussSineX_pow_eq_integral`: equation (4.65).

## Implementation notes

The formulas are special cases of the formulas for the traces of `(N† N) ^ J` and `G (N† N) ^ J`,
where `N` and `G` are integral operators with square integrable kernels, see
`MeasureTheory.trace_adjoint_integralOperator_comp_self_pow` and
`MeasureTheory.trace_integralOperator_comp_adjoint_comp_self_pow`. The thesis states them with the
factor `l` of (4.53) already extracted; here the sum over the blocks is treated in
`FirstMainResult/BlockChainSums.lean`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct ComplexConjugate

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

/-! ### Kernels -/

/-- The kernel of `1_S T_l 1_{S'}` is square integrable. -/
theorem memLp_indicator_momentumKernel (hl : 0 ≤ l) {S S' : Set ℝ} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    MemLp ((S ×ˢ S').indicator (momentumKernel 1 l)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (memLp_momentumKernel one_pos hl).indicator (hS.prod hS').nullMeasurableSet

theorem stronglyMeasurable_indicator_momentumKernel (l : ℝ) {S S' : Set ℝ}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    StronglyMeasurable ((S ×ˢ S').indicator (momentumKernel 1 l)) :=
  ((measurable_momentumKernel 1 l).indicator (hS.prod hS')).stronglyMeasurable

/-- The operator `1_S T_l 1_{S'}` is the integral operator with the kernel
`(x, y) ↦ 1_S (x) t_l (x, y) 1_{S'} (y)`. -/
theorem momentumCut_eq_integralOperator (hl : 0 ≤ l) {S S' : Set ℝ} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    momentumCut l hS hS' =
      integralOperator ((memLp_indicator_momentumKernel hl hS hS').toLp _) := by
  rw [momentumCut, momentumBoxOperator_eq_integralOperator one_pos hl,
    indicatorCLM_comp_integralOperator_comp_indicatorCLM, Lp.indicatorCLM_toLp]

theorem stronglyMeasurable_indicator_gaussSineKernel (l : ℝ) {S S' : Set ℝ}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    StronglyMeasurable ((S ×ˢ S').indicator
      fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ)) := by
  have h := (continuous_gaussSineKernel l).measurable
  refine (Measurable.indicator ?_ (hS.prod hS')).stronglyMeasurable
  fun_prop

/-- The kernel of `1_S S_l 1_{S'}` for an interval `S'`. -/
theorem indicatorCLM_comp_gaussSineCutoff_eq_integralOperator' (l a b : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    Lp.indicatorCLM ℂ 2 volume hS ∘L gaussSineCutoff l a b =
      integralOperator ((memLp_indicator_prod_gaussSineKernel l a b hS).toLp _) :=
  indicatorCLM_comp_gaussSineCutoff_eq_integralOperator l a b hS

/-! ### The algebra of the integrands -/

private theorem indicator_one_mul_self (S : Set ℝ) (u : ℝ) :
    S.indicator (1 : ℝ → ℝ) u * S.indicator (1 : ℝ → ℝ) u = S.indicator (1 : ℝ → ℝ) u := by
  by_cases hu : u ∈ S <;> simp [hu]

private theorem prod_indicator_one_mul_self {ι : Type*} [Fintype ι] (S : Set ℝ) (x : ι → ℝ) :
    (∏ i, S.indicator (1 : ℝ → ℝ) (x i)) * ∏ i, S.indicator (1 : ℝ → ℝ) (x i) =
      ∏ i, S.indicator (1 : ℝ → ℝ) (x i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ indicator_one_mul_self S (x i)

/-- The cyclic product of the kernel `(z, x) ↦ 1_{[0,β]ᶜ} (z) 1_{[0,β]} (x) s_l (z - x) w (…)` is
the integrand of equation (4.52). -/
theorem prod_indicator_mul_weightedGaussSineKernel (β l : ℝ) (w : ℝ → ℝ) (J : ℕ)
    (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    ∏ j, ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 j) *
        weightedGaussSineKernel l w (p.2 j) (p.1 j)) *
      ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 (finRotate J j)) *
        weightedGaussSineKernel l w (p.2 j) (p.1 (finRotate J j))) =
      blockChainIntegrand β l w J p := by
  have h1 : ∀ j : Fin J, ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 j) *
        weightedGaussSineKernel l w (p.2 j) (p.1 j)) *
      ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 (finRotate J j)) *
        weightedGaussSineKernel l w (p.2 j) (p.1 (finRotate J j))) =
      (Icc 0 β).indicator 1 (p.1 j) * (Icc 0 β).indicator 1 (p.1 (finRotate J j)) *
        (Icc 0 β)ᶜ.indicator 1 (p.2 j) *
        (weightedGaussSineKernel l w (p.1 j) (p.2 j) *
          weightedGaussSineKernel l w (p.2 j) (p.1 (finRotate J j))) := fun j ↦ by
    rw [weightedGaussSineKernel_comm l w (p.1 j) (p.2 j)]
    have h := indicator_one_mul_self (Icc 0 β)ᶜ (p.2 j)
    linear_combination (Icc 0 β).indicator 1 (p.1 j) *
      (Icc 0 β).indicator 1 (p.1 (finRotate J j)) *
      weightedGaussSineKernel l w (p.1 j) (p.2 j) *
      weightedGaussSineKernel l w (p.2 j) (p.1 (finRotate J j)) * h
  rw [Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib,
    Equiv.prod_comp (finRotate J) fun j ↦ (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j),
    prod_indicator_one_mul_self, blockChainIntegrand]

/-- The closed chain product of the kernels `(x, y) ↦ 1_{[0,β]} (x) 1_{[0,β]} (y) s_l (x - y) w (…)`
and `(z, x) ↦ 1_{[0,β]ᶜ} (z) 1_{[0,β]} (x) s_l (z - x) w (…)` is the integrand of equation
(4.64). -/
theorem mul_prod_indicator_mul_weightedGaussSineKernel (β l : ℝ) (w : ℝ → ℝ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    (Icc 0 β).indicator 1 (p.1 (Fin.last J)) * (Icc 0 β).indicator 1 (p.1 0) *
        weightedGaussSineKernel l w (p.1 (Fin.last J)) (p.1 0) *
      ∏ j : Fin J, ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 j.castSucc) *
          weightedGaussSineKernel l w (p.2 j) (p.1 j.castSucc)) *
        ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 j.succ) *
          weightedGaussSineKernel l w (p.2 j) (p.1 j.succ)) =
      blockChainIntegrandSucc β l w J p := by
  have h1 : ∀ j : Fin J, ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 j.castSucc) *
          weightedGaussSineKernel l w (p.2 j) (p.1 j.castSucc)) *
        ((Icc 0 β)ᶜ.indicator 1 (p.2 j) * (Icc 0 β).indicator 1 (p.1 j.succ) *
          weightedGaussSineKernel l w (p.2 j) (p.1 j.succ)) =
      (Icc 0 β).indicator 1 (p.1 j.castSucc) * (Icc 0 β).indicator 1 (p.1 j.succ) *
        (Icc 0 β)ᶜ.indicator 1 (p.2 j) *
        (weightedGaussSineKernel l w (p.1 j.castSucc) (p.2 j) *
          weightedGaussSineKernel l w (p.2 j) (p.1 j.succ)) := fun j ↦ by
    rw [weightedGaussSineKernel_comm l w (p.1 j.castSucc) (p.2 j)]
    have h := indicator_one_mul_self (Icc 0 β)ᶜ (p.2 j)
    linear_combination (Icc 0 β).indicator 1 (p.1 j.castSucc) *
      (Icc 0 β).indicator 1 (p.1 j.succ) *
      weightedGaussSineKernel l w (p.1 j.castSucc) (p.2 j) *
      weightedGaussSineKernel l w (p.2 j) (p.1 j.succ) * h
  have h2 : (Icc 0 β).indicator 1 (p.1 (Fin.last J)) *
      ∏ j : Fin J, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j.castSucc) =
        ∏ i, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 i) := by
    rw [Fin.prod_univ_castSucc, mul_comm]
  have h3 : (Icc 0 β).indicator 1 (p.1 0) *
      ∏ j : Fin J, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j.succ) =
        ∏ i, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 i) := by
    rw [Fin.prod_univ_succ]
  have h4 := prod_indicator_one_mul_self (Icc 0 β) p.1
  have h5 : (Icc 0 β).indicator 1 (p.1 (Fin.last J)) * (Icc 0 β).indicator 1 (p.1 0) *
      (∏ j : Fin J, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j.castSucc)) *
      (∏ j : Fin J, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j.succ)) =
        ∏ i, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 i) := by
    calc _ = ((Icc 0 β).indicator 1 (p.1 (Fin.last J)) *
          ∏ j : Fin J, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j.castSucc)) *
        ((Icc 0 β).indicator 1 (p.1 0) *
          ∏ j : Fin J, (Icc 0 β).indicator (1 : ℝ → ℝ) (p.1 j.succ)) := by ring
      _ = _ := by rw [h2, h3, h4]
  rw [Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, blockChainIntegrandSucc]
  linear_combination (∏ j : Fin J, (Icc 0 β)ᶜ.indicator (1 : ℝ → ℝ) (p.2 j)) *
    weightedGaussSineKernel l w (p.1 (Fin.last J)) (p.1 0) *
    (∏ j : Fin J, weightedGaussSineKernel l w (p.1 j.castSucc) (p.2 j) *
      weightedGaussSineKernel l w (p.2 j) (p.1 j.succ)) * h5


/-! ### Pointwise identities -/

private theorem indicator_prod_apply {S S' : Set ℝ} (f : ℝ × ℝ → ℂ) (a b : ℝ) :
    (S ×ˢ S').indicator f (a, b) =
      ((S.indicator (1 : ℝ → ℝ) a * S'.indicator (1 : ℝ → ℝ) b : ℝ) : ℂ) * f (a, b) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S' <;> simp [ha, hb]

theorem add_mem_bandInterval_iff (β : ℝ) (n : ℤ) (x : ℝ) :
    x + 2 * n * β ∈ bandInterval β n ↔ x ∈ Icc 0 β := by
  simp only [mem_bandInterval, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem indicator_bandInterval_add (β : ℝ) (n : ℤ) (x : ℝ) :
    (bandInterval β n).indicator (1 : ℝ → ℝ) (x + 2 * n * β) =
      (Icc 0 β).indicator (1 : ℝ → ℝ) x := by
  simp only [indicator, add_mem_bandInterval_iff, Pi.one_apply]

theorem indicator_compl_bandInterval_add (β : ℝ) (n : ℤ) (x : ℝ) :
    (bandInterval β n)ᶜ.indicator (1 : ℝ → ℝ) (x + 2 * n * β) =
      (Icc 0 β)ᶜ.indicator (1 : ℝ → ℝ) x := by
  simp only [indicator, mem_compl_iff, add_mem_bandInterval_iff, Pi.one_apply]

/-- The function `f_l` shifted to the `n`-th block. -/
noncomputable def blockWeight (β l : ℝ) (n : ℤ) (Q : ℝ) : ℝ :=
  smoothedIndicator l (Q + 2 * n * β)

theorem measurable_blockWeight (β l : ℝ) (n : ℤ) : Measurable (blockWeight β l n) :=
  ((continuous_smoothedIndicator l).comp (continuous_id.add continuous_const)).measurable

private theorem momentumKernel_one_add_two_mul (l β : ℝ) (n : ℤ) (z x : ℝ) :
    momentumKernel 1 l (z + 2 * n * β, x + 2 * n * β) =
      ((weightedGaussSineKernel l (blockWeight β l n) z x : ℝ) : ℂ) := by
  rw [momentumKernel_one_add_add]
  rfl

theorem boundaryKernel_add (β l : ℝ) (n : ℤ) (z x : ℝ) :
    ((bandInterval β n)ᶜ ×ˢ bandInterval β n).indicator (momentumKernel 1 l)
        (z + 2 * n * β, x + 2 * n * β) =
      (((Icc 0 β)ᶜ.indicator 1 z * (Icc 0 β).indicator 1 x *
        weightedGaussSineKernel l (blockWeight β l n) z x : ℝ) : ℂ) := by
  rw [indicator_prod_apply, indicator_compl_bandInterval_add, indicator_bandInterval_add,
    momentumKernel_one_add_two_mul]
  push_cast
  ring

theorem bandKernel_add (β l : ℝ) (n : ℤ) (x y : ℝ) :
    (bandInterval β n ×ˢ bandInterval β n).indicator (momentumKernel 1 l)
        (x + 2 * n * β, y + 2 * n * β) =
      (((Icc 0 β).indicator 1 x * (Icc 0 β).indicator 1 y *
        weightedGaussSineKernel l (blockWeight β l n) x y : ℝ) : ℂ) := by
  rw [indicator_prod_apply, indicator_bandInterval_add, indicator_bandInterval_add,
    momentumKernel_one_add_two_mul]
  push_cast
  ring

theorem gaussSineBoundaryKernel_apply (β l z x : ℝ) :
    ((Icc 0 β)ᶜ ×ˢ Icc 0 β).indicator
        (fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ)) (z, x) =
      (((Icc 0 β)ᶜ.indicator 1 z * (Icc 0 β).indicator 1 x *
        weightedGaussSineKernel l 1 z x : ℝ) : ℂ) := by
  rw [indicator_prod_apply, weightedGaussSineKernel_one]
  push_cast
  ring

theorem gaussSineBlockKernel_apply (β l x y : ℝ) :
    (Icc 0 β ×ˢ Icc 0 β).indicator
        (fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ)) (x, y) =
      (((Icc 0 β).indicator 1 x * (Icc 0 β).indicator 1 y *
        weightedGaussSineKernel l 1 x y : ℝ) : ℂ) := by
  rw [indicator_prod_apply, weightedGaussSineKernel_one]
  push_cast
  ring

/-- The translation of both variables by the same vector preserves the product measure. -/
theorem measurePreserving_add_const_prod (J K : ℕ) (c : ℝ) :
    MeasurePreserving
      (fun p : (Fin J → ℝ) × (Fin K → ℝ) ↦ (p.1 + fun _ ↦ c, p.2 + fun _ ↦ c))
      ((Measure.pi fun _ : Fin J ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)))
      ((Measure.pi fun _ : Fin J ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ))) := by
  rw [← volume_pi, ← volume_pi]
  exact (measurePreserving_add_right volume _).prod (measurePreserving_add_right volume _)

theorem integral_comp_add_const_prod (J K : ℕ) (c : ℝ)
    (F : (Fin J → ℝ) × (Fin K → ℝ) → ℂ) :
    ∫ p, F (p.1 + (fun _ ↦ c), p.2 + fun _ ↦ c)
        ∂(Measure.pi fun _ : Fin J ↦ (volume : Measure ℝ)).prod
          (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)) =
      ∫ p, F p ∂(Measure.pi fun _ : Fin J ↦ (volume : Measure ℝ)).prod
          (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)) :=
  (measurePreserving_add_const_prod J K c).integral_comp'
    (f := (MeasurableEquiv.addRight _).prodCongr (MeasurableEquiv.addRight _)) F

theorem volume_eq_pi_prod_pi (J K : ℕ) :
    (volume : Measure ((Fin J → ℝ) × (Fin K → ℝ))) =
      (Measure.pi fun _ : Fin J ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)) := by
  rw [Measure.volume_eq_prod, volume_pi, volume_pi]

/-! ### The traces of the powers of the blocks as integrals -/

theorem cyclicIntegrand_boundaryKernel_add (β l : ℝ) (n : ℤ) (J : ℕ)
    (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    cyclicIntegrand (((bandInterval β n)ᶜ ×ˢ bandInterval β n).indicator (momentumKernel 1 l)) J
        (p.1 + (fun _ ↦ 2 * n * β), p.2 + fun _ ↦ 2 * n * β) =
      ((blockChainIntegrand β l (blockWeight β l n) J p : ℝ) : ℂ) := by
  simp only [cyclicIntegrand, Pi.add_apply, boundaryKernel_add, Complex.conj_ofReal]
  rw [← prod_indicator_mul_weightedGaussSineKernel]
  push_cast
  rfl

/-- **Equation (4.52)** for one block: the trace of `(M_n† M_n) ^ J` with
`M_n = 1_{I_nᶜ} T_l 1_{I_n}` is the integral of the integrand of (4.52) with the weight
`f_l (· + 2nβ)`. -/
theorem trace_adjoint_boundaryBlock_comp_pow (hl : 0 ≤ l) (n : ℤ) (hJ : J ≠ 0) :
    (((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J).trace =
      ∫ p : (Fin J → ℝ) × (Fin J → ℝ),
        ((blockChainIntegrand β l (blockWeight β l n) J p : ℝ) : ℂ) := by
  rw [boundaryBlock, momentumCut_eq_integralOperator hl,
    trace_adjoint_integralOperator_comp_self_pow (stronglyMeasurable_indicator_momentumKernel l
      (measurableSet_bandInterval β n).compl (measurableSet_bandInterval β n)) _ hJ,
    ← integral_comp_add_const_prod J J (2 * n * β), volume_eq_pi_prod_pi]
  simp_rw [cyclicIntegrand_boundaryKernel_add]

theorem closedChainIntegrand_bandKernel_add (β l : ℝ) (n : ℤ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    closedChainIntegrand ((bandInterval β n ×ˢ bandInterval β n).indicator (momentumKernel 1 l))
        (((bandInterval β n)ᶜ ×ˢ bandInterval β n).indicator (momentumKernel 1 l)) J
        (p.1 + (fun _ ↦ 2 * n * β), p.2 + fun _ ↦ 2 * n * β) =
      ((blockChainIntegrandSucc β l (blockWeight β l n) J p : ℝ) : ℂ) := by
  simp only [closedChainIntegrand, Pi.add_apply, boundaryKernel_add, bandKernel_add,
    Complex.conj_ofReal]
  rw [← mul_prod_indicator_mul_weightedGaussSineKernel]
  push_cast
  rfl

/-- **Equation (4.64)** for one block: the trace of `B_n (M_n† M_n) ^ J` with
`B_n = 1_{I_n} T_l 1_{I_n}` is the integral of the integrand of (4.64) with the weight
`f_l (· + 2nβ)`. -/
theorem trace_bandBlock_comp_adjoint_boundaryBlock_comp_pow (hl : 0 ≤ l) (n : ℤ) (hJ : J ≠ 0) :
    (bandBlock β l n ∘L ((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J).trace =
      ∫ p : (Fin (J + 1) → ℝ) × (Fin J → ℝ),
        ((blockChainIntegrandSucc β l (blockWeight β l n) J p : ℝ) : ℂ) := by
  rw [boundaryBlock, bandBlock, momentumCut_eq_integralOperator hl,
    momentumCut_eq_integralOperator hl,
    trace_integralOperator_comp_adjoint_comp_self_pow
      (stronglyMeasurable_indicator_momentumKernel l (measurableSet_bandInterval β n)
        (measurableSet_bandInterval β n)) _
      (stronglyMeasurable_indicator_momentumKernel l (measurableSet_bandInterval β n).compl
        (measurableSet_bandInterval β n)) _ hJ,
    ← integral_comp_add_const_prod (J + 1) J (2 * n * β), volume_eq_pi_prod_pi]
  simp_rw [closedChainIntegrand_bandKernel_add]

theorem gaussSineBoundary_eq_integralOperator (l β : ℝ) :
    gaussSineBoundary l 0 β = integralOperator
      ((memLp_indicator_prod_gaussSineKernel l 0 β (S := (Icc 0 β)ᶜ)
        measurableSet_Icc.compl).toLp (((Icc 0 β)ᶜ ×ˢ Icc 0 β).indicator
          fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ))) :=
  indicatorCLM_comp_gaussSineCutoff_eq_integralOperator l 0 β _

theorem gaussSineBlock_eq_integralOperator (l β : ℝ) :
    gaussSineBlock l 0 β = integralOperator
      ((memLp_indicator_prod_gaussSineKernel l 0 β (S := Icc 0 β)
        measurableSet_Icc).toLp ((Icc 0 β ×ˢ Icc 0 β).indicator
          fun p : ℝ × ℝ ↦ ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ))) :=
  indicatorCLM_comp_gaussSineCutoff_eq_integralOperator l 0 β _

/-- **Equation (4.54)**: the trace of `X_l ^ J` is the integral of the integrand of (4.52) with
the weight `1`. -/
theorem trace_gaussSineX_pow_eq_integral (β l : ℝ) (hJ : J ≠ 0) :
    ((gaussSineX l 0 β) ^ J).trace =
      ∫ p : (Fin J → ℝ) × (Fin J → ℝ), ((blockChainIntegrand β l 1 J p : ℝ) : ℂ) := by
  rw [gaussSineX, gaussSineBoundary_eq_integralOperator,
    trace_adjoint_integralOperator_comp_self_pow
      (stronglyMeasurable_indicator_gaussSineKernel l measurableSet_Icc.compl measurableSet_Icc)
      _ hJ, volume_eq_pi_prod_pi]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [cyclicIntegrand, gaussSineBoundaryKernel_apply, Complex.conj_ofReal]
  rw [← prod_indicator_mul_weightedGaussSineKernel]
  push_cast
  rfl

/-- **Equation (4.65)**: the trace of `1_{[0,β]} S_l 1_{[0,β]} X_l ^ J` is the integral of the
integrand of (4.64) with the weight `1`. -/
theorem trace_gaussSineBlock_mul_gaussSineX_pow_eq_integral (β l : ℝ) (hJ : J ≠ 0) :
    (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace =
      ∫ p : (Fin (J + 1) → ℝ) × (Fin J → ℝ), ((blockChainIntegrandSucc β l 1 J p : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.mul_def, gaussSineX, gaussSineBoundary_eq_integralOperator,
    gaussSineBlock_eq_integralOperator,
    trace_integralOperator_comp_adjoint_comp_self_pow
      (stronglyMeasurable_indicator_gaussSineKernel l measurableSet_Icc measurableSet_Icc) _
      (stronglyMeasurable_indicator_gaussSineKernel l measurableSet_Icc.compl measurableSet_Icc)
      _ hJ, volume_eq_pi_prod_pi]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [closedChainIntegrand, gaussSineBoundaryKernel_apply, gaussSineBlockKernel_apply,
    Complex.conj_ofReal]
  rw [← mul_prod_indicator_mul_weightedGaussSineKernel]
  push_cast
  rfl

end EnhancedAreaLaws
