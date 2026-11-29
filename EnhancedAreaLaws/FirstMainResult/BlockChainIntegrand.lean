/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.GaussSineKernel

/-!
# The integrands of equations (4.52) and (4.64) (thesis, proof of Lemma 4.2.7)

The proof of Lemma 4.2.7 of the thesis writes the traces of the powers of the diagonal blocks of
`1_{βΓ} T_l 1_{βΓ}` as integrals over `ℝ ^ J × ℝ ^ J`, respectively `ℝ ^ (J + 1) × ℝ ^ J`, of a
product of kernels along a closed chain `x₁, z₁, x₂, z₂, …`, see equations (4.52) and (4.64).
This file contains these integrands for the interval `[0, β]`, with the function `f_l` replaced by
an arbitrary weight `w`: the block which belongs to the interval `[2nβ, (2n + 1)β]` corresponds
to `w = f_l (· + 2nβ)` after a translation, and `w = 1` gives the integrands of equations (4.54)
and (4.65) for the operator `X_l`.

## Main definitions

* `EnhancedAreaLaws.blockChainIntegrand β l w J`: the integrand of equation (4.52),
  `∏ j, s_l (x_j - z_j) s_l (z_j - x_{j+1}) w ((x_j + z_j) / 2) w ((z_j + x_{j+1}) / 2)` for
  `x ∈ [0, β] ^ J` and `z ∈ (ℝ \ [0, β]) ^ J`, with `x_{J+1} = x_1`.
* `EnhancedAreaLaws.blockChainIntegrandSucc β l w J`: the integrand of equation (4.64), in which
  `x_{J+1}` is an additional variable and the chain is closed by the factor
  `s_l (x_{J+1} - x_1) w ((x_{J+1} + x_1) / 2)`.

## Implementation notes

The cyclic successor of `j : Fin J` is `finRotate J j`.
-/

@[expose] public section

open MeasureTheory Set

namespace EnhancedAreaLaws

variable {β l : ℝ} {w : ℝ → ℝ} {J : ℕ}

/-- The kernel `(x, y) ↦ s_l (x - y) w ((x + y) / 2)`. For `w = f_l` this is the kernel (4.4) of
`T_l`, for `w = 1` the kernel of the operator `S_l` of Definition 4.2.5. -/
noncomputable def weightedGaussSineKernel (l : ℝ) (w : ℝ → ℝ) (x y : ℝ) : ℝ :=
  gaussSineKernel l (x - y) * w ((x + y) / 2)

theorem weightedGaussSineKernel_comm (l : ℝ) (w : ℝ → ℝ) (x y : ℝ) :
    weightedGaussSineKernel l w y x = weightedGaussSineKernel l w x y := by
  rw [weightedGaussSineKernel, weightedGaussSineKernel, ← neg_sub, gaussSineKernel_neg,
    add_comm]

theorem weightedGaussSineKernel_one (l x y : ℝ) :
    weightedGaussSineKernel l 1 x y = gaussSineKernel l (x - y) := by
  simp [weightedGaussSineKernel]

/-- The kernel (4.4) of `T_l`, translated by `c`. -/
theorem momentumKernel_one_add_add (l c x y : ℝ) :
    momentumKernel 1 l (x + c, y + c) =
      ((weightedGaussSineKernel l (fun Q ↦ smoothedIndicator l (Q + c)) x y : ℝ) : ℂ) := by
  rw [momentumKernel_one_eq_gaussSineKernel_mul, weightedGaussSineKernel]
  congr 3 <;> ring

theorem measurable_weightedGaussSineKernel {α : Type*} [MeasurableSpace α] (l : ℝ)
    (hw : Measurable w) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ weightedGaussSineKernel l w (f a) (g a) := by
  have := (continuous_gaussSineKernel l).measurable
  unfold weightedGaussSineKernel
  fun_prop

/-- The integrand of **equation (4.52)** of the thesis for the interval `[0, β]` and a weight `w`
in place of `f_l`: for `x ∈ [0, β] ^ J` and `z ∈ (ℝ \ [0, β]) ^ J` the product of the kernels
`s_l (x_j - z_j) w ((x_j + z_j) / 2)` and `s_l (z_j - x_{j+1}) w ((z_j + x_{j+1}) / 2)` over
`j`, with `x_{J+1} = x_1`. The pair `p` is `(x, z)`. -/
noncomputable def blockChainIntegrand (β l : ℝ) (w : ℝ → ℝ) (J : ℕ)
    (p : (Fin J → ℝ) × (Fin J → ℝ)) : ℝ :=
  (∏ j, (Icc 0 β).indicator 1 (p.1 j)) * (∏ j, (Icc 0 β)ᶜ.indicator 1 (p.2 j)) *
    ∏ j, weightedGaussSineKernel l w (p.1 j) (p.2 j) *
      weightedGaussSineKernel l w (p.2 j) (p.1 (finRotate J j))

/-- The integrand of **equation (4.64)** of the thesis for the interval `[0, β]` and a weight `w`
in place of `f_l`: here `x ∈ [0, β] ^ (J + 1)`, and the chain `x_1, z_1, …, z_J, x_{J+1}` is
closed by the kernel `s_l (x_{J+1} - x_1) w ((x_{J+1} + x_1) / 2)`. The pair `p` is `(x, z)`. -/
noncomputable def blockChainIntegrandSucc (β l : ℝ) (w : ℝ → ℝ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) : ℝ :=
  (∏ i, (Icc 0 β).indicator 1 (p.1 i)) * (∏ j, (Icc 0 β)ᶜ.indicator 1 (p.2 j)) *
    (weightedGaussSineKernel l w (p.1 (Fin.last J)) (p.1 0) *
      ∏ j : Fin J, weightedGaussSineKernel l w (p.1 j.castSucc) (p.2 j) *
        weightedGaussSineKernel l w (p.2 j) (p.1 j.succ))

/-- The integrand of (4.52) is the integrand of (4.54) times the product of the weights. -/
theorem blockChainIntegrand_eq_mul (β l : ℝ) (w : ℝ → ℝ) (J : ℕ)
    (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    blockChainIntegrand β l w J p = blockChainIntegrand β l 1 J p *
      ∏ j, w ((p.1 j + p.2 j) / 2) * w ((p.2 j + p.1 (finRotate J j)) / 2) := by
  have h : ∏ j, weightedGaussSineKernel l w (p.1 j) (p.2 j) *
        weightedGaussSineKernel l w (p.2 j) (p.1 (finRotate J j)) =
      (∏ j, weightedGaussSineKernel l 1 (p.1 j) (p.2 j) *
        weightedGaussSineKernel l 1 (p.2 j) (p.1 (finRotate J j))) *
      ∏ j, w ((p.1 j + p.2 j) / 2) * w ((p.2 j + p.1 (finRotate J j)) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [weightedGaussSineKernel, Pi.one_apply, mul_one]
    ring
  rw [blockChainIntegrand, blockChainIntegrand, h]
  ring

/-- The integrand of (4.64) is the integrand of (4.65) times the product of the weights. -/
theorem blockChainIntegrandSucc_eq_mul (β l : ℝ) (w : ℝ → ℝ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    blockChainIntegrandSucc β l w J p = blockChainIntegrandSucc β l 1 J p *
      (w ((p.1 (Fin.last J) + p.1 0) / 2) *
        ∏ j : Fin J, w ((p.1 j.castSucc + p.2 j) / 2) * w ((p.2 j + p.1 j.succ) / 2)) := by
  have h : ∏ j : Fin J, weightedGaussSineKernel l w (p.1 j.castSucc) (p.2 j) *
        weightedGaussSineKernel l w (p.2 j) (p.1 j.succ) =
      (∏ j : Fin J, weightedGaussSineKernel l 1 (p.1 j.castSucc) (p.2 j) *
        weightedGaussSineKernel l 1 (p.2 j) (p.1 j.succ)) *
      ∏ j : Fin J, w ((p.1 j.castSucc + p.2 j) / 2) * w ((p.2 j + p.1 j.succ) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [weightedGaussSineKernel, Pi.one_apply, mul_one]
    ring
  rw [blockChainIntegrandSucc, blockChainIntegrandSucc, h, weightedGaussSineKernel,
    weightedGaussSineKernel_one]
  ring

theorem measurable_blockChainIntegrand (β l : ℝ) (hw : Measurable w) (J : ℕ) :
    Measurable (blockChainIntegrand β l w J) := by
  have h1 : Measurable ((Icc (0 : ℝ) β).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc
  have h2 : Measurable ((Icc (0 : ℝ) β)ᶜ.indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc.compl
  have hx : ∀ j : Fin J, Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) ↦ p.1 j := fun j ↦
    (measurable_pi_apply j).comp measurable_fst
  have hz : ∀ j : Fin J, Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) ↦ p.2 j := fun j ↦
    (measurable_pi_apply j).comp measurable_snd
  unfold blockChainIntegrand
  exact ((Finset.measurable_prod _ fun j _ ↦ h1.comp (hx j)).mul
    (Finset.measurable_prod _ fun j _ ↦ h2.comp (hz j))).mul
      (Finset.measurable_prod _ fun j _ ↦
        (measurable_weightedGaussSineKernel l hw (hx j) (hz j)).mul
          (measurable_weightedGaussSineKernel l hw (hz j) (hx _)))

theorem measurable_blockChainIntegrandSucc (β l : ℝ) (hw : Measurable w) (J : ℕ) :
    Measurable (blockChainIntegrandSucc β l w J) := by
  have h1 : Measurable ((Icc (0 : ℝ) β).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc
  have h2 : Measurable ((Icc (0 : ℝ) β)ᶜ.indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc.compl
  have hx : ∀ i : Fin (J + 1), Measurable fun p : (Fin (J + 1) → ℝ) × (Fin J → ℝ) ↦ p.1 i :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hz : ∀ j : Fin J, Measurable fun p : (Fin (J + 1) → ℝ) × (Fin J → ℝ) ↦ p.2 j := fun j ↦
    (measurable_pi_apply j).comp measurable_snd
  unfold blockChainIntegrandSucc
  exact ((Finset.measurable_prod _ fun i _ ↦ h1.comp (hx i)).mul
    (Finset.measurable_prod _ fun j _ ↦ h2.comp (hz j))).mul
      ((measurable_weightedGaussSineKernel l hw (hx _) (hx _)).mul
        (Finset.measurable_prod _ fun j _ ↦
          (measurable_weightedGaussSineKernel l hw (hx _) (hz j)).mul
            (measurable_weightedGaussSineKernel l hw (hz j) (hx _))))

end EnhancedAreaLaws
