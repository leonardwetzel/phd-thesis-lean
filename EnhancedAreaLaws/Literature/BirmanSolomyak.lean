/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Exponent
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.Preliminaries.SobolevNorms

/-!
# Estimates of Birman and Solomyak for integral operators (thesis, Section 2.2.4)

The thesis quotes two estimates for integral operators from the work of Birman and Solomyak:
Lemma 2.2.3, a bound on the singular values of an integral operator in terms of a Sobolev norm of
its kernel, and Lemma 2.2.4, a bound on the Schatten quasi-norms of operators with kernels of the
form `f x * exp (-i x y) * g y` in terms of lattice quasi-norms.

This file contains these estimates as propositions. They are *not* proved here, and they are not
assumed as axioms: a result which depends on one of them takes it as a hypothesis.

## Main definitions

* `EnhancedAreaLaws.kernelSobolevNorm γ I z`: the kernel norm `N_γ(z)` of equation (2.58).
* `EnhancedAreaLaws.BirmanSolomyakSingularValueBound`: the statement of Lemma 2.2.3.
* `EnhancedAreaLaws.oscillatoryKernel f g`: the kernel `(x, y) ↦ f x * exp (-i x y) * g y` of
  equation (2.62).
* `EnhancedAreaLaws.BirmanSolomyakLatticeBound`: the statement of the estimate (2.63).

## Main statements

* `EnhancedAreaLaws.BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_le`: given
  Lemma 2.2.3, the Schatten norm bound `‖Z‖_q ≤ C |I| ^ γ N_γ(z)` for `(1/2 + γ) q > 1`. This is
  the step from (4.101) to (4.102) in the thesis.
* `EnhancedAreaLaws.memLp_oscillatoryKernel`: the kernel (2.62) is square-integrable if `f` and
  `g` are.
* `EnhancedAreaLaws.BirmanSolomyakLatticeBound.exists_forall_eSchattenNorm_comp_le`: the estimate
  (2.63) persists under composition with a contraction, for example with the adjoint of the
  unitary Fourier transform. This is the step from (2.63) to Lemma 2.2.4.

## Implementation notes

The singular values `s_k`, `k ≥ 1`, of the thesis are the approximation numbers `approxNumber n`
with `n = k - 1`.

In Lemma 2.2.3 the kernel is assumed to be `⌊γ⌋` times continuously differentiable in the first
variable, because `sobolevNorm` is defined through classical derivatives. The target space
`L²(I)` is `Lp ℂ 2 (volume.restrict I)`.

## References

* M. S. Birman and M. Z. Solomyak, *Estimates of singular numbers of integral operators*,
  Russ. Math. Surv. 32 (1977), Theorem 11.1.
* M. S. Birman and M. Z. Solomyak, *Quantitative analysis in Sobolev imbedding theorems and
  applications to spectral theory*, Amer. Math. Soc. Transl. 114 (1980), Corollary 3.5.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace EnhancedAreaLaws

/-- The kernel norm `N_γ(z)` of equation (2.58): `N_γ(z)² = ∫ y, ‖z (·, y)‖²_{H^γ(I)}`. -/
noncomputable def kernelSobolevNorm (γ : ℝ) (I : Set ℝ) (z : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ y, sobolevNorm γ I (fun x ↦ z (x, y)) ^ 2) ^ (1 / 2 : ℝ)

/-- **Lemma 2.2.3** (statement), a special case of an estimate of Birman and Solomyak. For every
`γ > 1 / 2` there is a constant `C` such that for every interval `I = [a, b]` of length at least
`1` and every integral operator `Z : L²(ℝ) → L²(I)` with kernel `z`, the singular values satisfy
`s_k(Z) ≤ C |I| ^ γ k ^ (-1/2 - γ) N_γ(z)`. -/
def BirmanSolomyakSingularValueBound : Prop :=
  ∀ γ : ℝ, 1 / 2 < γ → ∃ C : ℝ≥0, ∀ a b : ℝ, a + 1 ≤ b →
    ∀ (z : ℝ × ℝ → ℂ) (hz : MemLp z 2 ((volume.restrict (Icc a b)).prod volume)),
      (∀ y, ContDiff ℝ ⌊γ⌋₊ fun x ↦ z (x, y)) → ∀ n : ℕ,
        ((integralOperator (hz.toLp z)).approxNumber n : ℝ≥0∞) ≤
          C * ENNReal.ofReal (b - a) ^ γ * ((n : ℝ≥0∞) + 1) ^ (-(1 / 2) - γ) *
            kernelSobolevNorm γ (Icc a b) z

/-- Given Lemma 2.2.3: for `γ > 1/2` and `q > 0` with `(1/2 + γ) q > 1` there is a constant `C`
such that `‖Z‖_q ≤ C |I| ^ γ N_γ(z)` for every integral operator `Z : L²(ℝ) → L²(I)` as in
Lemma 2.2.3. This is the step from (4.101) to (4.102) in the thesis. -/
theorem BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_le
    (h : BirmanSolomyakSingularValueBound) {γ q : ℝ} (hγ : 1 / 2 < γ) (hq : 0 < q)
    (hγq : 1 < (1 / 2 + γ) * q) :
    ∃ C : ℝ≥0, ∀ a b : ℝ, a + 1 ≤ b →
      ∀ (z : ℝ × ℝ → ℂ) (hz : MemLp z 2 ((volume.restrict (Icc a b)).prod volume)),
        (∀ y, ContDiff ℝ ⌊γ⌋₊ fun x ↦ z (x, y)) →
          (integralOperator (hz.toLp z)).eSchattenNorm (ENNReal.ofReal q) ≤
            C * ENNReal.ofReal (b - a) ^ γ * kernelSobolevNorm γ (Icc a b) z := by
  obtain ⟨C, hC⟩ := h γ hγ
  have hK : (∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ (-((1 / 2 + γ) * q))) ^ (1 / q) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.tsum_natCast_add_one_rpow_neg_lt_top hγq).ne
  refine ⟨C * ((∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ (-((1 / 2 + γ) * q))) ^ (1 / q)).toNNReal,
    fun a b hab z hz hzc ↦ ?_⟩
  have h1 := ContinuousLinearMap.eSchattenNorm_le_of_approxNumber_le_rpow
    (T := integralOperator (hz.toLp z))
    (c := C * ENNReal.ofReal (b - a) ^ γ * kernelSobolevNorm γ (Icc a b) z) (s := 1 / 2 + γ) hq
    fun n ↦ by
      have h2 := hC a b hab z hz hzc n
      rw [show -(1 / 2 : ℝ) - γ = -(1 / 2 + γ) by ring] at h2
      exact h2.trans_eq (mul_right_comm _ _ _)
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK]
  exact h1.trans_eq (by ring)

/-- The kernel `(x, y) ↦ f x * exp (-i x y) * g y` of equation (2.62). -/
noncomputable def oscillatoryKernel (f g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  f p.1 * Complex.exp (-(Complex.I * p.1 * p.2)) * g p.2

theorem norm_oscillatoryKernel (f g : ℝ → ℂ) (p : ℝ × ℝ) :
    ‖oscillatoryKernel f g p‖ = ‖f p.1‖ * ‖g p.2‖ := by
  simp [oscillatoryKernel, Complex.norm_exp]

/-- The kernel (2.62) is square-integrable if `f` and `g` are. -/
theorem memLp_oscillatoryKernel {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    MemLp (oscillatoryKernel f g) 2 (volume.prod volume) := by
  refine (hf.mul_prod hg).mono ?_ (.of_forall fun p ↦ ?_)
  · have hc : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(Complex.I * p.1 * p.2)) := by fun_prop
    exact (hf.aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable).mul
      hg.aestronglyMeasurable.comp_snd
  · rw [norm_oscillatoryKernel, norm_mul]

/-- **Estimate (2.63)** (statement), due to Birman and Solomyak. For every `0 < δ < 2` there is a
constant `C` such that the integral operator `E_{f,g}` with kernel `f x * exp (-i x y) * g y`
satisfies `‖E_{f,g}‖_δ ≤ C ‖f‖_{2,δ} ‖g‖_{2,δ}`. -/
def BirmanSolomyakLatticeBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ C : ℝ≥0, ∀ (f g : ℝ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2),
    (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g))).eSchattenNorm
      (ENNReal.ofReal δ) ≤ C * latticeNorm δ f * latticeNorm δ g

/-- **Lemma 2.2.4**, given the estimate (2.63): the bound persists under composition with a
contraction `U`, for example with the adjoint of the unitary Fourier transform. -/
theorem BirmanSolomyakLatticeBound.exists_forall_eSchattenNorm_comp_le
    (h : BirmanSolomyakLatticeBound) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2) :
    ∃ C : ℝ≥0, ∀ (f g : ℝ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2)
      (U : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)), ‖U‖ ≤ 1 →
      (integralOperator ((memLp_oscillatoryKernel hf hg).toLp (oscillatoryKernel f g)) ∘L
        U).eSchattenNorm (ENNReal.ofReal δ) ≤ C * latticeNorm δ f * latticeNorm δ g := by
  obtain ⟨C, hC⟩ := h δ hδ hδ'
  refine ⟨C, fun f g hf hg U hU ↦ ?_⟩
  have hU' : ‖U‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hU
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_right _ U _).trans ?_
  exact (mul_le_of_le_one_right' hU').trans (hC f g hf hg)

end EnhancedAreaLaws
