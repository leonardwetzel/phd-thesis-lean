/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.Distribution.LaplacianRegularity
public import EnhancedAreaLaws.ForMathlib.Analysis.Distribution.TestFunctionApprox
public import EnhancedAreaLaws.Preliminaries.MagneticHamiltonian

/-!
# The magnetic Sobolev space (2.3) as printed (thesis, Section 2.1.1)

The thesis defines the domain of the magnetic Schrödinger operator `H_A` in (2.3) as the magnetic
Sobolev space of all `f ∈ L²(ℝ²)` with existing weak derivatives up to the second order such that
`(-i ∂₁ - A₁) f`, `(-i ∂₂ - A₂) f` and `(-i ∇ - A)² f` belong to `L²(ℝ²)`. The operator
`magneticHamiltonian A` of `MagneticHamiltonian.lean` is defined on `magneticSobolevSpace A`, which
asks only for the magnetic derivatives in the sense of distributions. This file shows that both
spaces coincide for every potential `A` of class `C¹`: the weak derivatives up to the second order
of a function in `magneticSobolevSpace A` exist, and they are even locally square integrable.

The proof is interior elliptic regularity for the Laplacian. For `u` in the magnetic Sobolev space,
`∂ⱼ u = i ((-i ∂ⱼ - Aⱼ) u + Aⱼ u)` and
`Δ u = -(-i ∇ - A)² u + ∑ⱼ (2 i Aⱼ ∂ⱼ u + i (∂ⱼ Aⱼ) u + Aⱼ² u)` are locally square integrable. For a
smooth cut-off `χ`, the function `χ u` and its Laplacian are then square integrable, so all second
derivatives of `χ u` are square integrable, by the Fourier characterization of the Sobolev space
`H²` (`MeasureTheory.exists_memLp_integral_fderiv_fderiv_mul_eq_of_laplacian`). Gluing over balls
gives the second derivatives of `u`.

## Main definitions

* `EnhancedAreaLaws.HasWeakPartialDeriv j f g`: `g` is the weak partial derivative `∂ⱼ f`.
* `EnhancedAreaLaws.MemL2Loc f`: `f` is square integrable on every compact set.
* `EnhancedAreaLaws.printedMagneticSobolevSpace A`: the space (2.3), literally as printed.

## Main statements

* `EnhancedAreaLaws.exists_hasWeakPartialDeriv_of_mem_magneticSobolevSpace`: for `A` of class
  `C¹`, the weak derivatives up to the second order of a function in the magnetic Sobolev space
  exist and are locally square integrable.
* `EnhancedAreaLaws.printedMagneticSobolevSpace_eq`,
  `EnhancedAreaLaws.magneticHamiltonian_domain_eq_printedMagneticSobolevSpace`: the space (2.3) as
  printed is the domain of `magneticHamiltonian A`.
* `EnhancedAreaLaws.exists_memL2Loc_integral_partialDeriv_partialDeriv_mul_eq`: interior
  regularity for the Laplacian in the plane.

## Implementation notes

* Weak derivatives are tested against smooth functions with compact support. The identities then
  also hold for test functions of class `C¹` (`HasWeakPartialDeriv.integral_eq`, by mollification);
  this is needed since a test function times a potential of class `C¹` is only of class `C¹`.
* The thesis does not say in which space the weak derivatives in (2.3) are to lie; the definition
  asks for locally integrable functions, and they turn out to be locally square integrable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate

namespace EnhancedAreaLaws

local notation "L²" => Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-! ### Weak partial derivatives -/

/-- `HasWeakPartialDeriv j f g`: the locally integrable function `g` is the weak partial
derivative `∂ⱼ f` of the locally integrable function `f`, that is, `∫ (∂ⱼ φ) f = -∫ φ g` for all
smooth functions `φ` with compact support. -/
def HasWeakPartialDeriv (j : Fin 2) (f g : ℝ × ℝ → ℂ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, partialDeriv j φ x * f x = -∫ x, φ x * g x

section WeakDeriv

variable {j : Fin 2} {f g : ℝ × ℝ → ℂ}

/-- The identity that defines a weak partial derivative also holds for test functions of class
`C¹` (by mollification). -/
theorem HasWeakPartialDeriv.integral_eq (h : HasWeakPartialDeriv j f g) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, partialDeriv j φ x * f x = -∫ x, φ x * g x := by
  have key := integral_fderiv_mul_eq_of_forall_smooth h.1 h.2.1.neg (planeBasis j)
    (fun ψ hψ hψc ↦ by
      simp only [Pi.neg_apply, mul_neg, integral_neg]
      exact h.2.2 ψ hψ hψc) hφ hφc
  simp only [Pi.neg_apply, mul_neg, integral_neg] at key
  exact key

/-- Locally integrable functions with the same integrals against smooth compactly supported
complex test functions agree almost everywhere. -/
theorem ae_eq_of_forall_integral_mul_eq {f f' : ℝ × ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hf' : LocallyIntegrable f' volume)
    (h : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x * f x = ∫ x, φ x * f' x) : f =ᵐ[volume] f' :=
  ae_eq_of_integral_contDiff_smul_eq hf hf' fun g hg hgc ↦ by
    have := h (fun x ↦ (g x : ℂ)) (ofRealCLM.contDiff.comp hg) (hgc.comp_left ofReal_zero)
    simpa only [real_smul] using this

/-- The weak partial derivative is unique up to equality almost everywhere. -/
theorem HasWeakPartialDeriv.ae_eq {g' : ℝ × ℝ → ℂ} (h : HasWeakPartialDeriv j f g)
    (h' : HasWeakPartialDeriv j f g') : g =ᵐ[volume] g' :=
  ae_eq_of_forall_integral_mul_eq h.2.1 h'.2.1 fun φ hφ hφc ↦ by
    have e₁ := h.2.2 φ hφ hφc
    have e₂ := h'.2.2 φ hφ hφc
    rw [e₁, neg_inj] at e₂
    exact e₂

end WeakDeriv

/-! ### From weak magnetic derivatives to weak derivatives -/

section Magnetic

variable {A : ℝ × ℝ → ℝ × ℝ}

private theorem partialDeriv_conj (φ : ℝ × ℝ → ℂ) (j : Fin 2) (x : ℝ × ℝ) :
    partialDeriv j (fun y ↦ conj (φ y)) x = conj (partialDeriv j φ x) :=
  congrArg (· (planeBasis j)) (conjCLE.comp_fderiv (f := φ) (x := x))

private theorem contDiff_conj {n : WithTop ℕ∞} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun x ↦ conj (φ x)) :=
  conjCLE.contDiff.comp hφ

private theorem hasCompactSupport_conj {φ : ℝ × ℝ → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ conj (φ x)) :=
  hφ.comp_left (map_zero _)

private theorem integrable_mul_of_locallyIntegrable {φ f : ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hf : LocallyIntegrable f volume) :
    Integrable (fun x ↦ φ x * f x) := by
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hφ hφc

private theorem continuous_partialDeriv_of_contDiff {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (j : Fin 2) : Continuous (partialDeriv j φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_planeComp_ofReal (hA : Continuous A) (j : Fin 2) :
    Continuous fun x ↦ (planeComp j (A x) : ℂ) :=
  continuous_ofReal.comp ((planeComp j).continuous.comp hA)

/-- For a continuous potential, a function `u ∈ L²(ℝ²)` with the weak magnetic derivative
`v = (-i ∂ⱼ - Aⱼ) u ∈ L²(ℝ²)` has the weak partial derivative `∂ⱼ u = i (v + Aⱼ u)`. -/
theorem HasWeakMagneticDeriv.hasWeakPartialDeriv (hA : Continuous A) {j : Fin 2} {u v : L²}
    (h : HasWeakMagneticDeriv A j u v) :
    HasWeakPartialDeriv j u (fun x ↦ I * (v x + (planeComp j (A x) : ℂ) * u x)) := by
  have hu : LocallyIntegrable (u : ℝ × ℝ → ℂ) volume := (Lp.memLp u).locallyIntegrable one_le_two
  have hv : LocallyIntegrable (v : ℝ × ℝ → ℂ) volume := (Lp.memLp v).locallyIntegrable one_le_two
  have ha := continuous_planeComp_ofReal hA j
  have hau : LocallyIntegrable (fun x ↦ (planeComp j (A x) : ℂ) * u x) volume :=
    hu.continuous_mul ha
  refine ⟨hu, (hv.add hau).continuous_mul continuous_const, fun φ hφ hφc ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have e := (h _ (contDiff_conj (hφ.of_le (by simp))) (hasCompactSupport_conj hφc)).2
  have e₁ : ∀ x, conj (magneticDeriv A j (fun y ↦ conj (φ y)) x) =
      I * partialDeriv j φ x - (planeComp j (A x) : ℂ) * φ x := by
    intro x
    simp only [magneticDeriv, partialDeriv_conj, map_sub, map_mul, map_neg, conj_I, conj_conj,
      conj_ofReal]
    ring
  simp only [e₁, conj_conj] at e
  have i₁ : Integrable (fun x ↦ partialDeriv j φ x * u x) :=
    integrable_mul_of_locallyIntegrable (continuous_partialDeriv_of_contDiff hφ1 j)
      (hasCompactSupport_partialDeriv hφc j) hu
  have i₂ : Integrable (fun x ↦ φ x * ((planeComp j (A x) : ℂ) * u x)) :=
    integrable_mul_of_locallyIntegrable hφ.continuous hφc hau
  have i₃ : Integrable (fun x ↦ φ x * v x) :=
    integrable_mul_of_locallyIntegrable hφ.continuous hφc hv
  have e₂ : (fun x ↦ (I * partialDeriv j φ x - (planeComp j (A x) : ℂ) * φ x) * u x) =
      fun x ↦ I * (partialDeriv j φ x * u x) - φ x * ((planeComp j (A x) : ℂ) * u x) := by
    funext x
    ring
  rw [e₂, integral_sub (i₁.const_mul I) i₂, integral_const_mul] at e
  have e₃ : (fun x ↦ φ x * (I * (v x + (planeComp j (A x) : ℂ) * u x))) =
      fun x ↦ I * (φ x * v x + φ x * ((planeComp j (A x) : ℂ) * u x)) := by
    funext x
    ring
  rw [e₃, integral_const_mul, integral_add i₃ i₂]
  linear_combination (-I) * e + (∫ x, partialDeriv j φ x * u x) * I_sq

private theorem partialDeriv_conj_fun (φ : ℝ × ℝ → ℂ) (j : Fin 2) :
    partialDeriv j (fun y ↦ conj (φ y)) = fun x ↦ conj (partialDeriv j φ x) :=
  funext (partialDeriv_conj φ j)

private theorem partialDeriv_planeComp {x : ℝ × ℝ} (hA : DifferentiableAt ℝ A x) (j k : Fin 2) :
    partialDeriv j (fun y ↦ planeComp k (A y)) x = planeComp k (partialDeriv j A x) := by
  have h : HasFDerivAt (fun y ↦ planeComp k (A y)) ((planeComp k).comp (fderiv ℝ A x)) x :=
    (planeComp k).hasFDerivAt.comp x hA.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  rfl

private theorem partialDeriv_ofReal_mul {a : ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a x) (hφ : DifferentiableAt ℝ φ x) (j : Fin 2) :
    partialDeriv j (fun y ↦ (a y : ℂ) * φ y) x =
      ((partialDeriv j a x : ℝ) : ℂ) * φ x + (a x : ℂ) * partialDeriv j φ x := by
  have h₁ : HasFDerivAt (fun y ↦ (a y : ℂ)) (ofRealCLM.comp (fderiv ℝ a x)) x :=
    ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  have h₂ : HasFDerivAt (fun y ↦ (a y : ℂ) * φ y)
      ((a x : ℂ) • fderiv ℝ φ x + φ x • ofRealCLM.comp (fderiv ℝ a x)) x :=
    h₁.mul hφ.hasFDerivAt
  rw [partialDeriv, h₂.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul, partialDeriv]
  ring

/-- `conj (Dⱼ (Dⱼ (conj φ)))` in expanded form, for `A` of class `C¹` and `φ` of class `C²`. -/
private theorem conj_magneticDeriv_magneticDeriv_conj (hA : ContDiff ℝ 1 A) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (j : Fin 2) (x : ℝ × ℝ) :
    conj (magneticDeriv A j (magneticDeriv A j (fun y ↦ conj (φ y))) x) =
      -partialDeriv j (partialDeriv j φ) x -
        2 * I * ((planeComp j (A x) : ℂ) * partialDeriv j φ x) -
        I * ((planeComp j (partialDeriv j A x) : ℂ) * φ x) +
        (planeComp j (A x) : ℂ) ^ 2 * φ x := by
  have hψ : ContDiff ℝ 2 (fun y ↦ conj (φ y)) := contDiff_conj hφ
  rw [magneticDeriv_magneticDeriv j (hA.differentiable one_ne_zero x)
    (hψ.differentiable two_ne_zero x)
    ((contDiff_partialDeriv (n := 1) hψ j).differentiable one_ne_zero x)]
  simp only [partialDeriv_conj_fun, partialDeriv_conj, map_add, map_neg, map_mul, conj_conj,
    conj_I, conj_ofReal, map_pow, map_ofNat]
  ring

private theorem continuous_partialDeriv_partialDeriv {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (j k : Fin 2) : Continuous (partialDeriv j (partialDeriv k φ)) :=
  (contDiff_partialDeriv (n := 0) (contDiff_partialDeriv (n := 1) hφ k) j).continuous

/-- One summand of the weak Laplacian: for `A` of class `C¹`, `g = ∂ⱼ u` weakly and `φ` of
class `C²` with compact support, `∫ conj (Dⱼ (Dⱼ (conj φ))) u = -∫ (∂ⱼ² φ) u +
∫ φ (2 i Aⱼ g + i (∂ⱼ Aⱼ) u + Aⱼ² u)`. -/
private theorem integral_conj_magneticDeriv_magneticDeriv_conj_mul (hA : ContDiff ℝ 1 A)
    {u : L²} {j : Fin 2} {g : ℝ × ℝ → ℂ} (hg : HasWeakPartialDeriv j u g) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, conj (magneticDeriv A j (magneticDeriv A j (fun y ↦ conj (φ y))) x) * u x =
      -(∫ x, partialDeriv j (partialDeriv j φ) x * u x) +
        ∫ x, φ x * (2 * I * (planeComp j (A x) : ℂ) * g x +
          I * (planeComp j (partialDeriv j A x) : ℂ) * u x +
          (planeComp j (A x) : ℂ) ^ 2 * u x) := by
  have hu : LocallyIntegrable (u : ℝ × ℝ → ℂ) volume := hg.1
  have hgi : LocallyIntegrable g volume := hg.2.1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have ha := continuous_planeComp_ofReal hA.continuous j
  have hc : Continuous fun x ↦ (planeComp j (partialDeriv j A x) : ℂ) :=
    continuous_ofReal.comp ((planeComp j).continuous.comp
      (contDiff_partialDeriv (n := 0) hA j).continuous)
  have hdφ := continuous_partialDeriv_of_contDiff hφ1 j
  have hdφc := hasCompactSupport_partialDeriv hφc j
  -- the product rule for the test function `Aⱼ φ`
  set ψ : ℝ × ℝ → ℂ := fun y ↦ (planeComp j (A y) : ℂ) * φ y with hψ_def
  have hψ : ContDiff ℝ 1 ψ :=
    (ofRealCLM.contDiff.comp ((planeComp j).contDiff.comp hA)).mul hφ1
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hdψ : ∀ x, partialDeriv j ψ x =
      (planeComp j (partialDeriv j A x) : ℂ) * φ x +
        (planeComp j (A x) : ℂ) * partialDeriv j φ x := by
    intro x
    have hAx : DifferentiableAt ℝ A x := hA.differentiable one_ne_zero x
    rw [hψ_def, partialDeriv_ofReal_mul (a := fun y ↦ planeComp j (A y))
      (((planeComp j).differentiableAt).comp x hAx) (hφ1.differentiable one_ne_zero x),
      partialDeriv_planeComp hAx]
  have P := hg.integral_eq hψ hψc
  simp only [hdψ, add_mul] at P
  -- integrability
  have i₁ : Integrable (fun x ↦ partialDeriv j (partialDeriv j φ) x * u x) :=
    integrable_mul_of_locallyIntegrable (continuous_partialDeriv_partialDeriv hφ j j)
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφc j) j) hu
  have i₂ : Integrable (fun x ↦ ((planeComp j (A x) : ℂ) * partialDeriv j φ x) * u x) :=
    integrable_mul_of_locallyIntegrable (ha.mul hdφ) hdφc.mul_left hu
  have i₃ : Integrable (fun x ↦ ((planeComp j (partialDeriv j A x) : ℂ) * φ x) * u x) :=
    integrable_mul_of_locallyIntegrable (hc.mul hφ.continuous) hφc.mul_left hu
  have i₄ : Integrable (fun x ↦ ((planeComp j (A x) : ℂ) ^ 2 * φ x) * u x) :=
    integrable_mul_of_locallyIntegrable ((ha.pow 2).mul hφ.continuous) hφc.mul_left hu
  have i₅ : Integrable (fun x ↦ ψ x * g x) :=
    integrable_mul_of_locallyIntegrable hψ.continuous hψc hgi
  rw [integral_add i₃ i₂] at P
  have e₁ : (fun x ↦ conj (magneticDeriv A j (magneticDeriv A j (fun y ↦ conj (φ y))) x) *
      u x) = fun x ↦ -(partialDeriv j (partialDeriv j φ) x * u x) -
        2 * I * (((planeComp j (A x) : ℂ) * partialDeriv j φ x) * u x) -
        I * (((planeComp j (partialDeriv j A x) : ℂ) * φ x) * u x) +
        ((planeComp j (A x) : ℂ) ^ 2 * φ x) * u x := by
    funext x
    rw [conj_magneticDeriv_magneticDeriv_conj hA hφ j x]
    ring
  have e₂ : (fun x ↦ φ x * (2 * I * (planeComp j (A x) : ℂ) * g x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)) =
      fun x ↦ 2 * I * (ψ x * g x) + I * (((planeComp j (partialDeriv j A x) : ℂ) * φ x) * u x) +
        ((planeComp j (A x) : ℂ) ^ 2 * φ x) * u x := by
    funext x
    rw [hψ_def]
    ring
  have j₀ : Integrable (fun x ↦ -(partialDeriv j (partialDeriv j φ) x * u x)) := i₁.neg
  have j₁ : Integrable (fun x ↦ -(partialDeriv j (partialDeriv j φ) x * u x) -
      2 * I * (((planeComp j (A x) : ℂ) * partialDeriv j φ x) * u x)) :=
    j₀.sub (i₂.const_mul _)
  have j₂ : Integrable (fun x ↦ -(partialDeriv j (partialDeriv j φ) x * u x) -
      2 * I * (((planeComp j (A x) : ℂ) * partialDeriv j φ x) * u x) -
      I * (((planeComp j (partialDeriv j A x) : ℂ) * φ x) * u x)) :=
    j₁.sub (i₃.const_mul _)
  have k₁ : Integrable (fun x ↦ 2 * I * (ψ x * g x) +
      I * (((planeComp j (partialDeriv j A x) : ℂ) * φ x) * u x)) :=
    (i₅.const_mul _).add (i₃.const_mul _)
  rw [e₁, e₂, integral_add j₂ i₄, integral_sub j₁ (i₃.const_mul _),
    integral_sub j₀ (i₂.const_mul _), integral_neg, integral_const_mul, integral_const_mul,
    integral_add k₁ i₄, integral_add (i₅.const_mul _) (i₃.const_mul _), integral_const_mul,
    integral_const_mul]
  linear_combination (-2 * I) * P

/-- The weak Laplacian of a function in the magnetic Sobolev space: for `A` of class `C¹`, if
`gⱼ = ∂ⱼ u` weakly and `w = (-i ∇ - A)² u` weakly, then for every test function `φ` of class `C²`,
`∫ (Δφ) u = ∫ φ (-w + ∑ⱼ (2 i Aⱼ gⱼ + i (∂ⱼ Aⱼ) u + Aⱼ² u))`. -/
theorem integral_laplacian_mul_eq_of_hasWeakMagneticLaplacian (hA : ContDiff ℝ 1 A) {u w : L²}
    {g : Fin 2 → ℝ × ℝ → ℂ} (hg : ∀ k, HasWeakPartialDeriv k u (g k))
    (hw : HasWeakMagneticLaplacian A u w) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * u x =
      ∫ x, φ x * (-w x + ∑ j : Fin 2, (2 * I * (planeComp j (A x) : ℂ) * g j x +
        I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)) := by
  have hu : LocallyIntegrable (u : ℝ × ℝ → ℂ) volume := (hg 0).1
  have e := (hw _ (contDiff_conj hφ) (hasCompactSupport_conj hφc)).2
  simp only [conj_conj] at e
  have hsplit : (fun x ↦ conj (magneticLaplacian A (fun y ↦ conj (φ y)) x) * u x) =
      fun x ↦ conj (magneticDeriv A 0 (magneticDeriv A 0 (fun y ↦ conj (φ y))) x) * u x +
        conj (magneticDeriv A 1 (magneticDeriv A 1 (fun y ↦ conj (φ y))) x) * u x := by
    funext x
    rw [magneticLaplacian, map_add, add_mul]
  have hint : ∀ j : Fin 2, Integrable
      (fun x ↦ conj (magneticDeriv A j (magneticDeriv A j (fun y ↦ conj (φ y))) x) * u x) := by
    intro j
    refine integrable_mul_of_locallyIntegrable (continuous_conj.comp ?_)
      ((hasCompactSupport_magneticDeriv (hasCompactSupport_magneticDeriv
        (hasCompactSupport_conj hφc) A j) A j).comp_left (map_zero _)) hu
    exact continuous_magneticDeriv hA.continuous
      (contDiff_magneticDeriv (n := 1) hA (contDiff_conj hφ) j) j
  rw [hsplit, integral_add (hint 0) (hint 1),
    integral_conj_magneticDeriv_magneticDeriv_conj_mul hA (hg 0) hφ hφc,
    integral_conj_magneticDeriv_magneticDeriv_conj_mul hA (hg 1) hφ hφc] at e
  have hφ0 : Continuous φ := hφ.continuous
  have iL : ∀ j : Fin 2, Integrable (fun x ↦ partialDeriv j (partialDeriv j φ) x * u x) :=
    fun j ↦ integrable_mul_of_locallyIntegrable (continuous_partialDeriv_partialDeriv hφ j j)
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφc j) j) hu
  have iR : ∀ j : Fin 2, Integrable (fun x ↦ φ x * (2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)) := by
    intro j
    have ha := continuous_planeComp_ofReal hA.continuous j
    have hc : Continuous fun x ↦ (planeComp j (partialDeriv j A x) : ℂ) :=
      continuous_ofReal.comp ((planeComp j).continuous.comp
        (contDiff_partialDeriv (n := 0) hA j).continuous)
    refine integrable_mul_of_locallyIntegrable hφ0 hφc ?_
    exact (((hg j).2.1.continuous_mul (continuous_const.mul ha)).add
      (hu.continuous_mul (continuous_const.mul hc))).add (hu.continuous_mul (ha.pow 2))
  have iw : Integrable (fun x ↦ φ x * w x) :=
    integrable_mul_of_locallyIntegrable hφ0 hφc ((Lp.memLp w).locallyIntegrable one_le_two)
  have eL : (fun x ↦ (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * u x) =
      fun x ↦ partialDeriv 0 (partialDeriv 0 φ) x * u x +
        partialDeriv 1 (partialDeriv 1 φ) x * u x := by
    funext x
    rw [Fin.sum_univ_two, add_mul]
  have eR : (fun x ↦ φ x * (-w x + ∑ j : Fin 2, (2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x))) =
      fun x ↦ -(φ x * w x) + (φ x * (2 * I * (planeComp 0 (A x) : ℂ) * g 0 x +
        I * (planeComp 0 (partialDeriv 0 A x) : ℂ) * u x + (planeComp 0 (A x) : ℂ) ^ 2 * u x) +
        φ x * (2 * I * (planeComp 1 (A x) : ℂ) * g 1 x +
        I * (planeComp 1 (partialDeriv 1 A x) : ℂ) * u x + (planeComp 1 (A x) : ℂ) ^ 2 * u x)) := by
    funext x
    rw [Fin.sum_univ_two]
    ring
  have iw' : Integrable (fun x ↦ -(φ x * w x)) := iw.neg
  have iR' : Integrable (fun x ↦ φ x * (2 * I * (planeComp 0 (A x) : ℂ) * g 0 x +
        I * (planeComp 0 (partialDeriv 0 A x) : ℂ) * u x + (planeComp 0 (A x) : ℂ) ^ 2 * u x) +
        φ x * (2 * I * (planeComp 1 (A x) : ℂ) * g 1 x +
        I * (planeComp 1 (partialDeriv 1 A x) : ℂ) * u x + (planeComp 1 (A x) : ℂ) ^ 2 * u x)) :=
    (iR 0).add (iR 1)
  rw [eL, eR, integral_add (iL 0) (iL 1), integral_add iw' iR', integral_neg,
    integral_add (iR 0) (iR 1)]
  linear_combination -e

end Magnetic

/-! ### Locally square integrable functions -/

/-- `f` is square integrable on every compact subset of the plane. -/
def MemL2Loc (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → MemLp f 2 (volume.restrict K)

namespace MemL2Loc

theorem of_memLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) : MemL2Loc f :=
  fun _ _ ↦ hf.restrict _

theorem add {f g : ℝ × ℝ → ℂ} (hf : MemL2Loc f) (hg : MemL2Loc g) :
    MemL2Loc (fun x ↦ f x + g x) :=
  fun K hK ↦ (hf K hK).add (hg K hK)

theorem neg {f : ℝ × ℝ → ℂ} (hf : MemL2Loc f) : MemL2Loc (fun x ↦ -f x) :=
  fun K hK ↦ (hf K hK).neg

theorem continuous_mul {c f : ℝ × ℝ → ℂ} (hc : Continuous c) (hf : MemL2Loc f) :
    MemL2Loc (fun x ↦ c x * f x) := by
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine (hf K hK).of_le_mul (c := C)
    (hc.aestronglyMeasurable.mul (hf K hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem const_mul {f : ℝ × ℝ → ℂ} (hf : MemL2Loc f) (c : ℂ) : MemL2Loc (fun x ↦ c * f x) :=
  hf.continuous_mul continuous_const

theorem locallyIntegrable {f : ℝ × ℝ → ℂ} (hf : MemL2Loc f) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf K hK).integrable one_le_two

theorem memLp_mul_of_hasCompactSupport {ψ f : ℝ × ℝ → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : MemL2Loc f) : MemLp (fun x ↦ ψ x * f x) 2 volume := by
  have hK : IsCompact (tsupport ψ) := hψc
  have h₁ := (hf.continuous_mul hψ) _ hK
  have h₂ : (tsupport ψ).indicator (fun x ↦ ψ x * f x) = fun x ↦ ψ x * f x :=
    Set.indicator_eq_self.2 ((Function.support_mul_subset_left _ _).trans (subset_tsupport ψ))
  rw [← h₂]
  exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 h₁

end MemL2Loc

/-! ### Cut-offs -/

section Cutoff

private theorem contDiff_infty_partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ ∞ u) (j : Fin 2) : ContDiff ℝ ∞ (partialDeriv j u) :=
  (contDiff_infty_iff_fderiv.1 hu).2.clm_apply contDiff_const

private theorem partialDeriv_add {f g : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    partialDeriv j (fun y ↦ f y + g y) x = partialDeriv j f x + partialDeriv j g x := by
  have h : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  rfl

private theorem partialDeriv_partialDeriv_ofReal_mul {χ : ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ) (k : Fin 2) (x : ℝ × ℝ) :
    partialDeriv k (partialDeriv k (fun y ↦ (χ y : ℂ) * φ y)) x =
      ((partialDeriv k (partialDeriv k χ) x : ℝ) : ℂ) * φ x +
        2 * (((partialDeriv k χ x : ℝ) : ℂ) * partialDeriv k φ x) +
        (χ x : ℂ) * partialDeriv k (partialDeriv k φ) x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable two_ne_zero
  have hφd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hχ' : Differentiable ℝ (partialDeriv k χ) :=
    (contDiff_partialDeriv (n := 1) hχ k).differentiable one_ne_zero
  have hφ' : Differentiable ℝ (partialDeriv k φ) :=
    (contDiff_partialDeriv (n := 1) hφ k).differentiable one_ne_zero
  have h₁ : partialDeriv k (fun y ↦ (χ y : ℂ) * φ y) =
      fun y ↦ ((partialDeriv k χ y : ℝ) : ℂ) * φ y + (χ y : ℂ) * partialDeriv k φ y :=
    funext fun y ↦ partialDeriv_ofReal_mul (hχd y) (hφd y) k
  have d₁ : DifferentiableAt ℝ (fun y ↦ ((partialDeriv k χ y : ℝ) : ℂ) * φ y) x :=
    (ofRealCLM.differentiableAt.comp x (hχ' x)).mul (hφd x)
  have d₂ : DifferentiableAt ℝ (fun y ↦ (χ y : ℂ) * partialDeriv k φ y) x :=
    (ofRealCLM.differentiableAt.comp x (hχd x)).mul (hφ' x)
  rw [h₁, partialDeriv_add d₁ d₂, partialDeriv_ofReal_mul (hχ' x) (hφd x),
    partialDeriv_ofReal_mul (hχd x) (hφ' x)]
  ring

private theorem integral_add_mul {F G f : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hG : Continuous G) (hGc : HasCompactSupport G)
    (hf : LocallyIntegrable f volume) :
    ∫ x, (F x + G x) * f x = (∫ x, F x * f x) + ∫ x, G x * f x := by
  rw [← integral_add (integrable_mul_of_locallyIntegrable hF hFc hf)
    (integrable_mul_of_locallyIntegrable hG hGc hf)]
  congr 1
  funext x
  ring

private theorem integral_const_mul_mul (c : ℂ) (F f : ℝ × ℝ → ℂ) :
    ∫ x, (c * F x) * f x = c * ∫ x, F x * f x := by
  simp_rw [mul_assoc]
  exact integral_const_mul c _

/-- One second derivative of a product with a smooth cut-off, in weak form. -/
private theorem integral_partialDeriv_partialDeriv_cutoff_mul {f g : ℝ × ℝ → ℂ} {j : Fin 2}
    (hg : HasWeakPartialDeriv j f g) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, partialDeriv j (partialDeriv j (fun y ↦ (χ y : ℂ) * φ y)) x * f x =
      -(∫ x, (((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x) * f x) -
        2 * (∫ x, (((partialDeriv j χ x : ℝ) : ℂ) * φ x) * g x) +
        ∫ x, partialDeriv j (partialDeriv j φ) x * ((χ x : ℂ) * f x) := by
  have hf := hg.1
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have cφ : Continuous φ := hφ.continuous
  have cχ : Continuous (fun y ↦ (χ y : ℂ)) := (ofRealCLM.contDiff.comp hχ).continuous
  have cdχ : Continuous (fun y ↦ ((partialDeriv j χ y : ℝ) : ℂ)) :=
    continuous_ofReal.comp (contDiff_infty_partialDeriv hχ j).continuous
  have cddχ : Continuous (fun y ↦ ((partialDeriv j (partialDeriv j χ) y : ℝ) : ℂ)) :=
    continuous_ofReal.comp
      (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hχ j) j).continuous
  have cdφ : Continuous (partialDeriv j φ) := (contDiff_infty_partialDeriv hφ j).continuous
  have cddφ : Continuous (partialDeriv j (partialDeriv j φ)) :=
    (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hφ j) j).continuous
  have sdφ : HasCompactSupport (partialDeriv j φ) := hasCompactSupport_partialDeriv hφc j
  have sddφ : HasCompactSupport (partialDeriv j (partialDeriv j φ)) :=
    hasCompactSupport_partialDeriv sdφ j
  have hθ : ContDiff ℝ ∞ (fun y ↦ ((partialDeriv j χ y : ℝ) : ℂ) * φ y) :=
    (ofRealCLM.contDiff.comp (contDiff_infty_partialDeriv hχ j)).mul hφ
  have eg := hg.2.2 _ hθ hφc.mul_left
  have e₁ : partialDeriv j (fun y ↦ ((partialDeriv j χ y : ℝ) : ℂ) * φ y) =
      fun x ↦ ((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x +
        ((partialDeriv j χ x : ℝ) : ℂ) * partialDeriv j φ x :=
    funext fun x ↦ partialDeriv_ofReal_mul
      ((contDiff_partialDeriv (n := 1) hχ2 j).differentiable one_ne_zero x)
      (hφ2.differentiable two_ne_zero x) j
  rw [e₁] at eg
  have i₁ : Integrable (fun x ↦ (((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x) * f x) :=
    integrable_mul_of_locallyIntegrable (cddχ.mul cφ) hφc.mul_left hf
  have i₂ : Integrable
      (fun x ↦ (((partialDeriv j χ x : ℝ) : ℂ) * partialDeriv j φ x) * f x) :=
    integrable_mul_of_locallyIntegrable (cdχ.mul cdφ) sdφ.mul_left hf
  have i₃ : Integrable (fun x ↦ partialDeriv j (partialDeriv j φ) x * ((χ x : ℂ) * f x)) := by
    have h := integrable_mul_of_locallyIntegrable (cddφ.mul cχ) sddφ.mul_right hf
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc]
  have eg' : (fun x ↦ (((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x +
      ((partialDeriv j χ x : ℝ) : ℂ) * partialDeriv j φ x) * f x) =
      fun x ↦ (((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x) * f x +
        (((partialDeriv j χ x : ℝ) : ℂ) * partialDeriv j φ x) * f x :=
    funext fun x ↦ add_mul _ _ _
  rw [eg', integral_add i₁ i₂] at eg
  have e₂ : (fun x ↦ partialDeriv j (partialDeriv j (fun y ↦ (χ y : ℂ) * φ y)) x * f x) =
      fun x ↦ ((((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x) * f x +
        2 * ((((partialDeriv j χ x : ℝ) : ℂ) * partialDeriv j φ x) * f x)) +
        partialDeriv j (partialDeriv j φ) x * ((χ x : ℂ) * f x) := by
    funext x
    rw [partialDeriv_partialDeriv_ofReal_mul hχ2 hφ2]
    ring
  have i₁₂ : Integrable (fun x ↦ (((partialDeriv j (partialDeriv j χ) x : ℝ) : ℂ) * φ x) * f x +
      2 * ((((partialDeriv j χ x : ℝ) : ℂ) * partialDeriv j φ x) * f x)) :=
    i₁.add (i₂.const_mul 2)
  rw [e₂, integral_add i₁₂ i₃, integral_add i₁ (i₂.const_mul 2), integral_const_mul]
  linear_combination 2 * eg

/-- Weak derivatives of a product with a smooth cut-off: if `gₖ = ∂ₖ f` weakly and
`∫ (Δφ) f = ∫ φ L` for all test functions, then `∫ (Δφ) (χ f) = ∫ φ (χ L + 2 ∑ₖ (∂ₖχ) gₖ + (Δχ) f)`
for a smooth real function `χ` with compact support. -/
theorem integral_laplacian_mul_cutoff {f L : ℝ × ℝ → ℂ} {g : Fin 2 → ℝ × ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hL : LocallyIntegrable L volume)
    (hg : ∀ k, HasWeakPartialDeriv k f (g k))
    (hΔ : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * f x = ∫ x, φ x * L x)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * ((χ x : ℂ) * f x) =
      ∫ x, φ x * ((χ x : ℂ) * L x +
        2 * ∑ k : Fin 2, ((partialDeriv k χ x : ℝ) : ℂ) * g k x +
        ((∑ k : Fin 2, partialDeriv k (partialDeriv k χ) x : ℝ) : ℂ) * f x) := by
  have hχC : ContDiff ℝ ∞ (fun y ↦ (χ y : ℂ)) := ofRealCLM.contDiff.comp hχ
  have hψ : ContDiff ℝ ∞ (fun y ↦ (χ y : ℂ) * φ y) := hχC.mul hφ
  have hψc : HasCompactSupport (fun y ↦ (χ y : ℂ) * φ y) := hφc.mul_left
  have cφ : Continuous φ := hφ.continuous
  have cχ : Continuous (fun y ↦ (χ y : ℂ)) := hχC.continuous
  have cdχ : ∀ k : Fin 2, Continuous (fun y ↦ ((partialDeriv k χ y : ℝ) : ℂ)) := fun k ↦
    continuous_ofReal.comp (contDiff_infty_partialDeriv hχ k).continuous
  have cddχ : ∀ k : Fin 2,
      Continuous (fun y ↦ ((partialDeriv k (partialDeriv k χ) y : ℝ) : ℂ)) := fun k ↦
    continuous_ofReal.comp
      (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hχ k) k).continuous
  have cddφ : ∀ k : Fin 2, Continuous (partialDeriv k (partialDeriv k φ)) := fun k ↦
    (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hφ k) k).continuous
  have sddφ : ∀ k : Fin 2, HasCompactSupport (partialDeriv k (partialDeriv k φ)) := fun k ↦
    hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφc k) k
  have eΔ := hΔ _ hψ hψc
  have iψ : ∀ j : Fin 2, Integrable
      (fun x ↦ partialDeriv j (partialDeriv j (fun y ↦ (χ y : ℂ) * φ y)) x * f x) := fun j ↦
    integrable_mul_of_locallyIntegrable
      (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hψ j) j).continuous
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hψc j) j) hf
  have hsum : (fun x ↦ (∑ j : Fin 2,
      partialDeriv j (partialDeriv j (fun y ↦ (χ y : ℂ) * φ y)) x) * f x) =
      fun x ↦ partialDeriv 0 (partialDeriv 0 (fun y ↦ (χ y : ℂ) * φ y)) x * f x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ (χ y : ℂ) * φ y)) x * f x := by
    funext x
    rw [Fin.sum_univ_two, add_mul]
  rw [hsum, integral_add (iψ 0) (iψ 1),
    integral_partialDeriv_partialDeriv_cutoff_mul (hg 0) hχ hφ hφc,
    integral_partialDeriv_partialDeriv_cutoff_mul (hg 1) hχ hφ hφc] at eΔ
  -- the left-hand side
  have iC : ∀ j : Fin 2,
      Integrable (fun x ↦ partialDeriv j (partialDeriv j φ) x * ((χ x : ℂ) * f x)) := by
    intro j
    have h := integrable_mul_of_locallyIntegrable ((cddφ j).mul cχ) (sddφ j).mul_right hf
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc]
  have hl : (fun x ↦ (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * ((χ x : ℂ) * f x)) =
      fun x ↦ partialDeriv 0 (partialDeriv 0 φ) x * ((χ x : ℂ) * f x) +
        partialDeriv 1 (partialDeriv 1 φ) x * ((χ x : ℂ) * f x) := by
    funext x
    rw [Fin.sum_univ_two, add_mul]
  rw [hl, integral_add (iC 0) (iC 1)]
  -- the right-hand side
  have iE : Integrable (fun x ↦ ((χ x : ℂ) * φ x) * L x) :=
    integrable_mul_of_locallyIntegrable (cχ.mul cφ) hφc.mul_left hL
  have iF : ∀ k : Fin 2, Integrable (fun x ↦ (((partialDeriv k χ x : ℝ) : ℂ) * φ x) * g k x) :=
    fun k ↦ integrable_mul_of_locallyIntegrable ((cdχ k).mul cφ) hφc.mul_left (hg k).2.1
  have iA : ∀ k : Fin 2,
      Integrable (fun x ↦ (((partialDeriv k (partialDeriv k χ) x : ℝ) : ℂ) * φ x) * f x) :=
    fun k ↦ integrable_mul_of_locallyIntegrable ((cddχ k).mul cφ) hφc.mul_left hf
  have hr : (fun x ↦ φ x * ((χ x : ℂ) * L x +
      2 * ∑ k : Fin 2, ((partialDeriv k χ x : ℝ) : ℂ) * g k x +
      ((∑ k : Fin 2, partialDeriv k (partialDeriv k χ) x : ℝ) : ℂ) * f x)) =
      fun x ↦ ((χ x : ℂ) * φ x) * L x +
        (2 * ((((partialDeriv 0 χ x : ℝ) : ℂ) * φ x) * g 0 x) +
          2 * ((((partialDeriv 1 χ x : ℝ) : ℂ) * φ x) * g 1 x)) +
        ((((partialDeriv 0 (partialDeriv 0 χ) x : ℝ) : ℂ) * φ x) * f x +
          (((partialDeriv 1 (partialDeriv 1 χ) x : ℝ) : ℂ) * φ x) * f x) := by
    funext x
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    push_cast
    ring
  have iF' : Integrable (fun x ↦ 2 * ((((partialDeriv 0 χ x : ℝ) : ℂ) * φ x) * g 0 x) +
      2 * ((((partialDeriv 1 χ x : ℝ) : ℂ) * φ x) * g 1 x)) :=
    ((iF 0).const_mul 2).add ((iF 1).const_mul 2)
  have iEF : Integrable (fun x ↦ ((χ x : ℂ) * φ x) * L x +
      (2 * ((((partialDeriv 0 χ x : ℝ) : ℂ) * φ x) * g 0 x) +
        2 * ((((partialDeriv 1 χ x : ℝ) : ℂ) * φ x) * g 1 x))) :=
    iE.add iF'
  have iA' : Integrable
      (fun x ↦ (((partialDeriv 0 (partialDeriv 0 χ) x : ℝ) : ℂ) * φ x) * f x +
        (((partialDeriv 1 (partialDeriv 1 χ) x : ℝ) : ℂ) * φ x) * f x) :=
    (iA 0).add (iA 1)
  rw [hr, integral_add iEF iA', integral_add iE iF',
    integral_add ((iF 0).const_mul 2) ((iF 1).const_mul 2), integral_const_mul,
    integral_const_mul, integral_add (iA 0) (iA 1)]
  linear_combination eΔ

end Cutoff

/-! ### Interior regularity -/

section Regularity

/-- Smooth cut-offs on the plane: a smooth real function with compact support that is `1` on the
closed ball of radius `n + 1`. -/
private theorem exists_cutoff (n : ℕ) : ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    ∀ x ∈ closedBall (0 : ℝ × ℝ) (n + 1), χ x = 1 := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun x hx ↦ b.one_of_mem_closedBall hx⟩

private theorem tsupport_partialDeriv_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (j : Fin 2) : tsupport (partialDeriv j u) ⊆ tsupport u :=
  (tsupport_comp_subset (g := fun L : ℝ × ℝ →L[ℝ] F ↦ L (planeBasis j)) (by simp)
    (fderiv ℝ u)).trans (tsupport_fderiv_subset ℝ)

/-- Second partial derivatives of functions of class `C²` commute. -/
theorem partialDeriv_partialDeriv_comm {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin 2)
    (x : ℝ × ℝ) : partialDeriv k (partialDeriv j φ) x = partialDeriv j (partialDeriv k φ) x := by
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have e : ∀ a b : Fin 2, partialDeriv a (partialDeriv b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (planeBasis a) (planeBasis b) := by
    intro a b
    have h := hφ'.hasFDerivAt.clm_apply (hasFDerivAt_const (planeBasis b) x)
    rw [partialDeriv, show partialDeriv b φ = fun y ↦ fderiv ℝ φ y (planeBasis b) from rfl,
      h.fderiv]
    simp
  rw [e, e, hφ.contDiffAt.isSymmSndFDerivAt (by simp) (planeBasis k) (planeBasis j)]

/-- Interior regularity for the Laplacian in the plane: if `f`, its weak first derivatives `gₖ`
and its weak Laplacian `L` are locally square integrable, then every weak second derivative of `f`
exists and is locally square integrable. -/
theorem exists_memL2Loc_integral_partialDeriv_partialDeriv_mul_eq {f L : ℝ × ℝ → ℂ}
    {g : Fin 2 → ℝ × ℝ → ℂ} (hf : MemL2Loc f) (hL : MemL2Loc L) (hgL : ∀ k, MemL2Loc (g k))
    (hg : ∀ k, HasWeakPartialDeriv k f (g k))
    (hΔ : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * f x = ∫ x, φ x * L x)
    (j k : Fin 2) :
    ∃ h : ℝ × ℝ → ℂ, MemL2Loc h ∧ ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, partialDeriv j (partialDeriv k φ) x * f x = ∫ x, φ x * h x := by
  choose χ hχ hχc hχ1 using exists_cutoff
  have cχ : ∀ n, Continuous (fun x ↦ (χ n x : ℂ)) := fun n ↦
    continuous_ofReal.comp (hχ n).continuous
  have sχ : ∀ n, HasCompactSupport (fun x ↦ (χ n x : ℂ)) := fun n ↦
    (hχc n).comp_left ofReal_zero
  have cdχ : ∀ n (k : Fin 2), Continuous (fun x ↦ ((partialDeriv k (χ n) x : ℝ) : ℂ)) :=
    fun n k ↦ continuous_ofReal.comp (contDiff_infty_partialDeriv (hχ n) k).continuous
  have sdχ : ∀ n (k : Fin 2), HasCompactSupport (fun x ↦ ((partialDeriv k (χ n) x : ℝ) : ℂ)) :=
    fun n k ↦ (hasCompactSupport_partialDeriv (hχc n) k).comp_left ofReal_zero
  have cddχ : ∀ n, Continuous (fun x ↦
      ((∑ k : Fin 2, partialDeriv k (partialDeriv k (χ n)) x : ℝ) : ℂ)) := by
    intro n
    simp only [Fin.sum_univ_two]
    exact continuous_ofReal.comp
      ((contDiff_infty_partialDeriv (contDiff_infty_partialDeriv (hχ n) 0) 0).continuous.add
        (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv (hχ n) 1) 1).continuous)
  have sddχ : ∀ n, HasCompactSupport (fun x ↦
      ((∑ k : Fin 2, partialDeriv k (partialDeriv k (χ n)) x : ℝ) : ℂ)) := by
    intro n
    simp only [Fin.sum_univ_two]
    exact ((hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv (hχc n) 0) 0).add
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv (hχc n) 1) 1)).comp_left
        ofReal_zero
  -- the localized problems
  have hloc : ∀ n, ∃ W : ℝ × ℝ → ℂ, MemLp W 2 volume ∧
      ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, partialDeriv j (partialDeriv k φ) x * ((χ n x : ℂ) * f x) = ∫ x, φ x * W x := by
    intro n
    have hG : MemLp (fun x ↦ (χ n x : ℂ) * f x) 2 volume :=
      hf.memLp_mul_of_hasCompactSupport (cχ n) (sχ n)
    have hH : MemLp (fun x ↦ (χ n x : ℂ) * L x +
        2 * ∑ k : Fin 2, ((partialDeriv k (χ n) x : ℝ) : ℂ) * g k x +
        ((∑ k : Fin 2, partialDeriv k (partialDeriv k (χ n)) x : ℝ) : ℂ) * f x) 2 volume := by
      have h₁ := hL.memLp_mul_of_hasCompactSupport (cχ n) (sχ n)
      have h₂ : ∀ k : Fin 2, MemLp (fun x ↦ ((partialDeriv k (χ n) x : ℝ) : ℂ) * g k x) 2 volume :=
        fun k ↦ (hgL k).memLp_mul_of_hasCompactSupport (cdχ n k) (sdχ n k)
      have h₃ := hf.memLp_mul_of_hasCompactSupport (cddχ n) (sddχ n)
      have h₂' : MemLp (fun x ↦ 2 * ∑ k : Fin 2, ((partialDeriv k (χ n) x : ℝ) : ℂ) * g k x) 2
          volume := by
        have := ((h₂ 0).add (h₂ 1)).const_mul (2 : ℂ)
        refine this.congr_norm this.aestronglyMeasurable ?_ |>.ae_eq (ae_of_all _ fun x ↦ ?_)
        · exact ae_of_all _ fun x ↦ rfl
        · simp [Fin.sum_univ_two]
      exact (h₁.add h₂').add h₃
    have hGc : HasCompactSupport (fun x ↦ (χ n x : ℂ) * f x) := (sχ n).mul_right
    have hHc : HasCompactSupport (fun x ↦ (χ n x : ℂ) * L x +
        2 * ∑ k : Fin 2, ((partialDeriv k (χ n) x : ℝ) : ℂ) * g k x +
        ((∑ k : Fin 2, partialDeriv k (partialDeriv k (χ n)) x : ℝ) : ℂ) * f x) := by
      refine (((sχ n).mul_right).add ?_).add (sddχ n).mul_right
      refine HasCompactSupport.mul_left (f := fun _ ↦ (2 : ℂ)) ?_
      simp only [Fin.sum_univ_two]
      exact (sdχ n 0).mul_right.add (sdχ n 1).mul_right
    obtain ⟨W, hW, hWi⟩ := exists_memLp_integral_fderiv_fderiv_mul_eq_of_laplacian hG hH hGc hHc
      (fun φ hφ hφc ↦ by
        have := integral_laplacian_mul_cutoff hf.locallyIntegrable hL.locallyIntegrable hg hΔ
          (hχ n) hφ hφc
        simp only [Fin.sum_univ_two] at this ⊢
        exact this)
      (planeBasis j) (planeBasis k)
    exact ⟨W, hW, hWi⟩
  choose W hWm hW using hloc
  -- on the ball of radius `n + 1`, the cut-off is `1`
  have hWloc : ∀ (n : ℕ) (φ : ℝ × ℝ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) (n + 1) →
        ∫ x, partialDeriv j (partialDeriv k φ) x * f x = ∫ x, φ x * W n x := by
    intro n φ hφ hφc hφs
    rw [← hW n φ hφ hφc]
    congr 1
    funext x
    by_cases hx : x ∈ closedBall (0 : ℝ × ℝ) (n + 1)
    · rw [hχ1 n x hx, ofReal_one, one_mul]
    · have hx' : x ∉ tsupport (partialDeriv j (partialDeriv k φ)) := fun h ↦
        hx (ball_subset_closedBall (hφs (((tsupport_partialDeriv_subset _ j).trans
          (tsupport_partialDeriv_subset φ k)) h)))
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul, zero_mul]
  -- the local solutions agree where both are defined
  have hcons : ∀ m n : ℕ, ∀ᵐ x ∂volume,
      x ∈ ball (0 : ℝ × ℝ) ((min m n : ℕ) + 1) → W m x = W n x := by
    intro m n
    have hli : LocallyIntegrableOn (fun x ↦ W m x - W n x)
        (ball (0 : ℝ × ℝ) ((min m n : ℕ) + 1)) volume :=
      (((hWm m).locallyIntegrable one_le_two).sub
        ((hWm n).locallyIntegrable one_le_two)).locallyIntegrableOn _
    have key := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli
      (fun γ hγ hγc hγs ↦ by
        have hγC : ContDiff ℝ ∞ (fun x ↦ (γ x : ℂ)) := ofRealCLM.contDiff.comp hγ
        have hγCc : HasCompactSupport (fun x ↦ (γ x : ℂ)) := hγc.comp_left ofReal_zero
        have hs : tsupport (fun x ↦ (γ x : ℂ)) ⊆ tsupport γ :=
          tsupport_comp_subset ofReal_zero γ
        have hm : tsupport (fun x ↦ (γ x : ℂ)) ⊆ ball (0 : ℝ × ℝ) (m + 1) :=
          hs.trans (hγs.trans (ball_subset_ball (by
            have := Nat.cast_le (α := ℝ) |>.2 (min_le_left m n)
            linarith)))
        have hn : tsupport (fun x ↦ (γ x : ℂ)) ⊆ ball (0 : ℝ × ℝ) (n + 1) :=
          hs.trans (hγs.trans (ball_subset_ball (by
            have := Nat.cast_le (α := ℝ) |>.2 (min_le_right m n)
            linarith)))
        have e₁ := hWloc m _ hγC hγCc hm
        have e₂ := hWloc n _ hγC hγCc hn
        have i₁ : Integrable (fun x ↦ (γ x : ℂ) * W m x) :=
          integrable_mul_of_locallyIntegrable hγC.continuous hγCc
            ((hWm m).locallyIntegrable one_le_two)
        have i₂ : Integrable (fun x ↦ (γ x : ℂ) * W n x) :=
          integrable_mul_of_locallyIntegrable hγC.continuous hγCc
            ((hWm n).locallyIntegrable one_le_two)
        simp only [real_smul]
        rw [show (fun x ↦ (γ x : ℂ) * (W m x - W n x)) =
            fun x ↦ (γ x : ℂ) * W m x - (γ x : ℂ) * W n x from funext fun x ↦ mul_sub _ _ _,
          integral_sub i₁ i₂, ← e₁, ← e₂, sub_self])
    filter_upwards [key] with x hx hxU
    exact sub_eq_zero.1 (hx hxU)
  -- the global solution
  set N : ℝ × ℝ → ℕ := fun x ↦ ⌈‖x‖⌉₊ with hN
  have hxN : ∀ x, x ∈ ball (0 : ℝ × ℝ) ((N x : ℝ) + 1) := fun x ↦ by
    rw [mem_ball_zero_iff]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hglob : ∀ n : ℕ, ∀ᵐ x ∂volume,
      x ∈ ball (0 : ℝ × ℝ) (n + 1) → W (N x) x = W n x := by
    intro n
    have hall : ∀ᵐ x ∂volume, ∀ m : ℕ,
        x ∈ ball (0 : ℝ × ℝ) ((min m n : ℕ) + 1) → W m x = W n x :=
      ae_all_iff.2 fun m ↦ hcons m n
    filter_upwards [hall] with x hx hxn
    apply hx (N x)
    rcases min_choice (N x) n with h | h <;> rw [h]
    · exact hxN x
    · exact hxn
  refine ⟨fun x ↦ W (N x) x, ?_, ?_⟩
  · intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ × ℝ)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    have hKn : K ⊆ ball (0 : ℝ × ℝ) (n + 1) := hr.trans (ball_subset_ball (by linarith))
    refine ((hWm n).restrict K).ae_eq ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hK.measurableSet]
    filter_upwards [hglob n] with x hx hxK
    exact (hx (hKn hxK)).symm
  · intro φ hφ hφc
    obtain ⟨r, hr⟩ := (hφc : IsCompact (tsupport φ)).isBounded.subset_ball (0 : ℝ × ℝ)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    have hs : tsupport φ ⊆ ball (0 : ℝ × ℝ) (n + 1) :=
      hr.trans (ball_subset_ball (by linarith))
    rw [hWloc n φ hφ hφc hs]
    refine integral_congr_ae ?_
    filter_upwards [hglob n] with x hx
    by_cases hxs : x ∈ ball (0 : ℝ × ℝ) (n + 1)
    · simp only [hx hxs]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxs (hs h)
      simp only [this, zero_mul]

end Regularity

/-! ### The magnetic Sobolev space (2.3) as printed -/

section Printed

variable {A : ℝ × ℝ → ℝ × ℝ}

/-- The magnetic Sobolev space (2.3) as printed in the thesis: all `u ∈ L²(ℝ²)` whose weak
derivatives `gₖ = ∂ₖ u` and `hⱼₖ = ∂ⱼ ∂ₖ u` up to the second order exist, such that the magnetic
derivatives `(-i ∂ⱼ - Aⱼ) u = -i gⱼ - Aⱼ u` and the magnetic Laplacian
`(-i ∇ - A)² u = ∑ⱼ (-hⱼⱼ + 2 i Aⱼ gⱼ + i (∂ⱼ Aⱼ) u + Aⱼ² u)`, computed from these weak derivatives,
belong to `L²(ℝ²)`. -/
def printedMagneticSobolevSpace (A : ℝ × ℝ → ℝ × ℝ) : Set L² :=
  {u | ∃ (g : Fin 2 → ℝ × ℝ → ℂ) (h : Fin 2 → Fin 2 → ℝ × ℝ → ℂ),
    (∀ k, HasWeakPartialDeriv k u (g k)) ∧ (∀ j k, HasWeakPartialDeriv j (g k) (h j k)) ∧
    (∀ j, MemLp (fun x ↦ -I * g j x - (planeComp j (A x) : ℂ) * u x) 2 volume) ∧
    MemLp (fun x ↦ ∑ j : Fin 2, (-h j j x + 2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x))
      2 volume}

/-- For a potential of class `C¹`, the weak derivatives up to the second order of every function in
the magnetic Sobolev space exist, and they are locally square integrable. -/
theorem exists_hasWeakPartialDeriv_of_mem_magneticSobolevSpace (hA : ContDiff ℝ 1 A) {u : L²}
    (hu : u ∈ magneticSobolevSpace A) :
    ∃ (g : Fin 2 → ℝ × ℝ → ℂ) (h : Fin 2 → Fin 2 → ℝ × ℝ → ℂ),
      (∀ k, HasWeakPartialDeriv k u (g k)) ∧ (∀ j k, HasWeakPartialDeriv j (g k) (h j k)) ∧
      (∀ k, MemL2Loc (g k)) ∧ ∀ j k, MemL2Loc (h j k) := by
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨w, hw⟩⟩ := mem_magneticSobolevSpace_iff.1 hu
  have hv : ∀ k : Fin 2, HasWeakMagneticDeriv A k u (![v₀, v₁] k) := by
    intro k
    fin_cases k
    · exact hv₀
    · exact hv₁
  set g : Fin 2 → ℝ × ℝ → ℂ :=
    fun k x ↦ I * ((![v₀, v₁] k : L²) x + (planeComp k (A x) : ℂ) * u x) with hg_def
  have hg : ∀ k, HasWeakPartialDeriv k u (g k) := fun k ↦
    (hv k).hasWeakPartialDeriv hA.continuous
  have hu₂ : MemL2Loc (u : ℝ × ℝ → ℂ) := MemL2Loc.of_memLp (Lp.memLp u)
  have ha : ∀ j : Fin 2, Continuous fun x ↦ (planeComp j (A x) : ℂ) := fun j ↦
    continuous_planeComp_ofReal hA.continuous j
  have hc : ∀ j : Fin 2, Continuous fun x ↦ (planeComp j (partialDeriv j A x) : ℂ) := fun j ↦
    continuous_ofReal.comp ((planeComp j).continuous.comp
      (contDiff_partialDeriv (n := 0) hA j).continuous)
  have hgL : ∀ k, MemL2Loc (g k) := fun k ↦
    ((MemL2Loc.of_memLp (Lp.memLp (![v₀, v₁] k))).add (hu₂.continuous_mul (ha k))).const_mul I
  have hterm : ∀ j : Fin 2, MemL2Loc (fun x ↦ 2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x) :=
    fun j ↦ (((hgL j).continuous_mul (continuous_const.mul (ha j))).add
      (hu₂.continuous_mul (continuous_const.mul (hc j)))).add (hu₂.continuous_mul ((ha j).pow 2))
  have hLL : MemL2Loc (fun x ↦ -w x + ∑ j : Fin 2, (2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)) := by
    have := (MemL2Loc.of_memLp (Lp.memLp w)).neg.add ((hterm 0).add (hterm 1))
    simpa only [Fin.sum_univ_two] using this
  have hΔ : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) * u x =
        ∫ x, φ x * (-w x + ∑ j : Fin 2, (2 * I * (planeComp j (A x) : ℂ) * g j x +
          I * (planeComp j (partialDeriv j A x) : ℂ) * u x +
          (planeComp j (A x) : ℂ) ^ 2 * u x)) := fun φ hφ hφc ↦
    integral_laplacian_mul_eq_of_hasWeakMagneticLaplacian hA hg hw (hφ.of_le (by simp)) hφc
  choose h hhL hh using exists_memL2Loc_integral_partialDeriv_partialDeriv_mul_eq hu₂ hLL hgL hg hΔ
  refine ⟨g, h, hg, fun j k ↦ ⟨(hgL k).locallyIntegrable, (hhL j k).locallyIntegrable,
    fun φ hφ hφc ↦ ?_⟩, hgL, hhL⟩
  have e₁ := (hg k).2.2 _ (contDiff_infty_partialDeriv hφ j) (hasCompactSupport_partialDeriv hφc j)
  have e₂ := hh j k φ hφ hφc
  have hcomm : (fun x ↦ partialDeriv k (partialDeriv j φ) x * u x) =
      fun x ↦ partialDeriv j (partialDeriv k φ) x * u x :=
    funext fun x ↦ by rw [partialDeriv_partialDeriv_comm (hφ.of_le (by simp)) j k x]
  rw [hcomm, e₂] at e₁
  linear_combination e₁

/-- For a continuous potential, if `g = ∂ⱼ u` weakly and `-i g - Aⱼ u` is square integrable, then
this function is the weak magnetic derivative `(-i ∂ⱼ - Aⱼ) u`. -/
theorem HasWeakPartialDeriv.hasWeakMagneticDeriv (hA : Continuous A) {j : Fin 2} {u : L²}
    {g : ℝ × ℝ → ℂ} (hg : HasWeakPartialDeriv j u g)
    (hv : MemLp (fun x ↦ -I * g x - (planeComp j (A x) : ℂ) * u x) 2 volume) :
    HasWeakMagneticDeriv A j u (hv.toLp _) := by
  rw [hasWeakMagneticDeriv_iff hA]
  intro ψ hψ hψc
  have hφ : ContDiff ℝ 1 (fun y ↦ conj (ψ y)) := contDiff_conj (hψ.of_le one_le_two)
  have hφc := hasCompactSupport_conj hψc
  have e := hg.integral_eq hφ hφc
  have hu : LocallyIntegrable (u : ℝ × ℝ → ℂ) volume := hg.1
  have hau : LocallyIntegrable (fun x ↦ (planeComp j (A x) : ℂ) * u x) volume :=
    hu.continuous_mul (continuous_planeComp_ofReal hA j)
  have i₁ : Integrable (fun x ↦ partialDeriv j (fun y ↦ conj (ψ y)) x * u x) :=
    integrable_mul_of_locallyIntegrable (continuous_partialDeriv_of_contDiff hφ j)
      (hasCompactSupport_partialDeriv hφc j) hu
  have i₂ : Integrable (fun x ↦ conj (ψ x) * ((planeComp j (A x) : ℂ) * u x)) :=
    integrable_mul_of_locallyIntegrable hφ.continuous hφc hau
  have i₃ : Integrable (fun x ↦ conj (ψ x) * g x) :=
    integrable_mul_of_locallyIntegrable hφ.continuous hφc hg.2.1
  have e₁ : (fun x ↦ conj (magneticDeriv A j ψ x) * u x) =
      fun x ↦ I * (partialDeriv j (fun y ↦ conj (ψ y)) x * u x) -
        conj (ψ x) * ((planeComp j (A x) : ℂ) * u x) := by
    funext x
    simp only [magneticDeriv, partialDeriv_conj, map_sub, map_mul, map_neg, conj_I, conj_ofReal]
    ring
  have e₂ : (fun x ↦ conj (ψ x) * (hv.toLp _ : L²) x) =ᵐ[volume]
      fun x ↦ -I * (conj (ψ x) * g x) - conj (ψ x) * ((planeComp j (A x) : ℂ) * u x) := by
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
    ring
  rw [e₁, integral_congr_ae e₂, integral_sub (i₁.const_mul I) i₂,
    integral_sub (i₃.const_mul (-I)) i₂, integral_const_mul, integral_const_mul, e]
  ring

/-- For `A` of class `C¹`, if the weak derivatives `gₖ = ∂ₖ u` and `hⱼₖ = ∂ⱼ gₖ` exist and the
function `∑ⱼ (-hⱼⱼ + 2 i Aⱼ gⱼ + i (∂ⱼ Aⱼ) u + Aⱼ² u)` is square integrable, then it is the weak
magnetic Laplacian `(-i ∇ - A)² u`. -/
theorem hasWeakMagneticLaplacian_of_hasWeakPartialDeriv (hA : ContDiff ℝ 1 A) {u : L²}
    {g : Fin 2 → ℝ × ℝ → ℂ} {h : Fin 2 → Fin 2 → ℝ × ℝ → ℂ}
    (hg : ∀ k, HasWeakPartialDeriv k u (g k)) (hh : ∀ j k, HasWeakPartialDeriv j (g k) (h j k))
    (hw : MemLp (fun x ↦ ∑ j : Fin 2, (-h j j x + 2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x))
      2 volume) :
    HasWeakMagneticLaplacian A u (hw.toLp _) := by
  rw [hasWeakMagneticLaplacian_iff hA]
  intro ψ hψ hψc
  set φ : ℝ × ℝ → ℂ := fun y ↦ conj (ψ y) with hφ_def
  have hφ : ContDiff ℝ 2 φ := contDiff_conj hψ
  have hφc : HasCompactSupport φ := hasCompactSupport_conj hψc
  have hψφ : ψ = fun y ↦ conj (φ y) := funext fun y ↦ (conj_conj (ψ y)).symm
  have hu : LocallyIntegrable (u : ℝ × ℝ → ℂ) volume := (hg 0).1
  have ha : ∀ j : Fin 2, Continuous fun x ↦ (planeComp j (A x) : ℂ) := fun j ↦
    continuous_planeComp_ofReal hA.continuous j
  have hc : ∀ j : Fin 2, Continuous fun x ↦ (planeComp j (partialDeriv j A x) : ℂ) := fun j ↦
    continuous_ofReal.comp ((planeComp j).continuous.comp
      (contDiff_partialDeriv (n := 0) hA j).continuous)
  have iE : ∀ j : Fin 2, Integrable (fun x ↦ φ x * (2 * I * (planeComp j (A x) : ℂ) * g j x +
      I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)) :=
    fun j ↦ integrable_mul_of_locallyIntegrable hφ.continuous hφc
      ((((hg j).2.1.continuous_mul (continuous_const.mul (ha j))).add
        (hu.continuous_mul (continuous_const.mul (hc j)))).add (hu.continuous_mul ((ha j).pow 2)))
  have iH : ∀ j : Fin 2, Integrable (fun x ↦ φ x * h j j x) := fun j ↦
    integrable_mul_of_locallyIntegrable hφ.continuous hφc (hh j j).2.1
  have hj : ∀ j : Fin 2, ∫ x, conj (magneticDeriv A j (magneticDeriv A j ψ) x) * u x =
      ∫ x, φ x * (-h j j x + 2 * I * (planeComp j (A x) : ℂ) * g j x +
        I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x) := by
    intro j
    rw [hψφ, integral_conj_magneticDeriv_magneticDeriv_conj_mul hA (hg j) hφ hφc]
    have e₁ := (hg j).integral_eq (contDiff_partialDeriv (n := 1) hφ j)
      (hasCompactSupport_partialDeriv hφc j)
    have e₂ := (hh j j).integral_eq (hφ.of_le one_le_two) hφc
    have hneg : Integrable (fun x ↦ -(φ x * h j j x)) := (iH j).neg
    rw [show (fun x ↦ φ x * (-h j j x + 2 * I * (planeComp j (A x) : ℂ) * g j x +
        I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)) =
        fun x ↦ -(φ x * h j j x) + φ x * (2 * I * (planeComp j (A x) : ℂ) * g j x +
          I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)
        from funext fun x ↦ by ring, integral_add hneg (iE j), integral_neg]
    linear_combination (-1 : ℂ) * e₁ + e₂
  have hint : ∀ j : Fin 2, Integrable
      (fun x ↦ conj (magneticDeriv A j (magneticDeriv A j ψ) x) * u x) := by
    intro j
    refine integrable_mul_of_locallyIntegrable (continuous_conj.comp ?_)
      ((hasCompactSupport_magneticDeriv (hasCompactSupport_magneticDeriv hψc A j) A j).comp_left
        (map_zero _)) hu
    exact continuous_magneticDeriv hA.continuous (contDiff_magneticDeriv (n := 1) hA hψ j) j
  have iT : ∀ j : Fin 2, Integrable (fun x ↦ φ x * (-h j j x +
      2 * I * (planeComp j (A x) : ℂ) * g j x + I * (planeComp j (partialDeriv j A x) : ℂ) * u x +
      (planeComp j (A x) : ℂ) ^ 2 * u x)) := by
    intro j
    refine ((iH j).neg.add (iE j)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  have e₁ : (fun x ↦ conj (magneticLaplacian A ψ x) * u x) =
      fun x ↦ conj (magneticDeriv A 0 (magneticDeriv A 0 ψ) x) * u x +
        conj (magneticDeriv A 1 (magneticDeriv A 1 ψ) x) * u x := by
    funext x
    rw [magneticLaplacian, map_add, add_mul]
  have e₂ : (fun x ↦ conj (ψ x) * (hw.toLp _ : L²) x) =ᵐ[volume]
      fun x ↦ φ x * (-h 0 0 x + 2 * I * (planeComp 0 (A x) : ℂ) * g 0 x +
        I * (planeComp 0 (partialDeriv 0 A x) : ℂ) * u x + (planeComp 0 (A x) : ℂ) ^ 2 * u x) +
      φ x * (-h 1 1 x + 2 * I * (planeComp 1 (A x) : ℂ) * g 1 x +
        I * (planeComp 1 (partialDeriv 1 A x) : ℂ) * u x + (planeComp 1 (A x) : ℂ) ^ 2 * u x) := by
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx, Fin.sum_univ_two, hφ_def]
    ring
  rw [e₁, integral_add (hint 0) (hint 1), hj 0, hj 1, integral_congr_ae e₂,
    integral_add (iT 0) (iT 1)]

/-- Every function of the printed magnetic Sobolev space (2.3) belongs to `magneticSobolevSpace A`,
for a potential of class `C¹`. -/
theorem mem_magneticSobolevSpace_of_mem_printedMagneticSobolevSpace (hA : ContDiff ℝ 1 A)
    {u : L²} (hu : u ∈ printedMagneticSobolevSpace A) : u ∈ magneticSobolevSpace A := by
  obtain ⟨g, h, hg, hh, hv, hw⟩ := hu
  exact mem_magneticSobolevSpace_iff.2 ⟨⟨_, (hg 0).hasWeakMagneticDeriv hA.continuous (hv 0)⟩,
    ⟨_, (hg 1).hasWeakMagneticDeriv hA.continuous (hv 1)⟩,
    ⟨_, hasWeakMagneticLaplacian_of_hasWeakPartialDeriv hA hg hh hw⟩⟩

/-- The magnetic Sobolev space (2.3) as printed coincides with `magneticSobolevSpace A`, the domain
of `magneticHamiltonian A`, for every potential of class `C¹`: the clause of (2.3) that the weak
derivatives up to the second order exist follows from the other conditions. -/
theorem printedMagneticSobolevSpace_eq (hA : ContDiff ℝ 1 A) :
    printedMagneticSobolevSpace A = (magneticSobolevSpace A : Set L²) := by
  ext u
  refine ⟨mem_magneticSobolevSpace_of_mem_printedMagneticSobolevSpace hA, fun hu ↦ ?_⟩
  obtain ⟨g, h, hg, hh, -, -⟩ := exists_hasWeakPartialDeriv_of_mem_magneticSobolevSpace hA hu
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨w, hw⟩⟩ := mem_magneticSobolevSpace_iff.1 hu
  have hv : ∀ k : Fin 2, HasWeakMagneticDeriv A k u (![v₀, v₁] k) := by
    intro k
    fin_cases k
    · exact hv₀
    · exact hv₁
  have hu' : LocallyIntegrable (u : ℝ × ℝ → ℂ) volume := (hg 0).1
  have ha : ∀ j : Fin 2, Continuous fun x ↦ (planeComp j (A x) : ℂ) := fun j ↦
    continuous_planeComp_ofReal hA.continuous j
  have hc : ∀ j : Fin 2, Continuous fun x ↦ (planeComp j (partialDeriv j A x) : ℂ) := fun j ↦
    continuous_ofReal.comp ((planeComp j).continuous.comp
      (contDiff_partialDeriv (n := 0) hA j).continuous)
  refine ⟨g, h, hg, hh, fun j ↦ ?_, ?_⟩
  · -- the magnetic derivatives: `-i gⱼ - Aⱼ u = (-i ∂ⱼ - Aⱼ) u`
    have hae := (hg j).ae_eq ((hv j).hasWeakPartialDeriv hA.continuous)
    refine (Lp.memLp (![v₀, v₁] j)).ae_eq ?_
    filter_upwards [hae] with x hx
    rw [hx]
    linear_combination ((![v₀, v₁] j : L²) x + (planeComp j (A x) : ℂ) * u x) * I_sq
  · -- the magnetic Laplacian
    have hT : ∀ j : Fin 2, LocallyIntegrable (fun x ↦ 2 * I * (planeComp j (A x) : ℂ) * g j x +
        I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x)
        volume := fun j ↦
      (((hg j).2.1.continuous_mul (continuous_const.mul (ha j))).add
        (hu'.continuous_mul (continuous_const.mul (hc j)))).add (hu'.continuous_mul ((ha j).pow 2))
    have hLI : LocallyIntegrable (fun x ↦ -w x + ∑ j : Fin 2,
        (2 * I * (planeComp j (A x) : ℂ) * g j x +
          I * (planeComp j (partialDeriv j A x) : ℂ) * u x +
          (planeComp j (A x) : ℂ) ^ 2 * u x)) volume := by
      simp only [Fin.sum_univ_two]
      exact ((Lp.memLp w).locallyIntegrable one_le_two).neg.add ((hT 0).add (hT 1))
    have hsum : (fun x ↦ h 0 0 x + h 1 1 x) =ᵐ[volume] fun x ↦ -w x + ∑ j : Fin 2,
        (2 * I * (planeComp j (A x) : ℂ) * g j x +
          I * (planeComp j (partialDeriv j A x) : ℂ) * u x +
          (planeComp j (A x) : ℂ) ^ 2 * u x) := by
      refine ae_eq_of_forall_integral_mul_eq ((hh 0 0).2.1.add (hh 1 1).2.1) hLI
        fun φ hφ hφc ↦ ?_
      have eΔ := integral_laplacian_mul_eq_of_hasWeakMagneticLaplacian hA hg hw
        (hφ.of_le (by simp)) hφc
      have ed : ∀ j : Fin 2,
          ∫ x, partialDeriv j (partialDeriv j φ) x * u x = ∫ x, φ x * h j j x := by
        intro j
        rw [(hg j).2.2 _ (contDiff_infty_partialDeriv hφ j) (hasCompactSupport_partialDeriv hφc j),
          (hh j j).2.2 φ hφ hφc, neg_neg]
      have i₀ : Integrable (fun x ↦ φ x * h 0 0 x) :=
        integrable_mul_of_locallyIntegrable hφ.continuous hφc (hh 0 0).2.1
      have i₁ : Integrable (fun x ↦ φ x * h 1 1 x) :=
        integrable_mul_of_locallyIntegrable hφ.continuous hφc (hh 1 1).2.1
      have iL : ∀ j : Fin 2, Integrable (fun x ↦ partialDeriv j (partialDeriv j φ) x * u x) :=
        fun j ↦ integrable_mul_of_locallyIntegrable
          (contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hφ j) j).continuous
          (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφc j) j) hu'
      rw [show (fun x ↦ φ x * (h 0 0 x + h 1 1 x)) =
          fun x ↦ φ x * h 0 0 x + φ x * h 1 1 x from funext fun x ↦ mul_add _ _ _,
        integral_add i₀ i₁, ← ed 0, ← ed 1, ← integral_add (iL 0) (iL 1), ← eΔ]
      congr 1
      funext x
      rw [Fin.sum_univ_two, add_mul]
    refine (Lp.memLp w).ae_eq ?_
    filter_upwards [hsum] with x hx
    simp only [Fin.sum_univ_two] at hx ⊢
    linear_combination hx

/-- The domain of `magneticHamiltonian A` is the magnetic Sobolev space (2.3) as printed, for every
potential of class `C¹`. -/
theorem magneticHamiltonian_domain_eq_printedMagneticSobolevSpace (hA : ContDiff ℝ 1 A) :
    ((magneticHamiltonian A).domain : Set L²) = printedMagneticSobolevSpace A := by
  rw [magneticHamiltonian_domain, printedMagneticSobolevSpace_eq hA]

end Printed

end EnhancedAreaLaws
