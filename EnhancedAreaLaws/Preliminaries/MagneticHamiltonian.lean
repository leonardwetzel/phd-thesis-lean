/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Preliminaries.LandauHamiltonian
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum

/-!
# The magnetic Schrödinger operator on `L²(ℝ²)` (thesis, Sections 2.1.1 and 2.1.2)

For a vector potential `A : ℝ² → ℝ²`, the magnetic Schrödinger operator `H_A = (-i ∇ - A)²` of
equation (2.1) is a partially defined operator on `L²(ℝ²)`. Its domain is the magnetic Sobolev
space (2.3) of all `u ∈ L²(ℝ²)` such that `(-i ∂₁ - A₁) u`, `(-i ∂₂ - A₂) u` and `(-i ∇ - A)² u`,
taken in the sense of distributions, belong to `L²(ℝ²)`. We define this space and the operator
`H_A`. For potentials of class `C¹` we show that `H_A` acts on test functions as the differential
expression, that it is symmetric on test functions and that it is densely defined. We prove the
gauge covariance (2.5), in the corrected form `U_φ* H_A U_φ = H_{A - ∇φ}` of the erratum, and the
Poincaré lemma (2.6) in the plane. Consequently, potentials of class `C¹` with the same curl give
unitarily equivalent operators; in particular, the operators in the Landau gauge and in the
symmetric gauge are unitarily equivalent.

## Main definitions

* `EnhancedAreaLaws.partialDeriv j u`: the partial derivative `∂ⱼ u`.
* `EnhancedAreaLaws.grad φ`: the gradient `∇φ` of a real function on the plane.
* `EnhancedAreaLaws.magneticDeriv A j φ`, `EnhancedAreaLaws.magneticLaplacian A φ`: the
  differential expressions `(-i ∂ⱼ - Aⱼ) φ` and `(-i ∇ - A)² φ`.
* `EnhancedAreaLaws.HasWeakMagneticDeriv A j u v`,
  `EnhancedAreaLaws.HasWeakMagneticLaplacian A u w`: `v = (-i ∂ⱼ - Aⱼ) u` and
  `w = (-i ∇ - A)² u` in the sense of distributions.
* `EnhancedAreaLaws.magneticSobolevSpace A`: the magnetic Sobolev space (2.3).
* `EnhancedAreaLaws.magneticHamiltonian A`: the operator `H_A` with domain (2.3).
* `EnhancedAreaLaws.gaugeUnitary φ`: the gauge transformation `U_φ f = e^{iφ} f` of (2.4).

## Main statements

* `EnhancedAreaLaws.magneticLaplacian_landauGauge`: in the Landau gauge, `(-i ∇ - A)²` is the
  differential expression `landauGaugeOp` of equation (2.12).
* `EnhancedAreaLaws.mem_graph_magneticHamiltonian_iff`: the graph of `H_A` in terms of the weak
  formulation.
* `EnhancedAreaLaws.magneticHamiltonian_toLp`,
  `EnhancedAreaLaws.inner_toLp_magneticLaplacian_toLp`,
  `EnhancedAreaLaws.inner_toLp_magneticLaplacian`, `EnhancedAreaLaws.dense_magneticSobolevSpace`:
  for potentials of class `C¹`, test functions belong to the domain of `H_A`, where `H_A` acts as
  the differential expression; `H_A` is symmetric on test functions, `⟪H_A φ, u⟫ = ⟪φ, H_A u⟫`
  for test functions `φ` and all `u` in the domain, and the domain is dense.
* `EnhancedAreaLaws.magneticHamiltonian_conj_gaugeUnitary_symm`: the gauge covariance
  `U_φ* H_A U_φ = H_{A - ∇φ}`, including domains (equation (2.5′) of the erratum).
* `EnhancedAreaLaws.magneticHamiltonian_landauGauge_conj_gaugeUnitary_symm`:
  `U_φ* H_{A_L} U_φ = H_{A_s}` for the function `φ` of equation (2.9).
* `EnhancedAreaLaws.exists_contDiff_sub_eq_grad_of_curl_eq`: the Poincaré lemma (2.6) in the
  plane.
* `EnhancedAreaLaws.exists_magneticHamiltonian_conj_eq_of_curl_eq`: potentials of class `C¹` with
  the same curl give unitarily equivalent operators.

## Implementation notes

* The plane is `ℝ × ℝ`. Indices `j : Fin 2` start at `0`, so `j = 0` and `j = 1` belong to the
  coordinates `x₁` and `x₂` of the thesis. Partial derivatives are defined with the Fréchet
  derivative; for differentiable functions they agree with the derivatives of one variable used in
  `LandauHamiltonian.lean`, see `partialDeriv_zero_eq_deriv` and `partialDeriv_one_eq_deriv`.
* Test functions are functions `ℝ × ℝ → ℂ` of class `C²` with compact support. For potentials of
  class `C¹`, smooth test functions would give the same notions (by mollification), but test
  functions of class `C²` are stable under multiplication by `e^{iφ}` for a gauge function `φ` of
  class `C²`, which is what the Poincaré lemma provides for potentials of class `C¹`.
* The weak formulations use that the formal operators are symmetric: `v = (-i ∂ⱼ - Aⱼ) u` means
  `∫ conj ((-i ∂ⱼ - Aⱼ) φ) u = ∫ conj φ v` for all test functions `φ`. For an arbitrary potential
  we also require that the integrand on the left is integrable (for the magnetic derivatives this
  says that `Aⱼ u` is locally integrable); this makes the magnetic Sobolev space a linear subspace
  for every `A`. For continuous potentials (for the Laplacian, potentials of class `C¹`) the
  integrability is automatic, see `hasWeakMagneticDeriv_iff` and `hasWeakMagneticLaplacian_iff`.
* In (2.3) the thesis also asks for the existence of the weak derivatives of `u` up to second
  order. They are not part of the definition here; for potentials of class `C¹` they follow from
  the other conditions by interior elliptic regularity, so that the space (2.3) as printed is the
  same (`printedMagneticSobolevSpace_eq` in `MagneticSobolevRegularity.lean`).
* `gaugeUnitary φ` is defined for every function `φ : ℝ × ℝ → ℝ`; it is the identity if `φ` is not
  measurable.
* The thesis prints (2.5) as `U_φ* H_A U_φ = H_{A + ∇φ}`; the erratum corrects this to
  `U_φ* H_A U_φ = H_{A - ∇φ}`. The symmetric gauge is used with the corrected sign (2.7′), see
  `LandauHamiltonian.lean`.
* The self-adjointness of `H_A` (Proposition 2.1.1 of the thesis) is not proved here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

namespace EnhancedAreaLaws

/-- The Hilbert space `L²(ℝ²)` of the thesis. -/
local notation "L²" => Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-! ### Partial derivatives on the plane -/

/-- The standard basis vectors `(1, 0)` (for `j = 0`) and `(0, 1)` (for `j = 1`) of the plane. -/
def planeBasis (j : Fin 2) : ℝ × ℝ :=
  ![(1, 0), (0, 1)] j

/-- The first standard basis vector is `(1, 0)`. -/
@[simp]
theorem planeBasis_zero : planeBasis 0 = (1, 0) :=
  rfl

/-- The second standard basis vector is `(0, 1)`. -/
@[simp]
theorem planeBasis_one : planeBasis 1 = (0, 1) :=
  rfl

/-- The coordinate functionals `p ↦ p.1` (for `j = 0`) and `p ↦ p.2` (for `j = 1`) of the plane;
`planeComp j (A x)` is the component `Aⱼ (x)` of a vector field `A`. -/
def planeComp (j : Fin 2) : ℝ × ℝ →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j

/-- The first coordinate functional is `p ↦ p.1`. -/
@[simp]
theorem planeComp_zero_apply (p : ℝ × ℝ) : planeComp 0 p = p.1 :=
  rfl

/-- The second coordinate functional is `p ↦ p.2`. -/
@[simp]
theorem planeComp_one_apply (p : ℝ × ℝ) : planeComp 1 p = p.2 :=
  rfl

section PartialDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂ⱼ u (x) = Du (x) eⱼ` of a function `u` on the plane, in terms of the
Fréchet derivative `Du`. For `j = 0` and `j = 1` this is the derivative with respect to the first
and the second coordinate. As usual in mathlib, it is `0` where `u` is not differentiable. -/
def partialDeriv (j : Fin 2) (u : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  fderiv ℝ u x (planeBasis j)

/-- `∂₁ u (x)` is the derivative of `s ↦ u (s, x₂)` at `x₁`. -/
theorem hasDerivAt_partialDeriv_zero {u : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) : HasDerivAt (fun s ↦ u (s, x.2)) (partialDeriv 0 u x) x.1 := by
  have h : HasDerivAt (fun s : ℝ ↦ (s, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact hu.hasFDerivAt.comp_hasDerivAt x.1 h

/-- `∂₂ u (x)` is the derivative of `s ↦ u (x₁, s)` at `x₂`. -/
theorem hasDerivAt_partialDeriv_one {u : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) : HasDerivAt (fun s ↦ u (x.1, s)) (partialDeriv 1 u x) x.2 := by
  have h : HasDerivAt (fun s : ℝ ↦ (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact hu.hasFDerivAt.comp_hasDerivAt x.2 h

/-- For differentiable functions, `partialDeriv 0` is the derivative in the first variable used in
`LandauHamiltonian.lean`. -/
theorem partialDeriv_zero_eq_deriv {u : ℝ × ℝ → F} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) :
    partialDeriv 0 u x = deriv (fun s ↦ u (s, x.2)) x.1 :=
  (hasDerivAt_partialDeriv_zero hu).deriv.symm

/-- For differentiable functions, `partialDeriv 1` is the derivative in the second variable used
in `LandauHamiltonian.lean`. -/
theorem partialDeriv_one_eq_deriv {u : ℝ × ℝ → F} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) :
    partialDeriv 1 u x = deriv (fun s ↦ u (x.1, s)) x.2 :=
  (hasDerivAt_partialDeriv_one hu).deriv.symm

/-- The partial derivatives of a function of class `C^(n+1)` are of class `Cⁿ`. -/
theorem contDiff_partialDeriv {n : WithTop ℕ∞} {u : ℝ × ℝ → F} (hu : ContDiff ℝ (n + 1) u)
    (j : Fin 2) : ContDiff ℝ n (partialDeriv j u) :=
  (hu.fderiv_right le_rfl).clm_apply contDiff_const

/-- The partial derivatives of a function with compact support have compact support. -/
theorem hasCompactSupport_partialDeriv {u : ℝ × ℝ → F} (hu : HasCompactSupport u) (j : Fin 2) :
    HasCompactSupport (partialDeriv j u) :=
  hu.fderiv_apply ℝ (planeBasis j)

/-- For functions of class `C²`, `∂₁ ∂₁ u` is the second derivative in the first variable. -/
theorem partialDeriv_zero_partialDeriv_zero {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u)
    (x : ℝ × ℝ) :
    partialDeriv 0 (partialDeriv 0 u) x = iteratedDeriv 2 (fun s ↦ u (s, x.2)) x.1 := by
  have hd : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hd' : Differentiable ℝ (partialDeriv 0 u) :=
    (contDiff_partialDeriv (n := 1) hu 0).differentiable one_ne_zero
  have h : deriv (fun s ↦ u (s, x.2)) = fun s ↦ partialDeriv 0 u (s, x.2) :=
    funext fun s ↦ (partialDeriv_zero_eq_deriv (x := (s, x.2)) (hd _)).symm
  rw [iteratedDeriv_succ, iteratedDeriv_one, h]
  exact partialDeriv_zero_eq_deriv (hd' x)

/-- For functions of class `C²`, `∂₂ ∂₂ u` is the second derivative in the second variable. -/
theorem partialDeriv_one_partialDeriv_one {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u)
    (x : ℝ × ℝ) :
    partialDeriv 1 (partialDeriv 1 u) x = iteratedDeriv 2 (fun s ↦ u (x.1, s)) x.2 := by
  have hd : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hd' : Differentiable ℝ (partialDeriv 1 u) :=
    (contDiff_partialDeriv (n := 1) hu 1).differentiable one_ne_zero
  have h : deriv (fun s ↦ u (x.1, s)) = fun s ↦ partialDeriv 1 u (x.1, s) :=
    funext fun s ↦ (partialDeriv_one_eq_deriv (x := (x.1, s)) (hd _)).symm
  rw [iteratedDeriv_succ, iteratedDeriv_one, h]
  exact partialDeriv_one_eq_deriv (hd' x)

end PartialDeriv

/-- Second partial derivatives in terms of the second Fréchet derivative:
`∂ₖ ∂ⱼ φ (x) = D²φ (x) eₖ eⱼ`. -/
theorem partialDeriv_partialDeriv {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ (fderiv ℝ φ) x) (j k : Fin 2) :
    partialDeriv k (partialDeriv j φ) x =
      fderiv ℝ (fderiv ℝ φ) x (planeBasis k) (planeBasis j) := by
  have h := hφ.hasFDerivAt.clm_apply (hasFDerivAt_const (planeBasis j) x)
  rw [partialDeriv, show partialDeriv j φ = fun y ↦ fderiv ℝ φ y (planeBasis j) from rfl,
    h.fderiv]
  simp

/-- The curl `∂₁ A₂ - ∂₂ A₁` of equation (2.2) in terms of `partialDeriv`, for vector fields which
are differentiable at the point. -/
theorem curl_eq_partialDeriv {A : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} (hA : DifferentiableAt ℝ A x) :
    curl A x = (partialDeriv 0 A x).2 - (partialDeriv 1 A x).1 := by
  have h₁ : HasDerivAt (fun s ↦ (A (s, x.2)).2) (partialDeriv 0 A x).2 x.1 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x.1
      (hasDerivAt_partialDeriv_zero hA)
  have h₂ : HasDerivAt (fun s ↦ (A (x.1, s)).1) (partialDeriv 1 A x).1 x.2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x.2
      (hasDerivAt_partialDeriv_one hA)
  rw [curl, h₁.deriv, h₂.deriv]

/-- The gradient `∇φ = (∂₁ φ, ∂₂ φ)` of a real function `φ` on the plane. -/
def grad (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (partialDeriv 0 φ x, partialDeriv 1 φ x)

/-- The components of the gradient are the partial derivatives. -/
theorem planeComp_grad (φ : ℝ × ℝ → ℝ) (j : Fin 2) (x : ℝ × ℝ) :
    planeComp j (grad φ x) = partialDeriv j φ x := by
  fin_cases j <;> rfl

/-- `∇(-φ) = -∇φ`. -/
theorem grad_neg (φ : ℝ × ℝ → ℝ) : grad (-φ) = -grad φ := by
  funext x
  simp only [grad, partialDeriv, fderiv_neg, Pi.neg_apply, neg_apply, Prod.neg_mk]

/-- The gradient of a function of class `C^(n+1)` is of class `Cⁿ`. -/
theorem contDiff_grad {n : WithTop ℕ∞} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (n + 1) φ) :
    ContDiff ℝ n (grad φ) :=
  (contDiff_partialDeriv hφ 0).prodMk (contDiff_partialDeriv hφ 1)

/-- A gradient field has curl zero: `curl ∇φ = 0` for `φ` of class `C²`. -/
theorem curl_grad {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ × ℝ) : curl (grad φ) x = 0 := by
  have hd₀ : Differentiable ℝ (partialDeriv 0 φ) :=
    (contDiff_partialDeriv (n := 1) hφ 0).differentiable one_ne_zero
  have hd₁ : Differentiable ℝ (partialDeriv 1 φ) :=
    (contDiff_partialDeriv (n := 1) hφ 1).differentiable one_ne_zero
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hg : HasFDerivAt (grad φ) ((fderiv ℝ (partialDeriv 0 φ) x).prod
      (fderiv ℝ (partialDeriv 1 φ) x)) x :=
    (hd₀ x).hasFDerivAt.prodMk (hd₁ x).hasFDerivAt
  rw [curl_eq_partialDeriv hg.differentiableAt]
  have e₀ : (partialDeriv 0 (grad φ) x).2 = partialDeriv 0 (partialDeriv 1 φ) x := by
    rw [partialDeriv, hg.fderiv]
    rfl
  have e₁ : (partialDeriv 1 (grad φ) x).1 = partialDeriv 1 (partialDeriv 0 φ) x := by
    rw [partialDeriv, hg.fderiv]
    rfl
  rw [e₀, e₁, partialDeriv_partialDeriv hdd, partialDeriv_partialDeriv hdd,
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (planeBasis 0) (planeBasis 1), sub_self]

/-- A gauge transformation does not change the magnetic field: `curl (A - ∇φ) = curl A` for `φ` of
class `C²`. -/
theorem curl_sub_grad {A : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hA : DifferentiableAt ℝ A x) (hφ : ContDiff ℝ 2 φ) : curl (A - grad φ) x = curl A x := by
  have hg : DifferentiableAt ℝ (grad φ) x :=
    (contDiff_grad (n := 1) hφ).differentiable one_ne_zero x
  have h := curl_grad hφ x
  rw [curl_eq_partialDeriv hg] at h
  rw [curl_eq_partialDeriv (hA.sub hg), curl_eq_partialDeriv hA]
  simp only [partialDeriv, fderiv_sub hA hg, sub_apply, Prod.fst_sub, Prod.snd_sub] at h ⊢
  linarith

/-! ### The magnetic derivatives as differential expressions -/

/-- The magnetic derivative `(-i ∂ⱼ - Aⱼ) φ` of a function `φ` on the plane, for a vector
potential `A`; for `j = 0` and `j = 1` these are the two components of `(-i ∇ - A) φ`. -/
def magneticDeriv (A : ℝ × ℝ → ℝ × ℝ) (j : Fin 2) (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  -I * partialDeriv j φ x - (planeComp j (A x) : ℂ) * φ x

/-- The magnetic Laplacian `(-i ∇ - A)² φ = D₁ (D₁ φ) + D₂ (D₂ φ)` with `Dⱼ = -i ∂ⱼ - Aⱼ`, the
differential expression of equation (2.1). -/
def magneticLaplacian (A : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  magneticDeriv A 0 (magneticDeriv A 0 φ) x + magneticDeriv A 1 (magneticDeriv A 1 φ) x

section Computations

variable {A : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℂ} {x : ℝ × ℝ}

/-- The partial derivatives of `Dⱼ u = -i ∂ⱼ u - Aⱼ u`. -/
theorem partialDeriv_magneticDeriv (j k : Fin 2) (hA : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (partialDeriv j u) x) :
    partialDeriv k (magneticDeriv A j u) x =
      -I * partialDeriv k (partialDeriv j u) x - (planeComp j (partialDeriv k A x) : ℂ) * u x -
        (planeComp j (A x) : ℂ) * partialDeriv k u x := by
  have h₂ : HasFDerivAt (fun y ↦ (planeComp j (A y) : ℂ))
      (ofRealCLM.comp ((planeComp j).comp (fderiv ℝ A x))) x :=
    ofRealCLM.hasFDerivAt.comp x ((planeComp j).hasFDerivAt.comp x hA.hasFDerivAt)
  have h₃ : HasFDerivAt (magneticDeriv A j u)
      ((-I) • fderiv ℝ (partialDeriv j u) x - ((planeComp j (A x) : ℂ) • fderiv ℝ u x +
        u x • ofRealCLM.comp ((planeComp j).comp (fderiv ℝ A x)))) x :=
    (hu'.hasFDerivAt.const_mul (-I)).sub (h₂.mul hu.hasFDerivAt)
  rw [partialDeriv, h₃.fderiv]
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    smul_eq_mul]
  rw [partialDeriv, partialDeriv, partialDeriv]
  ring

/-- The expanded form `Dⱼ (Dⱼ u) = -∂ⱼ² u + 2 i Aⱼ ∂ⱼ u + i (∂ⱼ Aⱼ) u + Aⱼ² u`. -/
theorem magneticDeriv_magneticDeriv (j : Fin 2) (hA : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (partialDeriv j u) x) :
    magneticDeriv A j (magneticDeriv A j u) x =
      -partialDeriv j (partialDeriv j u) x +
        2 * I * (planeComp j (A x) : ℂ) * partialDeriv j u x +
        I * (planeComp j (partialDeriv j A x) : ℂ) * u x + (planeComp j (A x) : ℂ) ^ 2 * u x := by
  rw [magneticDeriv, partialDeriv_magneticDeriv j j hA hu hu', magneticDeriv]
  linear_combination (partialDeriv j (partialDeriv j u) x) * I_sq

/-- The derivative of the Landau gauge `A_L (x) = (0, B x₁)`. -/
theorem hasFDerivAt_landauGauge (B : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (landauGauge B) ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (B • ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
  (hasFDerivAt_const 0 x).prodMk (hasFDerivAt_fst.const_mul B)

/-- The Landau gauge is smooth. -/
theorem contDiff_landauGauge (B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (landauGauge B) := by
  unfold landauGauge
  fun_prop

/-- The symmetric gauge is smooth. -/
theorem contDiff_symmetricGauge (B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (symmetricGauge B) := by
  unfold symmetricGauge
  fun_prop

/-- In the Landau gauge, the magnetic Laplacian `(-i ∇ - A_L)²` is the differential expression
`landauGaugeOp` of equation (2.12), for functions of class `C²`. -/
theorem magneticLaplacian_landauGauge (B : ℝ) (hu : ContDiff ℝ 2 u) (x : ℝ × ℝ) :
    magneticLaplacian (landauGauge B) u x = landauGaugeOp B u x := by
  have hA : DifferentiableAt ℝ (landauGauge B) x := (hasFDerivAt_landauGauge B x).differentiableAt
  have hd : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hd₀ : Differentiable ℝ (partialDeriv 0 u) :=
    (contDiff_partialDeriv (n := 1) hu 0).differentiable one_ne_zero
  have hd₁ : Differentiable ℝ (partialDeriv 1 u) :=
    (contDiff_partialDeriv (n := 1) hu 1).differentiable one_ne_zero
  have h₀ : planeComp 0 (partialDeriv 0 (landauGauge B) x) = 0 := by
    simp [partialDeriv, (hasFDerivAt_landauGauge B x).fderiv]
  have h₁ : planeComp 1 (partialDeriv 1 (landauGauge B) x) = 0 := by
    simp [partialDeriv, (hasFDerivAt_landauGauge B x).fderiv]
  rw [magneticLaplacian, magneticDeriv_magneticDeriv 0 hA (hd x) (hd₀ x),
    magneticDeriv_magneticDeriv 1 hA (hd x) (hd₁ x), partialDeriv_zero_partialDeriv_zero hu,
    partialDeriv_one_partialDeriv_one hu, partialDeriv_one_eq_deriv (hd x), landauGaugeOp, h₀, h₁]
  simp only [planeComp_zero_apply, planeComp_one_apply, landauGauge]
  push_cast
  ring

/-- For continuous `A` and `u` of class `C¹`, `(-i ∂ⱼ - Aⱼ) u` is continuous. -/
theorem continuous_magneticDeriv (hA : Continuous A) (hu : ContDiff ℝ 1 u) (j : Fin 2) :
    Continuous (magneticDeriv A j u) :=
  (continuous_const.mul ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)).sub
    ((continuous_ofReal.comp ((planeComp j).continuous.comp hA)).mul hu.continuous)

/-- For `A` of class `Cⁿ` and `u` of class `C^(n+1)`, `(-i ∂ⱼ - Aⱼ) u` is of class `Cⁿ`. -/
theorem contDiff_magneticDeriv {n : WithTop ℕ∞} (hA : ContDiff ℝ n A)
    (hu : ContDiff ℝ (n + 1) u) (j : Fin 2) : ContDiff ℝ n (magneticDeriv A j u) :=
  (contDiff_const.mul (contDiff_partialDeriv hu j)).sub
    ((ofRealCLM.contDiff.comp ((planeComp j).contDiff.comp hA)).mul hu.of_succ)

/-- For differentiable `A` and `u` of class `C²`, `(-i ∂ⱼ - Aⱼ) u` is differentiable. -/
theorem differentiable_magneticDeriv (hA : Differentiable ℝ A) (hu : ContDiff ℝ 2 u)
    (j : Fin 2) : Differentiable ℝ (magneticDeriv A j u) :=
  ((differentiable_const (-I)).mul
      ((contDiff_partialDeriv (n := 1) hu j).differentiable one_ne_zero)).sub
    ((ofRealCLM.differentiable.comp ((planeComp j).differentiable.comp hA)).mul
      (hu.differentiable two_ne_zero))

/-- If `u` has compact support, then so has `(-i ∂ⱼ - Aⱼ) u`. -/
theorem hasCompactSupport_magneticDeriv (hu : HasCompactSupport u) (A : ℝ × ℝ → ℝ × ℝ)
    (j : Fin 2) : HasCompactSupport (magneticDeriv A j u) :=
  (hasCompactSupport_partialDeriv hu j).mul_left.sub hu.mul_left

/-- For `A` of class `C¹` and `u` of class `C²`, `(-i ∇ - A)² u` is continuous. -/
theorem continuous_magneticLaplacian (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) :
    Continuous (magneticLaplacian A u) :=
  (continuous_magneticDeriv hA.continuous (contDiff_magneticDeriv (n := 1) hA hu 0) 0).add
    (continuous_magneticDeriv hA.continuous (contDiff_magneticDeriv (n := 1) hA hu 1) 1)

/-- If `u` has compact support, then so has `(-i ∇ - A)² u`. -/
theorem hasCompactSupport_magneticLaplacian (hu : HasCompactSupport u) (A : ℝ × ℝ → ℝ × ℝ) :
    HasCompactSupport (magneticLaplacian A u) :=
  (hasCompactSupport_magneticDeriv (hasCompactSupport_magneticDeriv hu A 0) A 0).add
    (hasCompactSupport_magneticDeriv (hasCompactSupport_magneticDeriv hu A 1) A 1)

end Computations

/-! ### Weak magnetic derivatives -/

section Weak

/-- The common shape of the weak formulations: `v` is the image of `u` under the formal operator
`P`, tested against test functions and using that `P` is formally symmetric. -/
private def WeakRel (P : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ) (u v : L²) : Prop :=
  ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    Integrable (fun x ↦ conj (P φ x) * u x) ∧ ∫ x, conj (P φ x) * u x = ∫ x, conj (φ x) * v x

private theorem integrable_conj_mul_of_memLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) (v : L²) :
    Integrable (fun x ↦ conj (f x) * v x) := by
  have hf' : MemLp (fun x ↦ conj (f x)) 2 volume :=
    hf.congr_norm (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (RCLike.norm_conj (f x)).symm)
  exact hf'.integrable_mul (Lp.memLp v)

private theorem integrable_conj_mul_of_continuous {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (v : L²) : Integrable (fun x ↦ conj (f x) * v x) :=
  integrable_conj_mul_of_memLp (hf.memLp_of_hasCompactSupport hfc) v

private theorem WeakRel.add {P : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ} {u u' v v' : L²} (h : WeakRel P u v)
    (h' : WeakRel P u' v') : WeakRel P (u + u') (v + v') := by
  intro φ hφ hφc
  obtain ⟨hi, he⟩ := h φ hφ hφc
  obtain ⟨hi', he'⟩ := h' φ hφ hφc
  have e₁ : (fun x ↦ conj (P φ x) * (u + u') x) =ᵐ[volume]
      fun x ↦ conj (P φ x) * u x + conj (P φ x) * u' x := by
    filter_upwards [Lp.coeFn_add u u'] with x hx
    rw [hx, Pi.add_apply, mul_add]
  have e₂ : (fun x ↦ conj (φ x) * (v + v') x) =ᵐ[volume]
      fun x ↦ conj (φ x) * v x + conj (φ x) * v' x := by
    filter_upwards [Lp.coeFn_add v v'] with x hx
    rw [hx, Pi.add_apply, mul_add]
  refine ⟨(hi.add hi').congr e₁.symm, ?_⟩
  rw [integral_congr_ae e₁, integral_congr_ae e₂, integral_add hi hi',
    integral_add (integrable_conj_mul_of_continuous hφ.continuous hφc v)
      (integrable_conj_mul_of_continuous hφ.continuous hφc v'), he, he']

private theorem WeakRel.smul {P : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ} {u v : L²} (h : WeakRel P u v)
    (c : ℂ) : WeakRel P (c • u) (c • v) := by
  intro φ hφ hφc
  obtain ⟨hi, he⟩ := h φ hφ hφc
  have e₁ : (fun x ↦ conj (P φ x) * (c • u) x) =ᵐ[volume]
      fun x ↦ c * (conj (P φ x) * u x) := by
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  have e₂ : (fun x ↦ conj (φ x) * (c • v) x) =ᵐ[volume] fun x ↦ c * (conj (φ x) * v x) := by
    filter_upwards [Lp.coeFn_smul c v] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨(hi.const_mul c).congr e₁.symm, ?_⟩
  rw [integral_congr_ae e₁, integral_congr_ae e₂, integral_const_mul, integral_const_mul, he]

private theorem weakRel_zero (P : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ) : WeakRel P 0 0 := by
  intro φ _ _
  have e : ∀ f : ℝ × ℝ → ℂ, (fun x ↦ f x * (0 : L²) x) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    intro f
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  exact ⟨(integrable_zero _ _ _).congr (e _).symm,
    by rw [integral_congr_ae (e _), integral_congr_ae (e _)]⟩

/-- A function in `L²(ℝ²)` is determined by its integrals against test functions (the
fundamental lemma of the calculus of variations). -/
private theorem eq_of_forall_integral_conj_mul_eq {v v' : L²}
    (h : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, conj (φ x) * v x = ∫ x, conj (φ x) * v' x) : v = v' := by
  refine Lp.ext (ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp v).locallyIntegrable one_le_two)
    ((Lp.memLp v').locallyIntegrable one_le_two) fun g hg hgc ↦ ?_)
  have := h (fun x ↦ (g x : ℂ)) (ofRealCLM.contDiff.comp (hg.of_le (by norm_num)))
    (hgc.comp_left ofReal_zero)
  simpa only [conj_ofReal, real_smul] using this

private theorem WeakRel.unique {P : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ} {u v v' : L²} (h : WeakRel P u v)
    (h' : WeakRel P u v') : v = v' :=
  eq_of_forall_integral_conj_mul_eq fun φ hφ hφc ↦ (h φ hφ hφc).2.symm.trans (h' φ hφ hφc).2

/-- `HasWeakMagneticDeriv A j u v`: the function `v ∈ L²(ℝ²)` is the magnetic derivative
`(-i ∂ⱼ - Aⱼ) u` of `u ∈ L²(ℝ²)` in the sense of distributions, that is,
`∫ conj ((-i ∂ⱼ - Aⱼ) φ) u = ∫ conj φ v` for all test functions `φ` (of class `C²` with compact
support). The integrand on the left is required to be integrable; this is automatic for
continuous `A`, see `hasWeakMagneticDeriv_iff`. -/
def HasWeakMagneticDeriv (A : ℝ × ℝ → ℝ × ℝ) (j : Fin 2) (u v : L²) : Prop :=
  ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    Integrable (fun x ↦ conj (magneticDeriv A j φ x) * u x) ∧
      ∫ x, conj (magneticDeriv A j φ x) * u x = ∫ x, conj (φ x) * v x

/-- `HasWeakMagneticLaplacian A u w`: the function `w ∈ L²(ℝ²)` is the magnetic Laplacian
`(-i ∇ - A)² u` of `u ∈ L²(ℝ²)` in the sense of distributions, that is,
`∫ conj ((-i ∇ - A)² φ) u = ∫ conj φ w` for all test functions `φ` (of class `C²` with compact
support). The integrand on the left is required to be integrable; this is automatic for `A` of
class `C¹`, see `hasWeakMagneticLaplacian_iff`. -/
def HasWeakMagneticLaplacian (A : ℝ × ℝ → ℝ × ℝ) (u w : L²) : Prop :=
  ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    Integrable (fun x ↦ conj (magneticLaplacian A φ x) * u x) ∧
      ∫ x, conj (magneticLaplacian A φ x) * u x = ∫ x, conj (φ x) * w x

variable {A : ℝ × ℝ → ℝ × ℝ} {j : Fin 2} {u u' v v' w w' : L²}

/-- Weak magnetic derivatives are additive. -/
theorem HasWeakMagneticDeriv.add (h : HasWeakMagneticDeriv A j u v)
    (h' : HasWeakMagneticDeriv A j u' v') : HasWeakMagneticDeriv A j (u + u') (v + v') :=
  WeakRel.add (P := magneticDeriv A j) h h'

/-- Weak magnetic derivatives are homogeneous. -/
theorem HasWeakMagneticDeriv.smul (h : HasWeakMagneticDeriv A j u v) (c : ℂ) :
    HasWeakMagneticDeriv A j (c • u) (c • v) :=
  WeakRel.smul (P := magneticDeriv A j) h c

/-- The weak magnetic derivative of `0` is `0`. -/
theorem hasWeakMagneticDeriv_zero (A : ℝ × ℝ → ℝ × ℝ) (j : Fin 2) :
    HasWeakMagneticDeriv A j 0 0 :=
  weakRel_zero (magneticDeriv A j)

/-- The weak magnetic derivative is unique. -/
theorem HasWeakMagneticDeriv.unique (h : HasWeakMagneticDeriv A j u v)
    (h' : HasWeakMagneticDeriv A j u v') : v = v' :=
  WeakRel.unique (P := magneticDeriv A j) h h'

/-- The weak magnetic Laplacian is additive. -/
theorem HasWeakMagneticLaplacian.add (h : HasWeakMagneticLaplacian A u w)
    (h' : HasWeakMagneticLaplacian A u' w') : HasWeakMagneticLaplacian A (u + u') (w + w') :=
  WeakRel.add (P := magneticLaplacian A) h h'

/-- The weak magnetic Laplacian is homogeneous. -/
theorem HasWeakMagneticLaplacian.smul (h : HasWeakMagneticLaplacian A u w) (c : ℂ) :
    HasWeakMagneticLaplacian A (c • u) (c • w) :=
  WeakRel.smul (P := magneticLaplacian A) h c

/-- The weak magnetic Laplacian of `0` is `0`. -/
theorem hasWeakMagneticLaplacian_zero (A : ℝ × ℝ → ℝ × ℝ) : HasWeakMagneticLaplacian A 0 0 :=
  weakRel_zero (magneticLaplacian A)

/-- The weak magnetic Laplacian is unique. -/
theorem HasWeakMagneticLaplacian.unique (h : HasWeakMagneticLaplacian A u w)
    (h' : HasWeakMagneticLaplacian A u w') : w = w' :=
  WeakRel.unique (P := magneticLaplacian A) h h'

end Weak

/-! ### The magnetic Sobolev space and the magnetic Schrödinger operator -/

/-- The magnetic Sobolev space of second order, equation (2.3): all `u ∈ L²(ℝ²)` such that
`(-i ∂₁ - A₁) u`, `(-i ∂₂ - A₂) u` and `(-i ∇ - A)² u`, taken in the sense of distributions,
belong to `L²(ℝ²)`. -/
def magneticSobolevSpace (A : ℝ × ℝ → ℝ × ℝ) : Submodule ℂ L² where
  carrier := {u | (∃ v, HasWeakMagneticDeriv A 0 u v) ∧ (∃ v, HasWeakMagneticDeriv A 1 u v) ∧
    ∃ w, HasWeakMagneticLaplacian A u w}
  add_mem' := fun ⟨⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, h₂⟩⟩ ⟨⟨_, h₀'⟩, ⟨_, h₁'⟩, ⟨_, h₂'⟩⟩ ↦
    ⟨⟨_, h₀.add h₀'⟩, ⟨_, h₁.add h₁'⟩, ⟨_, h₂.add h₂'⟩⟩
  zero_mem' := ⟨⟨0, hasWeakMagneticDeriv_zero A 0⟩, ⟨0, hasWeakMagneticDeriv_zero A 1⟩,
    ⟨0, hasWeakMagneticLaplacian_zero A⟩⟩
  smul_mem' := fun c _ ⟨⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦
    ⟨⟨_, h₀.smul c⟩, ⟨_, h₁.smul c⟩, ⟨_, h₂.smul c⟩⟩

section Operator

variable {A : ℝ × ℝ → ℝ × ℝ}

/-- Membership in the magnetic Sobolev space (2.3). -/
theorem mem_magneticSobolevSpace_iff {u : L²} :
    u ∈ magneticSobolevSpace A ↔ (∃ v, HasWeakMagneticDeriv A 0 u v) ∧
      (∃ v, HasWeakMagneticDeriv A 1 u v) ∧ ∃ w, HasWeakMagneticLaplacian A u w :=
  Iff.rfl

/-- The magnetic Schrödinger operator `H_A = (-i ∇ - A)²` of equation (2.1), as a partially
defined operator on `L²(ℝ²)` with the magnetic Sobolev space (2.3) as its domain. It maps `u` to
the weak magnetic Laplacian `(-i ∇ - A)² u`. -/
def magneticHamiltonian (A : ℝ × ℝ → ℝ × ℝ) : L² →ₗ.[ℂ] L² where
  domain := magneticSobolevSpace A
  toFun :=
    { toFun := fun u ↦ (mem_magneticSobolevSpace_iff.1 u.property).2.2.choose
      map_add' := fun u u' ↦
        (mem_magneticSobolevSpace_iff.1 (u + u').property).2.2.choose_spec.unique
          ((mem_magneticSobolevSpace_iff.1 u.property).2.2.choose_spec.add
            (mem_magneticSobolevSpace_iff.1 u'.property).2.2.choose_spec)
      map_smul' := fun c u ↦
        (mem_magneticSobolevSpace_iff.1 (c • u).property).2.2.choose_spec.unique
          ((mem_magneticSobolevSpace_iff.1 u.property).2.2.choose_spec.smul c) }

/-- The domain of `H_A` is the magnetic Sobolev space (2.3). -/
@[simp]
theorem magneticHamiltonian_domain (A : ℝ × ℝ → ℝ × ℝ) :
    (magneticHamiltonian A).domain = magneticSobolevSpace A :=
  rfl

/-- `H_A u` is the weak magnetic Laplacian of `u`. -/
theorem hasWeakMagneticLaplacian_magneticHamiltonian (u : (magneticHamiltonian A).domain) :
    HasWeakMagneticLaplacian A u (magneticHamiltonian A u) :=
  (mem_magneticSobolevSpace_iff.1 u.property).2.2.choose_spec

/-- If `w` is the weak magnetic Laplacian of `u`, then `H_A u = w`. -/
theorem magneticHamiltonian_apply {u : (magneticHamiltonian A).domain} {w : L²}
    (hw : HasWeakMagneticLaplacian A u w) : magneticHamiltonian A u = w :=
  (hasWeakMagneticLaplacian_magneticHamiltonian u).unique hw

/-- The graph of `H_A` consists of all pairs `(u, w)` such that `(-i ∂₁ - A₁) u` and
`(-i ∂₂ - A₂) u` belong to `L²(ℝ²)` and `w = (-i ∇ - A)² u`, all in the sense of distributions. -/
theorem mem_graph_magneticHamiltonian_iff {p : L² × L²} :
    p ∈ (magneticHamiltonian A).graph ↔ (∃ v, HasWeakMagneticDeriv A 0 p.1 v) ∧
      (∃ v, HasWeakMagneticDeriv A 1 p.1 v) ∧ HasWeakMagneticLaplacian A p.1 p.2 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u, hu₁, hu₂⟩
    have hm := mem_magneticSobolevSpace_iff.1 u.property
    rw [← hu₁, ← hu₂]
    exact ⟨hm.1, hm.2.1, hasWeakMagneticLaplacian_magneticHamiltonian u⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨⟨p.1, h₀, h₁, _, h₂⟩, rfl, magneticHamiltonian_apply h₂⟩

end Operator

/-! ### Potentials of class `C¹` -/

section Regular

variable {A : ℝ × ℝ → ℝ × ℝ}

private theorem fderiv_conj_apply (f : ℝ × ℝ → ℂ) (x v : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ conj (f y)) x v = conj (fderiv ℝ f x v) :=
  congrArg (· v) (conjCLE.comp_fderiv (f := f) (x := x))

private theorem integrable_mul_of_hasCompactSupport_left {F G : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hG : Continuous G) : Integrable (fun x ↦ F x * G x) :=
  (hF.mul hG).integrable_of_hasCompactSupport hFc.mul_right

/-- Integration by parts: `∫ conj (∂ⱼ f) g = -∫ conj f ∂ⱼ g` for `f` and `g` of class `C¹`, if `f`
has compact support. -/
theorem integral_conj_partialDeriv_mul {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f) (j : Fin 2) :
    ∫ x, conj (partialDeriv j f x) * g x = -∫ x, conj (f x) * partialDeriv j g x := by
  have hfd := hf.differentiable one_ne_zero
  have hgd := hg.differentiable one_ne_zero
  have hf' : Continuous (partialDeriv j f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous (partialDeriv j g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFc : HasCompactSupport (fun x ↦ conj (f x)) := hfc.comp_left (map_zero _)
  have hFc' : HasCompactSupport (fun x ↦ conj (partialDeriv j f x)) :=
    (hasCompactSupport_partialDeriv hfc j).comp_left (map_zero _)
  have i₀ : Integrable (fun x ↦ fderiv ℝ (fun y ↦ conj (f y)) x (planeBasis j) * g x) := by
    simp only [fderiv_conj_apply]
    exact integrable_mul_of_hasCompactSupport_left (continuous_conj.comp hf') hFc' hg.continuous
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) i₀
    (integrable_mul_of_hasCompactSupport_left (continuous_conj.comp hf.continuous) hFc hg')
    (integrable_mul_of_hasCompactSupport_left (continuous_conj.comp hf.continuous) hFc
      hg.continuous)
    (fun x _ ↦ (conjCLE.hasFDerivAt.comp x (hfd x).hasFDerivAt).differentiableAt)
    (fun x _ ↦ hgd x)
  simp only [fderiv_conj_apply] at key
  change ∫ x, conj (f x) * partialDeriv j g x = -∫ x, conj (partialDeriv j f x) * g x at key
  rw [key, neg_neg]

/-- The magnetic derivative `-i ∂ⱼ - Aⱼ` is formally symmetric:
`∫ conj ((-i ∂ⱼ - Aⱼ) f) g = ∫ conj f ((-i ∂ⱼ - Aⱼ) g)` for `f` and `g` of class `C¹`, if `f` has
compact support. -/
theorem integral_conj_magneticDeriv_mul (hA : Continuous A) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f) (j : Fin 2) :
    ∫ x, conj (magneticDeriv A j f x) * g x = ∫ x, conj (f x) * magneticDeriv A j g x := by
  set a : ℝ × ℝ → ℂ := fun x ↦ (planeComp j (A x) : ℂ) with ha_def
  have ha : Continuous a := continuous_ofReal.comp ((planeComp j).continuous.comp hA)
  have hf' : Continuous (partialDeriv j f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous (partialDeriv j g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFc : HasCompactSupport (fun x ↦ conj (f x)) := hfc.comp_left (map_zero _)
  have hFc' : HasCompactSupport (fun x ↦ conj (partialDeriv j f x)) :=
    (hasCompactSupport_partialDeriv hfc j).comp_left (map_zero _)
  have i₁ : Integrable (fun x ↦ conj (partialDeriv j f x) * g x) :=
    integrable_mul_of_hasCompactSupport_left (continuous_conj.comp hf') hFc' hg.continuous
  have i₂ : Integrable (fun x ↦ conj (f x) * partialDeriv j g x) :=
    integrable_mul_of_hasCompactSupport_left (continuous_conj.comp hf.continuous) hFc hg'
  have i₃ : Integrable (fun x ↦ a x * (conj (f x) * g x)) :=
    (ha.mul ((continuous_conj.comp hf.continuous).mul
      hg.continuous)).integrable_of_hasCompactSupport hFc.mul_right.mul_left
  have e₁ : (fun x ↦ conj (magneticDeriv A j f x) * g x) =
      fun x ↦ I * (conj (partialDeriv j f x) * g x) - a x * (conj (f x) * g x) := by
    funext x
    simp only [magneticDeriv, map_sub, map_mul, map_neg, conj_I, conj_ofReal, ha_def]
    ring
  have e₂ : (fun x ↦ conj (f x) * magneticDeriv A j g x) =
      fun x ↦ -I * (conj (f x) * partialDeriv j g x) - a x * (conj (f x) * g x) := by
    funext x
    simp only [magneticDeriv, ha_def]
    ring
  rw [e₁, e₂, integral_sub (i₁.const_mul I) i₃, integral_sub (i₂.const_mul (-I)) i₃,
    integral_const_mul, integral_const_mul, integral_conj_partialDeriv_mul hf hg hfc j]
  ring

/-- The magnetic Laplacian is formally symmetric:
`∫ conj ((-i ∇ - A)² f) g = ∫ conj f ((-i ∇ - A)² g)` for `f` and `g` of class `C²`, if `f` has
compact support. -/
theorem integral_conj_magneticLaplacian_mul (hA : ContDiff ℝ 1 A) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) :
    ∫ x, conj (magneticLaplacian A f x) * g x = ∫ x, conj (f x) * magneticLaplacian A g x := by
  have step : ∀ j : Fin 2, ∫ x, conj (magneticDeriv A j (magneticDeriv A j f) x) * g x =
      ∫ x, conj (f x) * magneticDeriv A j (magneticDeriv A j g) x := by
    intro j
    rw [integral_conj_magneticDeriv_mul hA.continuous (contDiff_magneticDeriv (n := 1) hA hf j)
        (hg.of_le one_le_two) (hasCompactSupport_magneticDeriv hfc A j) j,
      integral_conj_magneticDeriv_mul hA.continuous (hf.of_le one_le_two)
        (contDiff_magneticDeriv (n := 1) hA hg j) hfc j]
  have hDf : ∀ j : Fin 2, Continuous (magneticDeriv A j (magneticDeriv A j f)) := fun j ↦
    continuous_magneticDeriv hA.continuous (contDiff_magneticDeriv (n := 1) hA hf j) j
  have hDg : ∀ j : Fin 2, Continuous (magneticDeriv A j (magneticDeriv A j g)) := fun j ↦
    continuous_magneticDeriv hA.continuous (contDiff_magneticDeriv (n := 1) hA hg j) j
  have hFc : HasCompactSupport (fun x ↦ conj (f x)) := hfc.comp_left (map_zero _)
  have hDFc : ∀ j : Fin 2,
      HasCompactSupport (fun x ↦ conj (magneticDeriv A j (magneticDeriv A j f) x)) := fun j ↦
    (hasCompactSupport_magneticDeriv (hasCompactSupport_magneticDeriv hfc A j) A j).comp_left
      (map_zero _)
  have e₁ : (fun x ↦ conj (magneticLaplacian A f x) * g x) =
      fun x ↦ conj (magneticDeriv A 0 (magneticDeriv A 0 f) x) * g x +
        conj (magneticDeriv A 1 (magneticDeriv A 1 f) x) * g x := by
    funext x
    rw [magneticLaplacian, map_add, add_mul]
  have e₂ : (fun x ↦ conj (f x) * magneticLaplacian A g x) =
      fun x ↦ conj (f x) * magneticDeriv A 0 (magneticDeriv A 0 g) x +
        conj (f x) * magneticDeriv A 1 (magneticDeriv A 1 g) x := by
    funext x
    rw [magneticLaplacian, mul_add]
  have i₁ : ∀ j : Fin 2,
      Integrable (fun x ↦ conj (magneticDeriv A j (magneticDeriv A j f) x) * g x) := fun j ↦
    integrable_mul_of_hasCompactSupport_left (continuous_conj.comp (hDf j)) (hDFc j) hg.continuous
  have i₂ : ∀ j : Fin 2,
      Integrable (fun x ↦ conj (f x) * magneticDeriv A j (magneticDeriv A j g) x) := fun j ↦
    integrable_mul_of_hasCompactSupport_left (continuous_conj.comp hf.continuous) hFc (hDg j)
  rw [e₁, e₂, integral_add (i₁ 0) (i₁ 1), integral_add (i₂ 0) (i₂ 1), step 0, step 1]

/-- For continuous potentials, the integrability condition in `HasWeakMagneticDeriv` is
automatic. -/
theorem hasWeakMagneticDeriv_iff (hA : Continuous A) {j : Fin 2} {u v : L²} :
    HasWeakMagneticDeriv A j u v ↔ ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, conj (magneticDeriv A j φ x) * u x = ∫ x, conj (φ x) * v x :=
  ⟨fun h φ hφ hφc ↦ (h φ hφ hφc).2, fun h φ hφ hφc ↦
    ⟨integrable_conj_mul_of_continuous (continuous_magneticDeriv hA (hφ.of_le one_le_two) j)
      (hasCompactSupport_magneticDeriv hφc A j) u, h φ hφ hφc⟩⟩

/-- For potentials of class `C¹`, the integrability condition in `HasWeakMagneticLaplacian` is
automatic. -/
theorem hasWeakMagneticLaplacian_iff (hA : ContDiff ℝ 1 A) {u w : L²} :
    HasWeakMagneticLaplacian A u w ↔ ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, conj (magneticLaplacian A φ x) * u x = ∫ x, conj (φ x) * w x :=
  ⟨fun h φ hφ hφc ↦ (h φ hφ hφc).2, fun h φ hφ hφc ↦
    ⟨integrable_conj_mul_of_continuous (continuous_magneticLaplacian hA hφ)
      (hasCompactSupport_magneticLaplacian hφc A) u, h φ hφ hφc⟩⟩

/-- In the Landau gauge, the weak magnetic Laplacian is the weak form of the differential
expression `landauGaugeOp` of equation (2.12). -/
theorem hasWeakMagneticLaplacian_landauGauge_iff (B : ℝ) {u w : L²} :
    HasWeakMagneticLaplacian (landauGauge B) u w ↔
      ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ x, conj (landauGaugeOp B φ x) * u x = ∫ x, conj (φ x) * w x := by
  rw [hasWeakMagneticLaplacian_iff (contDiff_landauGauge B)]
  refine forall_congr' fun φ ↦ imp_congr_right fun hφ ↦ imp_congr_right fun _ ↦ ?_
  rw [show magneticLaplacian (landauGauge B) φ = landauGaugeOp B φ from
    funext (magneticLaplacian_landauGauge B hφ)]

/-- For continuous `A`, the magnetic derivatives of functions of class `C¹` with compact support
are square integrable. -/
theorem memLp_magneticDeriv (hA : Continuous A) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (j : Fin 2) : MemLp (magneticDeriv A j φ) 2 volume :=
  (continuous_magneticDeriv hA hφ j).memLp_of_hasCompactSupport
    (hasCompactSupport_magneticDeriv hφc A j)

/-- For `A` of class `C¹`, the magnetic Laplacian of a test function is square integrable. -/
theorem memLp_magneticLaplacian (hA : ContDiff ℝ 1 A) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : MemLp (magneticLaplacian A φ) 2 volume :=
  (continuous_magneticLaplacian hA hφ).memLp_of_hasCompactSupport
    (hasCompactSupport_magneticLaplacian hφc A)

/-- For a function `φ` of class `C¹` such that `φ` and `(-i ∂ⱼ - Aⱼ) φ` are square integrable, the
classical magnetic derivative is the weak one. -/
theorem hasWeakMagneticDeriv_toLp (hA : Continuous A) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (j : Fin 2) (h₁ : MemLp φ 2 volume) (h₂ : MemLp (magneticDeriv A j φ) 2 volume) :
    HasWeakMagneticDeriv A j (h₁.toLp φ) (h₂.toLp (magneticDeriv A j φ)) := by
  intro ψ hψ hψc
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have e₁ : (fun x ↦ conj (magneticDeriv A j ψ x) * h₁.toLp φ x) =ᵐ[volume]
      fun x ↦ conj (magneticDeriv A j ψ x) * φ x := by
    filter_upwards [h₁.coeFn_toLp] with x hx
    rw [hx]
  have e₂ : (fun x ↦ conj (ψ x) * h₂.toLp (magneticDeriv A j φ) x) =ᵐ[volume]
      fun x ↦ conj (ψ x) * magneticDeriv A j φ x := by
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨Integrable.congr ?_ e₁.symm, ?_⟩
  · exact integrable_mul_of_hasCompactSupport_left
      (continuous_conj.comp (continuous_magneticDeriv hA hψ₁ j))
      ((hasCompactSupport_magneticDeriv hψc A j).comp_left (map_zero _)) hφ.continuous
  · rw [integral_congr_ae e₁, integral_congr_ae e₂]
    exact integral_conj_magneticDeriv_mul hA hψ₁ hφ hψc j

/-- For a function `φ` of class `C²` such that `φ` and `(-i ∇ - A)² φ` are square integrable, the
classical magnetic Laplacian is the weak one. -/
theorem hasWeakMagneticLaplacian_toLp (hA : ContDiff ℝ 1 A) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (h₁ : MemLp φ 2 volume) (h₂ : MemLp (magneticLaplacian A φ) 2 volume) :
    HasWeakMagneticLaplacian A (h₁.toLp φ) (h₂.toLp (magneticLaplacian A φ)) := by
  intro ψ hψ hψc
  have e₁ : (fun x ↦ conj (magneticLaplacian A ψ x) * h₁.toLp φ x) =ᵐ[volume]
      fun x ↦ conj (magneticLaplacian A ψ x) * φ x := by
    filter_upwards [h₁.coeFn_toLp] with x hx
    rw [hx]
  have e₂ : (fun x ↦ conj (ψ x) * h₂.toLp (magneticLaplacian A φ) x) =ᵐ[volume]
      fun x ↦ conj (ψ x) * magneticLaplacian A φ x := by
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨Integrable.congr ?_ e₁.symm, ?_⟩
  · exact integrable_mul_of_hasCompactSupport_left
      (continuous_conj.comp (continuous_magneticLaplacian hA hψ))
      ((hasCompactSupport_magneticLaplacian hψc A).comp_left (map_zero _)) hφ.continuous
  · rw [integral_congr_ae e₁, integral_congr_ae e₂]
    exact integral_conj_magneticLaplacian_mul hA hψ hφ hψc

/-- For potentials of class `C¹`, every test function belongs to the domain of `H_A`. -/
theorem toLp_mem_magneticSobolevSpace (hA : ContDiff ℝ 1 A) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (h : MemLp φ 2 volume) :
    h.toLp φ ∈ magneticSobolevSpace A :=
  ⟨⟨_, hasWeakMagneticDeriv_toLp hA.continuous (hφ.of_le one_le_two) 0 h
      (memLp_magneticDeriv hA.continuous (hφ.of_le one_le_two) hφc 0)⟩,
    ⟨_, hasWeakMagneticDeriv_toLp hA.continuous (hφ.of_le one_le_two) 1 h
      (memLp_magneticDeriv hA.continuous (hφ.of_le one_le_two) hφc 1)⟩,
    ⟨_, hasWeakMagneticLaplacian_toLp hA hφ h (memLp_magneticLaplacian hA hφ hφc)⟩⟩

/-- For potentials of class `C¹`, the graph of `H_A` contains `(φ, (-i ∇ - A)² φ)` for every test
function `φ`. -/
theorem toLp_mem_graph_magneticHamiltonian (hA : ContDiff ℝ 1 A) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (h₁ : MemLp φ 2 volume)
    (h₂ : MemLp (magneticLaplacian A φ) 2 volume) :
    (h₁.toLp φ, h₂.toLp (magneticLaplacian A φ)) ∈ (magneticHamiltonian A).graph :=
  mem_graph_magneticHamiltonian_iff.2 ⟨(toLp_mem_magneticSobolevSpace hA hφ hφc h₁).1,
    (toLp_mem_magneticSobolevSpace hA hφ hφc h₁).2.1, hasWeakMagneticLaplacian_toLp hA hφ h₁ h₂⟩

/-- For potentials of class `C¹`, `H_A` acts on test functions as the differential expression
`(-i ∇ - A)²`. -/
theorem magneticHamiltonian_toLp (hA : ContDiff ℝ 1 A) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (h₁ : MemLp φ 2 volume)
    (h₂ : MemLp (magneticLaplacian A φ) 2 volume) :
    magneticHamiltonian A ⟨h₁.toLp φ, toLp_mem_magneticSobolevSpace hA hφ hφc h₁⟩ =
      h₂.toLp (magneticLaplacian A φ) :=
  magneticHamiltonian_apply (hasWeakMagneticLaplacian_toLp hA hφ h₁ h₂)

/-- `⟪(-i ∇ - A)² φ, u⟫ = ⟪φ, H_A u⟫` for test functions `φ` and all `u` in the domain of `H_A`. -/
theorem inner_toLp_magneticLaplacian {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (h₁ : MemLp φ 2 volume)
    (h₂ : MemLp (magneticLaplacian A φ) 2 volume) (u : (magneticHamiltonian A).domain) :
    ⟪h₂.toLp (magneticLaplacian A φ), (u : L²)⟫_ℂ = ⟪h₁.toLp φ, magneticHamiltonian A u⟫_ℂ := by
  have e₁ : (fun x ↦ ⟪h₂.toLp (magneticLaplacian A φ) x, (u : L²) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ conj (magneticLaplacian A φ x) * (u : L²) x := by
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have e₂ : (fun x ↦ ⟪h₁.toLp φ x, magneticHamiltonian A u x⟫_ℂ) =ᵐ[volume]
      fun x ↦ conj (φ x) * magneticHamiltonian A u x := by
    filter_upwards [h₁.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  rw [L2.inner_def, L2.inner_def, integral_congr_ae e₁, integral_congr_ae e₂]
  exact (hasWeakMagneticLaplacian_magneticHamiltonian u φ hφ hφc).2

/-- For potentials of class `C¹`, `H_A` is symmetric on test functions:
`⟪H_A φ, ψ⟫ = ⟪φ, H_A ψ⟫`. -/
theorem inner_toLp_magneticLaplacian_toLp (hA : ContDiff ℝ 1 A) {φ ψ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (h₁ : MemLp φ 2 volume)
    (h₂ : MemLp (magneticLaplacian A φ) 2 volume) (h₃ : MemLp ψ 2 volume)
    (h₄ : MemLp (magneticLaplacian A ψ) 2 volume) :
    ⟪h₂.toLp (magneticLaplacian A φ), h₃.toLp ψ⟫_ℂ =
      ⟪h₁.toLp φ, h₄.toLp (magneticLaplacian A ψ)⟫_ℂ := by
  rw [← magneticHamiltonian_toLp hA hψ hψc h₃ h₄]
  exact inner_toLp_magneticLaplacian hφ hφc h₁ h₂
    ⟨h₃.toLp ψ, toLp_mem_magneticSobolevSpace hA hψ hψc h₃⟩

/-- For potentials of class `C¹`, the magnetic Sobolev space is dense in `L²(ℝ²)`: it contains
all smooth functions with compact support. -/
theorem dense_magneticSobolevSpace (hA : ContDiff ℝ 1 A) :
    Dense (magneticSobolevSpace A : Set L²) := by
  refine (Lp.dense_hasCompactSupport_contDiff (E := ℝ × ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).mono ?_
  rintro f ⟨g, hfg, hgc, hg⟩
  have hmem : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hf : f = hmem.toLp g := Lp.ext (hfg.trans hmem.coeFn_toLp.symm)
  rw [hf]
  exact toLp_mem_magneticSobolevSpace hA (hg.of_le (by norm_num)) hgc hmem

/-- For potentials of class `C¹`, `H_A` is densely defined. -/
theorem dense_domain_magneticHamiltonian (hA : ContDiff ℝ 1 A) :
    Dense ((magneticHamiltonian A).domain : Set L²) :=
  dense_magneticSobolevSpace hA

end Regular

/-! ### Gauge transformations -/

section Gauge

/-- Multiplication by `e^{iφ}` preserves `L²(ℝ²)` for measurable real `φ`. -/
theorem memLp_cexp_mul {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (f : L²) :
    MemLp (fun x ↦ cexp (φ x * I) * f x) 2 volume :=
  (Lp.memLp f).congr_norm
    ((by fun_prop : Measurable fun x ↦ cexp (φ x * I)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])

/-- `e^{-it} (e^{it} z) = z`. -/
theorem cexp_neg_mul_cexp_mul (t : ℝ) (z : ℂ) :
    cexp ((-t : ℝ) * I) * (cexp (t * I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add, ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero,
    one_mul]

open Classical in
/-- The gauge transformation `U_φ f = e^{iφ} f` of equation (2.4), a unitary operator on
`L²(ℝ²)` for measurable real `φ` (the thesis takes `φ` smooth). Its inverse is `U_{-φ}`, see
`gaugeUnitary_symm`. If `φ` is not measurable, `gaugeUnitary φ` is defined as the identity. -/
def gaugeUnitary (φ : ℝ × ℝ → ℝ) : L² ≃ₗᵢ[ℂ] L² :=
  if hφ : Measurable φ then
    { toFun := fun f ↦ (memLp_cexp_mul hφ f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
      invFun := fun f ↦ (memLp_cexp_mul (φ := -φ) hφ.neg f).toLp _
      left_inv := fun f ↦ by
        refine Lp.ext ((memLp_cexp_mul (φ := -φ) hφ.neg _).coeFn_toLp.trans ?_)
        filter_upwards [(memLp_cexp_mul hφ f).coeFn_toLp] with x hx
        rw [hx, Pi.neg_apply, cexp_neg_mul_cexp_mul]
      right_inv := fun f ↦ by
        refine Lp.ext ((memLp_cexp_mul hφ _).coeFn_toLp.trans ?_)
        filter_upwards [(memLp_cexp_mul (φ := -φ) hφ.neg f).coeFn_toLp] with x hx
        rw [hx, Pi.neg_apply]
        simpa using cexp_neg_mul_cexp_mul (-φ x) (f x)
      norm_map' := fun f ↦ by
        rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (memLp_cexp_mul hφ f).aestronglyMeasurable
          (Lp.aestronglyMeasurable f) (ae_of_all _ fun x ↦ ?_)
        rw [norm_mul, norm_exp_ofReal_mul_I, one_mul] }
  else LinearIsometryEquiv.refl ℂ L²

/-- `U_φ f = e^{iφ} f` almost everywhere, for measurable `φ`. -/
theorem coeFn_gaugeUnitary {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (f : L²) :
    gaugeUnitary φ f =ᵐ[volume] fun x ↦ cexp (φ x * I) * f x := by
  rw [gaugeUnitary, dite_eq_left hφ]
  exact (memLp_cexp_mul hφ f).coeFn_toLp

/-- The inverse of `U_φ` is `U_{-φ}`. -/
theorem gaugeUnitary_symm (φ : ℝ × ℝ → ℝ) : (gaugeUnitary φ).symm = gaugeUnitary (-φ) := by
  by_cases hφ : Measurable φ
  · refine LinearIsometryEquiv.ext fun f ↦ ?_
    rw [LinearIsometryEquiv.symm_apply_eq]
    refine Lp.ext ((coeFn_gaugeUnitary hφ _).trans ?_).symm
    filter_upwards [coeFn_gaugeUnitary hφ.neg f] with x hx
    rw [hx, Pi.neg_apply]
    simpa using cexp_neg_mul_cexp_mul (-φ x) (f x)
  · have hφ' : ¬Measurable (-φ) := fun h ↦ hφ (by simpa using h.neg)
    rw [gaugeUnitary, dite_eq_right hφ, gaugeUnitary, dite_eq_right hφ']
    rfl

/-- `U_φ* f = e^{-iφ} f` almost everywhere, for measurable `φ`. -/
theorem coeFn_gaugeUnitary_symm {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (f : L²) :
    (gaugeUnitary φ).symm f =ᵐ[volume] fun x ↦ cexp (-(φ x * I)) * f x := by
  rw [gaugeUnitary_symm]
  filter_upwards [coeFn_gaugeUnitary hφ.neg f] with x hx
  rw [hx, Pi.neg_apply, ofReal_neg, neg_mul]

/-- `U_{-φ} (U_φ f) = f`. -/
@[simp]
theorem gaugeUnitary_neg_gaugeUnitary (φ : ℝ × ℝ → ℝ) (f : L²) :
    gaugeUnitary (-φ) (gaugeUnitary φ f) = f := by
  rw [← gaugeUnitary_symm, LinearIsometryEquiv.symm_apply_apply]

/-- `U_φ (U_{-φ} f) = f`. -/
@[simp]
theorem gaugeUnitary_gaugeUnitary_neg (φ : ℝ × ℝ → ℝ) (f : L²) :
    gaugeUnitary φ (gaugeUnitary (-φ) f) = f := by
  rw [← gaugeUnitary_symm, LinearIsometryEquiv.apply_symm_apply]

variable {φ : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℂ} {x : ℝ × ℝ}

/-- The product rule for `∂ⱼ (e^{iφ} ψ) = e^{iφ} (∂ⱼ ψ + i (∂ⱼ φ) ψ)`. -/
theorem partialDeriv_cexp_mul (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x)
    (j : Fin 2) :
    partialDeriv j (fun y ↦ cexp (φ y * I) * ψ y) x =
      cexp (φ x * I) * (partialDeriv j ψ x + partialDeriv j φ x * I * ψ x) := by
  have h₁ : HasFDerivAt (fun y ↦ (φ y : ℂ) * I) (I • ofRealCLM.comp (fderiv ℝ φ x)) x :=
    (ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).mul_const I
  have h₂ : HasFDerivAt (fun y ↦ cexp (φ y * I) * ψ y)
      (cexp (φ x * I) • fderiv ℝ ψ x +
        ψ x • (cexp (φ x * I) • I • ofRealCLM.comp (fderiv ℝ φ x))) x :=
    h₁.cexp.mul hψ.hasFDerivAt
  rw [partialDeriv, h₂.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul]
  rw [partialDeriv, partialDeriv]
  ring

/-- Gauge covariance of the magnetic derivatives:
`(-i ∂ⱼ - Aⱼ) (e^{iφ} ψ) = e^{iφ} (-i ∂ⱼ - (Aⱼ - ∂ⱼ φ)) ψ` at points where `φ` and `ψ` are
differentiable. -/
theorem magneticDeriv_cexp_mul_apply (A : ℝ × ℝ → ℝ × ℝ) (j : Fin 2)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    magneticDeriv A j (fun y ↦ cexp (φ y * I) * ψ y) x =
      cexp (φ x * I) * magneticDeriv (A - grad φ) j ψ x := by
  rw [magneticDeriv, partialDeriv_cexp_mul hφ hψ j, magneticDeriv, Pi.sub_apply, map_sub,
    planeComp_grad]
  push_cast
  linear_combination (-(cexp (φ x * I) * ((partialDeriv j φ x : ℝ) : ℂ) * ψ x)) * I_sq

/-- Gauge covariance of the magnetic derivatives:
`(-i ∂ⱼ - Aⱼ) (e^{iφ} ψ) = e^{iφ} (-i ∂ⱼ - (A - ∇φ)ⱼ) ψ` for differentiable `φ` and `ψ`. -/
theorem magneticDeriv_cexp_mul (A : ℝ × ℝ → ℝ × ℝ) (j : Fin 2) (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) :
    magneticDeriv A j (fun y ↦ cexp (φ y * I) * ψ y) =
      fun x ↦ cexp (φ x * I) * magneticDeriv (A - grad φ) j ψ x :=
  funext fun x ↦ magneticDeriv_cexp_mul_apply A j (hφ x) (hψ x)

/-- Gauge covariance of the magnetic Laplacian:
`(-i ∇ - A)² (e^{iφ} ψ) = e^{iφ} (-i ∇ - (A - ∇φ))² ψ` for differentiable `A` and for `φ` and `ψ`
of class `C²`. -/
theorem magneticLaplacian_cexp_mul {A : ℝ × ℝ → ℝ × ℝ} (hA : Differentiable ℝ A)
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    magneticLaplacian A (fun y ↦ cexp (φ y * I) * ψ y) =
      fun x ↦ cexp (φ x * I) * magneticLaplacian (A - grad φ) ψ x := by
  have hφd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hψd : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hA' : Differentiable ℝ (A - grad φ) :=
    hA.sub ((contDiff_grad (n := 1) hφ).differentiable one_ne_zero)
  funext x
  rw [magneticLaplacian, magneticDeriv_cexp_mul A 0 hφd hψd, magneticDeriv_cexp_mul A 1 hφd hψd,
    magneticDeriv_cexp_mul_apply A 0 (hφd x) (differentiable_magneticDeriv hA' hψ 0 x),
    magneticDeriv_cexp_mul_apply A 1 (hφd x) (differentiable_magneticDeriv hA' hψ 1 x),
    magneticLaplacian, mul_add]

end Gauge

/-! ### Gauge covariance of the magnetic Schrödinger operator -/

section GaugeCovariance

variable {A : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ}

private theorem conj_cexp_mul_mul_cexp_mul (t : ℝ) (a b : ℂ) :
    conj (cexp (t * I) * a) * (cexp (t * I) * b) = conj a * b := by
  have h : conj (cexp (t * I)) * cexp (t * I) = 1 := by
    rw [conj_mul', norm_exp_ofReal_mul_I, ofReal_one, one_pow]
  calc conj (cexp (t * I) * a) * (cexp (t * I) * b)
      = conj a * b * (conj (cexp (t * I)) * cexp (t * I)) := by rw [map_mul]; ring
    _ = conj a * b := by rw [h, mul_one]

/-- If the formal operators `P` and `P'` satisfy `P (e^{iφ} χ) = e^{iφ} P' χ` for test functions
`χ`, then `U_φ` maps weak solutions of `P' u = v` to weak solutions of `P (U_φ u) = U_φ v`. -/
private theorem weakRel_gaugeUnitary {P P' : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hP : ∀ χ : ℝ × ℝ → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      P (fun y ↦ cexp (φ y * I) * χ y) = fun x ↦ cexp (φ x * I) * P' χ x)
    {u v : L²} (h : WeakRel P' u v) : WeakRel P (gaugeUnitary φ u) (gaugeUnitary φ v) := by
  have hφm : Measurable φ := hφ.continuous.measurable
  intro ψ hψ hψc
  set χ : ℝ × ℝ → ℂ := fun y ↦ cexp ((-φ y : ℝ) * I) * ψ y with hχ_def
  have hχ : ContDiff ℝ 2 χ :=
    (((ofRealCLM.contDiff.comp hφ.neg).mul contDiff_const).cexp).mul hψ
  have hχc : HasCompactSupport χ := hψc.mul_left
  have hψχ : ψ = fun y ↦ cexp (φ y * I) * χ y := by
    funext y
    simpa [hχ_def] using (cexp_neg_mul_cexp_mul (-φ y) (ψ y)).symm
  have hPψ : P ψ = fun x ↦ cexp (φ x * I) * P' χ x := by
    rw [hψχ]
    exact hP χ hχ hχc
  obtain ⟨hi, he⟩ := h χ hχ hχc
  have e₁ : (fun x ↦ conj (P ψ x) * gaugeUnitary φ u x) =ᵐ[volume]
      fun x ↦ conj (P' χ x) * u x := by
    filter_upwards [coeFn_gaugeUnitary hφm u] with x hx
    rw [hx, hPψ, conj_cexp_mul_mul_cexp_mul]
  have e₂ : (fun x ↦ conj (ψ x) * gaugeUnitary φ v x) =ᵐ[volume]
      fun x ↦ conj (χ x) * v x := by
    filter_upwards [coeFn_gaugeUnitary hφm v] with x hx
    rw [hx, congrFun hψχ x, conj_cexp_mul_mul_cexp_mul]
  exact ⟨hi.congr e₁.symm, by rw [integral_congr_ae e₁, integral_congr_ae e₂, he]⟩

private theorem sub_grad_sub_grad_neg (A : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) :
    A - grad φ - grad (-φ) = A := by
  rw [grad_neg, sub_neg_eq_add, sub_add_cancel]

/-- Gauge covariance of the weak magnetic derivatives: `(-i ∂ⱼ - Aⱼ) (U_φ u) = U_φ v` if and only
if `(-i ∂ⱼ - (A - ∇φ)ⱼ) u = v`, in the sense of distributions, for `φ` of class `C²`. -/
theorem hasWeakMagneticDeriv_gaugeUnitary_iff (hφ : ContDiff ℝ 2 φ) {j : Fin 2} {u v : L²} :
    HasWeakMagneticDeriv A j (gaugeUnitary φ u) (gaugeUnitary φ v) ↔
      HasWeakMagneticDeriv (A - grad φ) j u v := by
  have hφd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  constructor
  · intro h
    have hφ' : ContDiff ℝ 2 (-φ) := hφ.neg
    have h' := weakRel_gaugeUnitary (P := magneticDeriv (A - grad φ) j)
      (P' := magneticDeriv A j) hφ' (fun χ hχ _ ↦ by
        rw [magneticDeriv_cexp_mul (A - grad φ) j (hφ'.differentiable two_ne_zero)
          (hχ.differentiable two_ne_zero), sub_grad_sub_grad_neg]) h
    rw [gaugeUnitary_neg_gaugeUnitary, gaugeUnitary_neg_gaugeUnitary] at h'
    exact h'
  · exact weakRel_gaugeUnitary (P := magneticDeriv A j) (P' := magneticDeriv (A - grad φ) j) hφ
      fun χ hχ _ ↦ magneticDeriv_cexp_mul A j hφd (hχ.differentiable two_ne_zero)

/-- Gauge covariance of the weak magnetic Laplacian: `(-i ∇ - A)² (U_φ u) = U_φ w` if and only if
`(-i ∇ - (A - ∇φ))² u = w`, in the sense of distributions, for differentiable `A` and `φ` of
class `C²`. -/
theorem hasWeakMagneticLaplacian_gaugeUnitary_iff (hA : Differentiable ℝ A)
    (hφ : ContDiff ℝ 2 φ) {u w : L²} :
    HasWeakMagneticLaplacian A (gaugeUnitary φ u) (gaugeUnitary φ w) ↔
      HasWeakMagneticLaplacian (A - grad φ) u w := by
  constructor
  · intro h
    have hφ' : ContDiff ℝ 2 (-φ) := hφ.neg
    have hA' : Differentiable ℝ (A - grad φ) :=
      hA.sub ((contDiff_grad (n := 1) hφ).differentiable one_ne_zero)
    have h' := weakRel_gaugeUnitary (P := magneticLaplacian (A - grad φ))
      (P' := magneticLaplacian A) hφ' (fun χ hχ _ ↦ by
        rw [magneticLaplacian_cexp_mul hA' hφ' hχ, sub_grad_sub_grad_neg]) h
    rw [gaugeUnitary_neg_gaugeUnitary, gaugeUnitary_neg_gaugeUnitary] at h'
    exact h'
  · exact weakRel_gaugeUnitary (P := magneticLaplacian A) (P' := magneticLaplacian (A - grad φ))
      hφ fun χ hχ _ ↦ magneticLaplacian_cexp_mul hA hφ hχ

/-- `(-i ∂ⱼ - Aⱼ) (U_φ u)` belongs to `L²(ℝ²)` if and only if `(-i ∂ⱼ - (A - ∇φ)ⱼ) u` does. -/
theorem exists_hasWeakMagneticDeriv_gaugeUnitary_iff (hφ : ContDiff ℝ 2 φ) {j : Fin 2}
    {u : L²} : (∃ v, HasWeakMagneticDeriv A j (gaugeUnitary φ u) v) ↔
      ∃ v, HasWeakMagneticDeriv (A - grad φ) j u v := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨gaugeUnitary (-φ) v, (hasWeakMagneticDeriv_gaugeUnitary_iff hφ).1 ?_⟩
    rwa [gaugeUnitary_gaugeUnitary_neg]
  · rintro ⟨v, hv⟩
    exact ⟨_, (hasWeakMagneticDeriv_gaugeUnitary_iff hφ).2 hv⟩

/-- `U_φ` maps the magnetic Sobolev space for `A - ∇φ` onto the one for `A`. -/
theorem gaugeUnitary_mem_magneticSobolevSpace_iff (hA : Differentiable ℝ A)
    (hφ : ContDiff ℝ 2 φ) {u : L²} :
    gaugeUnitary φ u ∈ magneticSobolevSpace A ↔ u ∈ magneticSobolevSpace (A - grad φ) := by
  rw [mem_magneticSobolevSpace_iff, mem_magneticSobolevSpace_iff,
    exists_hasWeakMagneticDeriv_gaugeUnitary_iff hφ,
    exists_hasWeakMagneticDeriv_gaugeUnitary_iff hφ]
  refine and_congr_right' (and_congr_right' ⟨fun ⟨w, hw⟩ ↦ ⟨gaugeUnitary (-φ) w, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨_, (hasWeakMagneticLaplacian_gaugeUnitary_iff hA hφ).2 hw⟩⟩)
  rw [← hasWeakMagneticLaplacian_gaugeUnitary_iff hA hφ, gaugeUnitary_gaugeUnitary_neg]
  exact hw

/-- **Gauge covariance**, equation (2.5) in the corrected form (2.5′) of the erratum:
`U_φ* H_A U_φ = H_{A - ∇φ}`, including the domains, for a differentiable potential `A` and a gauge
function `φ` of class `C²`. -/
theorem magneticHamiltonian_conj_gaugeUnitary_symm (hA : Differentiable ℝ A)
    (hφ : ContDiff ℝ 2 φ) :
    (magneticHamiltonian A).conj (gaugeUnitary φ).symm = magneticHamiltonian (A - grad φ) := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun p ↦ ?_)
  rw [LinearPMap.mem_graph_conj_iff, LinearIsometryEquiv.symm_symm,
    mem_graph_magneticHamiltonian_iff, mem_graph_magneticHamiltonian_iff,
    exists_hasWeakMagneticDeriv_gaugeUnitary_iff hφ,
    exists_hasWeakMagneticDeriv_gaugeUnitary_iff hφ,
    hasWeakMagneticLaplacian_gaugeUnitary_iff hA hφ]

/-- The gauge function `φ` of equation (2.9) is smooth. -/
theorem contDiff_gaugeFunction (B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (gaugeFunction B) := by
  unfold gaugeFunction
  fun_prop

/-- `A_L - ∇φ = A_s` for the gauge function `φ` of equation (2.9). -/
theorem landauGauge_sub_grad_gaugeFunction (B : ℝ) :
    landauGauge B - grad (gaugeFunction B) = symmetricGauge B := by
  funext x
  have h : grad (gaugeFunction B) x = landauGauge B x - symmetricGauge B x := by
    ext <;> simp [grad, partialDeriv, (hasFDerivAt_gaugeFunction B x).fderiv]
  rw [Pi.sub_apply, h, sub_sub_cancel]

/-- The Landau Hamiltonians in the Landau gauge and in the symmetric gauge are unitarily
equivalent: `U_φ* H_{A_L} U_φ = H_{A_s}` for the gauge function `φ` of equation (2.9), as
corrected in the erratum (the thesis prints `U_φ H_{A_L} U_φ* = H_{A_s}`). -/
theorem magneticHamiltonian_landauGauge_conj_gaugeUnitary_symm (B : ℝ) :
    (magneticHamiltonian (landauGauge B)).conj (gaugeUnitary (gaugeFunction B)).symm =
      magneticHamiltonian (symmetricGauge B) := by
  rw [magneticHamiltonian_conj_gaugeUnitary_symm
    (fun x ↦ (hasFDerivAt_landauGauge B x).differentiableAt) (contDiff_gaugeFunction B),
    landauGauge_sub_grad_gaugeFunction]

end GaugeCovariance

/-! ### The Poincaré lemma in the plane -/

section Poincare

/-- **The Poincaré lemma** in the plane, see (2.6): if two vector potentials `A` and `A'` of class
`C¹` have the same curl, then `A - A' = ∇φ` for a function `φ` of class `C²`. -/
theorem exists_contDiff_sub_eq_grad_of_curl_eq {A A' : ℝ × ℝ → ℝ × ℝ} (hA : ContDiff ℝ 1 A)
    (hA' : ContDiff ℝ 1 A') (h : ∀ x, curl A x = curl A' x) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧ A - A' = grad φ := by
  have hAd : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hA'd : Differentiable ℝ A' := hA'.differentiable one_ne_zero
  have hD : ContDiff ℝ 1 (A - A') := hA.sub hA'
  have hDd : Differentiable ℝ (A - A') := hD.differentiable one_ne_zero
  have hpD : ∀ (j : Fin 2) x,
      partialDeriv j (A - A') x = partialDeriv j A x - partialDeriv j A' x := by
    intro j x
    rw [partialDeriv, fderiv_sub (hAd x) (hA'd x)]
    rfl
  have hcurl : ∀ x, (partialDeriv 0 (A - A') x).2 = (partialDeriv 1 (A - A') x).1 := by
    intro x
    have := h x
    rw [curl_eq_partialDeriv (hAd x), curl_eq_partialDeriv (hA'd x)] at this
    rw [hpD, hpD, Prod.snd_sub, Prod.fst_sub]
    linarith
  -- the closed `1`-form `ω = D₁ dx₁ + D₂ dx₂` with `D = A - A'`
  set ω : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x ↦
    ((A - A') x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + ((A - A') x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    with hω_def
  have hω : ∀ x, HasFDerivAt ω
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (A - A') x)).smulRight
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (A - A') x)).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
    intro x
    have h₁ : HasFDerivAt (fun y ↦ ((A - A') y).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (A - A') x)) x :=
      hasFDerivAt_fst.comp x (hDd x).hasFDerivAt
    have h₂ : HasFDerivAt (fun y ↦ ((A - A') y).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (A - A') x)) x :=
      hasFDerivAt_snd.comp x (hDd x).hasFDerivAt
    exact (h₁.smul_const _).add (h₂.smul_const _)
  have hωc : ContDiff ℝ 1 ω :=
    ((contDiff_fst.comp hD).smul contDiff_const).add ((contDiff_snd.comp hD).smul contDiff_const)
  -- `ω` is closed since `curl (A - A') = 0`
  have hsymm : ∀ a ∈ Set.univ, ∀ v w : ℝ × ℝ, fderiv ℝ ω a v w = fderiv ℝ ω a w v := by
    intro a _ v w
    have hv : ∀ v : ℝ × ℝ, fderiv ℝ (A - A') a v =
        v.1 • partialDeriv 0 (A - A') a + v.2 • partialDeriv 1 (A - A') a := by
      intro v
      rw [partialDeriv, partialDeriv, planeBasis_zero, planeBasis_one, ← map_smul, ← map_smul,
        ← map_add]
      congr 1
      ext <;> simp
    rw [(hω a).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hv v, hv w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    linear_combination (v.1 * w.2 - v.2 * w.1) * hcurl a
  obtain ⟨f, hf⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (fun x _ ↦ (hω x).differentiableAt.differentiableWithinAt) hsymm
  have hfd : ∀ x, HasFDerivAt f (ω x) x := fun x ↦ hf x (Set.mem_univ x)
  have hfderiv : fderiv ℝ f = ω := funext fun x ↦ (hfd x).fderiv
  refine ⟨f, contDiff_succ_iff_fderiv (n := 1).2 ⟨fun x ↦ (hfd x).differentiableAt,
    by simp, hfderiv ▸ hωc⟩, funext fun x ↦ Prod.ext ?_ ?_⟩ <;>
  simp [grad, partialDeriv, hfderiv, hω_def]

/-- Vector potentials of class `C¹` with the same curl give unitarily equivalent magnetic
Schrödinger operators: `U_φ* H_A U_φ = H_{A'}` for a gauge function `φ` of class `C²`. -/
theorem exists_magneticHamiltonian_conj_eq_of_curl_eq {A A' : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiff ℝ 1 A) (hA' : ContDiff ℝ 1 A') (h : ∀ x, curl A x = curl A' x) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (magneticHamiltonian A).conj (gaugeUnitary φ).symm = magneticHamiltonian A' := by
  obtain ⟨φ, hφ, hAφ⟩ := exists_contDiff_sub_eq_grad_of_curl_eq hA hA' h
  refine ⟨φ, hφ, ?_⟩
  rw [magneticHamiltonian_conj_gaugeUnitary_symm (hA.differentiable one_ne_zero) hφ, ← hAφ,
    sub_sub_cancel]

end Poincare

end EnhancedAreaLaws
