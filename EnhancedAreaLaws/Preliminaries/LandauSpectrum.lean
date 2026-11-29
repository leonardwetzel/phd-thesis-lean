/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Preliminaries.MagneticHamiltonian
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.PartialFourier
public import EnhancedAreaLaws.ForMathlib.Analysis.SpecialFunctions.HarmonicOscillator

/-!
# The spectrum of the Landau Hamiltonian (thesis, Proposition 2.1.1)

Proposition 2.1.1 of the thesis states that the Landau Hamiltonian `H_B` is self-adjoint with
purely essential spectrum `σ(H_B) = σ_ess(H_B) = {B (2n + 1) | n ∈ ℕ₀}` (2.10), consisting of
eigenvalues of infinite multiplicity, and that `H_B = B ∑ (2n + 1) Pₙ` (2.11). In this file we prove
this for the operator `H_A = magneticHamiltonian A` with the magnetic Sobolev space (2.3) as its
domain, for every vector potential `A` of class `C¹` with `curl A = B > 0`.

The printed proof works in the Landau gauge `A_L (x) = (0, B x₁)`, where
`H_{A_L} = -∂₁² + (-i ∂₂ - B x₁)²` (2.12). The partial Fourier transform `F₂` in `x₂` gives
`-∂₁² + (k - B x₁)²` (2.13), and the shear `(T f) (y, k) = f (y + k / B, k)` (2.14) gives the
harmonic oscillator `H⁽³⁾ = -∂_y² + B² y²` in the first variable (2.15), whose eigenfunctions are
the functions `φ_n^B (y) g (k)` of (2.18). The thesis omits the domains of the transformed
operators. Here we prove `H_{A_L} = W⁻¹ H⁽³⁾ W` for `W = T F₂` as an identity of unbounded
operators, including the domains, where `H⁽³⁾ = Real.harmonicOscillatorFst hB` is defined weakly
(equivalently, as the diagonal operator for the subspaces `V_n = {φ_n^B (y) g (k)}`). Below,
`D₁ = -i ∂₁` and `D₂ = -i ∂₂ - B x₁` denote the magnetic derivatives in the Landau gauge.

## Main definitions

* `EnhancedAreaLaws.landauShear B`, `EnhancedAreaLaws.landauShearUnitary B`: the shear
  `(y, k) ↦ (y + k / B, k)` and the unitary operator `T` of (2.14).
* `EnhancedAreaLaws.landauUnitary B`: the unitary operator `W = T F₂` on `L²(ℝ²)`.
* `EnhancedAreaLaws.landauIntegral B f`, `EnhancedAreaLaws.landauIntegralInv B f`: the functions
  `W f` and `W⁻¹ f`, given by Fourier integrals in the second variable.
* `EnhancedAreaLaws.oscillatorFstOp B φ`: the differential expression `-∂_y² φ + B² y² φ`.
* `EnhancedAreaLaws.landauLevel hB n`: the `n`-th Landau level `W⁻¹ V_n` in the Landau gauge.

## Main statements

* `EnhancedAreaLaws.contDiff_partialFourierIntegral`,
  `EnhancedAreaLaws.hasDerivAt_partialFourierIntegral_fst`,
  `EnhancedAreaLaws.hasDerivAt_partialFourierIntegral_snd`,
  `EnhancedAreaLaws.partialFourierIntegral_partialDeriv_one`,
  `EnhancedAreaLaws.partialFourierIntegral_neg_I_mul_partialDeriv_one`: the partial Fourier integral
  of a function of class `Cⁿ` with compact support is of class `Cⁿ`, commutes with `∂₁` and turns
  `-i ∂₂` into the multiplication by `k`.
* `EnhancedAreaLaws.landauIntegral_magneticDeriv_zero`,
  `EnhancedAreaLaws.landauIntegral_magneticDeriv_one`,
  `EnhancedAreaLaws.landauIntegral_magneticLaplacian`: equations (2.13) and (2.15) on test
  functions, `W (D₁ φ) = -i ∂_y (W φ)`, `W (D₂ φ) = -B y (W φ)` and
  `W (H_{A_L} φ) = (-∂_y² + B² y²) (W φ)`;
  `EnhancedAreaLaws.magneticDeriv_zero_landauIntegralInv`,
  `EnhancedAreaLaws.magneticDeriv_one_landauIntegralInv`,
  `EnhancedAreaLaws.landauGaugeOp_landauIntegralInv`,
  `EnhancedAreaLaws.magneticLaplacian_landauIntegralInv`: the same identities for `W⁻¹`.
* `EnhancedAreaLaws.harmonicOscillatorFst_conj_le_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.magneticHamiltonian_landauGauge_le_harmonicOscillatorFst_conj`,
  `EnhancedAreaLaws.magneticHamiltonian_landauGauge_eq_conj`: `H_{A_L} = W⁻¹ H⁽³⁾ W`, including
  the domains.
* `EnhancedAreaLaws.isSelfAdjoint_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.spectrum_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.essentialSpectrum_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.discreteSpectrum_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.eigenspace_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.magneticHamiltonian_landauGauge_eq_diagonal`,
  `EnhancedAreaLaws.landauUnitary_symm_scaledHermiteTensor_mem_eigenspace`: Proposition 2.1.1 in the
  Landau gauge, the diagonal form (2.11) and the eigenfunctions (2.18).
* `EnhancedAreaLaws.isSelfAdjoint_magneticHamiltonian`,
  `EnhancedAreaLaws.spectrum_magneticHamiltonian`,
  `EnhancedAreaLaws.essentialSpectrum_magneticHamiltonian`,
  `EnhancedAreaLaws.discreteSpectrum_magneticHamiltonian`,
  `EnhancedAreaLaws.not_finiteDimensional_eigenspace_magneticHamiltonian`,
  `EnhancedAreaLaws.exists_magneticHamiltonian_eq_diagonal`: Proposition 2.1.1 for every vector
  potential of class `C¹` with `curl A = B > 0`.

## Implementation notes

* Test functions are of class `C²` with compact support, as in `MagneticHamiltonian.lean`. The
  function `W φ` of a test function `φ` is of class `C²`, but its support is only bounded in `y`
  (locally uniformly in `k`), not compact. To use it in the weak characterization of `H⁽³⁾`
  (`Real.mem_graph_harmonicOscillatorFst_iff`) we cut off with `χ (k / R)`, which commutes with the
  oscillator, and let `R → ∞` by dominated convergence. Similarly, `W⁻¹ ψ` for a test function `ψ`
  in `(y, k)` has support bounded in `x₁` but not in `x₂`; in the weak identity for `H_{A_L}` we cut
  off with `χ (x₂ / R)`, and the commutator terms, which contain derivatives of the cut-off, tend
  to zero.
* For `H_{A_L} ≤ W⁻¹ H⁽³⁾ W` only the weak identity for the magnetic Laplacian is used. For the
  converse inclusion the first-order conditions of (2.3) come from the first-order information
  `∂_y F, y F ∈ L²` for `F` in the domain of `H⁽³⁾`
  (`Real.exists_deriv_mul_of_mem_domain_harmonicOscillatorFst`).
* The shear is defined for every `B`; for `B = 0` it is the identity, since `k / 0 = 0`. All
  spectral statements assume `B > 0`, as in the thesis.
* The clause of (2.3) on the existence of the weak derivatives of second order is not treated
  here; see the implementation notes of `MagneticHamiltonian.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
open Complex (I)
open scoped InnerProductSpace ComplexConjugate Complex

namespace EnhancedAreaLaws

local notation "L²" => Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-! ### Auxiliary results on functions with compact support -/

/-- A function with compact support on the plane vanishes outside a square `[-M, M]²`. -/
private theorem exists_eq_zero_of_hasCompactSupport {f : ℝ × ℝ → ℂ} (hf : HasCompactSupport f) :
    ∃ M, 0 < M ∧ ∀ p : ℝ × ℝ, M < |p.1| ∨ M < |p.2| → f p = 0 := by
  obtain ⟨R, hR0, hR⟩ := hf.exists_pos_le_norm
  refine ⟨R, hR0, fun p hp ↦ hR p ?_⟩
  rcases hp with h | h
  · exact (h.le.trans (by simpa only [Real.norm_eq_abs] using norm_fst_le p))
  · exact (h.le.trans (by simpa only [Real.norm_eq_abs] using norm_snd_le p))

/-- A continuous function on `ℝ` which vanishes outside `[-M, M]` has compact support. -/
private theorem hasCompactSupport_of_eq_zero {g : ℝ → ℂ} {M : ℝ}
    (hM : ∀ t, M < |t| → g t = 0) : HasCompactSupport g :=
  HasCompactSupport.intro isCompact_Icc fun t ht ↦
    hM t (lt_of_not_ge fun h ↦ ht (abs_le.1 h))

/-- A continuous function on `ℝ` which vanishes outside `[-M, M]` is integrable. -/
private theorem integrable_of_eq_zero {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ t, M < |t| → g t = 0) : Integrable g :=
  hg.integrable_of_hasCompactSupport (hasCompactSupport_of_eq_zero hM)

/-- Differentiation under the integral sign for integrands which vanish outside a fixed compact
interval and have uniformly bounded derivatives. -/
private theorem hasDerivAt_integral_of_bounded {G G' : ℝ → ℝ → ℂ} {M C : ℝ}
    (hG : ∀ x, Continuous (G x)) (hG' : ∀ x, Continuous (G' x))
    (hGM : ∀ x t, M < |t| → G x t = 0) (hG'M : ∀ x t, M < |t| → G' x t = 0)
    (hC : ∀ x t, ‖G' x t‖ ≤ C) (hd : ∀ x t, HasDerivAt (fun x ↦ G x t) (G' x t) x)
    (x₀ : ℝ) : HasDerivAt (fun x ↦ ∫ t, G x t) (∫ t, G' x₀ t) x₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := (Set.Icc (-M) M).indicator fun _ ↦ C) Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦ (hG x).aestronglyMeasurable)
    (integrable_of_eq_zero (hG x₀) (hGM x₀)) (hG' x₀).aestronglyMeasurable ?_ ?_
    (ae_of_all _ fun t x _ ↦ hd x t)).2
  · refine ae_of_all _ fun t x _ ↦ ?_
    by_cases ht : t ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem ht]
      exact hC x t
    · rw [Set.indicator_of_notMem ht, hG'M x t (lt_of_not_ge fun h ↦ ht (abs_le.1 h)),
        norm_zero]
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const measure_Icc_lt_top.ne)

/-! ### The partial Fourier integral of functions with compact support -/

section PartialFourierIntegral

variable {c : ℝ} {f g : ℝ × ℝ → ℂ}

/-- The slices `t ↦ f (x, t)` of a continuous function with compact support are integrable. -/
private theorem integrable_slice (hf : Continuous f) (hc : HasCompactSupport f) (x : ℝ) :
    Integrable fun t ↦ f (x, t) := by
  obtain ⟨M, -, hM⟩ := exists_eq_zero_of_hasCompactSupport hc
  exact integrable_of_eq_zero (hf.comp (by fun_prop)) fun t ht ↦ hM (x, t) (Or.inr ht)

/-- The partial Fourier integral is additive on functions with integrable slices. -/
theorem partialFourierIntegral_add_apply {p : ℝ × ℝ} (hf : Integrable fun t ↦ f (p.1, t))
    (hg : Integrable fun t ↦ g (p.1, t)) :
    partialFourierIntegral c (fun q ↦ f q + g q) p =
      partialFourierIntegral c f p + partialFourierIntegral c g p := by
  have hf' : Integrable fun t ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) * f (p.1, t) :=
    hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hg' : Integrable fun t ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) * g (p.1, t) :=
    hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  simp only [partialFourierIntegral, mul_add]
  rw [integral_add hf' hg', mul_add]

/-- The partial Fourier integral is subtractive on functions with integrable slices. -/
theorem partialFourierIntegral_sub_apply {p : ℝ × ℝ} (hf : Integrable fun t ↦ f (p.1, t))
    (hg : Integrable fun t ↦ g (p.1, t)) :
    partialFourierIntegral c (fun q ↦ f q - g q) p =
      partialFourierIntegral c f p - partialFourierIntegral c g p := by
  have h := partialFourierIntegral_add_apply (c := c) (g := fun q ↦ -g q) hf hg.neg
  have e : partialFourierIntegral c (fun q ↦ -g q) p = -partialFourierIntegral c g p := by
    have := congrFun (partialFourierIntegral_mul_fst c (fun _ ↦ (-1 : ℂ)) g) p
    simpa using this
  simp only [← sub_eq_add_neg] at h
  rw [h, e, sub_eq_add_neg]

/-- The partial Fourier integral commutes with multiplication by constants. -/
theorem partialFourierIntegral_const_mul_apply (a : ℂ) (p : ℝ × ℝ) :
    partialFourierIntegral c (fun q ↦ a * f q) p = a * partialFourierIntegral c f p :=
  congrFun (partialFourierIntegral_mul_fst c (fun _ ↦ a) f) p

/-- The partial Fourier integral commutes with multiplication by functions of the first
variable. -/
theorem partialFourierIntegral_mul_fst_apply (a : ℝ → ℂ) (p : ℝ × ℝ) :
    partialFourierIntegral c (fun q ↦ a q.1 * f q) p = a p.1 * partialFourierIntegral c f p :=
  congrFun (partialFourierIntegral_mul_fst c a f) p

/-- The partial Fourier integral of a function `f` at `(x, k)` vanishes if the slice
`t ↦ f (x, t)` vanishes. -/
theorem partialFourierIntegral_eq_zero_of_forall {p : ℝ × ℝ} (h : ∀ t, f (p.1, t) = 0) :
    partialFourierIntegral c f p = 0 := by
  simp [partialFourierIntegral, h]

/-- The partial Fourier integral of a function of class `Cⁿ` with compact support is of class
`Cⁿ` (differentiation under the integral sign). -/
theorem contDiff_partialFourierIntegral {n : ℕ} (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) : ContDiff ℝ n (partialFourierIntegral c f) := by
  obtain ⟨M, -, hM⟩ := exists_eq_zero_of_hasCompactSupport hc
  have h : partialFourierIntegral c f = fun p ↦ √|c| *
      ∫ t in Set.Icc (-M) M, cexp (-(2 * π * c * t * p.2 : ℝ) * I) * f (p.1, t) := by
    funext p
    rw [partialFourierIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [hM (p.1, t) (Or.inr (lt_of_not_ge fun h ↦ ht (abs_le.1 h))), mul_zero]
  rw [h]
  refine contDiff_const.mul (ContDiff.parametric_integral
    (f := fun (p : ℝ × ℝ) (t : ℝ) ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) * f (p.1, t))
    isCompact_Icc subset_rfl measure_Icc_lt_top.ne ?_)
  have h1 : ContDiff ℝ n fun q : (ℝ × ℝ) × ℝ ↦ ((2 * π * c * q.2 * q.1.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_snd).mul
      (contDiff_snd.comp contDiff_fst))
  exact (h1.neg.mul contDiff_const).cexp.mul (hf.comp (by fun_prop))

/-- The phase factors `exp (-i r)` have norm one. -/
private theorem norm_cexp_neg_mul_I (r : ℝ) : ‖cexp (-(r : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- Differentiation under the integral sign in the first variable: the derivative of
`s ↦ F f (s, k)` is `F (∂₁ f) (x, k)`, for `f` of class `C¹` with compact support. -/
theorem hasDerivAt_partialFourierIntegral_fst (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ partialFourierIntegral c f (s, p.2))
      (partialFourierIntegral c (partialDeriv 0 f) p) p.1 := by
  obtain ⟨M, -, hM⟩ := exists_eq_zero_of_hasCompactSupport hc
  have hc' := hasCompactSupport_partialDeriv hc 0
  obtain ⟨M', -, hM'⟩ := exists_eq_zero_of_hasCompactSupport hc'
  have hcont' : Continuous (partialDeriv 0 f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hcont'.bounded_above_of_compact_support hc'
  have h := hasDerivAt_integral_of_bounded (M := max M M') (C := C)
    (G := fun x t ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) * f (x, t))
    (G' := fun x t ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) * partialDeriv 0 f (x, t))
    (fun x ↦ (by fun_prop : Continuous fun t : ℝ ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I)).mul
      (hf.continuous.comp (by fun_prop)))
    (fun x ↦ (by fun_prop : Continuous fun t : ℝ ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I)).mul
      (hcont'.comp (by fun_prop)))
    (fun x t ht ↦ by rw [hM (x, t) (Or.inr (lt_of_le_of_lt (le_max_left _ _) ht)), mul_zero])
    (fun x t ht ↦ by rw [hM' (x, t) (Or.inr (lt_of_le_of_lt (le_max_right _ _) ht)), mul_zero])
    (fun x t ↦ by rw [norm_mul, norm_cexp_neg_mul_I, one_mul]; exact hC _)
    (fun x t ↦ (hasDerivAt_partialDeriv_zero (x := (x, t))
      ((hf.differentiable one_ne_zero) _)).const_mul _) p.1
  simp only [partialFourierIntegral]
  exact h.const_mul _

/-- Differentiation under the integral sign in the second variable: the derivative of
`s ↦ F f (x, s)` is the partial Fourier integral of `-2πi c t f (x, t)`, for continuous `f` with
compact support. -/
theorem hasDerivAt_partialFourierIntegral_snd (hf : Continuous f) (hc : HasCompactSupport f)
    (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ partialFourierIntegral c f (p.1, s))
      (partialFourierIntegral c (fun q ↦ -((2 * π * c * q.2 : ℝ) * I) * f q) p) p.2 := by
  obtain ⟨M, hM0, hM⟩ := exists_eq_zero_of_hasCompactSupport hc
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd : ∀ s t : ℝ, HasDerivAt (fun s ↦ cexp (-(2 * π * c * t * s : ℝ) * I) * f (p.1, t))
      (cexp (-(2 * π * c * t * s : ℝ) * I) * (-((2 * π * c * t : ℝ) * I) * f (p.1, t))) s := by
    intro s t
    have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * π * c * t * s : ℝ) : ℂ))
        ((2 * π * c * t : ℝ) : ℂ) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * π * c * t)).ofReal_comp
    have h2 := ((h1.neg.mul_const I).cexp).mul_const (f (p.1, t))
    simp only [Pi.neg_apply] at h2
    convert h2 using 1
    ring
  have h := hasDerivAt_integral_of_bounded (M := M) (C := |2 * π * c| * M * C)
    (G := fun s t ↦ cexp (-(2 * π * c * t * s : ℝ) * I) * f (p.1, t))
    (G' := fun s t ↦
      cexp (-(2 * π * c * t * s : ℝ) * I) * (-((2 * π * c * t : ℝ) * I) * f (p.1, t)))
    (fun s ↦ (by fun_prop : Continuous fun t : ℝ ↦ cexp (-(2 * π * c * t * s : ℝ) * I)).mul
      (hf.comp (by fun_prop)))
    (fun s ↦ (by fun_prop : Continuous fun t : ℝ ↦ cexp (-(2 * π * c * t * s : ℝ) * I)).mul
      ((by fun_prop : Continuous fun t : ℝ ↦ -((2 * π * c * t : ℝ) * I)).mul
        (hf.comp (by fun_prop))))
    (fun s t ht ↦ by rw [hM (p.1, t) (Or.inr ht), mul_zero])
    (fun s t ht ↦ by rw [hM (p.1, t) (Or.inr ht), mul_zero, mul_zero])
    (fun s t ↦ by
      by_cases ht : M < |t|
      · rw [hM (p.1, t) (Or.inr ht), mul_zero, mul_zero, norm_zero]
        positivity
      · rw [norm_mul, norm_cexp_neg_mul_I, one_mul, norm_mul, norm_neg, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have ht' : |t| ≤ M := le_of_not_gt ht
        have e : |2 * π * c * t| = |2 * π * c| * |t| := abs_mul _ _
        rw [e]
        gcongr
        exact hC _)
    hd p.2
  simp only [partialFourierIntegral]
  exact h.const_mul _

/-- Integration by parts in the second variable: `F (∂₂ f) (x, k) = 2πi c k F f (x, k)` for `f` of
class `C¹` with compact support. -/
theorem partialFourierIntegral_partialDeriv_one (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : ℝ × ℝ) :
    partialFourierIntegral c (partialDeriv 1 f) p =
      ((2 * π * c * p.2 : ℝ) * I) * partialFourierIntegral c f p := by
  obtain ⟨M, -, hM⟩ := exists_eq_zero_of_hasCompactSupport hc
  have hc' := hasCompactSupport_partialDeriv hc 1
  obtain ⟨M', -, hM'⟩ := exists_eq_zero_of_hasCompactSupport hc'
  have hcont' : Continuous (partialDeriv 1 f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set u : ℝ → ℂ := fun t ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) with hu
  set u' : ℝ → ℂ :=
    fun t ↦ cexp (-(2 * π * c * t * p.2 : ℝ) * I) * (-((2 * π * c * p.2 : ℝ) : ℂ) * I) with hu'
  have hud : ∀ t, HasDerivAt u (u' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * π * c * s * p.2 : ℝ) : ℂ))
        ((2 * π * c * p.2 : ℝ) : ℂ) t := by
      have := ((hasDerivAt_id' t).const_mul (2 * π * c * p.2)).ofReal_comp
      convert this using 1
      · funext s
        push_cast
        ring
      · simp
    have h2 := (h1.neg.mul_const I).cexp
    simp only [Pi.neg_apply] at h2
    exact h2
  have hvd : ∀ t, HasDerivAt (fun t ↦ f (p.1, t)) (partialDeriv 1 f (p.1, t)) t := fun t ↦
    hasDerivAt_partialDeriv_one (x := (p.1, t)) ((hf.differentiable one_ne_zero) _)
  have hucont : Continuous u := by fun_prop
  have hu'cont : Continuous u' := by fun_prop
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (u' := u')
    (v := fun t ↦ f (p.1, t)) (v' := fun t ↦ partialDeriv 1 f (p.1, t))
    (fun t _ ↦ hud t) (fun t _ ↦ hvd t)
    (integrable_of_eq_zero (hucont.mul (hcont'.comp (by fun_prop)))
      fun t ht ↦ by simp only [Pi.mul_apply]; rw [hM' (p.1, t) (Or.inr ht), mul_zero])
    (integrable_of_eq_zero (hu'cont.mul (hf.continuous.comp (by fun_prop)))
      fun t ht ↦ by simp only [Pi.mul_apply]; rw [hM (p.1, t) (Or.inr ht), mul_zero])
    (integrable_of_eq_zero (hucont.mul (hf.continuous.comp (by fun_prop)))
      fun t ht ↦ by simp only [Pi.mul_apply]; rw [hM (p.1, t) (Or.inr ht), mul_zero])
  simp only [partialFourierIntegral]
  simp only [hu, hu'] at key
  rw [key, ← integral_neg, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1 with t
  ring

/-- Equation (2.13) for the derivative in the second variable: `F₂ (-i ∂₂ f) = k F₂ f` for the
partial Fourier integral `F₂` with angular frequency, for `f` of class `C¹` with compact support. -/
theorem partialFourierIntegral_neg_I_mul_partialDeriv_one (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (p : ℝ × ℝ) :
    partialFourierIntegral (2 * π)⁻¹ (fun x ↦ -I * partialDeriv 1 f x) p =
      p.2 * partialFourierIntegral (2 * π)⁻¹ f p := by
  rw [partialFourierIntegral_const_mul_apply, partialFourierIntegral_partialDeriv_one hf hc]
  have h : (2 * π * (2 * π)⁻¹ * p.2 : ℝ) = p.2 := by
    field_simp
  rw [h]
  linear_combination (-(p.2 : ℂ) * partialFourierIntegral (2 * π)⁻¹ f p) * Complex.I_sq

end PartialFourierIntegral

/-! ### The shear and the unitary operator `W = T F₂` -/

section Shear

variable {B : ℝ}

/-- The shear `(y, k) ↦ (y + k / B, k)` of the plane, as a measurable equivalence. Its inverse is
`(x₁, k) ↦ (x₁ - k / B, k)`. -/
def landauShear (B : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 + p.2 / B, p.2)
  invFun p := (p.1 - p.2 / B, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2 / B, p.2))
  measurable_invFun := (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2 / B, p.2))

/-- The shear maps `(y, k)` to `(y + k / B, k)`. -/
@[simp]
theorem landauShear_apply (B : ℝ) (p : ℝ × ℝ) : landauShear B p = (p.1 + p.2 / B, p.2) :=
  rfl

/-- The inverse shear maps `(x₁, k)` to `(x₁ - k / B, k)`. -/
@[simp]
theorem landauShear_symm_apply (B : ℝ) (p : ℝ × ℝ) :
    (landauShear B).symm p = (p.1 - p.2 / B, p.2) :=
  rfl

/-- The shear preserves the Lebesgue measure of the plane. -/
theorem measurePreserving_landauShear (B : ℝ) :
    MeasurePreserving (landauShear B) volume volume := by
  have h : MeasurePreserving (fun p : ℝ × ℝ ↦ (id p.1, p.2 + p.1 / B))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun a c ↦ c + a / B) (by fun_prop)
      (ae_of_all _ fun a ↦ (measurePreserving_add_right volume (a / B)).map_eq)
  rw [Measure.volume_eq_prod]
  have e : (landauShear B : ℝ × ℝ → ℝ × ℝ) =
      Prod.swap ∘ (fun p : ℝ × ℝ ↦ (id p.1, p.2 + p.1 / B)) ∘ Prod.swap := by
    funext p
    simp [landauShear_apply]
  rw [e]
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

/-- The measure identity which makes the shear a unitary weighted composition operator. -/
theorem eNorm_one_sq_smul_map_landauShear (B : ℝ) :
    ‖(1 : ℂ)‖ₑ ^ 2 • (volume : Measure (ℝ × ℝ)).map (landauShear B) = volume := by
  rw [eNorm_one, one_pow, one_smul]
  exact (measurePreserving_landauShear B).map_eq

/-- The shear `(T f) (y, k) = f (y + k / B, k)` of equation (2.14), a unitary operator on
`L²(ℝ²)`. Its inverse is `(T⁻¹ f) (x₁, k) = f (x₁ - k / B, k)`. For `B = 0` it is the identity,
since `k / 0 = 0` in Lean. -/
def landauShearUnitary (B : ℝ) : L² ≃ₗᵢ[ℂ] L² :=
  Lp.smulCompₗᵢ (landauShear B) (1 : ℂ) one_ne_zero (eNorm_one_sq_smul_map_landauShear B)

/-- `(T f) (y, k) = f (y + k / B, k)` almost everywhere. -/
theorem coeFn_landauShearUnitary (B : ℝ) (f : L²) :
    landauShearUnitary B f =ᵐ[volume] fun p ↦ f (p.1 + p.2 / B, p.2) := by
  filter_upwards [Lp.coeFn_smulCompₗᵢ (a := (1 : ℂ)) one_ne_zero
    (eNorm_one_sq_smul_map_landauShear B) f] with p hp
  rw [landauShearUnitary, hp, one_smul, landauShear_apply]

/-- `(T⁻¹ f) (x₁, k) = f (x₁ - k / B, k)` almost everywhere. -/
theorem coeFn_landauShearUnitary_symm (B : ℝ) (f : L²) :
    (landauShearUnitary B).symm f =ᵐ[volume] fun p ↦ f (p.1 - p.2 / B, p.2) := by
  filter_upwards [Lp.coeFn_smulCompₗᵢ_symm (a := (1 : ℂ)) one_ne_zero
    (eNorm_one_sq_smul_map_landauShear B) f] with p hp
  rw [landauShearUnitary, hp, inv_one, one_smul, landauShear_symm_apply]

/-- The unitary operator `W = T F₂` on `L²(ℝ²)` of the proof of Proposition 2.1.1: the partial
Fourier transform `F₂` in the second variable followed by the shear `T` of (2.14). It transforms
the Landau Hamiltonian in the Landau gauge into the harmonic oscillator `-∂_y² + B² y²` in the
first variable, see `EnhancedAreaLaws.magneticHamiltonian_landauGauge_eq_conj`. -/
def landauUnitary (B : ℝ) : L² ≃ₗᵢ[ℂ] L² :=
  Lp.partialFourierAngular.trans (landauShearUnitary B)

/-- `W f = T (F₂ f)`. -/
theorem landauUnitary_apply (B : ℝ) (f : L²) :
    landauUnitary B f = landauShearUnitary B (Lp.partialFourierAngular f) :=
  rfl

/-- `W⁻¹ f = F₂⁻¹ (T⁻¹ f)`. -/
theorem landauUnitary_symm_apply (B : ℝ) (f : L²) :
    (landauUnitary B).symm f = Lp.partialFourierAngular.symm ((landauShearUnitary B).symm f) :=
  rfl

end Shear

/-! ### The operator `W` on test functions -/

section Pointwise

variable {B : ℝ} {f : ℝ × ℝ → ℂ}

/-- The function `W f` for a function `f` on the plane: `(y, k) ↦ (F₂ f) (y + k / B, k)`, where
`(F₂ f) (x₁, k) = (2π) ^ (-1/2) ∫ exp (-i k x₂) f (x₁, x₂) dx₂` is the partial Fourier integral
with angular frequency. -/
def landauIntegral (B : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialFourierIntegral (2 * π)⁻¹ f (p.1 + p.2 / B, p.2)

/-- The function `W⁻¹ f` for a function `f` of the variables `(y, k)`: the inverse partial Fourier
integral `(x₁, x₂) ↦ (2π) ^ (-1/2) ∫ exp (i k x₂) f (x₁ - k / B, k) dk`. -/
def landauIntegralInv (B : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialFourierIntegral (-(2 * π)⁻¹) (fun q ↦ f (q.1 - q.2 / B, q.2)) p

/-- The function `(x₁, k) ↦ f (x₁ - k / B, k)` has compact support if `f` has. -/
private theorem hasCompactSupport_comp_shear_symm (hc : HasCompactSupport f) :
    HasCompactSupport fun q : ℝ × ℝ ↦ f (q.1 - q.2 / B, q.2) := by
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toEquiv := (landauShear B).symm.toEquiv
      continuous_toFun := (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2 / B, p.2))
      continuous_invFun := (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 + p.2 / B, p.2)) }
  exact hc.comp_homeomorph e

/-- The function `(x₁, k) ↦ f (x₁ - k / B, k)` is of class `Cⁿ` if `f` is. -/
private theorem contDiff_comp_shear_symm {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun q : ℝ × ℝ ↦ f (q.1 - q.2 / B, q.2) :=
  hf.comp ((contDiff_fst.sub (contDiff_snd.div_const B)).prodMk contDiff_snd)

/-- The function `W f` is of class `Cⁿ` for `f` of class `Cⁿ` with compact support. -/
theorem contDiff_landauIntegral {n : ℕ} (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ContDiff ℝ n (landauIntegral B f) :=
  (contDiff_partialFourierIntegral hf hc).comp
    ((contDiff_fst.add (contDiff_snd.div_const B)).prodMk contDiff_snd)

/-- The function `W⁻¹ f` is of class `Cⁿ` for `f` of class `Cⁿ` with compact support. -/
theorem contDiff_landauIntegralInv {n : ℕ} (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ContDiff ℝ n (landauIntegralInv B f) :=
  contDiff_partialFourierIntegral (contDiff_comp_shear_symm hf)
    (hasCompactSupport_comp_shear_symm hc)

/-- On continuous functions with compact support, the partial Fourier transform with angular
frequency is given by the partial Fourier integral. -/
private theorem partialFourierAngular_toLp_ae_eq (hf : Continuous f) (hc : HasCompactSupport f)
    (h : MemLp f 2 volume) :
    Lp.partialFourierAngular (h.toLp f) =ᵐ[volume] partialFourierIntegral (2 * π)⁻¹ f :=
  Lp.coeFn_partialFourierScaled_toLp _ h (ae_of_all _ (integrable_slice hf hc))

/-- On continuous functions with compact support, the inverse of the partial Fourier transform
with angular frequency is given by the partial Fourier integral with scale `-(2π)⁻¹`. -/
private theorem partialFourierAngular_symm_toLp_ae_eq (hf : Continuous f)
    (hc : HasCompactSupport f) (h : MemLp f 2 volume) :
    Lp.partialFourierAngular.symm (h.toLp f) =ᵐ[volume] partialFourierIntegral (-(2 * π)⁻¹) f := by
  rw [Lp.partialFourierAngular_symm]
  exact Lp.coeFn_partialFourierScaled_toLp _ h (ae_of_all _ (integrable_slice hf hc))

/-- `W f` is given by `EnhancedAreaLaws.landauIntegral B f` for continuous `f` with compact
support. -/
theorem landauUnitary_toLp_ae_eq (hf : Continuous f) (hc : HasCompactSupport f)
    (h : MemLp f 2 volume) : landauUnitary B (h.toLp f) =ᵐ[volume] landauIntegral B f := by
  have h2 := (measurePreserving_landauShear B).quasiMeasurePreserving.ae_eq_comp
    (partialFourierAngular_toLp_ae_eq hf hc h)
  filter_upwards [coeFn_landauShearUnitary B (Lp.partialFourierAngular (h.toLp f)), h2]
    with p hp1 hp2
  rw [landauUnitary_apply, hp1]
  exact hp2

/-- `W⁻¹ f` is given by `EnhancedAreaLaws.landauIntegralInv B f` for continuous `f` with compact
support. -/
theorem landauUnitary_symm_toLp_ae_eq (hf : Continuous f) (hc : HasCompactSupport f)
    (h : MemLp f 2 volume) :
    (landauUnitary B).symm (h.toLp f) =ᵐ[volume] landauIntegralInv B f := by
  have hg : MemLp (fun q : ℝ × ℝ ↦ f (q.1 - q.2 / B, q.2)) 2 volume :=
    h.comp_measurePreserving (measurePreserving_landauShear B).symm
  have e : (landauShearUnitary B).symm (h.toLp f) = hg.toLp _ := by
    refine Lp.ext ((coeFn_landauShearUnitary_symm B _).trans ?_)
    refine EventuallyEq.trans ?_ hg.coeFn_toLp.symm
    have := (measurePreserving_landauShear B).symm.quasiMeasurePreserving.ae_eq_comp
      h.coeFn_toLp
    exact this
  rw [landauUnitary_symm_apply, e]
  exact partialFourierAngular_symm_toLp_ae_eq (hf.comp (by fun_prop))
    (hasCompactSupport_comp_shear_symm hc) hg

/-- The function `W f` is square integrable for continuous `f` with compact support. -/
theorem memLp_landauIntegral (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (landauIntegral B f) 2 volume :=
  (Lp.memLp _).ae_eq (landauUnitary_toLp_ae_eq hf hc (hf.memLp_of_hasCompactSupport hc))

/-- The function `W⁻¹ f` is square integrable for continuous `f` with compact support. -/
theorem memLp_landauIntegralInv (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (landauIntegralInv B f) 2 volume :=
  (Lp.memLp _).ae_eq (landauUnitary_symm_toLp_ae_eq hf hc (hf.memLp_of_hasCompactSupport hc))

/-- `∫ conj φ F = ⟪φ, F⟫` for square integrable `φ`. -/
private theorem integral_conj_mul_eq_inner {Φ : ℝ × ℝ → ℂ} (hΦ : MemLp Φ 2 volume) (F : L²) :
    ∫ p, conj (Φ p) * F p = ⟪hΦ.toLp Φ, F⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hΦ.coeFn_toLp] with p hp
  rw [hp, RCLike.inner_apply']

/-- Transfer of integrals: `∫ conj φ (W⁻¹ F) = ∫ conj (W φ) F` for continuous `φ` with compact
support. -/
theorem integral_conj_mul_landauUnitary_symm (hf : Continuous f) (hc : HasCompactSupport f)
    (F : L²) :
    ∫ x, conj (f x) * (landauUnitary B).symm F x = ∫ p, conj (landauIntegral B f p) * F p := by
  have h := hf.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc
  rw [integral_conj_mul_eq_inner h, ← LinearIsometryEquiv.inner_map_eq_flip, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [landauUnitary_toLp_ae_eq (B := B) hf hc h] with p hp
  rw [hp, RCLike.inner_apply']

/-- Transfer of integrals: `∫ conj ψ (W u) = ∫ conj (W⁻¹ ψ) u` for continuous `ψ` with compact
support. -/
theorem integral_conj_mul_landauUnitary (hf : Continuous f) (hc : HasCompactSupport f) (u : L²) :
    ∫ p, conj (f p) * landauUnitary B u p = ∫ x, conj (landauIntegralInv B f x) * u x := by
  have h := hf.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc
  rw [integral_conj_mul_eq_inner h, ← LinearIsometryEquiv.symm_symm (landauUnitary B),
    ← LinearIsometryEquiv.inner_map_eq_flip, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [landauUnitary_symm_toLp_ae_eq (B := B) hf hc h] with p hp
  rw [hp, RCLike.inner_apply']

/-- The magnetic derivative `D₁ = -i ∂₁` in the Landau gauge. -/
theorem magneticDeriv_landauGauge_zero (B : ℝ) (f : ℝ × ℝ → ℂ) :
    magneticDeriv (landauGauge B) 0 f = fun x ↦ -I * partialDeriv 0 f x := by
  funext x
  simp [magneticDeriv, landauGauge]

/-- The magnetic derivative `D₂ = -i ∂₂ - B x₁` in the Landau gauge. -/
theorem magneticDeriv_landauGauge_one (B : ℝ) (f : ℝ × ℝ → ℂ) :
    magneticDeriv (landauGauge B) 1 f =
      fun x ↦ -I * partialDeriv 1 f x - ((B * x.1 : ℝ) : ℂ) * f x := by
  funext x
  simp [magneticDeriv, landauGauge]

/-- The derivative of `W f` in the first variable: `∂_y (W f) = W (∂₁ f)`, for `f` of class `C¹`
with compact support. -/
theorem hasDerivAt_landauIntegral_fst (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ landauIntegral B f (s, p.2)) (landauIntegral B (partialDeriv 0 f) p)
      p.1 :=
  (hasDerivAt_partialFourierIntegral_fst hf hc (p.1 + p.2 / B, p.2)).comp_add_const p.1 (p.2 / B)

/-- Equation (2.15) for the first magnetic derivative: `W (D₁ f) = -i ∂_y (W f)`, for `f` of class
`C¹` with compact support. -/
theorem landauIntegral_magneticDeriv_zero (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : ℝ × ℝ) :
    landauIntegral B (magneticDeriv (landauGauge B) 0 f) p =
      -I * deriv (fun s ↦ landauIntegral B f (s, p.2)) p.1 := by
  rw [(hasDerivAt_landauIntegral_fst hf hc p).deriv, magneticDeriv_landauGauge_zero]
  exact partialFourierIntegral_const_mul_apply (-I) _

/-- Equation (2.15) for the second magnetic derivative: `W (D₂ f) = -B y (W f)`, for `f` of class
`C¹` with compact support. -/
theorem landauIntegral_magneticDeriv_one (hB : B ≠ 0) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (p : ℝ × ℝ) :
    landauIntegral B (magneticDeriv (landauGauge B) 1 f) p =
      -((B * p.1 : ℝ) : ℂ) * landauIntegral B f p := by
  have hP1 : Continuous (partialDeriv 1 f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc1 := hasCompactSupport_partialDeriv hc 1
  have hx : Continuous fun x : ℝ × ℝ ↦ ((B * x.1 : ℝ) : ℂ) := by fun_prop
  rw [magneticDeriv_landauGauge_one]
  simp only [landauIntegral]
  rw [partialFourierIntegral_sub_apply (f := fun x ↦ -I * partialDeriv 1 f x)
      (g := fun x ↦ ((B * x.1 : ℝ) : ℂ) * f x)
      (integrable_slice (continuous_const.mul hP1) hc1.mul_left _)
      (integrable_slice (hx.mul hf.continuous) hc.mul_left _),
    partialFourierIntegral_const_mul_apply, partialFourierIntegral_partialDeriv_one hf hc,
    partialFourierIntegral_mul_fst_apply (fun t ↦ ((B * t : ℝ) : ℂ))]
  have h1 : (2 * π * (2 * π)⁻¹ * p.2 : ℝ) = p.2 := by
    field_simp
  have h2 : (B * (p.1 + p.2 / B) : ℝ) = B * p.1 + p.2 := by
    field_simp
  simp only [h1, h2]
  push_cast
  linear_combination (-(p.2 : ℂ) * partialFourierIntegral (2 * π)⁻¹ f (p.1 + p.2 / B, p.2)) *
    Complex.I_sq

/-- The harmonic oscillator `-∂_y² + B² y²` acting in the first variable `y` of functions
`φ (y, k)` on the plane, as a differential expression. -/
def oscillatorFstOp (B : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p

/-- Equations (2.13) and (2.15): `W (H_{A_L} f) = (-∂_y² + B² y²) (W f)` for `f` of class `C²` with
compact support. -/
theorem landauIntegral_magneticLaplacian (hB : B ≠ 0) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (p : ℝ × ℝ) :
    landauIntegral B (magneticLaplacian (landauGauge B) f) p =
      oscillatorFstOp B (landauIntegral B f) p := by
  have hA : ContDiff ℝ 1 (landauGauge B) := contDiff_landauGauge B
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hD0 : ContDiff ℝ 1 (magneticDeriv (landauGauge B) 0 f) := contDiff_magneticDeriv hA hf 0
  have hD1 : ContDiff ℝ 1 (magneticDeriv (landauGauge B) 1 f) := contDiff_magneticDeriv hA hf 1
  have hc0 := hasCompactSupport_magneticDeriv hc (landauGauge B) 0
  have hc1 := hasCompactSupport_magneticDeriv hc (landauGauge B) 1
  have hadd : landauIntegral B (magneticLaplacian (landauGauge B) f) p =
      landauIntegral B (magneticDeriv (landauGauge B) 0 (magneticDeriv (landauGauge B) 0 f)) p +
        landauIntegral B
          (magneticDeriv (landauGauge B) 1 (magneticDeriv (landauGauge B) 1 f)) p :=
    partialFourierIntegral_add_apply
      (integrable_slice (continuous_magneticDeriv hA.continuous hD0 0)
        (hasCompactSupport_magneticDeriv hc0 _ 0) _)
      (integrable_slice (continuous_magneticDeriv hA.continuous hD1 1)
        (hasCompactSupport_magneticDeriv hc1 _ 1) _)
  have e : (fun s ↦ landauIntegral B (magneticDeriv (landauGauge B) 0 f) (s, p.2)) =
      fun s ↦ -I * deriv (fun s' ↦ landauIntegral B f (s', p.2)) s := by
    funext s
    exact landauIntegral_magneticDeriv_zero hf1 hc (s, p.2)
  rw [hadd, landauIntegral_magneticDeriv_zero hD0 hc0, landauIntegral_magneticDeriv_one hB hD1 hc1,
    landauIntegral_magneticDeriv_one hB hf1 hc, e, deriv_const_mul_field, oscillatorFstOp,
    iteratedDeriv_succ, iteratedDeriv_one]
  push_cast
  linear_combination (deriv (deriv fun s' ↦ landauIntegral B f (s', p.2)) p.1) * Complex.I_sq

/-- The derivative of `W⁻¹ f` in the second variable: `∂₂ (W⁻¹ f) = W⁻¹ (i k f)`, for `f` of class
`C¹` with compact support. -/
theorem partialDeriv_one_landauIntegralInv (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    partialDeriv 1 (landauIntegralInv B f) = landauIntegralInv B (fun q ↦ (q.2 : ℂ) * I * f q) := by
  funext x
  rw [partialDeriv_one_eq_deriv ((contDiff_landauIntegralInv (n := 1) hf hc).differentiable
    one_ne_zero x)]
  simp only [landauIntegralInv]
  rw [(hasDerivAt_partialFourierIntegral_snd ((contDiff_comp_shear_symm hf).continuous)
    (hasCompactSupport_comp_shear_symm hc) x).deriv]
  congr 1 with q
  have h : (2 * π * -(2 * π)⁻¹ * q.2 : ℝ) = -q.2 := by
    field_simp
  rw [h]
  push_cast
  ring

/-- The first magnetic derivative of `W⁻¹ f` in the Landau gauge: `D₁ (W⁻¹ f) = W⁻¹ (-i ∂_y f)`, for
`f` of class `C¹` with compact support in the variables `(y, k)`. -/
theorem magneticDeriv_zero_landauIntegralInv (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (x : ℝ × ℝ) :
    magneticDeriv (landauGauge B) 0 (landauIntegralInv B f) x =
      landauIntegralInv B (fun q ↦ -I * deriv (fun y ↦ f (y, q.2)) q.1) x := by
  rw [magneticDeriv_landauGauge_zero]
  beta_reduce
  rw [partialDeriv_zero_eq_deriv
    ((contDiff_landauIntegralInv (n := 1) hf hc).differentiable one_ne_zero x)]
  simp only [landauIntegralInv]
  rw [(hasDerivAt_partialFourierIntegral_fst (contDiff_comp_shear_symm hf)
    (hasCompactSupport_comp_shear_symm hc) x).deriv, ← partialFourierIntegral_const_mul_apply]
  congr 1 with q
  rw [partialDeriv_zero_eq_deriv ((contDiff_comp_shear_symm hf).differentiable one_ne_zero q)]
  exact congrArg _ (deriv_comp_sub_const (f := fun y ↦ f (y, q.2)) (a := q.2 / B) (x := q.1))

/-- The second magnetic derivative of `W⁻¹ f` in the Landau gauge: `D₂ (W⁻¹ f) = W⁻¹ (-B y f)`, for
`f` of class `C¹` with compact support in the variables `(y, k)`. -/
theorem magneticDeriv_one_landauIntegralInv (hB : B ≠ 0) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (x : ℝ × ℝ) :
    magneticDeriv (landauGauge B) 1 (landauIntegralInv B f) x =
      landauIntegralInv B (fun q ↦ -((B * q.1 : ℝ) : ℂ) * f q) x := by
  have hh : Continuous fun q : ℝ × ℝ ↦ f (q.1 - q.2 / B, q.2) :=
    (contDiff_comp_shear_symm hf).continuous
  have hhc := hasCompactSupport_comp_shear_symm (B := B) hc
  have hk : Continuous fun q : ℝ × ℝ ↦ -I * ((q.2 : ℂ) * I * f (q.1 - q.2 / B, q.2)) :=
    continuous_const.mul ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2 : ℂ) * I).mul hh)
  have hx : Continuous fun q : ℝ × ℝ ↦ ((B * q.1 : ℝ) : ℂ) * f (q.1 - q.2 / B, q.2) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ ((B * q.1 : ℝ) : ℂ)).mul hh
  have e : (fun q : ℝ × ℝ ↦ -((B * (q.1 - q.2 / B) : ℝ) : ℂ) * f (q.1 - q.2 / B, q.2)) =
      fun q ↦ -I * ((q.2 : ℂ) * I * f (q.1 - q.2 / B, q.2)) -
        ((B * q.1 : ℝ) : ℂ) * f (q.1 - q.2 / B, q.2) := by
    funext q
    have h1 : (B * (q.1 - q.2 / B) : ℝ) = B * q.1 - q.2 := by
      field_simp
    rw [h1]
    push_cast
    linear_combination ((q.2 : ℂ) * f (q.1 - q.2 / B, q.2)) * Complex.I_sq
  rw [magneticDeriv_landauGauge_one, partialDeriv_one_landauIntegralInv hf hc]
  change _ = partialFourierIntegral (-(2 * π)⁻¹)
    (fun q ↦ -((B * (q.1 - q.2 / B) : ℝ) : ℂ) * f (q.1 - q.2 / B, q.2)) x
  rw [e, partialFourierIntegral_sub_apply
      (f := fun q ↦ -I * ((q.2 : ℂ) * I * f (q.1 - q.2 / B, q.2)))
      (g := fun q ↦ ((B * q.1 : ℝ) : ℂ) * f (q.1 - q.2 / B, q.2))
      (integrable_slice hk hhc.mul_left.mul_left x.1) (integrable_slice hx hhc.mul_left x.1),
    partialFourierIntegral_const_mul_apply,
    partialFourierIntegral_mul_fst_apply (fun t ↦ ((B * t : ℝ) : ℂ))]
  rfl

/-- Equations (2.13) and (2.15) for the inverse transform:
`H_{A_L} (W⁻¹ f) = W⁻¹ ((-∂_y² + B² y²) f)` pointwise, for `f` of class `C²` with compact support in
the variables `(y, k)`, with the differential expression `landauGaugeOp` of (2.12). -/
theorem landauGaugeOp_landauIntegralInv (hB : B ≠ 0) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : ℝ × ℝ) :
    landauGaugeOp B (landauIntegralInv B f) x = landauIntegralInv B (oscillatorFstOp B f) x := by
  set h : ℝ × ℝ → ℂ := fun q ↦ f (q.1 - q.2 / B, q.2) with hh
  have hg : landauIntegralInv B f = partialFourierIntegral (-(2 * π)⁻¹) h := rfl
  have h2 : ContDiff ℝ 2 h := contDiff_comp_shear_symm hf
  have hhc : HasCompactSupport h := hasCompactSupport_comp_shear_symm hc
  set m : ℝ × ℝ → ℂ := fun q ↦ -((2 * π * -(2 * π)⁻¹ * q.2 : ℝ) * I) with hm_def
  have hmc : Continuous m := by fun_prop
  have hP0 : ContDiff ℝ 1 (partialDeriv 0 h) := contDiff_partialDeriv (n := 1) h2 0
  have hP0c := hasCompactSupport_partialDeriv hhc 0
  have hP00 : Continuous (partialDeriv 0 (partialDeriv 0 h)) :=
    (contDiff_partialDeriv (n := 0) hP0 0).continuous
  have hP00c := hasCompactSupport_partialDeriv hP0c 0
  have hmh : Continuous fun q ↦ m q * h q := hmc.mul h2.continuous
  have hmhc : HasCompactSupport fun q ↦ m q * h q := hhc.mul_left
  have hmmh : Continuous fun q ↦ m q * (m q * h q) := hmc.mul hmh
  have hmmhc : HasCompactSupport fun q ↦ m q * (m q * h q) := hmhc.mul_left
  have d1 : deriv (fun s ↦ partialFourierIntegral (-(2 * π)⁻¹) h (s, x.2)) =
      fun s ↦ partialFourierIntegral (-(2 * π)⁻¹) (partialDeriv 0 h) (s, x.2) :=
    funext fun s ↦ (hasDerivAt_partialFourierIntegral_fst (h2.of_le one_le_two) hhc (s, x.2)).deriv
  have d11 : deriv (fun s ↦ partialFourierIntegral (-(2 * π)⁻¹) (partialDeriv 0 h) (s, x.2)) x.1 =
      partialFourierIntegral (-(2 * π)⁻¹) (partialDeriv 0 (partialDeriv 0 h)) x :=
    (hasDerivAt_partialFourierIntegral_fst hP0 hP0c x).deriv
  have d2 : deriv (fun s ↦ partialFourierIntegral (-(2 * π)⁻¹) h (x.1, s)) =
      fun s ↦ partialFourierIntegral (-(2 * π)⁻¹) (fun q ↦ m q * h q) (x.1, s) :=
    funext fun s ↦ (hasDerivAt_partialFourierIntegral_snd h2.continuous hhc (x.1, s)).deriv
  have d22 : deriv (fun s ↦ partialFourierIntegral (-(2 * π)⁻¹) (fun q ↦ m q * h q) (x.1, s)) x.2 =
      partialFourierIntegral (-(2 * π)⁻¹) (fun q ↦ m q * (m q * h q)) x :=
    (hasDerivAt_partialFourierIntegral_snd hmh hmhc x).deriv
  rw [hg, landauGaugeOp_eq_deriv, d1, d11, d2, d22]
  beta_reduce
  rw [Prod.mk.eta]
  -- the integrand of the right hand side
  have e : (fun q ↦ oscillatorFstOp B f (q.1 - q.2 / B, q.2)) = fun q ↦
      ((2 * I * B * q.1) * (m q * h q) + ((B * q.1) ^ 2 : ℂ) * h q) -
        (partialDeriv 0 (partialDeriv 0 h) q + m q * (m q * h q)) := by
    funext q
    have hq : partialDeriv 0 (partialDeriv 0 h) q =
        iteratedDeriv 2 (fun y ↦ f (y, q.2)) (q.1 - q.2 / B) := by
      rw [partialDeriv_zero_partialDeriv_zero h2]
      exact congrFun (iteratedDeriv_comp_sub_const 2 (fun y ↦ f (y, q.2)) (q.2 / B)) q.1
    have hcq : (2 * π * -(2 * π)⁻¹ * q.2 : ℝ) = -q.2 := by
      field_simp
    have hBq : (B ^ 2 * (q.1 - q.2 / B) ^ 2 : ℝ) = (B * q.1 - q.2) ^ 2 := by
      field_simp
    rw [oscillatorFstOp, hq, hm_def]
    simp only [hcq, hBq, hh]
    push_cast
    linear_combination (-(2 * (B : ℂ) * q.1 * q.2 * f (q.1 - q.2 / B, q.2)) +
      (q.2 : ℂ) ^ 2 * f (q.1 - q.2 / B, q.2)) * Complex.I_sq
  have i1 : ∀ F : ℝ × ℝ → ℂ, Continuous F → HasCompactSupport F →
      Integrable fun t ↦ F (x.1, t) := fun F hF hFc ↦ integrable_slice hF hFc x.1
  change _ =
    partialFourierIntegral (-(2 * π)⁻¹) (fun q ↦ oscillatorFstOp B f (q.1 - q.2 / B, q.2)) x
  rw [e,
    partialFourierIntegral_sub_apply
      (f := fun q ↦ (2 * I * B * q.1) * (m q * h q) + ((B * q.1) ^ 2 : ℂ) * h q)
      (g := fun q ↦ partialDeriv 0 (partialDeriv 0 h) q + m q * (m q * h q))
      (i1 _ ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ 2 * I * B * q.1).mul hmh |>.add
        ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ ((B * q.1) ^ 2 : ℂ)).mul h2.continuous))
        (hmhc.mul_left.add hhc.mul_left))
      (i1 _ (hP00.add hmmh) (hP00c.add hmmhc)),
    partialFourierIntegral_add_apply
      (f := fun q ↦ (2 * I * B * q.1) * (m q * h q)) (g := fun q ↦ ((B * q.1) ^ 2 : ℂ) * h q)
      (i1 _ ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ 2 * I * B * q.1).mul hmh) hmhc.mul_left)
      (i1 _ ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ ((B * q.1) ^ 2 : ℂ)).mul h2.continuous)
        hhc.mul_left),
    partialFourierIntegral_add_apply
      (f := partialDeriv 0 (partialDeriv 0 h)) (g := fun q ↦ m q * (m q * h q))
      (i1 _ hP00 hP00c) (i1 _ hmmh hmmhc),
    partialFourierIntegral_mul_fst_apply (fun t ↦ 2 * I * B * t),
    partialFourierIntegral_mul_fst_apply (fun t ↦ ((B * t) ^ 2 : ℂ))]
  ring

/-- Equations (2.13) and (2.15) for the inverse transform, with the magnetic Laplacian:
`(-i ∇ - A_L)² (W⁻¹ f) = W⁻¹ ((-∂_y² + B² y²) f)` pointwise, for `f` of class `C²` with compact
support in the variables `(y, k)`. -/
theorem magneticLaplacian_landauIntegralInv (hB : B ≠ 0) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : ℝ × ℝ) :
    magneticLaplacian (landauGauge B) (landauIntegralInv B f) x =
      landauIntegralInv B (oscillatorFstOp B f) x := by
  rw [magneticLaplacian_landauGauge B (contDiff_landauIntegralInv (n := 2) hf hc),
    landauGaugeOp_landauIntegralInv hB hf hc]

end Pointwise

/-! ### Cut-off functions in the second variable -/

section Cutoff

/-- A smooth bump function on `ℝ` with `χ = 1` on `[-1, 1]` and `χ = 0` outside `(-2, 2)`. -/
private def cutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off function `t ↦ χ (t / R)`. -/
private def cutoff (R t : ℝ) : ℝ :=
  cutoffBump (t / R)

private theorem cutoff_nonneg (R t : ℝ) : 0 ≤ cutoff R t :=
  cutoffBump.nonneg

private theorem cutoff_le_one (R t : ℝ) : cutoff R t ≤ 1 :=
  cutoffBump.le_one

private theorem norm_cutoff_le_one (R t : ℝ) : ‖(cutoff R t : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg R t)]
  exact cutoff_le_one R t

private theorem cutoff_eq_zero {R t : ℝ} (hR : 0 < R) (ht : 2 * R < |t|) : cutoff R t = 0 := by
  refine cutoffBump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, le_div_iff₀ hR]
  exact ht.le

private theorem contDiff_cutoffBump {n : ℕ} : ContDiff ℝ n cutoffBump :=
  cutoffBump.contDiff

/-- Near points `s` with `|s| < 1`, the bump function is constant. -/
private theorem cutoffBump_eventuallyEq_one {s : ℝ} (hs : |s| < 1) :
    (cutoffBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ 1 :=
  cutoffBump.eventuallyEq_one_of_mem_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hs)

private theorem deriv_cutoffBump_eq_zero {s : ℝ} (hs : |s| < 1) :
    deriv (cutoffBump : ℝ → ℝ) s = 0 := by
  rw [(cutoffBump_eventuallyEq_one hs).deriv_eq, deriv_const]

private theorem deriv_deriv_cutoffBump_eq_zero {s : ℝ} (hs : |s| < 1) :
    deriv (deriv (cutoffBump : ℝ → ℝ)) s = 0 := by
  have h : deriv (cutoffBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ 0 := by
    have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact deriv_cutoffBump_eq_zero ht
  rw [h.deriv_eq, deriv_const]

private theorem exists_abs_deriv_cutoffBump_le :
    ∃ C, ∀ s, |deriv (cutoffBump : ℝ → ℝ) s| ≤ C := by
  obtain ⟨C, hC⟩ := (contDiff_cutoffBump (n := 1)).continuous_deriv le_rfl
    |>.bounded_above_of_compact_support cutoffBump.hasCompactSupport.deriv
  exact ⟨C, fun s ↦ by simpa only [Real.norm_eq_abs] using hC s⟩

private theorem exists_abs_deriv_deriv_cutoffBump_le :
    ∃ C, ∀ s, |deriv (deriv (cutoffBump : ℝ → ℝ)) s| ≤ C := by
  have h : ContDiff ℝ 1 (deriv (cutoffBump : ℝ → ℝ)) :=
    (contDiff_succ_iff_deriv (n := 1).1 (contDiff_cutoffBump (n := 2))).2.2
  obtain ⟨C, hC⟩ := (h.continuous_deriv le_rfl).bounded_above_of_compact_support
    cutoffBump.hasCompactSupport.deriv.deriv
  exact ⟨C, fun s ↦ by simpa only [Real.norm_eq_abs] using hC s⟩

/-- For every `t`, eventually `|t / (n + 1)| < 1`. -/
private theorem eventually_abs_div_lt_one (t : ℝ) : ∀ᶠ n : ℕ in atTop, |t / (n + 1)| < 1 := by
  filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
  have h1 : |t| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : (0 : ℝ) < n + 1 := by positivity
  rw [abs_div, abs_of_pos h2, div_lt_one h2]
  linarith

private theorem eventually_cutoff_eq_one (t : ℝ) : ∀ᶠ n : ℕ in atTop, cutoff (n + 1) t = 1 := by
  filter_upwards [eventually_abs_div_lt_one t] with n hn
  exact (cutoffBump_eventuallyEq_one hn).eq_of_nhds

/-- The cut-off function multiplied with a function of class `Cⁿ` is of class `Cⁿ`. -/
private theorem contDiff_cutoff_mul {n : ℕ} (R : ℝ) {Ψ : ℝ × ℝ → ℂ}
    (hΨ : ContDiff ℝ n Ψ) : ContDiff ℝ n fun p : ℝ × ℝ ↦ (cutoff R p.2 : ℂ) * Ψ p :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffBump.comp
    (contDiff_snd.div_const R))).mul hΨ

/-- A function on the plane which vanishes outside a rectangle has compact support. -/
private theorem hasCompactSupport_of_eq_zero_rect {g : ℝ × ℝ → ℂ} {A M : ℝ}
    (h : ∀ p : ℝ × ℝ, A < |p.1| ∨ M < |p.2| → g p = 0) : HasCompactSupport g := by
  refine HasCompactSupport.intro ((isCompact_Icc (a := -A) (b := A)).prod
    (isCompact_Icc (a := -M) (b := M))) fun p hp ↦ h p ?_
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  exact hp ⟨abs_le.1 hcon.1, abs_le.1 hcon.2⟩

/-- The cut-off of a function whose support is bounded in the first variable, locally uniformly in
the second variable, has compact support. -/
private theorem hasCompactSupport_cutoff_mul {Ψ : ℝ × ℝ → ℂ}
    (hsupp : ∀ M, ∃ A, ∀ p : ℝ × ℝ, |p.2| ≤ M → A < |p.1| → Ψ p = 0) (n : ℕ) :
    HasCompactSupport fun p : ℝ × ℝ ↦ (cutoff (n + 1) p.2 : ℂ) * Ψ p := by
  obtain ⟨A, hA⟩ := hsupp (2 * (n + 1))
  refine hasCompactSupport_of_eq_zero_rect (A := A) (M := 2 * (n + 1)) fun p hp ↦ ?_
  by_cases h2 : 2 * ((n : ℝ) + 1) < |p.2|
  · rw [cutoff_eq_zero (by positivity) h2, Complex.ofReal_zero, zero_mul]
  · rcases hp with h1 | h1
    · rw [hA p (le_of_not_gt h2) h1, mul_zero]
    · exact absurd h1 h2

/-- `∫ χ (p.2 / (n + 1)) h p → ∫ h` for integrable `h`, by dominated convergence. -/
private theorem tendsto_integral_cutoff_mul {h : ℝ × ℝ → ℂ} (hh : Integrable h) :
    Tendsto (fun n : ℕ ↦ ∫ p, (cutoff (n + 1) p.2 : ℂ) * h p) atTop (𝓝 (∫ p, h p)) := by
  refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖h p‖) (fun n ↦ ?_) hh.norm
    (fun n ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp ((contDiff_cutoffBump (n := 0)).continuous.comp
      (continuous_snd.div_const _))).aestronglyMeasurable).mul hh.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le_one _ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one p.2] with n hn
    rw [hn, Complex.ofReal_one, one_mul]

end Cutoff

/-! ### Extension of weak identities from test functions by cut-offs -/

section Extension

variable {B : ℝ}

/-- The weak identity of the harmonic oscillator in the first variable extends from test functions
to functions `Ψ` of class `C²` whose support is bounded in `y`, locally uniformly in `k`, if `Ψ` and
`(-∂_y² + B² y²) Ψ` are square integrable. The proof cuts off with `χ (k / R)`, which commutes with
the oscillator, and lets `R → ∞`. -/
private theorem integral_conj_oscillatorFstOp_mul_eq (hB : 0 < B) {F G : L²}
    (hFG : (F, G) ∈ (harmonicOscillatorFst hB).graph) {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ)
    (hsupp : ∀ M, ∃ A, ∀ p : ℝ × ℝ, |p.2| ≤ M → A < |p.1| → Ψ p = 0)
    (h0 : MemLp Ψ 2 volume) (h2 : MemLp (oscillatorFstOp B Ψ) 2 volume) :
    ∫ p, conj (oscillatorFstOp B Ψ p) * F p = ∫ p, conj (Ψ p) * G p := by
  have hn : ∀ n : ℕ, ∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (oscillatorFstOp B Ψ p) * F p) =
      ∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (Ψ p) * G p) := by
    intro n
    have h := (mem_graph_harmonicOscillatorFst_iff hB).1 hFG _ (contDiff_cutoff_mul (n + 1) hΨ)
      (hasCompactSupport_cutoff_mul hsupp n)
    calc ∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (oscillatorFstOp B Ψ p) * F p)
        = ∫ p, conj (-iteratedDeriv 2 (fun y ↦ (cutoff (n + 1) p.2 : ℂ) * Ψ (y, p.2)) p.1 +
            ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * ((cutoff (n + 1) p.2 : ℂ) * Ψ p)) * F p := by
          congr 1 with p
          rw [iteratedDeriv_const_mul_field, oscillatorFstOp]
          simp only [map_add, map_neg, map_mul, Complex.conj_ofReal]
          ring
      _ = ∫ p, conj ((cutoff (n + 1) p.2 : ℂ) * Ψ p) * G p := h
      _ = ∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (Ψ p) * G p) := by
          congr 1 with p
          rw [map_mul, Complex.conj_ofReal]
          ring
  have hL := tendsto_integral_cutoff_mul (h2.star.integrable_mul (Lp.memLp F))
  have hR := tendsto_integral_cutoff_mul (h0.star.integrable_mul (Lp.memLp G))
  exact tendsto_nhds_unique (hL.congr hn) hR

/-- The weak first derivative in the first variable extends from test functions to functions `Ψ`
of class `C¹` whose support is bounded in `y`, locally uniformly in `k`, if `Ψ` and `∂_y Ψ` are
square integrable. -/
private theorem integral_conj_deriv_mul_eq {F V : L²}
    (hV : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ p, conj (deriv (fun y ↦ φ (y, p.2)) p.1) * F p = -∫ p, conj (φ p) * V p)
    {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
    (hsupp : ∀ M, ∃ A, ∀ p : ℝ × ℝ, |p.2| ≤ M → A < |p.1| → Ψ p = 0)
    (h0 : MemLp Ψ 2 volume)
    (h1 : MemLp (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Ψ (y, p.2)) p.1) 2 volume) :
    ∫ p, conj (deriv (fun y ↦ Ψ (y, p.2)) p.1) * F p = -∫ p, conj (Ψ p) * V p := by
  have hn : ∀ n : ℕ,
      ∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (deriv (fun y ↦ Ψ (y, p.2)) p.1) * F p) =
        -∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (Ψ p) * V p) := by
    intro n
    have h := hV _ (contDiff_cutoff_mul (n + 1) hΨ) (hasCompactSupport_cutoff_mul hsupp n)
    calc ∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (deriv (fun y ↦ Ψ (y, p.2)) p.1) * F p)
        = ∫ p, conj (deriv (fun y ↦ (cutoff (n + 1) p.2 : ℂ) * Ψ (y, p.2)) p.1) * F p := by
          congr 1 with p
          rw [deriv_const_mul_field, map_mul, Complex.conj_ofReal]
          ring
      _ = -∫ p, conj ((cutoff (n + 1) p.2 : ℂ) * Ψ p) * V p := h
      _ = -∫ p, (cutoff (n + 1) p.2 : ℂ) * (conj (Ψ p) * V p) := by
          congr 2 with p
          rw [map_mul, Complex.conj_ofReal]
          ring
  have hL := tendsto_integral_cutoff_mul (h1.star.integrable_mul (Lp.memLp F))
  have hR := (tendsto_integral_cutoff_mul (h0.star.integrable_mul (Lp.memLp V))).neg
  exact tendsto_nhds_unique (hL.congr hn) hR

/-- The product rule for the Landau gauge operator `-∂₁² - ∂₂² + 2iB x₁ ∂₂ + B² x₁²` and a
cut-off `χ (x₂ / R)` in the second variable. -/
private theorem landauGaugeOp_cutoff_mul (B R : ℝ) {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (x : ℝ × ℝ) :
    landauGaugeOp B (fun p ↦ (cutoff R p.2 : ℂ) * g p) x =
      (cutoff R x.2 : ℂ) * landauGaugeOp B g x -
        ((deriv (deriv cutoffBump) (x.2 / R) / R ^ 2 : ℝ) : ℂ) * g x -
        2 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * partialDeriv 1 g x +
        2 * I * B * x.1 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * g x := by
  set a : ℝ → ℂ := fun t ↦ (cutoff R t : ℂ) with ha_def
  set a' : ℝ → ℂ := fun t ↦ ((deriv cutoffBump (t / R) / R : ℝ) : ℂ) with ha'_def
  set a'' : ℝ → ℂ := fun t ↦ ((deriv (deriv cutoffBump) (t / R) / R ^ 2 : ℝ) : ℂ) with ha''_def
  have hdiv : ∀ t, HasDerivAt (fun t ↦ t / R) (1 / R) t := fun t ↦ (hasDerivAt_id t).div_const R
  have ha : ∀ t, HasDerivAt a (a' t) t := by
    intro t
    have h2 : HasDerivAt (cutoffBump : ℝ → ℝ) (deriv cutoffBump (t / R)) (t / R) :=
      ((contDiff_cutoffBump (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have := (h2.comp t (hdiv t)).ofReal_comp
    convert this using 1
    · rfl
    · simp only [ha'_def]
      push_cast
      ring
  have ha' : ∀ t, HasDerivAt a' (a'' t) t := by
    intro t
    have hd : ContDiff ℝ 1 (deriv (cutoffBump : ℝ → ℝ)) :=
      (contDiff_succ_iff_deriv (n := 1).1 (contDiff_cutoffBump (n := 2))).2.2
    have h2 : HasDerivAt (deriv (cutoffBump : ℝ → ℝ)) (deriv (deriv cutoffBump) (t / R))
        (t / R) := (hd.differentiable one_ne_zero _).hasDerivAt
    have := ((h2.comp t (hdiv t)).div_const R).ofReal_comp
    convert this using 1
    · rfl
    · simp only [ha''_def]
      push_cast
      ring
  have hg1 : ∀ s, HasDerivAt (fun s ↦ g (x.1, s)) (partialDeriv 1 g (x.1, s)) s := fun s ↦
    hasDerivAt_partialDeriv_one (x := (x.1, s)) (hg.differentiable two_ne_zero _)
  have hP1 : Differentiable ℝ (partialDeriv 1 g) :=
    (contDiff_partialDeriv (n := 1) hg 1).differentiable one_ne_zero
  have hg11 : HasDerivAt (fun s ↦ partialDeriv 1 g (x.1, s))
      (partialDeriv 1 (partialDeriv 1 g) x) x.2 := hasDerivAt_partialDeriv_one (hP1 x)
  have e1 : deriv (fun s ↦ g (x.1, s)) = fun s ↦ partialDeriv 1 g (x.1, s) :=
    funext fun s ↦ (hg1 s).deriv
  have e2 : deriv (fun s ↦ a s * g (x.1, s)) =
      fun s ↦ a' s * g (x.1, s) + a s * partialDeriv 1 g (x.1, s) :=
    funext fun s ↦ ((ha s).mul (hg1 s)).deriv
  have e3 : deriv (fun s ↦ a' s * g (x.1, s) + a s * partialDeriv 1 g (x.1, s)) x.2 =
      a'' x.2 * g (x.1, x.2) + a' x.2 * partialDeriv 1 g (x.1, x.2) +
        (a' x.2 * partialDeriv 1 g (x.1, x.2) + a x.2 * partialDeriv 1 (partialDeriv 1 g) x) :=
    (((ha' x.2).mul (hg1 x.2)).add ((ha x.2).mul hg11)).deriv
  have e4 : deriv (fun s ↦ partialDeriv 1 g (x.1, s)) x.2 = partialDeriv 1 (partialDeriv 1 g) x :=
    hg11.deriv
  rw [landauGaugeOp_eq_deriv, landauGaugeOp_eq_deriv]
  change -deriv (deriv fun s ↦ a x.2 * g (s, x.2)) x.1 -
      deriv (deriv fun s ↦ a s * g (x.1, s)) x.2 +
      2 * I * B * x.1 * deriv (fun s ↦ a s * g (x.1, s)) x.2 + (B * x.1) ^ 2 * (a x.2 * g x) = _
  rw [deriv_const_mul_field', deriv_const_mul_field, e2, e3, e1, e4]
  simp only [Prod.mk.eta]
  ring

/-- A bound for the Landau gauge operator applied to the cut-off `χ (x₂ / (n + 1)) g`. -/
private theorem norm_landauGaugeOp_cutoff_mul_le {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) {A : ℝ}
    (hA : ∀ x : ℝ × ℝ, A < |x.1| → g x = 0) {C₁ C₂ : ℝ}
    (hC₁ : ∀ s, |deriv (cutoffBump : ℝ → ℝ) s| ≤ C₁)
    (hC₂ : ∀ s, |deriv (deriv (cutoffBump : ℝ → ℝ)) s| ≤ C₂) (n : ℕ) (x : ℝ × ℝ) :
    ‖landauGaugeOp B (fun p ↦ (cutoff (n + 1) p.2 : ℂ) * g p) x‖ ≤
      ‖landauGaugeOp B g x‖ + (C₂ + 2 * |B| * A * C₁) * ‖g x‖ +
        2 * C₁ * ‖partialDeriv 1 g x‖ := by
  set R : ℝ := n + 1 with hR_def
  have hR : 1 ≤ R := by
    rw [hR_def]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hR0 : 0 < R := by linarith
  have h1 : ‖((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ)‖ ≤ C₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR0]
    exact (div_le_self (abs_nonneg _) hR).trans (hC₁ _)
  have h2 : ‖((deriv (deriv cutoffBump) (x.2 / R) / R ^ 2 : ℝ) : ℂ)‖ ≤ C₂ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR0 2)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hR)).trans (hC₂ _)
  have h4 : ‖2 * I * B * x.1 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * g x‖ ≤
      2 * |B| * A * C₁ * ‖g x‖ := by
    by_cases hx : A < |x.1|
    · rw [hA x hx, mul_zero, norm_zero, mul_zero]
    · have hx' : |x.1| ≤ A := le_of_not_gt hx
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_two]
      have hA0 : 0 ≤ A := (abs_nonneg _).trans hx'
      calc 2 * 1 * |B| * |x.1| * ‖((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ)‖ * ‖g x‖
          ≤ 2 * 1 * |B| * A * C₁ * ‖g x‖ := by
            gcongr
        _ = 2 * |B| * A * C₁ * ‖g x‖ := by ring
  rw [landauGaugeOp_cutoff_mul B R hg x]
  calc ‖(cutoff R x.2 : ℂ) * landauGaugeOp B g x -
        ((deriv (deriv cutoffBump) (x.2 / R) / R ^ 2 : ℝ) : ℂ) * g x -
        2 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * partialDeriv 1 g x +
        2 * I * B * x.1 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * g x‖
      ≤ ‖(cutoff R x.2 : ℂ) * landauGaugeOp B g x‖ +
          ‖((deriv (deriv cutoffBump) (x.2 / R) / R ^ 2 : ℝ) : ℂ) * g x‖ +
          ‖2 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * partialDeriv 1 g x‖ +
          ‖2 * I * B * x.1 * ((deriv cutoffBump (x.2 / R) / R : ℝ) : ℂ) * g x‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _) |>.trans_eq ?_
        ring
    _ ≤ ‖landauGaugeOp B g x‖ + C₂ * ‖g x‖ + 2 * C₁ * ‖partialDeriv 1 g x‖ +
          2 * |B| * A * C₁ * ‖g x‖ := by
        gcongr
        · rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le_one _ _)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        · rw [norm_mul, norm_mul, Complex.norm_two]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
            (norm_nonneg _)
    _ = ‖landauGaugeOp B g x‖ + (C₂ + 2 * |B| * A * C₁) * ‖g x‖ +
          2 * C₁ * ‖partialDeriv 1 g x‖ := by ring

/-- The weak identity of `u` for the Landau gauge operator extends from test functions to
functions `g` of class `C²` whose support is bounded in `x₁`, if `g`, `∂₂ g` and
`(-i ∇ - A_L)² g` are square integrable. The proof cuts off with `χ (x₂ / R)` and lets `R → ∞`;
the commutator terms contain the derivatives of the cut-off and tend to zero. -/
private theorem integral_conj_landauGaugeOp_mul_eq {u w : L²}
    (huw : HasWeakMagneticLaplacian (landauGauge B) u w) {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    {A : ℝ} (hA : ∀ x : ℝ × ℝ, A < |x.1| → g x = 0) (h0 : MemLp g 2 volume)
    (h1 : MemLp (partialDeriv 1 g) 2 volume) (hL : MemLp (landauGaugeOp B g) 2 volume) :
    ∫ x, conj (landauGaugeOp B g x) * u x = ∫ x, conj (g x) * w x := by
  have hweak := (hasWeakMagneticLaplacian_landauGauge_iff B).1 huw
  obtain ⟨C₁, hC₁⟩ := exists_abs_deriv_cutoffBump_le
  obtain ⟨C₂, hC₂⟩ := exists_abs_deriv_deriv_cutoffBump_le
  have hsupp : ∀ M, ∃ A', ∀ p : ℝ × ℝ, |p.2| ≤ M → A' < |p.1| → g p = 0 :=
    fun _ ↦ ⟨A, fun p _ hp ↦ hA p hp⟩
  have hn : ∀ n : ℕ,
      ∫ x, conj (landauGaugeOp B (fun p ↦ (cutoff (n + 1) p.2 : ℂ) * g p) x) * u x =
        ∫ x, (cutoff (n + 1) x.2 : ℂ) * (conj (g x) * w x) := by
    intro n
    rw [hweak _ (contDiff_cutoff_mul (n + 1) hg) (hasCompactSupport_cutoff_mul hsupp n)]
    congr 1 with x
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hR := tendsto_integral_cutoff_mul (h0.star.integrable_mul (Lp.memLp w))
  have hLim : Tendsto (fun n : ℕ ↦
      ∫ x, conj (landauGaugeOp B (fun p ↦ (cutoff (n + 1) p.2 : ℂ) * g p) x) * u x) atTop
      (𝓝 (∫ x, conj (landauGaugeOp B g x) * u x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (‖landauGaugeOp B g x‖ +
      (C₂ + 2 * |B| * A * C₁) * ‖g x‖ + 2 * C₁ * ‖partialDeriv 1 g x‖) * ‖u x‖) (fun n ↦ ?_) ?_
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have hc : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ (cutoff (n + 1) p.2 : ℂ) * g p :=
        contDiff_cutoff_mul (n + 1) hg
      have e : landauGaugeOp B (fun p ↦ (cutoff (n + 1) p.2 : ℂ) * g p) =
          magneticLaplacian (landauGauge B) (fun p ↦ (cutoff (n + 1) p.2 : ℂ) * g p) :=
        funext fun x ↦ (magneticLaplacian_landauGauge B hc x).symm
      rw [e]
      exact ((Complex.continuous_conj.comp (continuous_magneticLaplacian
        (contDiff_landauGauge B) hc)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable u)
    · exact (((hL.norm.add (h0.norm.const_mul _)).add (h1.norm.const_mul _)).integrable_mul
        (Lp.memLp u).norm)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right
        (norm_landauGaugeOp_cutoff_mul_le hg hA hC₁ hC₂ n x) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_abs_div_lt_one x.2] with n hn
      rw [landauGaugeOp_cutoff_mul B _ hg x, deriv_cutoffBump_eq_zero hn,
        deriv_deriv_cutoffBump_eq_zero hn, cutoff, (cutoffBump_eventuallyEq_one hn).eq_of_nhds]
      simp
  exact tendsto_nhds_unique (hLim.congr hn) hR

end Extension

/-! ### The unitary equivalence of the Landau Hamiltonian and the harmonic oscillator -/

section Main

variable {B : ℝ}

/-- `(-∂_y² + B² y²) ψ` in terms of the partial derivative `∂₁ ∂₁ ψ`, for `ψ` of class `C²`. -/
private theorem oscillatorFstOp_eq {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    oscillatorFstOp B ψ =
      fun p ↦ -partialDeriv 0 (partialDeriv 0 ψ) p + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * ψ p :=
  funext fun p ↦ by rw [oscillatorFstOp, partialDeriv_zero_partialDeriv_zero hψ]

/-- `(-∂_y² + B² y²) ψ` is continuous for `ψ` of class `C²`. -/
theorem continuous_oscillatorFstOp {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (oscillatorFstOp B ψ) := by
  rw [oscillatorFstOp_eq hψ]
  exact (contDiff_partialDeriv (n := 0) (contDiff_partialDeriv (n := 1) hψ 0) 0).continuous.neg.add
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ)).mul hψ.continuous)

/-- `(-∂_y² + B² y²) ψ` has compact support if `ψ` has. -/
theorem hasCompactSupport_oscillatorFstOp {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) : HasCompactSupport (oscillatorFstOp B ψ) := by
  rw [oscillatorFstOp_eq hψ]
  exact (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hc 0) 0).neg.add
    hc.mul_left

/-- The support of `W f` is bounded in `y`, locally uniformly in `k`. -/
private theorem landauIntegral_eq_zero {f : ℝ × ℝ → ℂ} (hc : HasCompactSupport f) (M : ℝ) :
    ∃ A, ∀ p : ℝ × ℝ, |p.2| ≤ M → A < |p.1| → landauIntegral B f p = 0 := by
  obtain ⟨M₀, -, hM₀⟩ := exists_eq_zero_of_hasCompactSupport hc
  refine ⟨M₀ + M / |B|, fun p hp2 hp1 ↦ partialFourierIntegral_eq_zero_of_forall fun t ↦
    hM₀ _ (Or.inl ?_)⟩
  have h1 : |p.2 / B| ≤ M / |B| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right hp2 (abs_nonneg B)
  have h2 := abs_add_le (p.1 + p.2 / B) (-(p.2 / B))
  rw [add_neg_cancel_right, abs_neg] at h2
  change M₀ < |p.1 + p.2 / B|
  linarith

/-- The support of `W⁻¹ f` is bounded in `x₁`. -/
private theorem landauIntegralInv_eq_zero {f : ℝ × ℝ → ℂ} (hc : HasCompactSupport f) :
    ∃ A, ∀ x : ℝ × ℝ, A < |x.1| → landauIntegralInv B f x = 0 := by
  obtain ⟨M₀, -, hM₀⟩ := exists_eq_zero_of_hasCompactSupport
    (hasCompactSupport_comp_shear_symm (B := B) hc)
  exact ⟨M₀, fun x hx ↦ partialFourierIntegral_eq_zero_of_forall fun t ↦ hM₀ _ (Or.inl hx)⟩

/-- `W⁻¹ H⁽³⁾ W ≤ H_{A_L}`: if `(F, G)` lies in the graph of the harmonic oscillator
`H⁽³⁾ = -∂_y² + B² y²` in the first variable, then `(W⁻¹ F, W⁻¹ G)` lies in the graph of the Landau
Hamiltonian in the Landau gauge, with domain (2.3). -/
theorem mem_graph_magneticHamiltonian_landauGauge_of_mem_graph (hB : 0 < B) {F G : L²}
    (hFG : (F, G) ∈ (harmonicOscillatorFst hB).graph) :
    ((landauUnitary B).symm F, (landauUnitary B).symm G) ∈
      (magneticHamiltonian (landauGauge B)).graph := by
  have hB0 : B ≠ 0 := hB.ne'
  have hA : Continuous (landauGauge B) := (contDiff_landauGauge B (n := 0)).continuous
  obtain ⟨Fd, hFd1, -⟩ := (LinearPMap.mem_graph_iff _).1 hFG
  obtain ⟨V, Y, hV, hY, -⟩ := exists_deriv_mul_of_mem_domain_harmonicOscillatorFst hB Fd
  change (Fd : L²) = F at hFd1
  subst hFd1
  rw [mem_graph_magneticHamiltonian_iff]
  refine ⟨⟨(landauUnitary B).symm ((-I) • V), ?_⟩,
    ⟨(landauUnitary B).symm ((-(B : ℂ)) • Y), ?_⟩, ?_⟩
  · -- the first magnetic derivative `D₁ = -i ∂₁`
    rw [hasWeakMagneticDeriv_iff hA]
    intro φ hφ hφc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
    rw [integral_conj_mul_landauUnitary_symm (continuous_magneticDeriv hA hφ1 0)
        (hasCompactSupport_magneticDeriv hφc _ 0),
      integral_conj_mul_landauUnitary_symm hφ.continuous hφc]
    have hd : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ landauIntegral B φ (y, p.2)) p.1) =
        landauIntegral B (partialDeriv 0 φ) :=
      funext fun p ↦ (hasDerivAt_landauIntegral_fst hφ1 hφc p).deriv
    have key := integral_conj_deriv_mul_eq hV (contDiff_landauIntegral (n := 1) hφ1 hφc)
      (landauIntegral_eq_zero hφc) (memLp_landauIntegral hφ.continuous hφc)
      (hd ▸ memLp_landauIntegral ((hφ1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const) (hasCompactSupport_partialDeriv hφc 0))
    calc ∫ p, conj (landauIntegral B (magneticDeriv (landauGauge B) 0 φ) p) * (Fd : L²) p
        = I * ∫ p, conj (deriv (fun y ↦ landauIntegral B φ (y, p.2)) p.1) * (Fd : L²) p := by
          rw [← integral_const_mul]
          congr 1 with p
          rw [landauIntegral_magneticDeriv_zero hφ1 hφc, map_mul, map_neg, Complex.conj_I]
          ring
      _ = ∫ p, -I * (conj (landauIntegral B φ p) * V p) := by
          rw [key, integral_const_mul]
          ring
      _ = ∫ p, conj (landauIntegral B φ p) * ((-I) • V) p := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul (-I) V] with p hp
          rw [hp, Pi.smul_apply, smul_eq_mul]
          ring
  · -- the second magnetic derivative `D₂ = -i ∂₂ - B x₁`
    rw [hasWeakMagneticDeriv_iff hA]
    intro φ hφ hφc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
    rw [integral_conj_mul_landauUnitary_symm (continuous_magneticDeriv hA hφ1 1)
        (hasCompactSupport_magneticDeriv hφc _ 1),
      integral_conj_mul_landauUnitary_symm hφ.continuous hφc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (-(B : ℂ)) Y, hY] with p hp1 hp2
    rw [landauIntegral_magneticDeriv_one hB0 hφ1 hφc, hp1, Pi.smul_apply, hp2, smul_eq_mul,
      map_mul, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  · -- the magnetic Laplacian
    rw [hasWeakMagneticLaplacian_iff (contDiff_landauGauge B)]
    intro φ hφ hφc
    rw [integral_conj_mul_landauUnitary_symm
        (continuous_magneticLaplacian (contDiff_landauGauge B) hφ)
        (hasCompactSupport_magneticLaplacian hφc _),
      integral_conj_mul_landauUnitary_symm hφ.continuous hφc]
    have e : landauIntegral B (magneticLaplacian (landauGauge B) φ) =
        oscillatorFstOp B (landauIntegral B φ) :=
      funext (landauIntegral_magneticLaplacian hB0 hφ hφc)
    rw [e]
    exact integral_conj_oscillatorFstOp_mul_eq hB hFG (contDiff_landauIntegral (n := 2) hφ hφc)
      (landauIntegral_eq_zero hφc) (memLp_landauIntegral hφ.continuous hφc)
      (e ▸ memLp_landauIntegral (continuous_magneticLaplacian (contDiff_landauGauge B) hφ)
        (hasCompactSupport_magneticLaplacian hφc _))

/-- `H_{A_L} ≤ W⁻¹ H⁽³⁾ W`: if `(u, w)` lies in the graph of the Landau Hamiltonian in the Landau
gauge, then `(W u, W w)` lies in the graph of the harmonic oscillator `H⁽³⁾ = -∂_y² + B² y²` in the
first variable. Only the weak identity for the magnetic Laplacian is used. -/
theorem mem_graph_harmonicOscillatorFst_of_mem_graph (hB : 0 < B) {u w : L²}
    (huw : (u, w) ∈ (magneticHamiltonian (landauGauge B)).graph) :
    (landauUnitary B u, landauUnitary B w) ∈ (harmonicOscillatorFst hB).graph := by
  have hB0 : B ≠ 0 := hB.ne'
  have hL := (mem_graph_magneticHamiltonian_iff.1 huw).2.2
  rw [mem_graph_harmonicOscillatorFst_iff hB]
  intro ψ hψ hψc
  change ∫ p, conj (oscillatorFstOp B ψ p) * landauUnitary B u p =
    ∫ p, conj (ψ p) * landauUnitary B w p
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have e : landauGaugeOp B (landauIntegralInv B ψ) = landauIntegralInv B (oscillatorFstOp B ψ) :=
    funext (landauGaugeOp_landauIntegralInv hB0 hψ hψc)
  rw [integral_conj_mul_landauUnitary (continuous_oscillatorFstOp hψ)
      (hasCompactSupport_oscillatorFstOp hψ hψc),
    integral_conj_mul_landauUnitary hψ.continuous hψc, ← e]
  obtain ⟨A, hA⟩ := landauIntegralInv_eq_zero (B := B) hψc
  refine integral_conj_landauGaugeOp_mul_eq hL (contDiff_landauIntegralInv (n := 2) hψ hψc) hA
    (memLp_landauIntegralInv hψ.continuous hψc) ?_ ?_
  · rw [partialDeriv_one_landauIntegralInv hψ1 hψc]
    exact memLp_landauIntegralInv ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2 : ℂ) * I).mul
      hψ.continuous) hψc.mul_left
  · rw [e]
    exact memLp_landauIntegralInv (continuous_oscillatorFstOp hψ)
      (hasCompactSupport_oscillatorFstOp hψ hψc)

/-- `W⁻¹ H⁽³⁾ W ≤ H_{A_L}`: the conjugate of the harmonic oscillator in the first variable is a
restriction of the Landau Hamiltonian in the Landau gauge. -/
theorem harmonicOscillatorFst_conj_le_magneticHamiltonian_landauGauge (hB : 0 < B) :
    (harmonicOscillatorFst hB).conj (landauUnitary B).symm ≤
      magneticHamiltonian (landauGauge B) := by
  refine LinearPMap.le_of_le_graph fun p hp ↦ ?_
  rw [LinearPMap.mem_graph_conj_iff, LinearIsometryEquiv.symm_symm] at hp
  simpa using mem_graph_magneticHamiltonian_landauGauge_of_mem_graph hB hp

/-- `H_{A_L} ≤ W⁻¹ H⁽³⁾ W`: the Landau Hamiltonian in the Landau gauge is a restriction of the
conjugate of the harmonic oscillator in the first variable. -/
theorem magneticHamiltonian_landauGauge_le_harmonicOscillatorFst_conj (hB : 0 < B) :
    magneticHamiltonian (landauGauge B) ≤
      (harmonicOscillatorFst hB).conj (landauUnitary B).symm := by
  refine LinearPMap.le_of_le_graph fun p hp ↦ ?_
  rw [LinearPMap.mem_graph_conj_iff, LinearIsometryEquiv.symm_symm]
  exact mem_graph_harmonicOscillatorFst_of_mem_graph hB hp

/-- **The Landau Hamiltonian in the Landau gauge is unitarily equivalent to the harmonic
oscillator**, equations (2.13) and (2.15) of the thesis including the domains:
`H_{A_L} = W⁻¹ H⁽³⁾ W` with `W = T F₂`, where `H⁽³⁾ = -∂_y² + B² y²` acts in the first variable of
`L²(ℝ × ℝ)` and `H_{A_L}` has the magnetic Sobolev space (2.3) as its domain. -/
theorem magneticHamiltonian_landauGauge_eq_conj (hB : 0 < B) :
    magneticHamiltonian (landauGauge B) =
      (harmonicOscillatorFst hB).conj (landauUnitary B).symm :=
  le_antisymm (magneticHamiltonian_landauGauge_le_harmonicOscillatorFst_conj hB)
    (harmonicOscillatorFst_conj_le_magneticHamiltonian_landauGauge hB)

end Main

/-! ### Proposition 2.1.1 in the Landau gauge -/

section LandauGauge

variable {B : ℝ}

/-- The `n`-th Landau level `W⁻¹ V_n`, where `V_n = {φ_n^B (y) g (k) | g ∈ L²(ℝ)}`: the eigenspace
of the Landau Hamiltonian in the Landau gauge for the eigenvalue `B (2n + 1)`, see
`EnhancedAreaLaws.eigenspace_magneticHamiltonian_landauGauge`. -/
def landauLevel (hB : 0 < B) (n : ℕ) : Submodule ℂ L² :=
  (scaledHermiteSubspace hB n).map ((landauUnitary B).symm.toLinearEquiv : L² →ₗ[ℂ] L²)

/-- The Landau levels are closed subspaces, so they have orthogonal projections. -/
instance (hB : 0 < B) (n : ℕ) : (landauLevel hB n).HasOrthogonalProjection := by
  unfold landauLevel
  infer_instance

/-- The function `W⁻¹ (φ_n^B ⊗ g)`, whose image under `W` is the function
`(y, k) ↦ φ_n^B (y) g (k)` of equation (2.18), lies in the `n`-th Landau level. -/
theorem landauUnitary_symm_scaledHermiteTensor_mem_landauLevel (hB : 0 < B) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (landauUnitary B).symm (scaledHermiteTensor hB n g) ∈ landauLevel hB n :=
  Submodule.mem_map_of_mem (LinearMap.mem_range_self _ g)

/-- The Landau levels are mutually orthogonal. -/
theorem orthogonalFamily_landauLevel (hB : 0 < B) :
    OrthogonalFamily ℂ (fun n ↦ landauLevel hB n) fun n ↦ (landauLevel hB n).subtypeₗᵢ :=
  (orthogonalFamily_scaledHermiteSubspace hB).map_linearIsometryEquiv _

/-- The Landau levels span a dense subspace of `L²(ℝ²)`. -/
theorem orthogonal_iSup_landauLevel_eq_bot (hB : 0 < B) : (⨆ n, landauLevel hB n)ᗮ = ⊥ :=
  Submodule.orthogonal_iSup_map_eq_bot (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB) _

/-- The Landau levels are infinite-dimensional. -/
theorem not_finiteDimensional_landauLevel (hB : 0 < B) (n : ℕ) :
    ¬FiniteDimensional ℂ (landauLevel hB n) := by
  intro h
  have h' : FiniteDimensional ℂ ((scaledHermiteSubspace hB n).map
      ((landauUnitary B).symm.toLinearEquiv : L² →ₗ[ℂ] L²)) := h
  exact not_finiteDimensional_scaledHermiteSubspace hB n
    (((landauUnitary B).symm.toLinearEquiv.submoduleMap
      (scaledHermiteSubspace hB n)).symm.finiteDimensional)

/-- Equation (2.11) of the thesis in the Landau gauge: the Landau Hamiltonian is the diagonal
operator `B ∑ (2n + 1) Pₙ`, where `Pₙ` is the orthogonal projection onto the `n`-th Landau level,
including the domains. -/
theorem magneticHamiltonian_landauGauge_eq_diagonal (hB : 0 < B) :
    magneticHamiltonian (landauGauge B) =
      LinearPMap.diagonal (landauLevel hB) fun n : ℕ ↦ B * (2 * n + 1) := by
  rw [magneticHamiltonian_landauGauge_eq_conj hB, harmonicOscillatorFst, LinearPMap.diagonal_conj]
  rfl

/-- **Proposition 2.1.1**, self-adjointness: the Landau Hamiltonian in the Landau gauge, with the
magnetic Sobolev space (2.3) as its domain, is self-adjoint. -/
theorem isSelfAdjoint_magneticHamiltonian_landauGauge (hB : 0 < B) :
    IsSelfAdjoint (magneticHamiltonian (landauGauge B)) := by
  rw [magneticHamiltonian_landauGauge_eq_conj hB]
  exact (isSelfAdjoint_harmonicOscillatorFst hB).conj _

/-- **Proposition 2.1.1**, equation (2.10): the spectrum of the Landau Hamiltonian in the Landau
gauge consists of the Landau levels `B (2n + 1)`, `n ∈ ℕ₀`. -/
theorem spectrum_magneticHamiltonian_landauGauge (hB : 0 < B) :
    (magneticHamiltonian (landauGauge B)).spectrum =
      Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  rw [magneticHamiltonian_landauGauge_eq_conj hB, LinearPMap.spectrum_conj,
    spectrum_harmonicOscillatorFst]

/-- **Proposition 2.1.1**, equation (2.10): the spectrum of the Landau Hamiltonian in the Landau
gauge is purely essential. -/
theorem essentialSpectrum_magneticHamiltonian_landauGauge (hB : 0 < B) :
    (magneticHamiltonian (landauGauge B)).essentialSpectrum =
      Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  rw [magneticHamiltonian_landauGauge_eq_conj hB, LinearPMap.essentialSpectrum_conj,
    essentialSpectrum_harmonicOscillatorFst]

/-- The essential spectrum of the Landau Hamiltonian in the Landau gauge is its whole spectrum. -/
theorem essentialSpectrum_magneticHamiltonian_landauGauge_eq_spectrum (hB : 0 < B) :
    (magneticHamiltonian (landauGauge B)).essentialSpectrum =
      (magneticHamiltonian (landauGauge B)).spectrum := by
  rw [essentialSpectrum_magneticHamiltonian_landauGauge hB,
    spectrum_magneticHamiltonian_landauGauge hB]

/-- The Landau Hamiltonian in the Landau gauge has empty discrete spectrum. -/
theorem discreteSpectrum_magneticHamiltonian_landauGauge (hB : 0 < B) :
    (magneticHamiltonian (landauGauge B)).discreteSpectrum = ∅ :=
  LinearPMap.essentialSpectrum_eq_spectrum_iff.1
    (essentialSpectrum_magneticHamiltonian_landauGauge_eq_spectrum hB)

/-- The eigenspace of the Landau Hamiltonian in the Landau gauge for the eigenvalue `B (2n + 1)` is
the `n`-th Landau level `W⁻¹ V_n`. -/
theorem eigenspace_magneticHamiltonian_landauGauge (hB : 0 < B) (n : ℕ) :
    (magneticHamiltonian (landauGauge B)).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ) =
      landauLevel hB n := by
  rw [magneticHamiltonian_landauGauge_eq_conj hB, LinearPMap.eigenspace_conj,
    eigenspace_harmonicOscillatorFst]
  rfl

/-- The eigenvalues of the Landau Hamiltonian in the Landau gauge are the numbers `B (2n + 1)`. -/
theorem hasEigenvalue_magneticHamiltonian_landauGauge_iff (hB : 0 < B) {μ : ℂ} :
    (magneticHamiltonian (landauGauge B)).HasEigenvalue μ ↔
      ∃ n : ℕ, ((B * (2 * n + 1) : ℝ) : ℂ) = μ := by
  rw [magneticHamiltonian_landauGauge_eq_conj hB, LinearPMap.hasEigenvalue_conj_iff,
    hasEigenvalue_harmonicOscillatorFst_iff]

/-- The eigenvalues `B (2n + 1)` of the Landau Hamiltonian in the Landau gauge have infinite
multiplicity. -/
theorem not_finiteDimensional_eigenspace_magneticHamiltonian_landauGauge (hB : 0 < B) (n : ℕ) :
    ¬FiniteDimensional ℂ
      ((magneticHamiltonian (landauGauge B)).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ)) := by
  rw [eigenspace_magneticHamiltonian_landauGauge hB n]
  exact not_finiteDimensional_landauLevel hB n

/-- The eigenfunctions (2.18): for `g ∈ L²(ℝ)`, the function `W⁻¹ (φ_n^B ⊗ g)` is an eigenfunction
of the Landau Hamiltonian in the Landau gauge for the eigenvalue `B (2n + 1)`. -/
theorem landauUnitary_symm_scaledHermiteTensor_mem_eigenspace (hB : 0 < B) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (landauUnitary B).symm (scaledHermiteTensor hB n g) ∈
      (magneticHamiltonian (landauGauge B)).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ) := by
  rw [eigenspace_magneticHamiltonian_landauGauge hB n]
  exact landauUnitary_symm_scaledHermiteTensor_mem_landauLevel hB n g

end LandauGauge

/-! ### Proposition 2.1.1 for an arbitrary gauge -/

section GeneralGauge

variable {A : ℝ × ℝ → ℝ × ℝ} {B : ℝ}

/-- For a vector potential `A` of class `C¹` with `curl A = B`, the magnetic Schrödinger operator
`H_A` is gauge equivalent to the Landau Hamiltonian in the Landau gauge:
`H_A = U_φ H_{A_L} U_φ*` for a gauge transformation `U_φ` with `φ` of class `C²`. -/
theorem exists_magneticHamiltonian_eq_conj_landauGauge (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) : ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧
      magneticHamiltonian A = (magneticHamiltonian (landauGauge B)).conj (gaugeUnitary φ) := by
  obtain ⟨φ, hφ, h⟩ := exists_magneticHamiltonian_conj_eq_of_curl_eq hA (contDiff_landauGauge B)
    fun x ↦ by rw [hcurl, curl_landauGauge]
  exact ⟨φ, hφ, by rw [← h, LinearPMap.conj_conj_symm]⟩

/-- For a vector potential `A` of class `C¹` with `curl A = B > 0`, the magnetic Schrödinger
operator `H_A` is unitarily equivalent to the harmonic oscillator `-∂_y² + B² y²` in the first
variable: `H_A = U H⁽³⁾ U⁻¹` with `U = U_φ W⁻¹` for a gauge transformation `U_φ`. -/
theorem exists_magneticHamiltonian_eq_conj (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) : ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧
      magneticHamiltonian A =
        (harmonicOscillatorFst hB).conj ((landauUnitary B).symm.trans (gaugeUnitary φ)) := by
  obtain ⟨φ, hφ, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  exact ⟨φ, hφ, by rw [h, magneticHamiltonian_landauGauge_eq_conj hB, LinearPMap.conj_conj]⟩

/-- Equation (2.11) for a vector potential `A` of class `C¹` with `curl A = B > 0`: the magnetic
Schrödinger operator `H_A` is the diagonal operator `B ∑ (2n + 1) Pₙ`, where `Pₙ` is the orthogonal
projection onto the image `U_φ (W⁻¹ V_n)` of the `n`-th Landau level in the Landau gauge under a
gauge transformation `U_φ`. -/
theorem exists_magneticHamiltonian_eq_diagonal (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) : ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧
      magneticHamiltonian A = LinearPMap.diagonal
        (fun n ↦ (landauLevel hB n).map ((gaugeUnitary φ).toLinearEquiv : L² →ₗ[ℂ] L²))
        fun n : ℕ ↦ B * (2 * n + 1) := by
  obtain ⟨φ, hφ, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  exact ⟨φ, hφ, by rw [h, magneticHamiltonian_landauGauge_eq_diagonal hB,
    LinearPMap.diagonal_conj]⟩

/-- For a vector potential `A` of class `C¹` with `curl A = B > 0`, the eigenspaces of `H_A` are the
images `U_φ (W⁻¹ V_n)` of the Landau levels in the Landau gauge under a gauge transformation
`U_φ`. -/
theorem exists_eigenspace_magneticHamiltonian (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) : ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧ ∀ n : ℕ,
      (magneticHamiltonian A).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ) =
        (landauLevel hB n).map ((gaugeUnitary φ).toLinearEquiv : L² →ₗ[ℂ] L²) := by
  obtain ⟨φ, hφ, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  exact ⟨φ, hφ, fun n ↦ by rw [h, LinearPMap.eigenspace_conj,
    eigenspace_magneticHamiltonian_landauGauge hB n]⟩

/-- **Proposition 2.1.1**, self-adjointness, for every vector potential `A` of class `C¹` with
`curl A = B > 0`: the magnetic Schrödinger operator with domain (2.3) is self-adjoint. -/
theorem isSelfAdjoint_magneticHamiltonian (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) : IsSelfAdjoint (magneticHamiltonian A) := by
  obtain ⟨φ, -, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  rw [h]
  exact (isSelfAdjoint_magneticHamiltonian_landauGauge hB).conj _

/-- **Proposition 2.1.1**, equation (2.10), for every vector potential `A` of class `C¹` with
`curl A = B > 0`: the spectrum of `H_A` consists of the Landau levels `B (2n + 1)`. -/
theorem spectrum_magneticHamiltonian (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) :
    (magneticHamiltonian A).spectrum = Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  obtain ⟨φ, -, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  rw [h, LinearPMap.spectrum_conj, spectrum_magneticHamiltonian_landauGauge hB]

/-- **Proposition 2.1.1**, equation (2.10), for every vector potential `A` of class `C¹` with
`curl A = B > 0`: the spectrum of `H_A` is purely essential. -/
theorem essentialSpectrum_magneticHamiltonian (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) :
    (magneticHamiltonian A).essentialSpectrum =
      Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  obtain ⟨φ, -, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  rw [h, LinearPMap.essentialSpectrum_conj, essentialSpectrum_magneticHamiltonian_landauGauge hB]

/-- The essential spectrum of `H_A` is its whole spectrum, for `A` of class `C¹` with
`curl A = B > 0`. -/
theorem essentialSpectrum_magneticHamiltonian_eq_spectrum (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) :
    (magneticHamiltonian A).essentialSpectrum = (magneticHamiltonian A).spectrum := by
  rw [essentialSpectrum_magneticHamiltonian hA hcurl hB, spectrum_magneticHamiltonian hA hcurl hB]

/-- The discrete spectrum of `H_A` is empty, for `A` of class `C¹` with `curl A = B > 0`. -/
theorem discreteSpectrum_magneticHamiltonian (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) : (magneticHamiltonian A).discreteSpectrum = ∅ :=
  LinearPMap.essentialSpectrum_eq_spectrum_iff.1
    (essentialSpectrum_magneticHamiltonian_eq_spectrum hA hcurl hB)

/-- The eigenvalues of `H_A` are the numbers `B (2n + 1)`, for `A` of class `C¹` with
`curl A = B > 0`. -/
theorem hasEigenvalue_magneticHamiltonian_iff (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) {μ : ℂ} :
    (magneticHamiltonian A).HasEigenvalue μ ↔ ∃ n : ℕ, ((B * (2 * n + 1) : ℝ) : ℂ) = μ := by
  obtain ⟨φ, -, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  rw [h, LinearPMap.hasEigenvalue_conj_iff, hasEigenvalue_magneticHamiltonian_landauGauge_iff hB]

/-- The eigenvalues `B (2n + 1)` of `H_A` have infinite multiplicity, for `A` of class `C¹` with
`curl A = B > 0`. -/
theorem not_finiteDimensional_eigenspace_magneticHamiltonian (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) (n : ℕ) :
    ¬FiniteDimensional ℂ ((magneticHamiltonian A).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ)) := by
  obtain ⟨φ, -, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  rw [h, LinearPMap.finiteDimensional_eigenspace_conj_iff]
  exact not_finiteDimensional_eigenspace_magneticHamiltonian_landauGauge hB n

end GeneralGauge

end EnhancedAreaLaws
