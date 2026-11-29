/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.SmulComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperator
public import EnhancedAreaLaws.ForMathlib.Analysis.SpecialFunctions.HermiteFunction

/-!
# The harmonic oscillator

For `B > 0` we study the harmonic oscillator `h_B = -d²/dy² + B² y²` on `L²(ℝ)` and the operator
`-∂_y² + B² y²` on `L²(ℝ × ℝ)` which acts in the first variable `y` of functions `F (y, k)`. In the
proof of Proposition 2.1.1 of the thesis, the Landau Hamiltonian is transformed by a partial Fourier
transform and a shear into the latter operator, and the scaled Hermite functions
`φ_n^B (y) = B ^ (1/4) φ_n (√B y)` form an orthonormal basis of eigenfunctions of `h_B` with the
eigenvalues `B (2n + 1)`.

We define `h_B` with its maximal domain in the weak sense, with `C²` test functions of compact
support, and we show that it is the diagonal operator `∑ n, B (2n + 1) Pₙ` of
`LinearPMap.diagonal`, where `Pₙ` is the orthogonal projection onto the span of `φ_n^B`. Hence `h_B`
is self-adjoint with spectrum `{B (2n + 1) | n ∈ ℕ}`. Every `u` in the domain has a weak derivative
`u' ∈ L²(ℝ)`, the function `y u` is square integrable, and `⟪u, h_B u⟫ = ‖u'‖² + B² ‖y u‖²`.

On `L²(ℝ × ℝ)` the operator is the diagonal operator for the subspaces
`{φ_n^B (y) g (k) | g ∈ L²(ℝ)}`, and we characterize its graph weakly, with `C²`, smooth or Schwartz
test functions. Its eigenspaces are infinite-dimensional, so that its spectrum
`{B (2n + 1) | n ∈ ℕ}` is purely essential.

## Main definitions

* `Real.scaledHermiteFunction B n`: the scaled Hermite function `φ_n^B`.
* `Real.scaledHermiteBasis hB`: the Hilbert basis `(φ_n^B)` of `L²(ℝ)`.
* `Real.scaledHermiteSchwartz hB n`: the function `φ_n^B` as a Schwartz function.
* `Real.harmonicOscillatorGraph B`, `Real.harmonicOscillator B`: the weak graph and the harmonic
  oscillator `h_B` on `L²(ℝ)` with its maximal domain.
* `Real.tensorL2 f g`: the function `(y, k) ↦ f y * g k` as an element of `L²(ℝ × ℝ)`.
* `Real.scaledHermiteTensor hB n`: the isometry `g ↦ φ_n^B ⊗ g` from `L²(ℝ)` to `L²(ℝ × ℝ)`, and
  `Real.scaledHermiteSubspace hB n`: its range.
* `Real.harmonicOscillatorFst hB`: the operator `-∂_y² + B² y²` on `L²(ℝ × ℝ)`.

## Main statements

* `Real.iteratedDeriv_two_scaledHermiteFunction`: `-(φ_n^B)'' + B² y² φ_n^B = B (2n + 1) φ_n^B`.
* `Real.hasDerivAt_scaledHermiteFunction`, `Real.mul_scaledHermiteFunction`: the ladder relations.
* `Real.coeFn_scaledHermiteBasis`, `Real.toLp_scaledHermiteSchwartz`: the elements of the Hilbert
  basis are the scaled Hermite functions.
* `Real.harmonicOscillator_eq_diagonal`: `h_B = ∑ n, B (2n + 1) Pₙ`, including the domains.
* `Real.mem_graph_harmonicOscillator_iff`, `Real.mem_graph_harmonicOscillator_iff_smooth`,
  `Real.mem_graph_harmonicOscillator_iff_schwartz`, `Real.mem_graph_harmonicOscillator_iff_inner`,
  `Real.mem_domain_harmonicOscillator_iff_summable`: the graph and the domain of `h_B`.
* `Real.isSelfAdjoint_harmonicOscillator`, `Real.spectrum_harmonicOscillator`,
  `Real.eigenspace_harmonicOscillator`: spectral properties of `h_B`.
* `Real.exists_deriv_mul_of_mem_domain_harmonicOscillator`,
  `Real.hasSum_inner_harmonicOscillator_apply`: first-order information,
  `⟪u, h_B u⟫ = ‖u'‖² + B² ‖y u‖² = ∑ n, B (2n + 1) |⟪φ_n^B, u⟫|²`.
* `Real.orthogonalFamily_scaledHermiteSubspace`,
  `Real.orthogonal_iSup_scaledHermiteSubspace_eq_bot`: the subspaces `{φ_n^B (y) g (k)}` are
  mutually orthogonal and complete.
* `Real.mem_graph_harmonicOscillatorFst_iff`, `Real.mem_graph_harmonicOscillatorFst_iff_smooth`,
  `Real.mem_graph_harmonicOscillatorFst_iff_schwartz`: the weak characterization of the operator on
  `L²(ℝ × ℝ)`.
* `Real.eigenspace_harmonicOscillatorFst`, `Real.spectrum_harmonicOscillatorFst`,
  `Real.essentialSpectrum_harmonicOscillatorFst`: its spectrum is purely essential.
* `Real.exists_deriv_mul_of_mem_domain_harmonicOscillatorFst`: first-order information on
  `ℝ × ℝ`.

## Implementation notes

* The scaled Hermite basis is the image of `Real.hermiteBasis` under the unitary dilation
  `MeasureTheory.Lp.dilation₁`.
* The weak identity extends from compactly supported test functions to Schwartz test functions by
  the density of the compactly supported Schwartz functions in the Schwartz space
  (`SchwartzMap.dense_hasCompactSupport`, which is proved with the cut-offs `φ χ (ε ·)`). Testing
  with `φ_n^B` then gives `⟪φ_n^B, w⟫ = B (2n + 1) ⟪φ_n^B, u⟫`. Conversely, every test function lies
  in the domain of the diagonal operator by integration by parts, and the weak identity follows from
  the symmetry of the diagonal operator.
* The weak derivative and `y u` are constructed from the Hermite expansion
  `u = ∑ n, ⟪φ_n^B, u⟫ φ_n^B` and the ladder relations. That `y u` is square integrable follows from
  the closedness of multiplication operators (almost everywhere convergent subsequences). The same
  argument with coefficients in `L²(ℝ)` instead of `ℂ` gives the result on `ℝ × ℝ`.
* The completeness of the subspaces `{φ_n^B (y) g (k)}` follows from the Hilbert-Schmidt identity
  for the integral operator with kernel `(k, y) ↦ F (y, k)`. The weak characterization on `ℝ × ℝ`
  is reduced to the one-dimensional one by pairing with test functions `ψ (y) χ (k)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap ComplexConjugate ContDiff

namespace Real

variable {B : ℝ}

/-! ### Scaled Hermite functions -/

/-- The scaled Hermite function `φ_n^B (y) = B ^ (1/4) * φ_n (√B * y)`. -/
def scaledHermiteFunction (B : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  B ^ (1 / 4 : ℝ) * hermiteFunction n (√B * y)

/-- The scaled Hermite functions are smooth. -/
theorem contDiff_scaledHermiteFunction {k : WithTop ℕ∞} (B : ℝ) (n : ℕ) :
    ContDiff ℝ k (scaledHermiteFunction B n) :=
  contDiff_const.mul ((contDiff_hermiteFunction n).comp (contDiff_const.mul contDiff_id))

/-- The derivative of the scaled Hermite functions:
`(φ_n^B)' = √B (√(n/2) φ_(n-1)^B - √((n+1)/2) φ_(n+1)^B)`. -/
theorem hasDerivAt_scaledHermiteFunction (B : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (scaledHermiteFunction B n)
      (√B * (√(n / 2) * scaledHermiteFunction B (n - 1) y -
        √((n + 1) / 2) * scaledHermiteFunction B (n + 1) y)) y := by
  have h := ((hasDerivAt_hermiteFunction n (√B * y)).comp y
    ((hasDerivAt_id' y).const_mul √B)).const_mul (B ^ (1 / 4 : ℝ))
  convert h using 1
  · rfl
  · simp only [scaledHermiteFunction]
    ring

/-- The derivative of the scaled Hermite functions:
`(φ_n^B)' = √B (√(n/2) φ_(n-1)^B - √((n+1)/2) φ_(n+1)^B)`. -/
theorem deriv_scaledHermiteFunction (B : ℝ) (n : ℕ) (y : ℝ) :
    deriv (scaledHermiteFunction B n) y = √B * (√(n / 2) * scaledHermiteFunction B (n - 1) y -
      √((n + 1) / 2) * scaledHermiteFunction B (n + 1) y) :=
  (hasDerivAt_scaledHermiteFunction B n y).deriv

/-- The recurrence relation of the scaled Hermite functions:
`y φ_n^B (y) = (√B)⁻¹ (√(n/2) φ_(n-1)^B (y) + √((n+1)/2) φ_(n+1)^B (y))`. -/
theorem mul_scaledHermiteFunction (hB : 0 < B) (n : ℕ) (y : ℝ) :
    y * scaledHermiteFunction B n y = (√B)⁻¹ * (√(n / 2) * scaledHermiteFunction B (n - 1) y +
      √((n + 1) / 2) * scaledHermiteFunction B (n + 1) y) := by
  have h := mul_hermiteFunction n (√B * y)
  have hs : (√B)⁻¹ * √B = 1 := inv_mul_cancel₀ (sqrt_pos.2 hB).ne'
  simp only [scaledHermiteFunction]
  linear_combination (B ^ (1 / 4 : ℝ) * (√B)⁻¹) * h - (B ^ (1 / 4 : ℝ) * y *
    hermiteFunction n (√B * y)) * hs

/-- The eigenvalue equation of the harmonic oscillator `-d²/dy² + B² y²`:
`-(φ_n^B)'' + B² y² φ_n^B = B (2n + 1) φ_n^B`. -/
theorem iteratedDeriv_two_scaledHermiteFunction (hB : 0 ≤ B) (n : ℕ) (y : ℝ) :
    -iteratedDeriv 2 (scaledHermiteFunction B n) y + B ^ 2 * y ^ 2 * scaledHermiteFunction B n y =
      B * (2 * n + 1) * scaledHermiteFunction B n y := by
  have h := iteratedDeriv_two_hermiteFunction n (√B * y)
  have hd : iteratedDeriv 2 (scaledHermiteFunction B n) y =
      B ^ (1 / 4 : ℝ) * (√B ^ 2 * iteratedDeriv 2 (hermiteFunction n) (√B * y)) := by
    change iteratedDeriv 2 (fun y ↦ B ^ (1 / 4 : ℝ) * hermiteFunction n (√B * y)) y = _
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (contDiff_hermiteFunction n)]
  have hs : √B ^ 2 = B := sq_sqrt hB
  rw [hd, hs]
  simp only [scaledHermiteFunction]
  rw [mul_pow, hs] at h
  linear_combination (B ^ (1 / 4 : ℝ) * B) * h

/-- The scaled Hermite function `φ_n^B`, as a Schwartz function with complex values. -/
def scaledHermiteSchwartz (hB : 0 < B) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((B ^ (1 / 4 : ℝ) : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 √B (sqrt_pos.2 hB).ne')) (hermiteSchwartz n)

/-- The Schwartz function `Real.scaledHermiteSchwartz hB n` is the scaled Hermite function. -/
@[simp]
theorem scaledHermiteSchwartz_apply (hB : 0 < B) (n : ℕ) (y : ℝ) :
    scaledHermiteSchwartz hB n y = scaledHermiteFunction B n y := by
  simp [scaledHermiteSchwartz, scaledHermiteFunction, mul_comm y]

/-- The Schwartz function `Real.scaledHermiteSchwartz hB n` is the scaled Hermite function. -/
theorem coe_scaledHermiteSchwartz (hB : 0 < B) (n : ℕ) :
    ⇑(scaledHermiteSchwartz hB n) = fun y ↦ (scaledHermiteFunction B n y : ℂ) :=
  funext (scaledHermiteSchwartz_apply hB n)

/-- The scaled Hermite functions are square integrable. -/
theorem memLp_scaledHermiteFunction (hB : 0 < B) (n : ℕ) :
    MemLp (fun y ↦ (scaledHermiteFunction B n y : ℂ)) 2 := by
  simpa only [coe_scaledHermiteSchwartz] using (scaledHermiteSchwartz hB n).memLp 2

/-- The scaled Hermite functions `φ_n^B` form a Hilbert basis of `L²(ℝ)`. It is the image of the
Hilbert basis `Real.hermiteBasis` under the unitary dilation `g ↦ B ^ (1/4) g (√B ·)`. -/
def scaledHermiteBasis (hB : 0 < B) : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr ((MeasureTheory.Lp.dilation₁ (sqrt_pos.2 hB)).symm.trans hermiteBasis.repr)

/-- The `n`-th element of `Real.scaledHermiteBasis hB` is the image of the `n`-th Hermite function
under the dilation `g ↦ B ^ (1/4) g (√B ·)`. -/
theorem scaledHermiteBasis_apply (hB : 0 < B) (n : ℕ) :
    scaledHermiteBasis hB n = MeasureTheory.Lp.dilation₁ (sqrt_pos.2 hB) (hermiteBasis n) :=
  rfl

/-- The `n`-th element of `Real.scaledHermiteBasis hB` is almost everywhere equal to the scaled
Hermite function `φ_n^B`. -/
theorem coeFn_scaledHermiteBasis (hB : 0 < B) (n : ℕ) :
    scaledHermiteBasis hB n =ᵐ[volume] fun y ↦ (scaledHermiteFunction B n y : ℂ) := by
  have hr : 0 < √B := sqrt_pos.2 hB
  rw [scaledHermiteBasis_apply]
  filter_upwards [MeasureTheory.Lp.dilation₁_ae_eq hr (hermiteBasis n),
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp (coeFn_hermiteBasis n)]
    with y h1 h2
  rw [h1]
  simp only [Function.comp_apply, smul_eq_mul] at h2
  rw [h2, scaledHermiteFunction, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hB.le]
  push_cast
  norm_num

/-- The orthonormality relations `∫ φ_m^B φ_n^B = δ_mn` of the scaled Hermite functions. -/
theorem integral_scaledHermiteFunction_mul_scaledHermiteFunction (hB : 0 < B) (m n : ℕ) :
    ∫ y, scaledHermiteFunction B m y * scaledHermiteFunction B n y = if m = n then 1 else 0 := by
  classical
  have h := orthonormal_iff_ite.1 (scaledHermiteBasis hB).orthonormal m n
  have e : ⟪scaledHermiteBasis hB m, scaledHermiteBasis hB n⟫_ℂ =
      ((∫ y, scaledHermiteFunction B m y * scaledHermiteFunction B n y : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scaledHermiteBasis hB m, coeFn_scaledHermiteBasis hB n] with y h1 h2
    rw [h1, h2, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]
  rw [e] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- The `L²` class of `Real.scaledHermiteSchwartz hB n` is the `n`-th element of
`Real.scaledHermiteBasis hB`. -/
theorem toLp_scaledHermiteSchwartz (hB : 0 < B) (n : ℕ) :
    (scaledHermiteSchwartz hB n).toLp 2 = scaledHermiteBasis hB n := by
  refine Lp.ext (((scaledHermiteSchwartz hB n).coeFn_toLp 2 volume).trans ?_)
  filter_upwards [coeFn_scaledHermiteBasis hB n] with y hy
  rw [hy, scaledHermiteSchwartz_apply]

/-- The coefficients of `f ∈ L²(ℝ)` with respect to the Hilbert basis `Real.scaledHermiteBasis hB`
are the integrals `∫ φ_n^B f`. -/
theorem inner_scaledHermiteBasis (hB : 0 < B) (n : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪scaledHermiteBasis hB n, f⟫_ℂ = ∫ y, (scaledHermiteFunction B n y : ℂ) * f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteBasis hB n] with y hy
  rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-! ### Auxiliary results -/

/-- The integral `∫ conj (ψ a) * u a` is the inner product of `ψ` and `u` in `L²`. -/
private theorem integral_conj_mul_eq_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ : α → ℂ} (hψ : MemLp ψ 2 μ) (u : Lp ℂ 2 μ) :
    ∫ a, conj (ψ a) * u a ∂μ = ⟪hψ.toLp ψ, u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp] with a ha
  rw [ha, RCLike.inner_apply']

/-- The second derivative of a real function, viewed as a complex function. -/
private theorem iteratedDeriv_two_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y : ℝ) :
    iteratedDeriv 2 (fun x ↦ (f x : ℂ)) y = ((iteratedDeriv 2 f y : ℝ) : ℂ) := by
  have h1 : deriv (fun x ↦ (f x : ℂ)) = fun x ↦ ((deriv f x : ℝ) : ℂ) := by
    funext x
    exact ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp).deriv
  have h2 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact (h2.differentiableAt.hasDerivAt.ofReal_comp).deriv

/-- The derivative of a Schwartz function on `ℝ`. -/
private theorem deriv_schwartz (h : 𝓢(ℝ, ℂ)) : deriv ⇑h = ⇑(SchwartzMap.derivCLM ℂ ℂ h) :=
  funext fun y ↦ (SchwartzMap.derivCLM_apply ℂ h y).symm

/-- The second derivative of a Schwartz function on `ℝ`. -/
private theorem iteratedDeriv_two_schwartz (h : 𝓢(ℝ, ℂ)) :
    iteratedDeriv 2 ⇑h = ⇑(SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ h)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_schwartz, deriv_schwartz]

/-- A `C²` function with compact support is square integrable, together with its first two
derivatives. -/
private theorem memLp_of_contDiff_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    MemLp φ 2 ∧ MemLp (deriv φ) 2 ∧ MemLp (iteratedDeriv 2 φ) 2 := by
  refine ⟨hφ.continuous.memLp_of_hasCompactSupport hc,
    (hφ.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hc.deriv,
    (hφ.continuous_iteratedDeriv 2 le_rfl).memLp_of_hasCompactSupport ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hc.deriv.deriv

/-- For a `C²` function `φ` with compact support, `-φ'' + B² y² φ` is square integrable. -/
private theorem memLp_oscillator_of_contDiff_two (B : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    MemLp (fun y ↦ -iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) 2 := by
  have h2 : HasCompactSupport (iteratedDeriv 2 φ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hc.deriv.deriv
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · exact (hφ.continuous_iteratedDeriv 2 le_rfl).neg.add
      ((by fun_prop : Continuous fun y : ℝ ↦ ((B ^ 2 * y ^ 2 : ℝ) : ℂ)).mul hφ.continuous)
  · exact h2.neg.add (hc.mul_left (f := fun y : ℝ ↦ ((B ^ 2 * y ^ 2 : ℝ) : ℂ)))

/-- Integration by parts twice: `∫ h φ'' = ∫ h'' φ` for a Schwartz function `h` and a `C²` function
`φ` such that `φ`, `φ'` and `φ''` are square integrable. -/
private theorem integral_mul_iteratedDeriv_two_eq (h : 𝓢(ℝ, ℂ)) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (h0 : MemLp φ 2) (h1 : MemLp (deriv φ) 2)
    (h2 : MemLp (iteratedDeriv 2 φ) 2) :
    ∫ y, h y * iteratedDeriv 2 φ y = ∫ y, iteratedDeriv 2 h y * φ y := by
  set h' := SchwartzMap.derivCLM ℂ ℂ h
  set h'' := SchwartzMap.derivCLM ℂ ℂ h'
  have hdd : iteratedDeriv 2 φ = deriv (deriv φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hφ1 : Differentiable ℝ (deriv φ) := by
    simpa only [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (by norm_num)
  have k1 : ∫ y, h y * iteratedDeriv 2 φ y = -∫ y, h' y * deriv φ y := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ ↦ ?_) (fun y _ ↦ ?_)
      ((h.memLp 2).integrable_mul h2) ((h'.memLp 2).integrable_mul h1)
      ((h.memLp 2).integrable_mul h1)
    · rw [← deriv_schwartz]
      exact h.hasDerivAt y
    · rw [hdd]
      exact (hφ1 y).hasDerivAt
  have k2 : ∫ y, h' y * deriv φ y = -∫ y, h'' y * φ y := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ ↦ ?_) (fun y _ ↦ ?_)
      ((h'.memLp 2).integrable_mul h1) ((h''.memLp 2).integrable_mul h0)
      ((h'.memLp 2).integrable_mul h0)
    · rw [← deriv_schwartz]
      exact h'.hasDerivAt y
    · exact ((hφ.differentiable (by norm_num)) y).hasDerivAt
  rw [k1, k2, neg_neg, iteratedDeriv_two_schwartz]

/-- Integration by parts against a scaled Hermite function:
`∫ φ_n^B (-φ'' + B² y² φ) = B (2n + 1) ∫ φ_n^B φ`. -/
private theorem integral_scaledHermite_mul_oscillator (hB : 0 < B) (n : ℕ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (h0 : MemLp φ 2) (h1 : MemLp (deriv φ) 2)
    (h2 : MemLp (iteratedDeriv 2 φ) 2) :
    ∫ y, (scaledHermiteFunction B n y : ℂ) *
        (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) =
      ((B * (2 * n + 1) : ℝ) : ℂ) * ∫ y, (scaledHermiteFunction B n y : ℂ) * φ y := by
  have hS2 : ∀ y, iteratedDeriv 2 ⇑(scaledHermiteSchwartz hB n) y =
      ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * (scaledHermiteFunction B n y : ℂ) -
        ((B * (2 * n + 1) : ℝ) : ℂ) * (scaledHermiteFunction B n y : ℂ) := by
    intro y
    rw [coe_scaledHermiteSchwartz, iteratedDeriv_two_ofReal (contDiff_scaledHermiteFunction B n)]
    have := iteratedDeriv_two_scaledHermiteFunction hB.le n y
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    linarith
  have key := integral_mul_iteratedDeriv_two_eq (scaledHermiteSchwartz hB n) hφ h0 h1 h2
  simp only [scaledHermiteSchwartz_apply] at key
  have hpt : ∀ y, (scaledHermiteFunction B n y : ℂ) *
      (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) =
      ((B * (2 * n + 1) : ℝ) : ℂ) * ((scaledHermiteFunction B n y : ℂ) * φ y) +
        (iteratedDeriv 2 ⇑(scaledHermiteSchwartz hB n) y * φ y -
          (scaledHermiteFunction B n y : ℂ) * iteratedDeriv 2 φ y) := by
    intro y
    rw [hS2]
    ring
  have i1 : Integrable fun y ↦ (scaledHermiteFunction B n y : ℂ) * φ y :=
    (memLp_scaledHermiteFunction hB n).integrable_mul h0
  have i2 : Integrable fun y ↦ iteratedDeriv 2 ⇑(scaledHermiteSchwartz hB n) y * φ y := by
    rw [iteratedDeriv_two_schwartz]
    exact ((SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ
      (scaledHermiteSchwartz hB n))).memLp 2).integrable_mul h0
  have i3 : Integrable fun y ↦ (scaledHermiteFunction B n y : ℂ) * iteratedDeriv 2 φ y :=
    (memLp_scaledHermiteFunction hB n).integrable_mul h2
  have i23 : Integrable fun y ↦ iteratedDeriv 2 ⇑(scaledHermiteSchwartz hB n) y * φ y -
      (scaledHermiteFunction B n y : ℂ) * iteratedDeriv 2 φ y := i2.sub i3
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add (i1.const_mul _) i23,
    integral_sub i2 i3, integral_const_mul, key, sub_self, add_zero]

/-- The integral `∫ conj (ψ a) * u a` for a Schwartz function `ψ` is the inner product of `ψ` and
`u` in `L²`. -/
private theorem integral_conj_mul_eq_inner_toLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).HasTemperateGrowth] (ψ : 𝓢(E, ℂ)) (u : Lp ℂ 2 (volume : Measure E)) :
    ∫ a, conj (ψ a) * u a = ⟪ψ.toLp 2, u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp 2 volume] with a ha
  rw [ha, RCLike.inner_apply']

/-- If the identity `⟪A φ, u⟫ = ⟪φ, w⟫` holds for all compactly supported Schwartz functions `φ`,
then it holds for all Schwartz functions, by density. -/
private theorem inner_toLp_eq_of_forall_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).HasTemperateGrowth] (A : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
    {u w : Lp ℂ 2 (volume : Measure E)}
    (h : ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → ⟪(A φ).toLp 2, u⟫_ℂ = ⟪φ.toLp 2, w⟫_ℂ)
    (φ : 𝓢(E, ℂ)) : ⟪(A φ).toLp 2, u⟫_ℂ = ⟪φ.toLp 2, w⟫_ℂ := by
  have h1 : Continuous fun φ : 𝓢(E, ℂ) ↦ (A φ).toLp 2 :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous.comp A.continuous
  have h2 : Continuous fun φ : 𝓢(E, ℂ) ↦ φ.toLp 2 := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous
  have hc : IsClosed {φ : 𝓢(E, ℂ) | ⟪(A φ).toLp 2, u⟫_ℂ = ⟪φ.toLp 2, w⟫_ℂ} :=
    isClosed_eq (h1.inner continuous_const) (h2.inner continuous_const)
  exact closure_minimal (fun φ hφ ↦ h φ hφ) hc (SchwartzMap.dense_hasCompactSupport φ)

/-- The graph of a diagonal operator with respect to a Hilbert basis `b`: `(x, y)` lies in the
graph iff `⟪b i, y⟫ = a i * ⟪b i, x⟫` for all `i`. -/
private theorem mem_graph_diagonal_span_iff {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) (a : ι → ℝ)
    {p : E × E} :
    p ∈ (LinearPMap.diagonal (fun i ↦ 𝕜 ∙ b i) a).graph ↔
      ∀ i, ⟪b i, p.2⟫_𝕜 = (a i : 𝕜) * ⟪b i, p.1⟫_𝕜 := by
  rw [LinearPMap.mem_graph_diagonal_iff b.orthogonalFamily_span_singleton
    b.orthogonal_iSup_span_singleton_eq_bot]
  refine forall_congr' fun i ↦ ?_
  rw [b.starProjection_span_singleton, b.starProjection_span_singleton, smul_smul]
  exact (smul_left_injective 𝕜 (b.orthonormal.ne_zero i)).eq_iff

/-! ### The harmonic oscillator on Schwartz functions -/

/-- The harmonic oscillator `φ ↦ -φ'' + B² y² φ` as a continuous linear map on `𝓢(ℝ, ℂ)`. -/
private def oscillatorSchwartz (B : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  -((SchwartzMap.derivCLM ℂ ℂ).comp (SchwartzMap.derivCLM ℂ ℂ)) +
    SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((B ^ 2 * y ^ 2 : ℝ) : ℂ))

/-- `Real.oscillatorSchwartz B φ = -φ'' + B² y² φ`. -/
private theorem oscillatorSchwartz_apply (B : ℝ) (φ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    oscillatorSchwartz B φ y = -iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y := by
  have hg : Function.HasTemperateGrowth fun y : ℝ ↦ ((B ^ 2 * y ^ 2 : ℝ) : ℂ) := by fun_prop
  rw [iteratedDeriv_two_schwartz]
  simp only [oscillatorSchwartz, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

/-! ### The weak harmonic oscillator -/

/-- The graph of the harmonic oscillator `-d²/dy² + B² y²` on `L²(ℝ)` with its maximal domain in
the weak sense: the pairs `(u, w)` with `∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all `C²`
functions `φ` with compact support. -/
def harmonicOscillatorGraph (B : ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {p | ∀ φ : ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * p.1 y =
      ∫ y, conj (φ y) * p.2 y}
  add_mem' {p q} hp hq φ hφ hc := by
    have h0 := (memLp_of_contDiff_two hφ hc).1
    have hH := memLp_oscillator_of_contDiff_two B hφ hc
    have hp' := hp φ hφ hc
    have hq' := hq φ hφ hc
    rw [integral_conj_mul_eq_inner hH, integral_conj_mul_eq_inner h0] at hp' hq' ⊢
    rw [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right, hp', hq']
  zero_mem' φ hφ hc := by
    rw [integral_conj_mul_eq_inner (memLp_oscillator_of_contDiff_two B hφ hc),
      integral_conj_mul_eq_inner (memLp_of_contDiff_two hφ hc).1]
    simp
  smul_mem' c p hp φ hφ hc := by
    have h0 := (memLp_of_contDiff_two hφ hc).1
    have hH := memLp_oscillator_of_contDiff_two B hφ hc
    have hp' := hp φ hφ hc
    rw [integral_conj_mul_eq_inner hH, integral_conj_mul_eq_inner h0] at hp' ⊢
    rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right, hp']

/-- The harmonic oscillator `-d²/dy² + B² y²` on `L²(ℝ)` with its maximal domain, defined in the
weak sense: `u` lies in the domain iff there is `w ∈ L²(ℝ)` with
`∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all `C²` functions `φ` with compact support, and then
the operator maps `u` to `w`. For `B > 0` this is the diagonal operator `∑ n, B (2n + 1) Pₙ`, where
`Pₙ` is the orthogonal projection onto the span of the scaled Hermite function `φ_n^B`, see
`Real.harmonicOscillator_eq_diagonal`. -/
def harmonicOscillator (B : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (harmonicOscillatorGraph B).toLinearPMap

/-- The graph of the diagonal operator of the scaled Hermite basis. -/
private theorem mem_graph_diagonal_scaledHermite_iff (hB : 0 < B)
    {p : Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)} :
    p ∈ (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
        (fun n : ℕ ↦ B * (2 * n + 1))).graph ↔
      ∀ n, ⟪scaledHermiteBasis hB n, p.2⟫_ℂ =
        ((B * (2 * n + 1) : ℝ) : ℂ) * ⟪scaledHermiteBasis hB n, p.1⟫_ℂ :=
  mem_graph_diagonal_span_iff (scaledHermiteBasis hB) _

/-- If `(u, w)` lies in the graph of the diagonal operator, then the weak identity holds for every
`C²` function `φ` such that `φ, φ', φ''` and `-φ'' + B² y² φ` are square integrable. -/
private theorem integral_eq_of_mem_graph_diagonal (hB : 0 < B)
    {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (u, w) ∈ (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
      (fun n : ℕ ↦ B * (2 * n + 1))).graph)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (h0 : MemLp φ 2) (h1 : MemLp (deriv φ) 2)
    (h2 : MemLp (iteratedDeriv 2 φ) 2)
    (hH : MemLp (fun y ↦ -iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) 2) :
    ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
      ∫ y, conj (φ y) * w y := by
  have hV := (scaledHermiteBasis hB).orthogonalFamily_span_singleton
  have hVc := (scaledHermiteBasis hB).orthogonal_iSup_span_singleton_eq_bot
  have hφg : (h0.toLp φ, hH.toLp _) ∈ (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
      (fun n : ℕ ↦ B * (2 * n + 1))).graph := by
    rw [mem_graph_diagonal_scaledHermite_iff]
    intro n
    have e1 : ∫ y, (scaledHermiteFunction B n y : ℂ) * hH.toLp _ y =
        ∫ y, (scaledHermiteFunction B n y : ℂ) *
          (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) :=
      integral_congr_ae (by filter_upwards [hH.coeFn_toLp] with y hy; rw [hy])
    have e2 : ∫ y, (scaledHermiteFunction B n y : ℂ) * h0.toLp φ y =
        ∫ y, (scaledHermiteFunction B n y : ℂ) * φ y :=
      integral_congr_ae (by filter_upwards [h0.coeFn_toLp] with y hy; rw [hy])
    dsimp only
    rw [inner_scaledHermiteBasis, inner_scaledHermiteBasis, e1, e2]
    exact integral_scaledHermite_mul_oscillator hB n hφ h0 h1 h2
  obtain ⟨x, hx1, hx2⟩ := LinearPMap.mem_graph_iff _ |>.1 hφg
  obtain ⟨z, hz1, hz2⟩ := LinearPMap.mem_graph_iff _ |>.1 h
  have hsym := LinearPMap.isSymmetric_diagonal hV hVc x z
  rw [integral_conj_mul_eq_inner hH, integral_conj_mul_eq_inner h0]
  rw [hx2, hz2, hx1, hz1] at hsym
  exact hsym

/-- If the weak identity holds for all Schwartz functions, then `(u, w)` lies in the graph of the
diagonal operator: test with the scaled Hermite functions. -/
private theorem mem_graph_diagonal_of_forall_schwartz (hB : 0 < B)
    {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
      ∫ y, conj (φ y) * w y) :
    (u, w) ∈ (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
      (fun n : ℕ ↦ B * (2 * n + 1))).graph := by
  rw [mem_graph_diagonal_scaledHermite_iff]
  intro n
  have hn := h (scaledHermiteSchwartz hB n)
  simp only [coe_scaledHermiteSchwartz,
    iteratedDeriv_two_ofReal (contDiff_scaledHermiteFunction B n)] at hn
  have e : ∀ y, -((iteratedDeriv 2 (scaledHermiteFunction B n) y : ℝ) : ℂ) +
      ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * (scaledHermiteFunction B n y : ℂ) =
        ((B * (2 * n + 1) * scaledHermiteFunction B n y : ℝ) : ℂ) := by
    intro y
    rw [← iteratedDeriv_two_scaledHermiteFunction hB.le n y]
    push_cast
    ring
  simp only [e, Complex.conj_ofReal] at hn
  rw [inner_scaledHermiteBasis, inner_scaledHermiteBasis, ← hn, ← integral_const_mul]
  congr 1
  funext y
  push_cast
  ring

/-- If the weak identity holds for all smooth functions with compact support, then `(u, w)` lies in
the graph of the diagonal operator. -/
private theorem mem_graph_diagonal_of_forall_smooth (hB : 0 < B)
    {u w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
        ∫ y, conj (φ y) * w y) :
    (u, w) ∈ (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
      (fun n : ℕ ↦ B * (2 * n + 1))).graph := by
  refine mem_graph_diagonal_of_forall_schwartz hB fun φ ↦ ?_
  have key := inner_toLp_eq_of_forall_hasCompactSupport (oscillatorSchwartz B) (u := u) (w := w)
    (fun ψ hψ ↦ by
      rw [← integral_conj_mul_eq_inner_toLp, ← integral_conj_mul_eq_inner_toLp]
      simp only [oscillatorSchwartz_apply]
      exact h ψ (ψ.smooth ⊤) hψ) φ
  rw [← integral_conj_mul_eq_inner_toLp, ← integral_conj_mul_eq_inner_toLp] at key
  simpa only [oscillatorSchwartz_apply] using key

/-- **The weak harmonic oscillator is diagonal in the scaled Hermite basis**: for `B > 0`, the graph
of the weak harmonic oscillator is the graph of the diagonal operator `∑ n, B (2n + 1) Pₙ`, where
`Pₙ` is the orthogonal projection onto the span of `φ_n^B`. -/
theorem harmonicOscillatorGraph_eq_graph_diagonal (hB : 0 < B) :
    harmonicOscillatorGraph B = (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
      (fun n : ℕ ↦ B * (2 * n + 1))).graph := by
  ext ⟨u, w⟩
  constructor
  · intro h
    exact mem_graph_diagonal_of_forall_smooth hB fun φ hφ hc ↦
      h φ (hφ.of_le (by norm_num)) hc
  · intro h φ hφ hc
    obtain ⟨h0, h1, h2⟩ := memLp_of_contDiff_two hφ hc
    exact integral_eq_of_mem_graph_diagonal hB h hφ h0 h1 h2
      (memLp_oscillator_of_contDiff_two B hφ hc)

/-- **The harmonic oscillator is diagonal in the scaled Hermite basis**: for `B > 0`, the weak
harmonic oscillator `-d²/dy² + B² y²` is the diagonal operator `∑ n, B (2n + 1) Pₙ`, where `Pₙ` is
the orthogonal projection onto the span of `φ_n^B`, including the domains. -/
theorem harmonicOscillator_eq_diagonal (hB : 0 < B) :
    harmonicOscillator B = LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
      (fun n : ℕ ↦ B * (2 * n + 1)) := by
  apply LinearPMap.eq_of_eq_graph
  rw [harmonicOscillator, harmonicOscillatorGraph_eq_graph_diagonal hB,
    Submodule.toLinearPMap_graph_eq _ fun ⟨_, _⟩ hx hx0 ↦
      LinearPMap.graph_fst_eq_zero_snd _ hx hx0]

/-- The graph of the harmonic oscillator is the weak graph `Real.harmonicOscillatorGraph B`. -/
theorem graph_harmonicOscillator (hB : 0 < B) :
    (harmonicOscillator B).graph = harmonicOscillatorGraph B := by
  rw [harmonicOscillator_eq_diagonal hB, harmonicOscillatorGraph_eq_graph_diagonal hB]

/-- The graph of the harmonic oscillator: `(u, w)` lies in the graph iff
`∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all `C²` functions `φ` with compact support. -/
theorem mem_graph_harmonicOscillator_iff (hB : 0 < B) {u w : Lp ℂ 2 (volume : Measure ℝ)} :
    (u, w) ∈ (harmonicOscillator B).graph ↔ ∀ φ : ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
        ∫ y, conj (φ y) * w y := by
  rw [graph_harmonicOscillator hB]
  rfl

/-- The graph of the harmonic oscillator in terms of smooth test functions: `(u, w)` lies in the
graph iff `∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all smooth functions `φ` with compact
support. -/
theorem mem_graph_harmonicOscillator_iff_smooth (hB : 0 < B)
    {u w : Lp ℂ 2 (volume : Measure ℝ)} :
    (u, w) ∈ (harmonicOscillator B).graph ↔ ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
        ∫ y, conj (φ y) * w y := by
  refine ⟨fun h φ hφ hc ↦ (mem_graph_harmonicOscillator_iff hB).1 h φ (hφ.of_le (by norm_num)) hc,
    fun h ↦ ?_⟩
  rw [harmonicOscillator_eq_diagonal hB]
  exact mem_graph_diagonal_of_forall_smooth hB h

/-- The graph of the harmonic oscillator in terms of Schwartz test functions: `(u, w)` lies in the
graph iff `∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all Schwartz functions `φ`. -/
theorem mem_graph_harmonicOscillator_iff_schwartz (hB : 0 < B)
    {u w : Lp ℂ 2 (volume : Measure ℝ)} :
    (u, w) ∈ (harmonicOscillator B).graph ↔ ∀ φ : 𝓢(ℝ, ℂ),
      ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
        ∫ y, conj (φ y) * w y := by
  rw [harmonicOscillator_eq_diagonal hB]
  refine ⟨fun h φ ↦ ?_, mem_graph_diagonal_of_forall_schwartz hB⟩
  have h1 : MemLp (deriv φ) 2 := by
    rw [deriv_schwartz]
    exact (SchwartzMap.derivCLM ℂ ℂ φ).memLp 2
  have h2 : MemLp (iteratedDeriv 2 φ) 2 := by
    rw [iteratedDeriv_two_schwartz]
    exact (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ φ)).memLp 2
  have hH : MemLp (fun y ↦ -iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) 2 := by
    rw [← funext (oscillatorSchwartz_apply B φ)]
    exact (oscillatorSchwartz B φ).memLp 2
  exact integral_eq_of_mem_graph_diagonal hB h (φ.smooth 2) (φ.memLp 2) h1 h2 hH

/-- The graph of the harmonic oscillator in terms of the Hermite expansion: `(u, w)` lies in the
graph iff `⟪φ_n^B, w⟫ = B (2n + 1) ⟪φ_n^B, u⟫` for all `n`. -/
theorem mem_graph_harmonicOscillator_iff_inner (hB : 0 < B)
    {u w : Lp ℂ 2 (volume : Measure ℝ)} :
    (u, w) ∈ (harmonicOscillator B).graph ↔ ∀ n, ⟪scaledHermiteBasis hB n, w⟫_ℂ =
      ((B * (2 * n + 1) : ℝ) : ℂ) * ⟪scaledHermiteBasis hB n, u⟫_ℂ := by
  rw [harmonicOscillator_eq_diagonal hB]
  exact mem_graph_diagonal_scaledHermite_iff hB

/-- The domain of the harmonic oscillator: `u` lies in the domain iff there is `w ∈ L²(ℝ)` with
`∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all `C²` functions `φ` with compact support. -/
theorem mem_domain_harmonicOscillator_iff (B : ℝ) {u : Lp ℂ 2 (volume : Measure ℝ)} :
    u ∈ (harmonicOscillator B).domain ↔ ∃ w : Lp ℂ 2 (volume : Measure ℝ),
      ∀ φ : ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) * u y =
          ∫ y, conj (φ y) * w y := by
  rw [harmonicOscillator, Submodule.toLinearPMap_domain, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u', w⟩, h, rfl⟩
    exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨(u, w), h, rfl⟩

/-- The domain of the harmonic oscillator in terms of the Hermite expansion: `u` lies in the domain
iff `∑ n, (B (2n + 1)) ^ 2 |⟪φ_n^B, u⟫| ^ 2 < ∞`. -/
theorem mem_domain_harmonicOscillator_iff_summable (hB : 0 < B)
    {u : Lp ℂ 2 (volume : Measure ℝ)} :
    u ∈ (harmonicOscillator B).domain ↔
      Summable fun n : ℕ ↦ (B * (2 * n + 1)) ^ 2 * ‖⟪scaledHermiteBasis hB n, u⟫_ℂ‖ ^ 2 := by
  rw [harmonicOscillator_eq_diagonal hB, HilbertBasis.mem_domain_diagonal_iff]

/-- The weak identity `∫ conj (-φ'' + B² y² φ) u = ∫ conj φ (h_B u)` for `u` in the domain of the
harmonic oscillator `h_B`. -/
theorem integral_conj_mul_harmonicOscillator_apply (hB : 0 < B)
    (u : (harmonicOscillator B).domain) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) *
        (u : Lp ℂ 2 (volume : Measure ℝ)) y =
      ∫ y, conj (φ y) * harmonicOscillator B u y :=
  (mem_graph_harmonicOscillator_iff hB).1 ((harmonicOscillator B).mem_graph u) φ hφ hc

/-- If `∫ conj (-φ'' + B² y² φ) u = ∫ conj φ w` for all `C²` functions `φ` with compact support,
then the harmonic oscillator maps `u` to `w`. -/
theorem harmonicOscillator_apply_eq (hB : 0 < B) (u : (harmonicOscillator B).domain)
    {w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ y, conj (-iteratedDeriv 2 φ y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ y) *
          (u : Lp ℂ 2 (volume : Measure ℝ)) y =
        ∫ y, conj (φ y) * w y) :
    harmonicOscillator B u = w :=
  (harmonicOscillator B).mem_graph_snd_inj ((harmonicOscillator B).mem_graph u)
    ((mem_graph_harmonicOscillator_iff hB).2 h) rfl

/-- The Hermite coefficients of `h_B u`: `⟪φ_n^B, h_B u⟫ = B (2n + 1) ⟪φ_n^B, u⟫`. -/
theorem inner_scaledHermiteBasis_harmonicOscillator_apply (hB : 0 < B)
    (u : (harmonicOscillator B).domain) (n : ℕ) :
    ⟪scaledHermiteBasis hB n, harmonicOscillator B u⟫_ℂ =
      ((B * (2 * n + 1) : ℝ) : ℂ) *
        ⟪scaledHermiteBasis hB n, (u : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ :=
  (mem_graph_harmonicOscillator_iff_inner hB).1 ((harmonicOscillator B).mem_graph u) n

/-- The Hermite expansion of `h_B u`: `h_B u = ∑ n, B (2n + 1) ⟪φ_n^B, u⟫ φ_n^B`. -/
theorem hasSum_harmonicOscillator_apply (hB : 0 < B) (u : (harmonicOscillator B).domain) :
    HasSum (fun n : ℕ ↦ (((B * (2 * n + 1) : ℝ) : ℂ) *
        ⟪scaledHermiteBasis hB n, (u : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ) • scaledHermiteBasis hB n)
      (harmonicOscillator B u) := by
  simpa only [HilbertBasis.repr_apply_apply, inner_scaledHermiteBasis_harmonicOscillator_apply hB u]
    using (scaledHermiteBasis hB).hasSum_repr (harmonicOscillator B u)

/-- The harmonic oscillator is self-adjoint. -/
theorem isSelfAdjoint_harmonicOscillator (hB : 0 < B) : IsSelfAdjoint (harmonicOscillator B) := by
  rw [harmonicOscillator_eq_diagonal hB]
  exact (scaledHermiteBasis hB).isSelfAdjoint_diagonal _

/-- The eigenvalues `B (2n + 1)` of the harmonic oscillator form a closed set. -/
private theorem isClosed_range_oscillatorEigenvalue (hB : 0 < B) :
    IsClosed (Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ)) := by
  refine Metric.isClosed_of_pairwise_le_dist (ε := 2 * B) (by positivity) ?_
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
  have hmn' : m ≠ n := fun h ↦ hmn (by rw [h])
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    have : ((m : ℤ) - n) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn')
    exact_mod_cast Int.one_le_abs this
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show B * (2 * m + 1) - B * (2 * n + 1) = 2 * B * ((m : ℝ) - n) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * B)]
  nlinarith

/-- The spectrum of the harmonic oscillator is `{B (2n + 1) | n ∈ ℕ}`. -/
theorem spectrum_harmonicOscillator (hB : 0 < B) :
    (harmonicOscillator B).spectrum = Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  rw [harmonicOscillator_eq_diagonal hB, HilbertBasis.spectrum_diagonal,
    RCLike.ofReal_eq_complex_ofReal]
  exact (isClosed_range_oscillatorEigenvalue hB).closure_eq

/-- The eigenvalues of the harmonic oscillator are the numbers `B (2n + 1)`. -/
theorem hasEigenvalue_harmonicOscillator_iff (hB : 0 < B) {μ : ℂ} :
    (harmonicOscillator B).HasEigenvalue μ ↔ ∃ n : ℕ, ((B * (2 * n + 1) : ℝ) : ℂ) = μ := by
  rw [harmonicOscillator_eq_diagonal hB, LinearPMap.hasEigenvalue_diagonal_iff
    (scaledHermiteBasis hB).orthogonalFamily_span_singleton
    (scaledHermiteBasis hB).orthogonal_iSup_span_singleton_eq_bot]
  simp only [ne_eq, Submodule.span_singleton_eq_bot, (scaledHermiteBasis hB).orthonormal.ne_zero,
    not_false_eq_true, true_and, RCLike.ofReal_eq_complex_ofReal]

/-- The eigenspace of the harmonic oscillator for the eigenvalue `B (2n + 1)` is spanned by the
scaled Hermite function `φ_n^B`. -/
theorem eigenspace_harmonicOscillator (hB : 0 < B) (n : ℕ) :
    (harmonicOscillator B).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ) =
      ℂ ∙ scaledHermiteBasis hB n := by
  rw [harmonicOscillator_eq_diagonal hB]
  refine LinearPMap.eigenspace_diagonal_of_injective
    (scaledHermiteBasis hB).orthogonalFamily_span_singleton
    (scaledHermiteBasis hB).orthogonal_iSup_span_singleton_eq_bot
    (a := fun n : ℕ ↦ B * (2 * n + 1)) (fun m k h ↦ ?_) n
  have h' : B * (2 * m + 1) = B * (2 * k + 1) := h
  have := mul_left_cancel₀ hB.ne' h'
  exact_mod_cast (by linarith : (m : ℝ) = k)

/-! ### Ladder operators on orthogonal sums -/

section Ladder

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If `x = ∑ i, V i (l i)` for an orthogonal family of isometries `V i`, then
`‖x‖ ^ 2 = ∑ i, ‖l i‖ ^ 2`. -/
private theorem hasSum_norm_sq_of_hasSum {ι : Type*} {V : ι → K →ₗᵢ[ℂ] E}
    (hV : OrthogonalFamily ℂ (fun _ ↦ K) V) {l : ι → K} {x : E}
    (h : HasSum (fun i ↦ V i (l i)) x) : HasSum (fun i ↦ ‖l i‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  have h1 : ∀ i, ⟪x, V i (l i)⟫_ℂ = ((‖l i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h2 : HasSum (fun j ↦ ⟪V i (l i), V j (l j)⟫_ℂ) ⟪V i (l i), V i (l i)⟫_ℂ :=
      hasSum_single i fun j hj ↦ hV (Ne.symm hj) _ _
    have h3 := h.mapL (innerSL ℂ (V i (l i)))
    simp only [innerSL_apply_apply] at h3
    rw [← inner_conj_symm, h3.unique h2, LinearIsometry.inner_map_map, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
  have h4 := h.mapL (innerSL ℂ x)
  simp only [innerSL_apply_apply, h1, inner_self_eq_norm_sq_to_K] at h4
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h4
  exact Complex.hasSum_ofReal.1 h4

variable [CompleteSpace E]

/-- The ladder operators on an orthogonal sum `x = ∑ n, T n (g n)` of isometric copies of `K`:
`L = ∑ n, √(n/2) T (n - 1) (g n)` and `R = ∑ n, √((n+1)/2) T (n + 1) (g n)` converge if
`∑ n, (n + 1) ‖g n‖ ^ 2 < ∞`, and `‖L‖ ^ 2 + ‖R‖ ^ 2 = ∑ n, (2n + 1) / 2 ‖g n‖ ^ 2`. -/
private theorem exists_hasSum_ladder {T : ℕ → K →ₗᵢ[ℂ] E}
    (hT : OrthogonalFamily ℂ (fun _ ↦ K) T) {g : ℕ → K}
    (hg : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖g n‖ ^ 2) :
    ∃ L R : E, HasSum (fun n : ℕ ↦ ((√(n / 2) : ℝ) : ℂ) • T (n - 1) (g n)) L ∧
      HasSum (fun n : ℕ ↦ ((√((n + 1) / 2) : ℝ) : ℂ) • T (n + 1) (g n)) R ∧
      HasSum (fun n : ℕ ↦ (2 * n + 1) / 2 * ‖g n‖ ^ 2) (‖L‖ ^ 2 + ‖R‖ ^ 2) := by
  have hnorm : ∀ (c : ℝ) (v : K), 0 ≤ c → ‖((√c : ℝ) : ℂ) • v‖ ^ 2 = c * ‖v‖ ^ 2 := by
    intro c v hc
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hc]
  -- the raising part
  have hT1 : OrthogonalFamily ℂ (fun _ : ℕ ↦ K) fun n ↦ T (n + 1) :=
    hT.comp (add_left_injective 1)
  have hR : Summable fun n : ℕ ↦ T (n + 1) (((√((n + 1) / 2) : ℝ) : ℂ) • g n) := by
    rw [hT1.summable_iff_norm_sq_summable]
    refine (hg.mul_left (1 / 2)).congr fun n ↦ ?_
    rw [hnorm _ _ (by positivity)]
    ring
  obtain ⟨R, hR⟩ := hR
  have hRn := hasSum_norm_sq_of_hasSum hT1 hR
  simp only [LinearIsometry.map_smul] at hR
  -- the lowering part
  have hL : Summable fun n : ℕ ↦ T n (((√((n + 1) / 2) : ℝ) : ℂ) • g (n + 1)) := by
    rw [hT.summable_iff_norm_sq_summable]
    have hg1 := (summable_nat_add_iff 1).2 hg
    refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) (hg1.mul_left (1 / 2))
    rw [hnorm _ _ (by positivity)]
    push_cast
    have := sq_nonneg ‖g (n + 1)‖
    nlinarith
  obtain ⟨L, hL⟩ := hL
  have hLn := hasSum_norm_sq_of_hasSum hT hL
  simp only [LinearIsometry.map_smul] at hL
  refine ⟨L, R, ?_, hR, ?_⟩
  · have h0 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ ((√(n / 2) : ℝ) : ℂ) • T (n - 1) (g n))
      1).1 (by simpa [add_div] using hL)
    simpa using h0
  · have hLn' : HasSum (fun n : ℕ ↦ (n / 2 : ℝ) * ‖g n‖ ^ 2) (‖L‖ ^ 2) := by
      have h0 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (n / 2 : ℝ) * ‖g n‖ ^ 2) 1).1 (by
        refine hLn.congr_fun fun n ↦ ?_
        rw [hnorm _ _ (by positivity)]
        push_cast
        ring)
      simpa using h0
    have hRn' : HasSum (fun n : ℕ ↦ ((n + 1) / 2 : ℝ) * ‖g n‖ ^ 2) (‖R‖ ^ 2) :=
      hRn.congr_fun fun n ↦ by rw [hnorm _ _ (by positivity)]
    convert hLn'.add hRn' using 1
    funext n
    ring

/-- Position and derivative on an orthogonal sum `x = ∑ n, T n (g n)` with
`∑ n, (n + 1) ‖g n‖ ^ 2 < ∞`: the series
`X = (√B)⁻¹ ∑ n, (√(n/2) T (n - 1) + √((n+1)/2) T (n + 1)) (g n)` and
`D = √B ∑ n, (√(n/2) T (n - 1) - √((n+1)/2) T (n + 1)) (g n)` converge, and
`‖D‖ ^ 2 + B ^ 2 ‖X‖ ^ 2 = ∑ n, B (2n + 1) ‖g n‖ ^ 2`. -/
private theorem exists_hasSum_position_deriv (hB : 0 < B) {T : ℕ → K →ₗᵢ[ℂ] E}
    (hT : OrthogonalFamily ℂ (fun _ ↦ K) T) {g : ℕ → K}
    (hg : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖g n‖ ^ 2) :
    ∃ X D : E,
      HasSum (fun n : ℕ ↦ ((√B : ℝ) : ℂ)⁻¹ • (((√(n / 2) : ℝ) : ℂ) • T (n - 1) (g n) +
        ((√((n + 1) / 2) : ℝ) : ℂ) • T (n + 1) (g n))) X ∧
      HasSum (fun n : ℕ ↦ ((√B : ℝ) : ℂ) • (((√(n / 2) : ℝ) : ℂ) • T (n - 1) (g n) -
        ((√((n + 1) / 2) : ℝ) : ℂ) • T (n + 1) (g n))) D ∧
      HasSum (fun n : ℕ ↦ B * (2 * n + 1) * ‖g n‖ ^ 2) (‖D‖ ^ 2 + B ^ 2 * ‖X‖ ^ 2) := by
  obtain ⟨L, R, hL, hR, hLR⟩ := exists_hasSum_ladder hT hg
  refine ⟨((√B : ℝ) : ℂ)⁻¹ • (L + R), ((√B : ℝ) : ℂ) • (L - R), (hL.add hR).const_smul _,
    (hL.sub hR).const_smul _, ?_⟩
  have hs : √B ^ 2 = B := Real.sq_sqrt hB.le
  have hpar := parallelogram_law_with_norm ℂ L R
  have e : ‖((√B : ℝ) : ℂ) • (L - R)‖ ^ 2 + B ^ 2 * ‖((√B : ℝ) : ℂ)⁻¹ • (L + R)‖ ^ 2 =
      2 * B * (‖L‖ ^ 2 + ‖R‖ ^ 2) := by
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow, hs,
      show B ^ 2 * (B⁻¹ * ‖L + R‖ ^ 2) = B * ‖L + R‖ ^ 2 by field_simp]
    linear_combination B * hpar
  rw [e]
  convert hLR.mul_left (2 * B) using 1
  funext n
  ring

end Ladder

/-! ### Closedness of multiplication operators and of weak derivatives -/

/-- If `xₙ → x` and `Xₙ → X` in `L²` and `Xₙ = m xₙ` almost everywhere, then `X = m x` almost
everywhere. -/
private theorem ae_eq_mul_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} (m : α → ℂ)
    {xs Xs : ℕ → Lp ℂ 2 μ} {x X : Lp ℂ 2 μ} (hx : Tendsto xs atTop (𝓝 x))
    (hX : Tendsto Xs atTop (𝓝 X)) (h : ∀ N, Xs N =ᵐ[μ] fun a ↦ m a * xs N a) :
    X =ᵐ[μ] fun a ↦ m a * x a := by
  obtain ⟨ns, hns, hns'⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hX.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hns', hms', ae_all_iff.2 h] with a h1 h2 h3
  refine tendsto_nhds_unique h2 (((h1.comp hms.tendsto_atTop).const_mul (m a)).congr fun j ↦ ?_)
  simp only [Function.comp_apply]
  exact (h3 _).symm

/-- If `x = ∑ n, f n` and `X = ∑ n, F n` in `L²` and `F n = m (f n)` almost everywhere for all `n`,
then `X = m x` almost everywhere. -/
private theorem ae_eq_mul_of_hasSum {α : Type*} [MeasurableSpace α] {μ : Measure α} (m : α → ℂ)
    {f F : ℕ → Lp ℂ 2 μ} {x X : Lp ℂ 2 μ} (hf : HasSum f x) (hF : HasSum F X)
    (h : ∀ n, F n =ᵐ[μ] fun a ↦ m a * f n a) : X =ᵐ[μ] fun a ↦ m a * x a := by
  refine ae_eq_mul_of_tendsto m hf.tendsto_sum_nat hF.tendsto_sum_nat fun N ↦ ?_
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with a ha
    simp only [Finset.range_zero, Finset.sum_empty, ha, Pi.zero_apply, mul_zero]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range N, F n) (F N),
      Lp.coeFn_add (∑ n ∈ Finset.range N, f n) (f N), ih, h N] with a h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, mul_add]

/-- A pointwise ladder relation `m Φ = c (a Φm + a' Φp)` between functions which represent `L²`
classes gives the corresponding relation in `L²`. -/
private theorem ae_eq_mul_of_ladder {α : Type*} [MeasurableSpace α] {μ : Measure α} (m : α → ℂ)
    {c a a' : ℂ} {ψm ψ ψp : Lp ℂ 2 μ} {Φm Φ Φp : α → ℂ} (hm : ψm =ᵐ[μ] Φm) (h : ψ =ᵐ[μ] Φ)
    (hp : ψp =ᵐ[μ] Φp) (hpt : ∀ x, m x * Φ x = c * (a * Φm x + a' * Φp x)) :
    (c • (a • ψm + a' • ψp) : Lp ℂ 2 μ) =ᵐ[μ] fun x ↦ m x * ψ x := by
  filter_upwards [Lp.coeFn_smul c (a • ψm + a' • ψp), Lp.coeFn_add (a • ψm) (a' • ψp),
    Lp.coeFn_smul a ψm, Lp.coeFn_smul a' ψp, hm, h, hp] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, h5, h6, h7, hpt]

/-- If `x = ∑ n, f n` and `X = ∑ n, F n` and `⟪a, f n⟫ = -⟪b, F n⟫` for all `n`, then
`⟪a, x⟫ = -⟪b, X⟫`. -/
private theorem inner_eq_neg_inner_of_hasSum {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {a b x X : F} {f G : ℕ → F} (hf : HasSum f x) (hG : HasSum G X)
    (h : ∀ n, ⟪a, f n⟫_ℂ = -⟪b, G n⟫_ℂ) : ⟪a, x⟫_ℂ = -⟪b, X⟫_ℂ := by
  have h1 := hf.mapL (innerSL ℂ a)
  have h2 := (hG.mapL (innerSL ℂ b)).neg
  simp only [innerSL_apply_apply, h] at h1 h2
  exact h1.unique h2

/-! ### First-order information for the harmonic oscillator -/

/-- The quadratic form of the harmonic oscillator in terms of the Hermite expansion:
`⟪u, h_B u⟫ = ∑ n, B (2n + 1) |⟪φ_n^B, u⟫| ^ 2`. -/
theorem hasSum_inner_harmonicOscillator_apply (hB : 0 < B) (u : (harmonicOscillator B).domain) :
    HasSum (fun n : ℕ ↦ ((B * (2 * n + 1) *
        ‖⟪scaledHermiteBasis hB n, (u : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      ⟪(u : Lp ℂ 2 (volume : Measure ℝ)), harmonicOscillator B u⟫_ℂ := by
  refine ((scaledHermiteBasis hB).hasSum_inner_mul_inner (u : Lp ℂ 2 (volume : Measure ℝ))
    (harmonicOscillator B u)).congr_fun fun n ↦ ?_
  rw [inner_scaledHermiteBasis_harmonicOscillator_apply hB u n,
    ← inner_conj_symm (u : Lp ℂ 2 (volume : Measure ℝ)) (scaledHermiteBasis hB n),
    mul_left_comm, Complex.conj_mul']
  push_cast
  ring

/-- The scaled Hermite functions as an orthogonal family of isometries `ℂ → L²(ℝ)`. -/
private theorem orthogonalFamily_toSpanSingleton_scaledHermiteBasis (hB : 0 < B) :
    OrthogonalFamily ℂ (fun _ : ℕ ↦ ℂ) fun n ↦
      LinearIsometry.toSpanSingleton ℂ (Lp ℂ 2 (volume : Measure ℝ))
        ((scaledHermiteBasis hB).orthonormal.1 n) :=
  (scaledHermiteBasis hB).orthonormal.orthogonalFamily

/-- The inner product of `φ ∈ L²(ℝ)` with a scaled Hermite function. -/
private theorem inner_toLp_scaledHermiteBasis (hB : 0 < B) {φ : ℝ → ℂ} (h0 : MemLp φ 2)
    (k : ℕ) : ⟪h0.toLp φ, scaledHermiteBasis hB k⟫_ℂ =
      ∫ y, conj (φ y) * (scaledHermiteFunction B k y : ℂ) := by
  rw [← integral_conj_mul_eq_inner h0]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteBasis hB k] with y hy
  rw [hy]

/-- Integration by parts against a scaled Hermite function:
`∫ conj (ψ') φ_n^B = -∫ conj ψ (φ_n^B)'` for a `C¹` function `ψ` with compact support. -/
private theorem integral_conj_deriv_mul_scaledHermite (hB : 0 < B) (n : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ y, conj (deriv ψ y) * (scaledHermiteFunction B n y : ℂ) =
      -∫ y, conj (ψ y) * ((√B * (√(n / 2) * scaledHermiteFunction B (n - 1) y -
        √((n + 1) / 2) * scaledHermiteFunction B (n + 1) y) : ℝ) : ℂ) := by
  have hc' : HasCompactSupport fun y ↦ conj (ψ y) := hc.comp_left (map_zero _)
  have hcd : Continuous fun y ↦ conj (deriv ψ y) :=
    Complex.continuous_conj.comp (hψ.continuous_deriv le_rfl)
  have hψd : ∀ y, HasDerivAt (fun y ↦ conj (ψ y)) (conj (deriv ψ y)) y := fun y ↦
    ((hψ.differentiable (by norm_num)) y).hasDerivAt.star
  have hSd : ∀ y, deriv ⇑(scaledHermiteSchwartz hB n) y =
      ((√B * (√(n / 2) * scaledHermiteFunction B (n - 1) y -
        √((n + 1) / 2) * scaledHermiteFunction B (n + 1) y) : ℝ) : ℂ) := by
    intro y
    rw [coe_scaledHermiteSchwartz]
    exact (hasDerivAt_scaledHermiteFunction B n y).ofReal_comp.deriv
  have i0 : MemLp (fun y ↦ conj (ψ y)) 2 :=
    (Complex.continuous_conj.comp hψ.continuous).memLp_of_hasCompactSupport hc'
  have i1 : MemLp (fun y ↦ conj (deriv ψ y)) 2 :=
    hcd.memLp_of_hasCompactSupport (hc.deriv.comp_left (map_zero _))
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := ⇑(scaledHermiteSchwartz hB n)) (v := fun y ↦ conj (ψ y))
    (u' := deriv ⇑(scaledHermiteSchwartz hB n)) (v' := fun y ↦ conj (deriv ψ y))
    (fun y _ ↦ (scaledHermiteSchwartz hB n).hasDerivAt y) (fun y _ ↦ hψd y)
    (((scaledHermiteSchwartz hB n).memLp 2).integrable_mul i1)
    (by
      rw [deriv_schwartz]
      exact ((SchwartzMap.derivCLM ℂ ℂ (scaledHermiteSchwartz hB n)).memLp 2).integrable_mul i0)
    (((scaledHermiteSchwartz hB n).memLp 2).integrable_mul i0)
  simp only [hSd, scaledHermiteSchwartz_apply] at key
  have e1 : ∫ y, conj (deriv ψ y) * (scaledHermiteFunction B n y : ℂ) =
      ∫ y, (scaledHermiteFunction B n y : ℂ) * conj (deriv ψ y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [e1, key]
  congr 2
  funext y
  ring

/-- Integration by parts: `⟪φ', φ_n^B⟫ = -⟪φ, (φ_n^B)'⟫` for a `C¹` function `φ` with compact
support, with the ladder relation for `(φ_n^B)'`. -/
private theorem inner_deriv_scaledHermiteBasis (hB : 0 < B) (n : ℕ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (h0 : MemLp φ 2)
    (h1 : MemLp (deriv φ) 2) :
    ⟪h1.toLp (deriv φ), scaledHermiteBasis hB n⟫_ℂ =
      -(((√B : ℝ) : ℂ) * (((√(n / 2) : ℝ) : ℂ) * ⟪h0.toLp φ, scaledHermiteBasis hB (n - 1)⟫_ℂ -
        ((√((n + 1) / 2) : ℝ) : ℂ) * ⟪h0.toLp φ, scaledHermiteBasis hB (n + 1)⟫_ℂ)) := by
  rw [inner_toLp_scaledHermiteBasis hB h1, inner_toLp_scaledHermiteBasis hB h0,
    inner_toLp_scaledHermiteBasis hB h0, integral_conj_deriv_mul_scaledHermite hB n hφ hc]
  have i0 : MemLp (fun y ↦ conj (φ y)) 2 :=
    (Complex.continuous_conj.comp hφ.continuous).memLp_of_hasCompactSupport
      (hc.comp_left (map_zero _))
  have j1 : Integrable fun y ↦ conj (φ y) * (scaledHermiteFunction B (n - 1) y : ℂ) :=
    i0.integrable_mul (memLp_scaledHermiteFunction hB (n - 1))
  have j2 : Integrable fun y ↦ conj (φ y) * (scaledHermiteFunction B (n + 1) y : ℂ) :=
    i0.integrable_mul (memLp_scaledHermiteFunction hB (n + 1))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (j1.const_mul _)
    (j2.const_mul _), ← integral_const_mul]
  congr 2
  funext y
  push_cast
  ring

/-- **First-order information** for the harmonic oscillator: every `u` in the domain of `h_B` has a
weak derivative `v ∈ L²(ℝ)`, the function `y ↦ y u(y)` is square integrable (it is represented by
`w ∈ L²(ℝ)`), and `⟪u, h_B u⟫ = ‖v‖ ^ 2 + B ^ 2 ‖w‖ ^ 2`. -/
theorem exists_deriv_mul_of_mem_domain_harmonicOscillator (hB : 0 < B)
    (u : (harmonicOscillator B).domain) :
    ∃ v w : Lp ℂ 2 (volume : Measure ℝ),
      (∀ φ : ℝ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ y, conj (deriv φ y) * (u : Lp ℂ 2 (volume : Measure ℝ)) y =
          -∫ y, conj (φ y) * v y) ∧
      (w =ᵐ[volume] fun y ↦ (y : ℂ) * (u : Lp ℂ 2 (volume : Measure ℝ)) y) ∧
      ⟪(u : Lp ℂ 2 (volume : Measure ℝ)), harmonicOscillator B u⟫_ℂ =
        ((‖v‖ ^ 2 + B ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
  set b := scaledHermiteBasis hB
  set T : ℕ → ℂ →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    LinearIsometry.toSpanSingleton ℂ (Lp ℂ 2 (volume : Measure ℝ)) (b.orthonormal.1 n)
  have hT : OrthogonalFamily ℂ (fun _ ↦ ℂ) T :=
    orthogonalFamily_toSpanSingleton_scaledHermiteBasis hB
  have hTg : ∀ n z, T n z = z • b n := fun n z ↦ LinearIsometry.toSpanSingleton_apply _ _
  set g : ℕ → ℂ := fun n ↦ ⟪b n, (u : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ
  have hu : HasSum (fun n ↦ T n (g n)) (u : Lp ℂ 2 (volume : Measure ℝ)) := by
    simpa only [hTg, b.repr_apply_apply] using b.hasSum_repr (u : Lp ℂ 2 (volume : Measure ℝ))
  have hsum := hasSum_inner_harmonicOscillator_apply hB u
  have hs : Summable fun n : ℕ ↦ B * (2 * n + 1) * ‖g n‖ ^ 2 :=
    Complex.summable_ofReal.1 hsum.summable
  have hg : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖g n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hs.mul_left B⁻¹)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨X, D, hX, hD, hXD⟩ := exists_hasSum_position_deriv hB hT hg
  refine ⟨D, X, fun φ hφ hc ↦ ?_, ?_, ?_⟩
  · have h0 : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
    have h1 : MemLp (deriv φ) 2 :=
      (hφ.continuous_deriv le_rfl).memLp_of_hasCompactSupport hc.deriv
    rw [integral_conj_mul_eq_inner h1, integral_conj_mul_eq_inner h0]
    refine inner_eq_neg_inner_of_hasSum hu hD fun n ↦ ?_
    simp only [hTg, inner_smul_right, inner_sub_right]
    rw [inner_deriv_scaledHermiteBasis hB n hφ hc h0 h1]
    ring
  · refine ae_eq_mul_of_hasSum (fun y : ℝ ↦ (y : ℂ)) hu hX fun n ↦ ?_
    simp only [hTg]
    refine ae_eq_mul_of_ladder _ ((Lp.coeFn_smul _ _).trans
      ((coeFn_scaledHermiteBasis hB (n - 1)).const_smul (g n)))
      ((Lp.coeFn_smul _ _).trans ((coeFn_scaledHermiteBasis hB n).const_smul (g n)))
      ((Lp.coeFn_smul _ _).trans ((coeFn_scaledHermiteBasis hB (n + 1)).const_smul (g n)))
      fun y ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have := congrArg (fun t : ℝ ↦ (t : ℂ)) (mul_scaledHermiteFunction hB n y)
    push_cast at this
    linear_combination (g n) * this
  · rw [hsum.unique (Complex.hasSum_ofReal.2 hXD)]

/-! ### Products of square integrable functions on `ℝ × ℝ` -/

/-- The function `(y, k) ↦ f y * g k` for `f, g ∈ L²(ℝ)`, as an element of `L²(ℝ × ℝ)`. -/
def tensorL2 (f g : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  ((Lp.memLp f).mul_prod (Lp.memLp g)).toLp _

/-- The function `Real.tensorL2 f g` is almost everywhere equal to `(y, k) ↦ f y * g k`. -/
theorem coeFn_tensorL2 (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    tensorL2 f g =ᵐ[volume] fun p ↦ f p.1 * g p.2 :=
  ((Lp.memLp f).mul_prod (Lp.memLp g)).coeFn_toLp

/-- The inner product of two products: `⟪f ⊗ g, f' ⊗ g'⟫ = ⟪f, f'⟫ ⟪g, g'⟫`. -/
theorem inner_tensorL2 (f g f' g' : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪tensorL2 f g, tensorL2 f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorL2 f g, coeFn_tensorL2 f' g'] with p h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply', map_mul]
  ring

/-- The norm of a product: `‖f ⊗ g‖ = ‖f‖ ‖g‖`. -/
theorem norm_tensorL2 (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖tensorL2 f g‖ = ‖f‖ * ‖g‖ := by
  have h := inner_tensorL2 f g f g
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tensorL2 f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow]
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h'

/-- `(f + f') ⊗ g = f ⊗ g + f' ⊗ g`. -/
theorem tensorL2_add_left (f f' g : Lp ℂ 2 (volume : Measure ℝ)) :
    tensorL2 (f + f') g = tensorL2 f g + tensorL2 f' g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensorL2 (f + f') g, Lp.coeFn_add (tensorL2 f g) (tensorL2 f' g),
    coeFn_tensorL2 f g, coeFn_tensorL2 f' g,
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f f')] with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_mul]

/-- `(c f) ⊗ g = c (f ⊗ g)`. -/
theorem tensorL2_smul_left (c : ℂ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    tensorL2 (c • f) g = c • tensorL2 f g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensorL2 (c • f) g, Lp.coeFn_smul c (tensorL2 f g),
    coeFn_tensorL2 f g, Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)]
    with p h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- `f ⊗ (g + g') = f ⊗ g + f ⊗ g'`. -/
theorem tensorL2_add_right (f g g' : Lp ℂ 2 (volume : Measure ℝ)) :
    tensorL2 f (g + g') = tensorL2 f g + tensorL2 f g' := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensorL2 f (g + g'), Lp.coeFn_add (tensorL2 f g) (tensorL2 f g'),
    coeFn_tensorL2 f g, coeFn_tensorL2 f g',
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g g')] with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

/-- `f ⊗ (c g) = c (f ⊗ g)`. -/
theorem tensorL2_smul_right (c : ℂ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    tensorL2 f (c • g) = c • tensorL2 f g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensorL2 f (c • g), Lp.coeFn_smul c (tensorL2 f g),
    coeFn_tensorL2 f g, Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)]
    with p h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The inner product of a product of two functions with an element of `L²(ℝ × ℝ)`. -/
private theorem inner_tensorL2_toLp {f h : ℝ → ℂ} (hf : MemLp f 2) (hh : MemLp h 2)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⟪tensorL2 (hf.toLp f) (hh.toLp h), F⟫_ℂ = ∫ p, conj (f p.1 * h p.2) * F p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorL2 (hf.toLp f) (hh.toLp h),
    Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae hh.coeFn_toLp] with p h1 h2 h3
  rw [h1, RCLike.inner_apply', h2, h3]

/-- The bounded operator `f ↦ f ⊗ χ` from `L²(ℝ)` to `L²(ℝ × ℝ)`. -/
private def tensorL2RightCLM (χ : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  LinearMap.mkContinuous
    { toFun f := tensorL2 f χ
      map_add' f f' := by exact tensorL2_add_left f f' χ
      map_smul' c f := by exact tensorL2_smul_left c f χ }
    ‖χ‖ fun f ↦ by
      change ‖tensorL2 f χ‖ ≤ ‖χ‖ * ‖f‖
      rw [norm_tensorL2, mul_comm]

/-- `Real.tensorL2RightCLM χ f = f ⊗ χ`. -/
private theorem tensorL2RightCLM_apply (χ f : Lp ℂ 2 (volume : Measure ℝ)) :
    tensorL2RightCLM χ f = tensorL2 f χ :=
  rfl

/-! ### The harmonic oscillator in the first variable of `ℝ × ℝ` -/

/-- The isometry `g ↦ φ_n^B ⊗ g` from `L²(ℝ)` to `L²(ℝ × ℝ)`, where
`(φ_n^B ⊗ g) (y, k) = φ_n^B (y) g (k)`. -/
def scaledHermiteTensor (hB : 0 < B) (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun g := tensorL2 (scaledHermiteBasis hB n) g
  map_add' g g' := tensorL2_add_right _ g g'
  map_smul' c g := tensorL2_smul_right c _ g
  norm_map' g := by
    change ‖tensorL2 (scaledHermiteBasis hB n) g‖ = ‖g‖
    rw [norm_tensorL2, (scaledHermiteBasis hB).orthonormal.1 n, one_mul]

/-- The isometry `Real.scaledHermiteTensor hB n` maps `g` to `φ_n^B ⊗ g`. -/
theorem scaledHermiteTensor_apply (hB : 0 < B) (n : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    scaledHermiteTensor hB n g = tensorL2 (scaledHermiteBasis hB n) g :=
  rfl

/-- The function `Real.scaledHermiteTensor hB n g` is almost everywhere equal to
`(y, k) ↦ φ_n^B (y) g (k)`. -/
theorem coeFn_scaledHermiteTensor (hB : 0 < B) (n : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    scaledHermiteTensor hB n g =ᵐ[volume] fun p ↦ (scaledHermiteFunction B n p.1 : ℂ) * g p.2 := by
  filter_upwards [coeFn_tensorL2 (scaledHermiteBasis hB n) g,
    Measure.quasiMeasurePreserving_fst.ae (coeFn_scaledHermiteBasis hB n)] with p h1 h2
  rw [scaledHermiteTensor_apply, h1, h2]

/-- The closed subspace `{φ_n^B (y) g (k) | g ∈ L²(ℝ)}` of `L²(ℝ × ℝ)`, the range of the isometry
`Real.scaledHermiteTensor hB n`. -/
def scaledHermiteSubspace (hB : 0 < B) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
  LinearMap.range (scaledHermiteTensor hB n).toLinearMap

/-- The subspaces `Real.scaledHermiteSubspace hB n` are complete, being ranges of isometries. -/
instance instCompleteSpaceScaledHermiteSubspace (hB : 0 < B) (n : ℕ) :
    CompleteSpace (scaledHermiteSubspace hB n) := by
  have h : IsComplete (scaledHermiteSubspace hB n : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) := by
    rw [scaledHermiteSubspace, LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
    exact (scaledHermiteTensor hB n).isometry.isUniformInducing.isComplete_range
  exact h.completeSpace_coe

/-- The orthogonal projection onto `Real.scaledHermiteSubspace hB n` is `T Tᴴ`, where `T` is the
isometry `Real.scaledHermiteTensor hB n`. -/
theorem starProjection_scaledHermiteSubspace (hB : 0 < B) (n : ℕ)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (scaledHermiteSubspace hB n).starProjection F = scaledHermiteTensor hB n
      (ContinuousLinearMap.adjoint (scaledHermiteTensor hB n).toContinuousLinearMap F) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
  rintro _ ⟨g, rfl⟩
  rw [inner_sub_left, LinearIsometry.coe_toLinearMap, LinearIsometry.inner_map_map,
    ← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.adjoint_inner_left, sub_self]

/-- The subspaces `Real.scaledHermiteSubspace hB n` are mutually orthogonal. -/
theorem orthogonalFamily_scaledHermiteSubspace (hB : 0 < B) :
    OrthogonalFamily ℂ (fun n ↦ scaledHermiteSubspace hB n)
      fun n ↦ (scaledHermiteSubspace hB n).subtypeₗᵢ := by
  rintro m n hmn ⟨_, g, rfl⟩ ⟨_, h, rfl⟩
  change ⟪scaledHermiteTensor hB m g, scaledHermiteTensor hB n h⟫_ℂ = 0
  rw [scaledHermiteTensor_apply, scaledHermiteTensor_apply, inner_tensorL2,
    (scaledHermiteBasis hB).orthonormal.2 hmn, zero_mul]

/-- The subspaces `Real.scaledHermiteSubspace hB n` span a dense subspace of `L²(ℝ × ℝ)`: if `F` is
orthogonal to all of them, then `F = 0`. The proof uses the integral operator with kernel
`(k, y) ↦ F (y, k)` and the Hilbert-Schmidt identity. -/
theorem orthogonal_iSup_scaledHermiteSubspace_eq_bot (hB : 0 < B) :
    (⨆ n, scaledHermiteSubspace hB n)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  have h0 : ∀ n g, ⟪scaledHermiteTensor hB n g, F⟫_ℂ = 0 := fun n g ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ g)) hF
  set K : Lp ℂ 2 ((volume : Measure ℝ).prod volume) :=
    Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap F with hKdef
  have hK : ∀ n g, ⟪g, integralOperator K (scaledHermiteBasis hB n)⟫_ℂ =
      ⟪scaledHermiteTensor hB n g, F⟫_ℂ := by
    intro n g
    rw [inner_integralOperator, L2.inner_def, ← integral_prod_swap]
    refine integral_congr_ae ?_
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving F Measure.measurePreserving_swap),
      Measure.quasiMeasurePreserving_fst.ae (coeFn_scaledHermiteBasis hB n),
      coeFn_scaledHermiteTensor hB n g] with z h1 h2 h3
    simp only [Prod.fst_swap, Prod.snd_swap, Function.comp_apply, Prod.swap_swap] at h1 h2 ⊢
    rw [h1, h2, RCLike.inner_apply', h3, map_mul, Complex.conj_ofReal]
    ring
  have h1 : ∀ n, integralOperator K (scaledHermiteBasis hB n) = 0 := fun n ↦
    ext_inner_left ℂ fun g ↦ by rw [hK, h0, inner_zero_right]
  have h2 := tsum_eNorm_integralOperator_apply_sq K (scaledHermiteBasis hB)
  simp only [h1, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at h2
  have hK0 : K = 0 := eNorm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2.symm)
  have hn : ‖F‖ = ‖K‖ := (Lp.norm_compMeasurePreserving F _).symm
  rw [hK0, norm_zero] at hn
  exact norm_eq_zero.1 hn

/-- The harmonic oscillator `-∂_y² + B² y²` on `L²(ℝ × ℝ)` in the variables `(y, k)`, acting in the
first variable: the diagonal operator `∑ n, B (2n + 1) Pₙ`, where `Pₙ` is the orthogonal
projection onto the subspace `{φ_n^B (y) g (k) | g ∈ L²(ℝ)}`. It is characterized weakly by
`Real.mem_graph_harmonicOscillatorFst_iff`. -/
def harmonicOscillatorFst (hB : 0 < B) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  LinearPMap.diagonal (scaledHermiteSubspace hB) fun n : ℕ ↦ B * (2 * n + 1)

/-- The graph of `Real.harmonicOscillatorFst hB` in terms of the adjoints of the isometries
`Tₙ = Real.scaledHermiteTensor hB n`: `(F, G)` lies in the graph iff
`Tₙᴴ G = B (2n + 1) Tₙᴴ F` for all `n`. -/
private theorem mem_graph_harmonicOscillatorFst_iff_adjoint (hB : 0 < B)
    {F G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} :
    (F, G) ∈ (harmonicOscillatorFst hB).graph ↔ ∀ n,
      ContinuousLinearMap.adjoint (scaledHermiteTensor hB n).toContinuousLinearMap G =
        ((B * (2 * n + 1) : ℝ) : ℂ) •
          ContinuousLinearMap.adjoint (scaledHermiteTensor hB n).toContinuousLinearMap F := by
  rw [harmonicOscillatorFst, LinearPMap.mem_graph_diagonal_iff
    (orthogonalFamily_scaledHermiteSubspace hB) (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB)]
  refine forall_congr' fun n ↦ ?_
  dsimp only
  rw [starProjection_scaledHermiteSubspace, starProjection_scaledHermiteSubspace,
    ← LinearIsometry.map_smul]
  exact (scaledHermiteTensor hB n).injective.eq_iff

/-! ### Test functions on `ℝ × ℝ` -/

/-- The partial derivative in the first variable of a differentiable function on `ℝ × ℝ`. -/
private theorem deriv_fst_eq_fderiv {f : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (y k : ℝ) :
    deriv (fun t ↦ f (t, k)) y = fderiv ℝ f (y, k) (1, 0) := by
  have h : HasDerivAt (fun t : ℝ ↦ ((t, k) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y k)
  exact ((hf (y, k)).hasFDerivAt.comp_hasDerivAt y h).deriv

/-- The second partial derivative in the first variable of a `C²` function on `ℝ × ℝ`. -/
private theorem iteratedDeriv_two_fst_eq {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (y k : ℝ) :
    iteratedDeriv 2 (fun t ↦ φ (t, k)) y =
      fderiv ℝ (fun p ↦ fderiv ℝ φ p (1, 0)) (y, k) (1, 0) := by
  have h1 : ContDiff ℝ 1 (fun p ↦ fderiv ℝ φ p (1, 0)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have e : deriv (fun t ↦ φ (t, k)) = fun t ↦ fderiv ℝ φ (t, k) (1, 0) :=
    funext fun t ↦ deriv_fst_eq_fderiv (hφ.differentiable (by norm_num)) t k
  rw [e]
  exact deriv_fst_eq_fderiv (f := fun p ↦ fderiv ℝ φ p (1, 0)) (h1.differentiable (by norm_num)) y k

/-- The slices of a `C^n` function on `ℝ × ℝ` are `C^n`. -/
private theorem contDiff_slice {n : WithTop ℕ∞} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ n φ) (k : ℝ) :
    ContDiff ℝ n (fun t ↦ φ (t, k)) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

/-- The slices of a function with compact support on `ℝ × ℝ` have compact support. -/
private theorem hasCompactSupport_slice {φ : ℝ × ℝ → ℂ} (hc : HasCompactSupport φ) (k : ℝ) :
    HasCompactSupport (fun t ↦ φ (t, k)) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun t ht ↦ ?_
  by_contra h
  exact ht ⟨(t, k), subset_tsupport φ h, rfl⟩

/-- The product `(y, k) ↦ f y g k` of two functions with compact support has compact support. -/
private theorem hasCompactSupport_mul_prod {f g : ℝ → ℂ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) : HasCompactSupport (fun p : ℝ × ℝ ↦ f p.1 * g p.2) := by
  refine HasCompactSupport.intro (hf.isCompact.prod hg.isCompact) fun p hp ↦ ?_
  simp only [Set.mem_prod, not_and_or] at hp
  rcases hp with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- For a `C²` function `φ` with compact support on `ℝ × ℝ`, the function
`-∂_y² φ + B² y² φ` is square integrable. -/
private theorem memLp_oscillatorFst (B : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    MemLp (fun p : ℝ × ℝ ↦ -iteratedDeriv 2 (fun t ↦ φ (t, p.2)) p.1 +
      ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) 2 := by
  have h1 : ContDiff ℝ 1 (fun p ↦ fderiv ℝ φ p (1, 0)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hc1 : HasCompactSupport (fun p ↦ fderiv ℝ φ p (1, 0)) :=
    (hc.fderiv ℝ).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L (1, 0)) rfl
  have hc2 : HasCompactSupport (fun p ↦ fderiv ℝ (fun p ↦ fderiv ℝ φ p (1, 0)) p (1, 0)) :=
    (hc1.fderiv ℝ).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L (1, 0)) rfl
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · refine Continuous.add ?_ ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ)).mul hφ.continuous)
    simp only [iteratedDeriv_two_fst_eq hφ]
    exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).neg
  · refine HasCompactSupport.add ?_
      (hc.mul_left (f := fun p : ℝ × ℝ ↦ ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ)))
    simp only [iteratedDeriv_two_fst_eq hφ]
    exact hc2.neg

/-- The inner product `⟪Tₙ g, Φ⟫` as an iterated integral, where
`Tₙ = Real.scaledHermiteTensor hB n` and `Φ` is square integrable. -/
private theorem inner_scaledHermiteTensor_toLp_eq (hB : 0 < B) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) {Φ : ℝ × ℝ → ℂ} (hΦ : MemLp Φ 2) :
    ⟪scaledHermiteTensor hB n g, hΦ.toLp Φ⟫_ℂ =
      ∫ k, ∫ y, conj ((scaledHermiteFunction B n y : ℂ) * g k) * Φ (y, k) := by
  rw [L2.inner_def]
  have hint : Integrable (fun p : ℝ × ℝ ↦ conj ((scaledHermiteFunction B n p.1 : ℂ) * g p.2) *
      Φ p) ((volume : Measure ℝ).prod volume) :=
    ((memLp_scaledHermiteFunction hB n).mul_prod (Lp.memLp g)).star.integrable_mul hΦ
  rw [← integral_prod_symm _ hint]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteTensor hB n g, hΦ.coeFn_toLp] with p h1 h2
  rw [RCLike.inner_apply', h1, h2]

/-- If `(F, G)` lies in the graph of `Real.harmonicOscillatorFst hB`, then the weak identity holds
for every `C²` function `φ` with compact support on `ℝ × ℝ`. -/
private theorem integral_eq_of_mem_graph_harmonicOscillatorFst (hB : 0 < B)
    {F G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} (h : (F, G) ∈ (harmonicOscillatorFst hB).graph)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ p, conj (-iteratedDeriv 2 (fun t ↦ φ (t, p.2)) p.1 + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) *
        F p = ∫ p, conj (φ p) * G p := by
  have h0 : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
  have hH := memLp_oscillatorFst B hφ hc
  have hφg : (h0.toLp φ, hH.toLp _) ∈ (harmonicOscillatorFst hB).graph := by
    rw [mem_graph_harmonicOscillatorFst_iff_adjoint]
    intro n
    refine ext_inner_left ℂ fun g ↦ ?_
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      inner_scaledHermiteTensor_toLp_eq hB n g hH, inner_scaledHermiteTensor_toLp_eq hB n g h0,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    obtain ⟨k0, k1, k2⟩ :=
      memLp_of_contDiff_two (contDiff_slice hφ k) (hasCompactSupport_slice hc k)
    have hk := integral_scaledHermite_mul_oscillator hB n (contDiff_slice hφ k) k0 k1 k2
    calc ∫ y, conj ((scaledHermiteFunction B n y : ℂ) * g k) *
          (-iteratedDeriv 2 (fun t ↦ φ (t, k)) y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ (y, k))
        = conj (g k) * ∫ y, (scaledHermiteFunction B n y : ℂ) *
            (-iteratedDeriv 2 (fun t ↦ φ (t, k)) y + ((B ^ 2 * y ^ 2 : ℝ) : ℂ) * φ (y, k)) := by
          rw [← integral_const_mul]
          congr 1
          funext y
          rw [map_mul, Complex.conj_ofReal]
          ring
      _ = ((B * (2 * n + 1) : ℝ) : ℂ) *
            ∫ y, conj ((scaledHermiteFunction B n y : ℂ) * g k) * φ (y, k) := by
          rw [hk, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
          congr 1
          funext y
          rw [map_mul, Complex.conj_ofReal]
          ring
  obtain ⟨x, hx1, hx2⟩ := LinearPMap.mem_graph_iff _ |>.1 hφg
  obtain ⟨z, hz1, hz2⟩ := LinearPMap.mem_graph_iff _ |>.1 h
  have hsym : (harmonicOscillatorFst hB).IsSymmetric := LinearPMap.isSymmetric_diagonal
    (orthogonalFamily_scaledHermiteSubspace hB) (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB)
  have h' := hsym x z
  rw [integral_conj_mul_eq_inner hH, integral_conj_mul_eq_inner h0]
  rw [hx2, hz2, hx1, hz1] at h'
  exact h'

/-- If the weak identity holds for all smooth functions `φ` with compact support on `ℝ × ℝ`, then
`(F, G)` lies in the graph of `Real.harmonicOscillatorFst hB`. The proof pairs with test functions
`ψ (y) χ (k)` and uses the one-dimensional result. -/
private theorem mem_graph_harmonicOscillatorFst_of_forall_smooth (hB : 0 < B)
    {F G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    (h : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ p, conj (-iteratedDeriv 2 (fun t ↦ φ (t, p.2)) p.1 + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) *
        F p = ∫ p, conj (φ p) * G p) :
    (F, G) ∈ (harmonicOscillatorFst hB).graph := by
  rw [mem_graph_harmonicOscillatorFst_iff_adjoint]
  intro n
  rw [← sub_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp _).locallyIntegrable
    (by norm_num)) fun χ hχ hcχ ↦ ?_
  have hχ2 : MemLp (fun k ↦ (χ k : ℂ)) 2 :=
    (Complex.continuous_ofReal.comp hχ.continuous).memLp_of_hasCompactSupport
      (hcχ.comp_left Complex.ofReal_zero)
  set ι := tensorL2RightCLM (hχ2.toLp fun k ↦ (χ k : ℂ))
  -- the one-dimensional weak identity for the partial pairings with `χ`
  have h1D : (ContinuousLinearMap.adjoint ι F, ContinuousLinearMap.adjoint ι G) ∈
      (LinearPMap.diagonal (fun n ↦ ℂ ∙ scaledHermiteBasis hB n)
        (fun n : ℕ ↦ B * (2 * n + 1))).graph := by
    refine mem_graph_diagonal_of_forall_smooth hB fun ψ hψ hcψ ↦ ?_
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
    have h0 := (memLp_of_contDiff_two hψ2 hcψ).1
    have hH := memLp_oscillator_of_contDiff_two B hψ2 hcψ
    rw [integral_conj_mul_eq_inner hH, integral_conj_mul_eq_inner h0,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      tensorL2RightCLM_apply, tensorL2RightCLM_apply, inner_tensorL2_toLp, inner_tensorL2_toLp]
    have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ ψ p.1 * (χ p.2 : ℂ) :=
      (hψ.comp contDiff_fst).mul ((Complex.ofRealCLM.contDiff.comp hχ).comp contDiff_snd)
    have hcφ : HasCompactSupport fun p : ℝ × ℝ ↦ ψ p.1 * (χ p.2 : ℂ) :=
      hasCompactSupport_mul_prod hcψ (hcχ.comp_left Complex.ofReal_zero)
    rw [← h _ hφ hcφ]
    congr 1
    funext p
    dsimp only
    rw [iteratedDeriv_mul_const_field]
    congr 2
    ring
  rw [mem_graph_diagonal_scaledHermite_iff] at h1D
  have hn := h1D n
  dsimp only at hn
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    tensorL2RightCLM_apply] at hn
  have e : ∫ k, χ k • (ContinuousLinearMap.adjoint (scaledHermiteTensor hB n).toContinuousLinearMap
      G - ((B * (2 * n + 1) : ℝ) : ℂ) • ContinuousLinearMap.adjoint
        (scaledHermiteTensor hB n).toContinuousLinearMap F) k =
      ⟪hχ2.toLp fun k ↦ (χ k : ℂ), ContinuousLinearMap.adjoint
        (scaledHermiteTensor hB n).toContinuousLinearMap G - ((B * (2 * n + 1) : ℝ) : ℂ) •
          ContinuousLinearMap.adjoint (scaledHermiteTensor hB n).toContinuousLinearMap F⟫_ℂ := by
    rw [← integral_conj_mul_eq_inner hχ2]
    congr 1
    funext k
    rw [Complex.conj_ofReal, Complex.real_smul]
  rw [e, inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    scaledHermiteTensor_apply, hn, sub_self]

/-- **Weak characterization of the harmonic oscillator in the first variable**: `(F, G)` lies in
the graph of `Real.harmonicOscillatorFst hB` iff `∫ conj (-∂_y² φ + B² y² φ) F = ∫ conj φ G` for
all `C²` functions `φ` with compact support on `ℝ × ℝ`. In particular, `F` lies in the domain iff
such a `G ∈ L²(ℝ × ℝ)` exists, and then the operator maps `F` to `G`. -/
theorem mem_graph_harmonicOscillatorFst_iff (hB : 0 < B)
    {F G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} :
    (F, G) ∈ (harmonicOscillatorFst hB).graph ↔
      ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ p, conj (-iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 +
          ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) * F p = ∫ p, conj (φ p) * G p :=
  ⟨fun h _ hφ hc ↦ integral_eq_of_mem_graph_harmonicOscillatorFst hB h hφ hc,
    fun h ↦ mem_graph_harmonicOscillatorFst_of_forall_smooth hB fun φ hφ hc ↦
      h φ (hφ.of_le (by norm_num)) hc⟩

/-- The weak characterization of `Real.harmonicOscillatorFst hB` with smooth test functions with
compact support. -/
theorem mem_graph_harmonicOscillatorFst_iff_smooth (hB : 0 < B)
    {F G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} :
    (F, G) ∈ (harmonicOscillatorFst hB).graph ↔
      ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ p, conj (-iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 +
          ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) * F p = ∫ p, conj (φ p) * G p :=
  ⟨fun h φ hφ hc ↦ integral_eq_of_mem_graph_harmonicOscillatorFst hB h (hφ.of_le (by norm_num)) hc,
    mem_graph_harmonicOscillatorFst_of_forall_smooth hB⟩

/-- The domain of `Real.harmonicOscillatorFst hB`: `F` lies in the domain iff there is
`G ∈ L²(ℝ × ℝ)` with `∫ conj (-∂_y² φ + B² y² φ) F = ∫ conj φ G` for all `C²` functions `φ` with
compact support. -/
theorem mem_domain_harmonicOscillatorFst_iff (hB : 0 < B)
    {F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} :
    F ∈ (harmonicOscillatorFst hB).domain ↔ ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ p, conj (-iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 +
          ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) * F p = ∫ p, conj (φ p) * G p := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr fun G ↦ mem_graph_harmonicOscillatorFst_iff hB

/-- The weak identity `∫ conj (-∂_y² φ + B² y² φ) F = ∫ conj φ (D F)` for `F` in the domain of
`D = Real.harmonicOscillatorFst hB`. -/
theorem integral_conj_mul_harmonicOscillatorFst_apply (hB : 0 < B)
    (F : (harmonicOscillatorFst hB).domain) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ p, conj (-iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) *
        (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) p =
      ∫ p, conj (φ p) * harmonicOscillatorFst hB F p :=
  (mem_graph_harmonicOscillatorFst_iff hB).1 ((harmonicOscillatorFst hB).mem_graph F) φ hφ hc

/-- If `∫ conj (-∂_y² φ + B² y² φ) F = ∫ conj φ G` for all `C²` functions `φ` with compact support,
then `Real.harmonicOscillatorFst hB` maps `F` to `G`. -/
theorem harmonicOscillatorFst_apply_eq (hB : 0 < B) (F : (harmonicOscillatorFst hB).domain)
    {G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    (h : ∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ p, conj (-iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) *
          (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) p = ∫ p, conj (φ p) * G p) :
    harmonicOscillatorFst hB F = G :=
  (harmonicOscillatorFst hB).mem_graph_snd_inj ((harmonicOscillatorFst hB).mem_graph F)
    ((mem_graph_harmonicOscillatorFst_iff hB).2 h) rfl

/-- The harmonic oscillator in the first variable is self-adjoint. -/
theorem isSelfAdjoint_harmonicOscillatorFst (hB : 0 < B) :
    IsSelfAdjoint (harmonicOscillatorFst hB) :=
  LinearPMap.isSelfAdjoint_diagonal (orthogonalFamily_scaledHermiteSubspace hB)
    (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB)

/-- The subspaces `Real.scaledHermiteSubspace hB n` are nonzero. -/
theorem scaledHermiteSubspace_ne_bot (hB : 0 < B) (n : ℕ) : scaledHermiteSubspace hB n ≠ ⊥ := by
  intro h
  have hmem : scaledHermiteTensor hB n (scaledHermiteBasis hB 0) ∈ scaledHermiteSubspace hB n :=
    LinearMap.mem_range_self _ _
  rw [h, Submodule.mem_bot] at hmem
  have := congrArg (‖·‖) hmem
  rw [LinearIsometry.norm_map, (scaledHermiteBasis hB).orthonormal.1 0, norm_zero] at this
  exact one_ne_zero this

/-- The subspaces `Real.scaledHermiteSubspace hB n` are infinite-dimensional. -/
theorem not_finiteDimensional_scaledHermiteSubspace (hB : 0 < B) (n : ℕ) :
    ¬FiniteDimensional ℂ (scaledHermiteSubspace hB n) := by
  intro h
  have e : Lp ℂ 2 (volume : Measure ℝ) ≃ₗ[ℂ] scaledHermiteSubspace hB n :=
    LinearEquiv.ofInjective (scaledHermiteTensor hB n).toLinearMap
      (scaledHermiteTensor hB n).injective
  have : FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure ℝ)) := LinearEquiv.finiteDimensional e.symm
  exact Module.Finite.not_linearIndependent_of_infinite _
    (scaledHermiteBasis hB).orthonormal.linearIndependent

/-- The eigenspace of `Real.harmonicOscillatorFst hB` for the eigenvalue `B (2n + 1)` is the
infinite-dimensional space `{φ_n^B (y) g (k) | g ∈ L²(ℝ)}`. -/
theorem eigenspace_harmonicOscillatorFst (hB : 0 < B) (n : ℕ) :
    (harmonicOscillatorFst hB).eigenspace ((B * (2 * n + 1) : ℝ) : ℂ) =
      scaledHermiteSubspace hB n := by
  refine LinearPMap.eigenspace_diagonal_of_injective (orthogonalFamily_scaledHermiteSubspace hB)
    (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB) (a := fun n : ℕ ↦ B * (2 * n + 1))
    (fun m k h ↦ ?_) n
  have h' : B * (2 * m + 1) = B * (2 * k + 1) := h
  have := mul_left_cancel₀ hB.ne' h'
  exact_mod_cast (by linarith : (m : ℝ) = k)

/-- The eigenvalues of `Real.harmonicOscillatorFst hB` are the numbers `B (2n + 1)`. -/
theorem hasEigenvalue_harmonicOscillatorFst_iff (hB : 0 < B) {μ : ℂ} :
    (harmonicOscillatorFst hB).HasEigenvalue μ ↔ ∃ n : ℕ, ((B * (2 * n + 1) : ℝ) : ℂ) = μ := by
  rw [harmonicOscillatorFst, LinearPMap.hasEigenvalue_diagonal_iff
    (orthogonalFamily_scaledHermiteSubspace hB) (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB)]
  simp only [ne_eq, scaledHermiteSubspace_ne_bot hB, not_false_eq_true, true_and,
    RCLike.ofReal_eq_complex_ofReal]

/-- The set `{μ | ∃ n, Vₙ ≠ ⊥ ∧ B (2n + 1) = μ}` of eigenvalues. -/
private theorem setOf_eigenvalue_harmonicOscillatorFst (hB : 0 < B) :
    {μ : ℂ | ∃ n, scaledHermiteSubspace hB n ≠ ⊥ ∧ ((B * (2 * n + 1) : ℝ) : ℂ) = μ} =
      Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  ext μ
  simp only [ne_eq, scaledHermiteSubspace_ne_bot hB, not_false_eq_true, true_and,
    Set.mem_ofPred_eq, Set.mem_range]

/-- The spectrum of `Real.harmonicOscillatorFst hB` is `{B (2n + 1) | n ∈ ℕ}`. -/
theorem spectrum_harmonicOscillatorFst (hB : 0 < B) :
    (harmonicOscillatorFst hB).spectrum = Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  rw [harmonicOscillatorFst, LinearPMap.spectrum_diagonal
    (orthogonalFamily_scaledHermiteSubspace hB) (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB),
    RCLike.ofReal_eq_complex_ofReal]
  rw [setOf_eigenvalue_harmonicOscillatorFst hB]
  exact (isClosed_range_oscillatorEigenvalue hB).closure_eq

/-- The spectrum of `Real.harmonicOscillatorFst hB` is purely essential: the essential spectrum is
`{B (2n + 1) | n ∈ ℕ}`, since all eigenspaces are infinite-dimensional. -/
theorem essentialSpectrum_harmonicOscillatorFst (hB : 0 < B) :
    (harmonicOscillatorFst hB).essentialSpectrum =
      Set.range fun n : ℕ ↦ ((B * (2 * n + 1) : ℝ) : ℂ) := by
  rw [harmonicOscillatorFst, LinearPMap.essentialSpectrum_diagonal_eq_spectrum
    (orthogonalFamily_scaledHermiteSubspace hB) (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB)
    fun n _ ↦ not_finiteDimensional_scaledHermiteSubspace hB n]
  exact spectrum_harmonicOscillatorFst hB

/-- The partial derivative `∂_y` on `𝓢(ℝ × ℝ, ℂ)`. -/
private def derivFstSchwartz : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) ((1, 0) : ℝ × ℝ)

/-- `Real.derivFstSchwartz φ` is the partial derivative `∂_y φ`. -/
private theorem derivFstSchwartz_apply (φ : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    derivFstSchwartz φ p = deriv (fun t ↦ φ (t, p.2)) p.1 := by
  rw [derivFstSchwartz, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    deriv_fst_eq_fderiv φ.differentiable]

/-- The harmonic oscillator `φ ↦ -∂_y² φ + B² y² φ` in the first variable as a continuous linear
map on `𝓢(ℝ × ℝ, ℂ)`. -/
private def oscillatorFstSchwartz (B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  -(derivFstSchwartz.comp derivFstSchwartz) +
    SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦ ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ))

/-- `Real.oscillatorFstSchwartz B φ = -∂_y² φ + B² y² φ`. -/
private theorem oscillatorFstSchwartz_apply (B : ℝ) (φ : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    oscillatorFstSchwartz B φ p =
      -iteratedDeriv 2 (fun t ↦ φ (t, p.2)) p.1 + ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p := by
  have hg : Function.HasTemperateGrowth fun p : ℝ × ℝ ↦ ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) :=
    (by fun_prop : Function.HasTemperateGrowth fun y : ℝ ↦ ((B ^ 2 * y ^ 2 : ℝ) : ℂ)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  have e : deriv (fun t ↦ φ (t, p.2)) = fun t ↦ derivFstSchwartz φ (t, p.2) :=
    funext fun t ↦ (derivFstSchwartz_apply φ (t, p.2)).symm
  simp only [oscillatorFstSchwartz, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, derivFstSchwartz_apply]
  rw [iteratedDeriv_succ, iteratedDeriv_one, e]

/-- The weak characterization of `Real.harmonicOscillatorFst hB` with Schwartz test functions:
`(F, G)` lies in the graph iff `∫ conj (-∂_y² φ + B² y² φ) F = ∫ conj φ G` for all
`φ ∈ 𝓢(ℝ × ℝ)`. -/
theorem mem_graph_harmonicOscillatorFst_iff_schwartz (hB : 0 < B)
    {F G : Lp ℂ 2 (volume : Measure (ℝ × ℝ))} :
    (F, G) ∈ (harmonicOscillatorFst hB).graph ↔ ∀ φ : 𝓢(ℝ × ℝ, ℂ),
      ∫ p, conj (-iteratedDeriv 2 (fun y ↦ φ (y, p.2)) p.1 +
        ((B ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * φ p) * F p = ∫ p, conj (φ p) * G p := by
  constructor
  · intro h φ
    have key := inner_toLp_eq_of_forall_hasCompactSupport (oscillatorFstSchwartz B) (u := F)
      (w := G) (fun ψ hψ ↦ by
        rw [← integral_conj_mul_eq_inner_toLp, ← integral_conj_mul_eq_inner_toLp]
        simp only [oscillatorFstSchwartz_apply]
        exact integral_eq_of_mem_graph_harmonicOscillatorFst hB h (ψ.smooth 2) hψ) φ
    rw [← integral_conj_mul_eq_inner_toLp, ← integral_conj_mul_eq_inner_toLp] at key
    simpa only [oscillatorFstSchwartz_apply] using key
  · intro h
    refine mem_graph_harmonicOscillatorFst_of_forall_smooth hB fun φ hφ hc ↦ ?_
    simpa only [HasCompactSupport.toSchwartzMap_toFun] using h (hc.toSchwartzMap hφ)

/-! ### First-order information for the harmonic oscillator in the first variable -/

/-- The quadratic form of a diagonal operator: `⟪x, A x⟫ = ∑ i, a i ‖Pᵢ x‖ ^ 2`. -/
private theorem hasSum_inner_diagonal_apply {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {V : ι → Submodule ℂ E}
    [∀ i, (V i).HasOrthogonalProjection]
    (hV : OrthogonalFamily ℂ (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) (hVc : (⨆ i, V i)ᗮ = ⊥)
    (a : ι → ℝ) (x : (LinearPMap.diagonal V a).domain) :
    HasSum (fun i ↦ ((a i * ‖(V i).starProjection (x : E)‖ ^ 2 : ℝ) : ℂ))
      ⟪(x : E), LinearPMap.diagonal V a x⟫_ℂ := by
  refine (hV.hasSum_inner_starProjection hVc (x : E) (LinearPMap.diagonal V a x)).congr_fun
    fun i ↦ ?_
  rw [LinearPMap.starProjection_diagonal_apply hV, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

/-- The partial derivative `∂_y φ` of a `C¹` function with compact support on `ℝ × ℝ` is square
integrable. -/
private theorem memLp_deriv_fst {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    MemLp (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) 2 := by
  have e : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) :=
    funext fun p ↦ deriv_fst_eq_fderiv (hφ.differentiable (by norm_num)) p.1 p.2
  rw [e]
  exact ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L (1, 0)) rfl)

/-- Integration by parts in the first variable against `φ_n^B ⊗ g`:
`⟪∂_y φ, φ_n^B ⊗ g⟫ = -⟪φ, (φ_n^B)' ⊗ g⟫`, with the ladder relation for `(φ_n^B)'`. -/
private theorem inner_deriv_fst_scaledHermiteTensor (hB : 0 < B) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (h0 : MemLp φ 2)
    (h1 : MemLp (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) 2) :
    ⟪h1.toLp _, scaledHermiteTensor hB n g⟫_ℂ =
      -⟪h0.toLp φ, ((√B : ℝ) : ℂ) • (((√(n / 2) : ℝ) : ℂ) • scaledHermiteTensor hB (n - 1) g -
        ((√((n + 1) / 2) : ℝ) : ℂ) • scaledHermiteTensor hB (n + 1) g)⟫_ℂ := by
  set d : ℝ → ℝ := fun y ↦ √B * (√(n / 2) * scaledHermiteFunction B (n - 1) y -
    √((n + 1) / 2) * scaledHermiteFunction B (n + 1) y) with hd
  have hdL : MemLp (fun y ↦ (d y : ℂ)) 2 := by
    have := (((memLp_scaledHermiteFunction hB (n - 1)).const_mul ((√(n / 2) : ℝ) : ℂ)).sub
      ((memLp_scaledHermiteFunction hB (n + 1)).const_mul
        ((√((n + 1) / 2) : ℝ) : ℂ))).const_mul ((√B : ℝ) : ℂ)
    convert this using 1
    funext y
    simp only [hd, Pi.sub_apply]
    push_cast
    ring
  have e1 : ⟪h1.toLp _, scaledHermiteTensor hB n g⟫_ℂ =
      ∫ p : ℝ × ℝ, conj (deriv (fun t ↦ φ (t, p.2)) p.1) *
        ((scaledHermiteFunction B n p.1 : ℂ) * g p.2) := by
    rw [← integral_conj_mul_eq_inner h1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scaledHermiteTensor hB n g] with p hp
    rw [hp]
  have e2 : ⟪h0.toLp φ, ((√B : ℝ) : ℂ) • (((√(n / 2) : ℝ) : ℂ) • scaledHermiteTensor hB (n - 1) g -
      ((√((n + 1) / 2) : ℝ) : ℂ) • scaledHermiteTensor hB (n + 1) g)⟫_ℂ =
      ∫ p : ℝ × ℝ, conj (φ p) * ((d p.1 : ℂ) * g p.2) := by
    rw [← integral_conj_mul_eq_inner h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((√B : ℝ) : ℂ) (((√(n / 2) : ℝ) : ℂ) •
        scaledHermiteTensor hB (n - 1) g - ((√((n + 1) / 2) : ℝ) : ℂ) •
          scaledHermiteTensor hB (n + 1) g),
      Lp.coeFn_sub (((√(n / 2) : ℝ) : ℂ) • scaledHermiteTensor hB (n - 1) g)
        (((√((n + 1) / 2) : ℝ) : ℂ) • scaledHermiteTensor hB (n + 1) g),
      Lp.coeFn_smul ((√(n / 2) : ℝ) : ℂ) (scaledHermiteTensor hB (n - 1) g),
      Lp.coeFn_smul ((√((n + 1) / 2) : ℝ) : ℂ) (scaledHermiteTensor hB (n + 1) g),
      coeFn_scaledHermiteTensor hB (n - 1) g, coeFn_scaledHermiteTensor hB (n + 1) g]
      with p k1 k2 k3 k4 k5 k6
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at k1 k2 k3 k4
    rw [k1, k2, k3, k4, k5, k6, hd]
    push_cast
    ring
  rw [e1, e2]
  have i1 : Integrable (fun p : ℝ × ℝ ↦ conj (deriv (fun t ↦ φ (t, p.2)) p.1) *
      ((scaledHermiteFunction B n p.1 : ℂ) * g p.2)) ((volume : Measure ℝ).prod volume) :=
    h1.star.integrable_mul ((memLp_scaledHermiteFunction hB n).mul_prod (Lp.memLp g))
  have i2 : Integrable (fun p : ℝ × ℝ ↦ conj (φ p) * ((d p.1 : ℂ) * g p.2))
      ((volume : Measure ℝ).prod volume) :=
    h0.star.integrable_mul (hdL.mul_prod (Lp.memLp g))
  rw [Measure.volume_eq_prod, integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  have hk := integral_conj_deriv_mul_scaledHermite hB n (contDiff_slice hφ k)
    (hasCompactSupport_slice hc k)
  calc ∫ y, conj (deriv (fun t ↦ φ (t, k)) y) * ((scaledHermiteFunction B n y : ℂ) * g k)
      = (∫ y, conj (deriv (fun t ↦ φ (t, k)) y) * (scaledHermiteFunction B n y : ℂ)) * g k := by
        rw [← integral_mul_const]
        congr 1
        funext y
        ring
    _ = -∫ y, conj (φ (y, k)) * ((d y : ℂ) * g k) := by
        rw [hk, neg_mul, ← integral_mul_const]
        congr 2
        funext y
        ring

/-- **First-order information** for the harmonic oscillator in the first variable: every `F` in the
domain of `D = Real.harmonicOscillatorFst hB` has a weak partial derivative `∂_y F = V` in
`L²(ℝ × ℝ)`, the function `(y, k) ↦ y F (y, k)` is square integrable (it is represented by
`W ∈ L²(ℝ × ℝ)`), and `⟪F, D F⟫ = ‖V‖ ^ 2 + B ^ 2 ‖W‖ ^ 2`. -/
theorem exists_deriv_mul_of_mem_domain_harmonicOscillatorFst (hB : 0 < B)
    (F : (harmonicOscillatorFst hB).domain) :
    ∃ V W : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ φ : ℝ × ℝ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ p, conj (deriv (fun y ↦ φ (y, p.2)) p.1) * (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) p =
          -∫ p, conj (φ p) * V p) ∧
      (W =ᵐ[volume] fun p ↦ (p.1 : ℂ) * (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) p) ∧
      ⟪(F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), harmonicOscillatorFst hB F⟫_ℂ =
        ((‖V‖ ^ 2 + B ^ 2 * ‖W‖ ^ 2 : ℝ) : ℂ) := by
  have hT : OrthogonalFamily ℂ (fun _ : ℕ ↦ Lp ℂ 2 (volume : Measure ℝ))
      (scaledHermiteTensor hB) := by
    intro m n hmn g h
    rw [scaledHermiteTensor_apply, scaledHermiteTensor_apply, inner_tensorL2,
      (scaledHermiteBasis hB).orthonormal.2 hmn, zero_mul]
  set g : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ ContinuousLinearMap.adjoint
    (scaledHermiteTensor hB n).toContinuousLinearMap (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
  have hP : ∀ n, (scaledHermiteSubspace hB n).starProjection
      (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = scaledHermiteTensor hB n (g n) := fun n ↦
    starProjection_scaledHermiteSubspace hB n _
  have hF : HasSum (fun n ↦ scaledHermiteTensor hB n (g n))
      (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) := by
    simpa only [hP] using (orthogonalFamily_scaledHermiteSubspace hB).hasSum_starProjection
      (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB) (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
  have hsum : HasSum (fun n : ℕ ↦ ((B * (2 * n + 1) * ‖g n‖ ^ 2 : ℝ) : ℂ))
      ⟪(F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), harmonicOscillatorFst hB F⟫_ℂ := by
    have := hasSum_inner_diagonal_apply (orthogonalFamily_scaledHermiteSubspace hB)
      (orthogonal_iSup_scaledHermiteSubspace_eq_bot hB) (fun n : ℕ ↦ B * (2 * n + 1)) F
    simp only [hP, LinearIsometry.norm_map] at this
    exact this
  have hs : Summable fun n : ℕ ↦ B * (2 * n + 1) * ‖g n‖ ^ 2 :=
    Complex.summable_ofReal.1 hsum.summable
  have hg : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖g n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hs.mul_left B⁻¹)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨X, D, hX, hD, hXD⟩ := exists_hasSum_position_deriv hB hT hg
  refine ⟨D, X, fun φ hφ hc ↦ ?_, ?_, ?_⟩
  · have h0 : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
    have h1 := memLp_deriv_fst hφ hc
    rw [integral_conj_mul_eq_inner h1, integral_conj_mul_eq_inner h0]
    exact inner_eq_neg_inner_of_hasSum hF hD fun n ↦
      inner_deriv_fst_scaledHermiteTensor hB n (g n) hφ hc h0 h1
  · refine ae_eq_mul_of_hasSum (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) hF hX fun n ↦ ?_
    refine ae_eq_mul_of_ladder _ (coeFn_scaledHermiteTensor hB (n - 1) (g n))
      (coeFn_scaledHermiteTensor hB n (g n)) (coeFn_scaledHermiteTensor hB (n + 1) (g n))
      fun p ↦ ?_
    have := congrArg (fun t : ℝ ↦ (t : ℂ)) (mul_scaledHermiteFunction hB n p.1)
    push_cast at this
    linear_combination (g n p.2) * this
  · rw [hsum.unique (Complex.hasSum_ofReal.2 hXD)]

end Real
