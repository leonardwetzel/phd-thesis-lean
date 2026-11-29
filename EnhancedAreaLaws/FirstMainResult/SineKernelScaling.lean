/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandIntervals
public import EnhancedAreaLaws.FirstMainResult.Scaling
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.IntegralOperatorComp
public import EnhancedAreaLaws.Literature.LandauWidom
public import EnhancedAreaLaws.MainResults.EnhancedAreaLaw

/-!
# Scaling of the truncated sine-kernel operator (thesis, Section 4.2.3 and equation (4.184))

The one-dimensional Widom formula of Landau and Widom, equation (4.76) of the thesis, is a
statement on the operator `1_{[0,1]} K_l 1_{[0,1]}`, where `K_l` is the convolution operator on
`L²(ℝ)` with the sine kernel `k_l (q) = sin (l q) / (π q)`. The proof of the first main result for
the set `βΓ` leads to the operators `1_{[a,b]} K_l 1_{[a,b]}`, where `[a, b]` is a connected
component of `βΓ`, an interval of length `β`. More generally, let `a < b` and `β = b - a`. The
affine map `x ↦ a + β x` maps `[0, 1]` onto `[a, b]`, and `β k_l (β q) = k_{βl} (q)`. Therefore
the unitary operator `(U g) x = √β g (a + β x)` on `L²(ℝ)` satisfies

`U (1_{[a,b]} K_l 1_{[a,b]}) U⁻¹ = 1_{[0,1]} K_{βl} 1_{[0,1]}`.

In particular, `tr h(1_{[a,b]} K_l 1_{[a,b]}) = tr h(1_{[0,1]} K_{βl} 1_{[0,1]})` for every
function `h`. Since `log (β l) = log l + log β`, see equation (4.184), the Widom formula for the
rescaled parameter `β l` reads `tr p(1_{[0,1]} K_{βl} 1_{[0,1]}) = I(p) log l + o(log l)` as
`l → ∞`, with the same leading term as for `β = 1`.

## Main definitions

* `EnhancedAreaLaws.affineMeasurableEquiv a hβ`: the affine map `x ↦ a + β * x` of `ℝ`, as a
  measurable equivalence.
* `EnhancedAreaLaws.affineUnitary a hβ`: the unitary operator `(U g) x = √β * g (a + β * x)` on
  `L²(ℝ)`.

## Main statements

* `MeasureTheory.Lp.smulCompₗᵢ_comp_integralOperator_toLp_comp_symm`: if `T` is the integral
  operator with kernel `K` and `U₁`, `U₂` are weighted composition operators,
  `(Uᵢ g) x = aᵢ • g (eᵢ x)`, then `U₁ ∘ T ∘ U₂⁻¹` is the integral operator with kernel
  `(x, y) ↦ a₁ * conj a₂ * K (e₁ x, e₂ y)`. This kernel is square-integrable by
  `MeasureTheory.MemLp.mul_conj_mul_comp_prodCongr`.
* `EnhancedAreaLaws.affineUnitary_comp_integralOperator_toLp_comp_symm`: conjugation of the
  integral operator on `L²(ℝ)` with kernel `K` by the unitary `U` gives the integral operator with
  kernel `(x, y) ↦ β * K (a + β * x, a + β * y)`. This kernel is square-integrable by
  `EnhancedAreaLaws.memLp_const_mul_comp_affine`.
* `EnhancedAreaLaws.affineUnitary_comp_integralOperator_indicator_sineKernel_comp_symm`:
  the identity `U (1_{[a,b]} K_l 1_{[a,b]}) U⁻¹ = 1_{[0,1]} K_{(b - a) l} 1_{[0,1]}`.
* `EnhancedAreaLaws.eigenvalueSum_integralOperator_indicator_sineKernel`: the operators
  `1_{[a,b]} K_l 1_{[a,b]}` and `1_{[0,1]} K_{(b - a) l} 1_{[0,1]}` have the same eigenvalue sums.
* `EnhancedAreaLaws.LandauWidomAsymptotics.isLittleO_eigenvalueSum_eval`: the Widom formula implies
  `tr p(1_{[0,1]} K_{βl} 1_{[0,1]}) = Re I(p) log l + o(log l)` as `l → ∞` for every `β > 0` and
  every real polynomial `p` with `p 0 = p 1 = 0`.
* `EnhancedAreaLaws.LandauWidomAsymptotics.isBigO_eigenvalueSum_eval`: in particular,
  `tr p(1_{[0,1]} K_{βl} 1_{[0,1]}) = O(log l)`.

## Implementation notes

* The operator `1_{[a,b]} K_l 1_{[a,b]}` is the integral operator whose kernel is the function
  `(x, y) ↦ 1_{[a,b]}(x) * k_l (x - y) * 1_{[a,b]}(y)`. The statements on this operator take the
  square-integrability of this kernel as a hypothesis, so that they apply to the operator
  `integralOperator (hK.toLp _)` for every proof `hK` of it.
* The unitary `U` is a special case of the weighted composition operators
  `MeasureTheory.Lp.smulCompₗᵢ`. The substitution in the integral which defines an integral
  operator does not use any property of the affine map except for the scaling of the measure.
  Therefore the conjugation formula is proved for general weighted composition operators, which
  may be different on the two sides of the integral operator.
* The statement `EnhancedAreaLaws.LandauWidomAsymptotics` of the Widom formula is about polynomials
  with complex coefficients and complex eigenvalue sums. For a polynomial `p` with real
  coefficients the eigenvalue sum is real, and the consequences in this file are formulated for
  the real eigenvalue sum and the real part of the coefficient `I(p)`.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Real ComplexConjugate

/-! ### Conjugation of integral operators with weighted composition operators -/

namespace MeasureTheory

variable {α₁ α₂ β₁ β₂ : Type*} {mα₁ : MeasurableSpace α₁} {mα₂ : MeasurableSpace α₂}
  {mβ₁ : MeasurableSpace β₁} {mβ₂ : MeasurableSpace β₂} {μ₁ : Measure α₁} {μ₂ : Measure α₂}
  {ν₁ : Measure β₁} {ν₂ : Measure β₂} {𝕜 : Type*} [RCLike 𝕜] {a₁ a₂ : 𝕜}
  {e₁ : α₁ ≃ᵐ β₁} {e₂ : α₂ ≃ᵐ β₂}

/-- If `‖a₁‖ ^ 2 • μ₁.map e₁ = ν₁` and `‖a₂‖ ^ 2 • μ₂.map e₂ = ν₂` for measurable equivalences
`e₁` and `e₂`, then the product `e` of `e₁` and `e₂` satisfies
`‖a₁ * conj a₂‖ ^ 2 • (μ₁.prod μ₂).map e = ν₁.prod ν₂`. -/
theorem Measure.eNorm_mul_conj_sq_smul_map_prodCongr [SFinite μ₂] (e₁ : α₁ ≃ᵐ β₁)
    (e₂ : α₂ ≃ᵐ β₂) (he₁ : ‖a₁‖ₑ ^ 2 • μ₁.map e₁ = ν₁) (he₂ : ‖a₂‖ₑ ^ 2 • μ₂.map e₂ = ν₂) :
    ‖a₁ * conj a₂‖ₑ ^ 2 • (μ₁.prod μ₂).map (e₁.prodCongr e₂) = ν₁.prod ν₂ := by
  rw [← he₁, ← he₂, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable, eNorm_mul, RCLike.eNorm_conj, mul_pow]
  rfl

/-- If `‖a₁‖ ^ 2 • μ₁.map e₁ = ν₁` and `‖a₂‖ ^ 2 • μ₂.map e₂ = ν₂` for measurable equivalences
`e₁`, `e₂` and scalars `a₁, a₂ ≠ 0`, and if `K` is square-integrable with respect to `ν₁.prod ν₂`,
then `(x, y) ↦ a₁ * conj a₂ * K (e₁ x, e₂ y)` is square-integrable with respect to
`μ₁.prod μ₂`. -/
theorem MemLp.mul_conj_mul_comp_prodCongr [SFinite μ₂] {K : β₁ × β₂ → 𝕜}
    (hK : MemLp K 2 (ν₁.prod ν₂)) (ha₁ : a₁ ≠ 0) (he₁ : ‖a₁‖ₑ ^ 2 • μ₁.map e₁ = ν₁)
    (ha₂ : a₂ ≠ 0) (he₂ : ‖a₂‖ₑ ^ 2 • μ₂.map e₂ = ν₂) :
    MemLp (fun p : α₁ × α₂ ↦ a₁ * conj a₂ * K (e₁ p.1, e₂ p.2)) 2 (μ₁.prod μ₂) :=
  hK.smul_comp_of_smul_map_eq (e₁.prodCongr e₂) (mul_ne_zero ha₁ ((map_ne_zero _).2 ha₂))
    (Measure.eNorm_mul_conj_sq_smul_map_prodCongr e₁ e₂ he₁ he₂)

/-- **Conjugation of an integral operator with weighted composition operators**: let `T` be the
integral operator with the square-integrable kernel `K`, and let `U₁` and `U₂` be the weighted
composition operators `(Uᵢ g) x = aᵢ • g (eᵢ x)`. Then `U₁ ∘ T ∘ U₂⁻¹` is the integral operator
with kernel `(x, y) ↦ a₁ * conj a₂ * K (e₁ x, e₂ y)`. -/
theorem Lp.smulCompₗᵢ_comp_integralOperator_toLp_comp_symm [SFinite ν₂] [SFinite μ₂]
    (ha₁ : a₁ ≠ 0) (he₁ : ‖a₁‖ₑ ^ 2 • μ₁.map e₁ = ν₁) (ha₂ : a₂ ≠ 0)
    (he₂ : ‖a₂‖ₑ ^ 2 • μ₂.map e₂ = ν₂) {K : β₁ × β₂ → 𝕜} (hK : MemLp K 2 (ν₁.prod ν₂))
    (hK' : MemLp (fun p : α₁ × α₂ ↦ a₁ * conj a₂ * K (e₁ p.1, e₂ p.2)) 2 (μ₁.prod μ₂)) :
    (Lp.smulCompₗᵢ (E := 𝕜) e₁ a₁ ha₁ he₁ : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 μ₁) ∘L
        integralOperator (hK.toLp K) ∘L
          ((Lp.smulCompₗᵢ (E := 𝕜) e₂ a₂ ha₂ he₂).symm : Lp 𝕜 2 μ₂ →L[𝕜] Lp 𝕜 2 ν₂) =
      integralOperator (hK'.toLp _) := by
  ext1 v
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smulCompₗᵢ ha₁ he₁
      (integralOperator (hK.toLp K) ((Lp.smulCompₗᵢ e₂ a₂ ha₂ he₂).symm v)),
    (e₁.quasiMeasurePreserving_of_eNorm_sq_smul_map_eq ha₁ he₁).ae
      (integralOperator_toLp_ae_eq hK ((Lp.smulCompₗᵢ e₂ a₂ ha₂ he₂).symm v)),
    integralOperator_toLp_ae_eq hK' v] with x hx₁ hx₂ hx₃
  -- The function `U₂⁻¹ v` is almost everywhere equal to `y ↦ a₂⁻¹ • v (e₂⁻¹ y)`.
  have h₁ : ∫ y, K (e₁ x, y) * ((Lp.smulCompₗᵢ e₂ a₂ ha₂ he₂).symm v) y ∂ν₂ =
      ∫ y, K (e₁ x, y) * (a₂⁻¹ • v (e₂.symm y)) ∂ν₂ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smulCompₗᵢ_symm ha₂ he₂ v] with y hy
    rw [hy]
  -- The substitution `y ↦ e₂ y`, where `ν₂ = ‖a₂‖ ^ 2 • μ₂.map e₂`.
  have h₂ : ∫ y, K (e₁ x, y) * (a₂⁻¹ • v (e₂.symm y)) ∂ν₂ =
      (‖a₂‖ ^ 2 : ℝ) • ∫ y, K (e₁ x, e₂ y) * (a₂⁻¹ • v y) ∂μ₂ := by
    conv_lhs => rw [← he₂]
    rw [integral_smul_measure, integral_map_equiv, ENNReal.toReal_pow, toReal_eNorm]
    simp only [MeasurableEquiv.symm_apply_apply]
  change (Lp.smulCompₗᵢ e₁ a₁ ha₁ he₁
    (integralOperator (hK.toLp K) ((Lp.smulCompₗᵢ e₂ a₂ ha₂ he₂).symm v))) x = _
  rw [hx₁, hx₂, hx₃, h₁, h₂, RCLike.real_smul_eq_coe_mul, smul_eq_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1 with y
  rw [RCLike.ofReal_pow, ← RCLike.mul_conj, smul_eq_mul]
  field_simp

end MeasureTheory

namespace EnhancedAreaLaws

/-! ### The affine change of variables on `L²(ℝ)` -/

section Affine

variable {β : ℝ}

/-- The affine map `x ↦ a + β * x` of `ℝ`, as a measurable equivalence, for `β > 0`. -/
noncomputable def affineMeasurableEquiv (a : ℝ) (hβ : 0 < β) : ℝ ≃ᵐ ℝ :=
  (MeasurableEquiv.smul₀ β hβ.ne').trans (MeasurableEquiv.addLeft a)

/-- The value of the affine map `x ↦ a + β * x`. -/
@[simp]
theorem affineMeasurableEquiv_apply (a : ℝ) (hβ : 0 < β) (x : ℝ) :
    affineMeasurableEquiv a hβ x = a + β * x :=
  rfl

/-- The affine map `x ↦ a + β * x` of `ℝ` scales the Lebesgue measure by the factor `β⁻¹`. -/
theorem eNorm_sqrt_sq_smul_map_affineMeasurableEquiv_volume (a : ℝ) (hβ : 0 < β) :
    ‖(√β : ℂ)‖ₑ ^ 2 • (volume : Measure ℝ).map (affineMeasurableEquiv a hβ) = volume := by
  have h := congrArg (Measure.map (a + ·)) (eNorm_sqrt_sq_smul_map_smul_volume hβ)
  rw [Measure.map_smul _ (measurable_const_add a).aemeasurable,
    Measure.map_map (measurable_const_add a) (measurable_const_smul β),
    map_add_left_eq_self] at h
  exact h

/-- The unitary operator `U` on `L²(ℝ)` which is given by `(U g) x = √β * g (a + β * x)`, for
`β > 0`. -/
noncomputable def affineUnitary (a : ℝ) (hβ : 0 < β) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.smulCompₗᵢ (affineMeasurableEquiv a hβ) (√β : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne')
    (eNorm_sqrt_sq_smul_map_affineMeasurableEquiv_volume a hβ)

/-- The function `affineUnitary a hβ g` is almost everywhere equal to
`x ↦ √β * g (a + β * x)`. -/
theorem affineUnitary_ae_eq (a : ℝ) (hβ : 0 < β) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    affineUnitary a hβ g =ᵐ[volume] fun x ↦ (√β : ℂ) * g (a + β * x) :=
  Lp.coeFn_smulCompₗᵢ _ _ g

private theorem sqrt_mul_conj_sqrt (hβ : 0 < β) : (√β : ℂ) * conj (√β : ℂ) = β := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]

/-- If `K` is square-integrable on `ℝ × ℝ`, then so is the function
`(x, y) ↦ β * K (a + β * x, a + β * y)`, for `β > 0`. -/
theorem memLp_const_mul_comp_affine (a : ℝ) (hβ : 0 < β) {K : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    MemLp (fun p : ℝ × ℝ ↦ (β : ℂ) * K (a + β * p.1, a + β * p.2)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h := hK.mul_conj_mul_comp_prodCongr
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne')
    (eNorm_sqrt_sq_smul_map_affineMeasurableEquiv_volume a hβ)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne')
    (eNorm_sqrt_sq_smul_map_affineMeasurableEquiv_volume a hβ)
  simpa only [sqrt_mul_conj_sqrt hβ, affineMeasurableEquiv_apply] using h

/-- Conjugation of an integral operator on `L²(ℝ)` with the unitary `(U g) x = √β * g (a + β * x)`:
the kernel `K` is replaced by `(x, y) ↦ β * K (a + β * x, a + β * y)`. -/
theorem affineUnitary_comp_integralOperator_toLp_comp_symm (a : ℝ) (hβ : 0 < β) {K : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hK' : MemLp (fun p : ℝ × ℝ ↦ (β : ℂ) * K (a + β * p.1, a + β * p.2)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    (affineUnitary a hβ : _ →L[ℂ] _) ∘L integralOperator (hK.toLp K) ∘L
        ((affineUnitary a hβ).symm :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      integralOperator (hK'.toLp _) := by
  have h : (fun p : ℝ × ℝ ↦ (√β : ℂ) * conj (√β : ℂ) *
      K (affineMeasurableEquiv a hβ p.1, affineMeasurableEquiv a hβ p.2)) =
      fun p : ℝ × ℝ ↦ (β : ℂ) * K (a + β * p.1, a + β * p.2) := by
    simp only [sqrt_mul_conj_sqrt hβ, affineMeasurableEquiv_apply]
  rw [affineUnitary, Lp.smulCompₗᵢ_comp_integralOperator_toLp_comp_symm _ _ _ _ hK (h ▸ hK')]
  exact integralOperator_toLp_congr _ hK' (.of_forall fun p ↦ congrFun h p)

end Affine

/-! ### The truncated sine-kernel operator on an interval -/

section SineKernel

/-- The affine change of variables `x ↦ a + (b - a) * x` maps the kernel of the truncated
sine-kernel operator on `[a, b]` with frequency `l` to the kernel of the operator
`sincOperator ((b - a) * l)`. -/
theorem const_mul_indicator_sineKernel_comp_affine {a b : ℝ} (hab : a < b) (l : ℝ)
    (p : ℝ × ℝ) :
    ((b - a : ℝ) : ℂ) * (Icc a b ×ˢ Icc a b).indicator
      (fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ))
        (a + (b - a) * p.1, a + (b - a) * p.2) = sincKernel ((b - a) * l) p := by
  have hβ : 0 < b - a := sub_pos.2 hab
  have hmem : ∀ x : ℝ, a + (b - a) * x ∈ Icc a b ↔ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    rw [mem_Icc, mem_Icc, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hβ,
      ← le_sub_iff_add_le', mul_le_iff_le_one_right hβ]
  have hmem' : (a + (b - a) * p.1, a + (b - a) * p.2) ∈ Icc a b ×ˢ Icc a b ↔
      p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [mem_prod, mem_prod, hmem, hmem]
  rw [sincKernel]
  by_cases hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  · have harg : l * (a + (b - a) * p.1 - (a + (b - a) * p.2)) = (b - a) * l * (p.1 - p.2) := by
      ring
    rw [indicator_of_mem (hmem'.2 hp), indicator_of_mem hp, ← Complex.ofReal_mul, sineKernel,
      harg]
    congr 1
    ring
  · rw [indicator_of_notMem (mt hmem'.1 hp), indicator_of_notMem hp, mul_zero]

/-- The truncated sine-kernel operator on `[a, b]` with frequency `l` is unitarily equivalent to
the operator `sincOperator ((b - a) * l)` on `[0, 1]`: conjugation with the unitary
`(U g) x = √(b - a) * g (a + (b - a) * x)` maps the former to the latter. -/
theorem affineUnitary_comp_integralOperator_indicator_sineKernel_comp_symm {a b : ℝ}
    (hab : a < b) (l : ℝ)
    (hK : MemLp ((Icc a b ×ˢ Icc a b).indicator
      fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ)) 2
        ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    (affineUnitary a (sub_pos.2 hab) : _ →L[ℂ] _) ∘L integralOperator (hK.toLp _) ∘L
        ((affineUnitary a (sub_pos.2 hab)).symm :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      sincOperator ((b - a) * l) := by
  have hK' := memLp_const_mul_comp_affine a (sub_pos.2 hab) hK
  rw [affineUnitary_comp_integralOperator_toLp_comp_symm a (sub_pos.2 hab) hK hK', sincOperator]
  exact integralOperator_toLp_congr hK' (memLp_sincKernel _)
    (.of_forall (const_mul_indicator_sineKernel_comp_affine hab l))

/-- The truncated sine-kernel operator on `[a, b]` with frequency `l` has the same eigenvalue sums
as the operator `sincOperator ((b - a) * l)` on `[0, 1]`. -/
theorem eigenvalueSum_integralOperator_indicator_sineKernel {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {a b : ℝ} (hab : a < b) (l : ℝ)
    (hK : MemLp ((Icc a b ×ˢ Icc a b).indicator
      fun p : ℝ × ℝ ↦ ((sineKernel l (p.1 - p.2) : ℝ) : ℂ)) 2
        ((volume : Measure ℝ).prod (volume : Measure ℝ))) (h : ℝ → M) :
    (integralOperator (hK.toLp _)).eigenvalueSum h =
      (sincOperator ((b - a) * l)).eigenvalueSum h := by
  rw [← affineUnitary_comp_integralOperator_indicator_sineKernel_comp_symm hab l hK]
  exact (ContinuousLinearMap.eigenvalueSum_conj
    (affineUnitary a (sub_pos.2 hab)).toContinuousLinearEquiv _ h).symm

end SineKernel

/-! ### The Widom formula with a rescaled parameter -/

section Widom

/-- The Widom formula for a polynomial `p` with real coefficients, in terms of the real eigenvalue
sum of `p` and the real part of the coefficient `I(p)`. -/
private theorem LandauWidomAsymptotics.isLittleO_eigenvalueSum_eval_aux
    (h : LandauWidomAsymptotics) {p : Polynomial ℝ} (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) :
    (fun l : ℝ ↦ (sincOperator l).eigenvalueSum (fun t ↦ p.eval t) -
      (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * Real.log l) =o[atTop]
        fun l : ℝ ↦ Real.log l := by
  have hP : ∀ t : ℝ, (p.map Complex.ofRealHom).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := fun t ↦ by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom t
  have hP₀ : (p.map Complex.ofRealHom).eval 0 = 0 := by
    have := hP 0
    rwa [hp₀, Complex.ofReal_zero] at this
  have hP₁ : (p.map Complex.ofRealHom).eval 1 = 0 := by
    have := hP 1
    rwa [hp₁, Complex.ofReal_zero, Complex.ofReal_one] at this
  have key := h _ hP₀ hP₁
  simp only [hP, ContinuousLinearMap.eigenvalueSum_ofReal] at key
  -- The real part of a function is bounded by the function.
  refine ((Complex.reCLM.isBigO_comp _ _).trans_isLittleO key).congr_left fun l ↦ ?_
  simp

/-- The Widom formula for real polynomials, with a rescaled parameter: for every `β > 0` and
every real polynomial `p` with `p 0 = p 1 = 0`,
`tr p(1_{[0,1]} K_{βl} 1_{[0,1]}) = Re I(p) log l + o(log l)` as `l → ∞`. -/
theorem LandauWidomAsymptotics.isLittleO_eigenvalueSum_eval (h : LandauWidomAsymptotics) {β : ℝ}
    (hβ : 0 < β) {p : Polynomial ℝ} (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) :
    (fun l : ℝ ↦ (sincOperator (β * l)).eigenvalueSum (fun t ↦ p.eval t) -
      (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * Real.log l) =o[atTop]
        fun l : ℝ ↦ Real.log l := by
  have hβ' : Tendsto (fun l : ℝ ↦ β * l) atTop atTop := tendsto_id.const_mul_atTop hβ
  have h₁ := (h.isLittleO_eigenvalueSum_eval_aux hp₀ hp₁).comp_tendsto hβ'
  -- Equation (4.184): `log (β l) = log β + log l`.
  have hlog : ∀ᶠ l : ℝ in atTop, Real.log (β * l) = Real.log β + Real.log l := by
    filter_upwards [eventually_gt_atTop 0] with l hl
    exact Real.log_mul hβ.ne' hl.ne'
  have h₂ : (fun l : ℝ ↦ Real.log (β * l)) =O[atTop] fun l : ℝ ↦ Real.log l :=
    (Real.isLittleO_const_log_atTop.isBigO.add (isBigO_refl _ _)).congr'
      (hlog.mono fun l hl ↦ hl.symm) .rfl
  have h₃ : (fun _ : ℝ ↦ (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re * Real.log β) =o[atTop]
      fun l : ℝ ↦ Real.log l :=
    Real.isLittleO_const_log_atTop
  refine ((h₁.trans_isBigO h₂).add h₃).congr' ?_ .rfl
  filter_upwards [hlog] with l hl
  simp only [Function.comp_apply, hl]
  ring

/-- The Widom formula implies that the eigenvalue sums of a real polynomial `p` with
`p 0 = p 1 = 0` for the operators `sincOperator (β * l)` are of order `log l` as `l → ∞`. -/
theorem LandauWidomAsymptotics.isBigO_eigenvalueSum_eval (h : LandauWidomAsymptotics) {β : ℝ}
    (hβ : 0 < β) {p : Polynomial ℝ} (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) :
    (fun l : ℝ ↦ (sincOperator (β * l)).eigenvalueSum (fun t ↦ p.eval t)) =O[atTop]
      fun l : ℝ ↦ Real.log l := by
  refine ((h.isLittleO_eigenvalueSum_eval hβ hp₀ hp₁).isBigO.add
    (isBigO_const_mul_self (asymptoticCoeff fun t ↦ ((p.eval t : ℝ) : ℂ)).re _ _)).congr_left
      fun l ↦ ?_
  ring

end Widom

end EnhancedAreaLaws
