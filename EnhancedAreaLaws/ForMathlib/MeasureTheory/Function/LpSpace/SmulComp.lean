/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLM

/-!
# Weighted composition operators and dilations on `L²`

For a measurable equivalence `e : α ≃ᵐ β` and a scalar `a ≠ 0` with `‖a‖ ^ 2 • μ.map e = ν`, the
weighted composition operator `g ↦ a • g ∘ e` is a linear isometric equivalence from `L²(ν)` onto
`L²(μ)`. The dilations `(D₁(r) g) (k) = √r * g (r * k)` on `L²(ℝ)` and `(D₂(r) F) (x) = r * F (r x)`
on `L²(ℝ²)` are special cases.

## Main definitions

* `MeasureTheory.Lp.smulCompₗᵢ e a ha he`: the weighted composition operator `g ↦ a • g ∘ e`.
* `MeasureTheory.Lp.dilation₁ hr`, `MeasureTheory.Lp.dilation₂ hr`: the dilations `D₁(r)` on
  `L²(ℝ)` and `D₂(r)` on `L²(ℝ²)`, for `r > 0`.

## Main statements

* `MeasureTheory.Lp.smulCompₗᵢ_indicatorCLM`: a weighted composition operator intertwines the
  multiplication operators by the indicator functions of `s` and of `e ⁻¹' s`.
* `MeasureTheory.Lp.dilation₁_comp_indicatorCLM_comp_symm`,
  `MeasureTheory.Lp.dilation₂_comp_indicatorCLM_comp_symm`: conjugation of indicator operators
  with the dilations.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped ENNReal InnerProductSpace InnerProduct Real

/-! ### Weighted composition operators on `L²` -/

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a a' : 𝕜}

/-- A measurable equivalence `e` with `‖a‖ ^ 2 • μ.map e = ν` for a scalar `a ≠ 0` is
quasi-measure-preserving. -/
theorem _root_.MeasurableEquiv.quasiMeasurePreserving_of_eNorm_sq_smul_map_eq (e : α ≃ᵐ β)
    (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) : QuasiMeasurePreserving e μ ν :=
  ⟨e.measurable.aemeasurable, he ▸ Measure.absolutelyContinuous_smul (by simpa using ha)⟩

/-- If `‖a‖ ^ 2 • μ.map e = ν` for a measurable equivalence `e` and a scalar `a ≠ 0`, then
`‖a⁻¹‖ ^ 2 • ν.map e.symm = μ`. -/
theorem Measure.eNorm_inv_sq_smul_map_symm (e : α ≃ᵐ β) (ha : a ≠ 0)
    (he : ‖a‖ₑ ^ 2 • μ.map e = ν) : ‖a⁻¹‖ₑ ^ 2 • ν.map e.symm = μ := by
  rw [← he, Measure.map_smul _ e.symm.measurable.aemeasurable, e.map_symm_map, smul_smul,
    eNorm_inv ha, ← mul_pow, ENNReal.inv_mul_cancel (by simpa using ha) (by simp), one_pow,
    one_smul]

/-- If `‖a‖ ^ 2 • μ.map e = ν` for a measurable equivalence `e` and a scalar `a ≠ 0`, then
`g ↦ a • g ∘ e` preserves the `L²` seminorm. -/
theorem eLpNorm_smul_comp_of_smul_map_eq (e : α ≃ᵐ β) (ha : a ≠ 0)
    (he : ‖a‖ₑ ^ 2 • μ.map e = ν) (g : β → E) :
    eLpNorm (fun x ↦ a • g (e x)) 2 μ = eLpNorm g 2 ν := by
  have h : (‖a‖ₑ ^ 2) ^ (1 / (2 : ℝ≥0∞)).toReal = ‖a‖ₑ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  rw [← he, eLpNorm_smul_measure_of_ne_zero (by simpa using ha), h,
    e.measurableEmbedding.eLpNorm_map_measure, smul_eq_mul]
  exact eLpNorm_const_smul a (g ∘ e) 2 μ

/-- If `‖a‖ ^ 2 • μ.map e = ν` for a measurable equivalence `e` and a scalar `a ≠ 0`, then
`g ↦ a • g ∘ e` maps `L²(ν)` to `L²(μ)`. -/
theorem MemLp.smul_comp_of_smul_map_eq {g : β → E} (hg : MemLp g 2 ν) (e : α ≃ᵐ β)
    (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) : MemLp (fun x ↦ a • g (e x)) 2 μ :=
  (eLpNorm_smul_comp_of_smul_map_eq e ha he g).trans_lt hg

namespace Lp

variable {e : α ≃ᵐ β} {e' : β ≃ᵐ α}

/-- For a measurable equivalence `e : α ≃ᵐ β` and a scalar `a ≠ 0` with
`‖a‖ ^ 2 • μ.map e = ν`, the weighted composition operator `g ↦ a • g ∘ e` from `L²(ν)` to
`L²(μ)`, as a linear map. It is a linear isometric equivalence, see
`MeasureTheory.Lp.smulCompₗᵢ`. -/
noncomputable def smulCompₗ (e : α ≃ᵐ β) (a : 𝕜) (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) :
    Lp E 2 ν →ₗ[𝕜] Lp E 2 μ where
  toFun g := ((Lp.memLp g).smul_comp_of_smul_map_eq e ha he).toLp _
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(e.quasiMeasurePreserving_of_eNorm_sq_smul_map_eq ha he).ae_eq_comp
      (Lp.coeFn_add g₁ g₂)] with x hx
    simp only [Function.comp_apply, Pi.add_apply] at hx ⊢
    rw [hx, smul_add]
  map_smul' b g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(e.quasiMeasurePreserving_of_eNorm_sq_smul_map_eq ha he).ae_eq_comp
      (Lp.coeFn_smul b g)] with x hx
    simp only [Function.comp_apply, Pi.smul_apply] at hx ⊢
    rw [hx, smul_comm]

theorem coeFn_smulCompₗ (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) (g : Lp E 2 ν) :
    smulCompₗ e a ha he g =ᵐ[μ] fun x ↦ a • g (e x) :=
  ((Lp.memLp g).smul_comp_of_smul_map_eq e ha he).coeFn_toLp

theorem norm_smulCompₗ (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) (g : Lp E 2 ν) :
    ‖smulCompₗ e a ha he g‖ = ‖g‖ := by
  simp only [smulCompₗ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_smul_comp_of_smul_map_eq e ha he]

/-- The composition of two weighted composition operators which are given by inverse maps and
inverse scalars is the identity. -/
theorem smulCompₗ_smulCompₗ (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) (ha' : a' ≠ 0)
    (he' : ‖a'‖ₑ ^ 2 • ν.map e' = μ) (h : ∀ x, e (e' x) = x) (h' : a' * a = 1)
    (g : Lp E 2 ν) : smulCompₗ e' a' ha' he' (smulCompₗ e a ha he g) = g := by
  ext1
  refine (coeFn_smulCompₗ ha' he' _).trans ?_
  filter_upwards [(e'.quasiMeasurePreserving_of_eNorm_sq_smul_map_eq ha' he').ae_eq_comp
    (coeFn_smulCompₗ ha he g)] with x hx
  simp only [Function.comp_apply] at hx
  rw [hx, h, smul_smul, h', one_smul]

/-- For a measurable equivalence `e : α ≃ᵐ β` and a scalar `a ≠ 0` with
`‖a‖ ^ 2 • μ.map e = ν`, the weighted composition operator `g ↦ a • g ∘ e` is a linear isometric
equivalence from `L²(ν)` onto `L²(μ)`. Its inverse is `g ↦ a⁻¹ • g ∘ e.symm`. -/
noncomputable def smulCompₗᵢ (e : α ≃ᵐ β) (a : 𝕜) (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) :
    Lp E 2 ν ≃ₗᵢ[𝕜] Lp E 2 μ where
  toLinearMap := smulCompₗ e a ha he
  invFun := smulCompₗ e.symm a⁻¹ (inv_ne_zero ha) (Measure.eNorm_inv_sq_smul_map_symm e ha he)
  left_inv := smulCompₗ_smulCompₗ ha he _ _ e.apply_symm_apply (inv_mul_cancel₀ ha)
  right_inv := smulCompₗ_smulCompₗ _ _ ha he e.symm_apply_apply (mul_inv_cancel₀ ha)
  norm_map' := norm_smulCompₗ ha he

/-- The function `smulCompₗᵢ e a ha he g` is almost everywhere equal to `a • g ∘ e`. -/
theorem coeFn_smulCompₗᵢ (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) (g : Lp E 2 ν) :
    smulCompₗᵢ e a ha he g =ᵐ[μ] fun x ↦ a • g (e x) :=
  coeFn_smulCompₗ ha he g

/-- The inverse of the weighted composition operator `g ↦ a • g ∘ e` is the weighted composition
operator `g ↦ a⁻¹ • g ∘ e.symm`. -/
theorem coeFn_smulCompₗᵢ_symm (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) (g : Lp E 2 μ) :
    (smulCompₗᵢ e a ha he).symm g =ᵐ[ν] fun x ↦ a⁻¹ • g (e.symm x) :=
  coeFn_smulCompₗ (inv_ne_zero ha) (Measure.eNorm_inv_sq_smul_map_symm e ha he) g

/-- A weighted composition operator `g ↦ a • g ∘ e` intertwines the multiplication operator by
the indicator function of a set `s` with the multiplication operator by the indicator function
of `e ⁻¹' s`. -/
theorem smulCompₗᵢ_indicatorCLM (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) {s : Set β}
    (hs : MeasurableSet s) (g : Lp E 2 ν) :
    smulCompₗᵢ e a ha he (indicatorCLM 𝕜 2 ν hs g) =
      indicatorCLM 𝕜 2 μ (e.measurable hs) (smulCompₗᵢ e a ha he g) := by
  ext1
  calc ⇑(smulCompₗᵢ e a ha he (indicatorCLM 𝕜 2 ν hs g))
    _ =ᵐ[μ] fun x ↦ a • indicatorCLM 𝕜 2 ν hs g (e x) := coeFn_smulCompₗᵢ ha he _
    _ =ᵐ[μ] fun x ↦ a • s.indicator g (e x) := by
      filter_upwards [(e.quasiMeasurePreserving_of_eNorm_sq_smul_map_eq ha he).ae_eq_comp
        (coeFn_indicatorCLM 𝕜 hs g)] with x hx
      simp only [Function.comp_apply] at hx
      rw [hx]
    _ = (e ⁻¹' s).indicator fun x ↦ a • g (e x) := by
      ext x
      by_cases hx : e x ∈ s <;> simp [hx]
    _ =ᵐ[μ] (e ⁻¹' s).indicator (smulCompₗᵢ e a ha he g) :=
      (coeFn_smulCompₗᵢ ha he g).symm.indicator
    _ =ᵐ[μ] ⇑(indicatorCLM 𝕜 2 μ (e.measurable hs) (smulCompₗᵢ e a ha he g)) :=
      (coeFn_indicatorCLM 𝕜 _ _).symm

theorem smulCompₗᵢ_symm_indicatorCLM (ha : a ≠ 0) (he : ‖a‖ₑ ^ 2 • μ.map e = ν) {s : Set β}
    (hs : MeasurableSet s) (g : Lp E 2 μ) :
    (smulCompₗᵢ e a ha he).symm (indicatorCLM 𝕜 2 μ (e.measurable hs) g) =
      indicatorCLM 𝕜 2 ν hs ((smulCompₗᵢ e a ha he).symm g) := by
  rw [LinearIsometryEquiv.symm_apply_eq, smulCompₗᵢ_indicatorCLM,
    LinearIsometryEquiv.apply_symm_apply]

end Lp

end MeasureTheory

namespace MeasureTheory

variable {r : ℝ}

/-! ### The dilations -/

/-- The dilation `k ↦ r * k` of `ℝ` scales the Lebesgue measure by the factor `r⁻¹`. -/
theorem eNorm_sqrt_sq_smul_map_smul_volume (hr : 0 < r) :
    ‖(√r : ℂ)‖ₑ ^ 2 • (volume : Measure ℝ).map (r • ·) = volume := by
  rw [Measure.map_addHaar_smul volume hr.ne', finrank_self, pow_one, abs_of_pos (inv_pos.2 hr),
    smul_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr.le, ← ENNReal.ofReal_mul hr.le,
    mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_smul]

/-- The dilation `x ↦ r • x` of `ℝ²` scales the Lebesgue measure by the factor `r⁻¹ ^ 2`. -/
theorem eNorm_sq_smul_map_smul_volume_prod (hr : 0 < r) :
    ‖(r : ℂ)‖ₑ ^ 2 • (volume : Measure (ℝ × ℝ)).map (r • ·) = volume := by
  have h2 : (0 : ℝ) < r ^ 2 := by positivity
  rw [Measure.map_addHaar_smul volume hr.ne', finrank_prod, finrank_self,
    abs_of_pos (inv_pos.2 h2), smul_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul h2.le,
    mul_inv_cancel₀ h2.ne', ENNReal.ofReal_one, one_smul]

namespace Lp

/-- The unitary dilation `D₁(r)` on `L²(ℝ)`, given by `(D₁(r) g) (k) = √r * g (r * k)`, for
`r > 0`. -/
noncomputable def dilation₁ (hr : 0 < r) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.smulCompₗᵢ (MeasurableEquiv.smul₀ r hr.ne') (√r : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne') (eNorm_sqrt_sq_smul_map_smul_volume hr)

/-- The unitary dilation `D₂(r)` on `L²(ℝ²)`, given by `(D₂(r) F) (x) = r * F (r • x)`, for
`r > 0`. -/
noncomputable def dilation₂ (hr : 0 < r) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.smulCompₗᵢ (MeasurableEquiv.smul₀ r hr.ne') (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')
    (eNorm_sq_smul_map_smul_volume_prod hr)

/-- The function `D₁(r) g` is almost everywhere equal to `k ↦ √r * g (r * k)`. -/
theorem dilation₁_ae_eq (hr : 0 < r) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    dilation₁ hr g =ᵐ[volume] fun k ↦ (√r : ℂ) * g (r * k) :=
  Lp.coeFn_smulCompₗᵢ _ _ g

/-- The function `D₂(r) F` is almost everywhere equal to `x ↦ r * F (r * x.1, r * x.2)`. -/
theorem dilation₂_ae_eq (hr : 0 < r) (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    dilation₂ hr F =ᵐ[volume] fun x ↦ (r : ℂ) * F (r * x.1, r * x.2) :=
  Lp.coeFn_smulCompₗᵢ _ _ F

/-- The inverse of the dilation `D₁(r)` is the dilation `D₁(r⁻¹)`. -/
theorem dilation₁_symm (hr : 0 < r) : (dilation₁ hr).symm = dilation₁ (inv_pos.2 hr) := by
  ext1 g
  ext1
  refine (Lp.coeFn_smulCompₗᵢ_symm _ _ g).trans (.trans ?_ (dilation₁_ae_eq _ g).symm)
  refine .of_forall fun k ↦ ?_
  change (√r : ℂ)⁻¹ * g (r⁻¹ * k) = ((√r⁻¹ : ℝ) : ℂ) * g (r⁻¹ * k)
  rw [Real.sqrt_inv, Complex.ofReal_inv]

/-- The inverse of the dilation `D₂(r)` is the dilation `D₂(r⁻¹)`. -/
theorem dilation₂_symm (hr : 0 < r) : (dilation₂ hr).symm = dilation₂ (inv_pos.2 hr) := by
  ext1 F
  ext1
  refine (Lp.coeFn_smulCompₗᵢ_symm _ _ F).trans (.trans ?_ (dilation₂_ae_eq _ F).symm)
  refine .of_forall fun x ↦ ?_
  change (r : ℂ)⁻¹ * F (r⁻¹ * x.1, r⁻¹ * x.2) = ((r⁻¹ : ℝ) : ℂ) * F (r⁻¹ * x.1, r⁻¹ * x.2)
  rw [Complex.ofReal_inv]

/-! ### Conjugation of indicator operators with the dilations -/

/-- The dilation `D₁(r)` intertwines the multiplication operators by the indicator functions of
`s` and of `{k | r * k ∈ s}`. -/
theorem dilation₁_indicatorCLM (hr : 0 < r) {s : Set ℝ} (hs : MeasurableSet s)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    dilation₁ hr (Lp.indicatorCLM ℂ 2 volume hs g) =
      Lp.indicatorCLM ℂ 2 volume (hs.preimage (measurable_const_mul r)) (dilation₁ hr g) :=
  Lp.smulCompₗᵢ_indicatorCLM _ _ hs g

theorem dilation₁_symm_indicatorCLM (hr : 0 < r) {s : Set ℝ} (hs : MeasurableSet s)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (dilation₁ hr).symm (Lp.indicatorCLM ℂ 2 volume (hs.preimage (measurable_const_mul r)) g) =
      Lp.indicatorCLM ℂ 2 volume hs ((dilation₁ hr).symm g) :=
  Lp.smulCompₗᵢ_symm_indicatorCLM _ _ hs g

/-- Conjugation with the dilation `D₁(r)` maps the multiplication operator by the indicator
function of `s` to the multiplication operator by the indicator function of `{k | r * k ∈ s}`. -/
theorem dilation₁_comp_indicatorCLM_comp_symm (hr : 0 < r) {s : Set ℝ} (hs : MeasurableSet s) :
    (dilation₁ hr : _ →L[ℂ] _) ∘L Lp.indicatorCLM ℂ 2 volume hs ∘L
        ((dilation₁ hr).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.indicatorCLM ℂ 2 volume (hs.preimage (measurable_const_mul r)) := by
  ext1 g
  simp [dilation₁_indicatorCLM]

/-- The dilation `D₂(r)` intertwines the multiplication operators by the indicator functions of
`s` and of `{x | r • x ∈ s}`. -/
theorem dilation₂_indicatorCLM (hr : 0 < r) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    dilation₂ hr (Lp.indicatorCLM ℂ 2 volume hs F) =
      Lp.indicatorCLM ℂ 2 volume (measurable_const_smul r hs) (dilation₂ hr F) :=
  Lp.smulCompₗᵢ_indicatorCLM _ _ hs F

theorem dilation₂_symm_indicatorCLM (hr : 0 < r) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (dilation₂ hr).symm (Lp.indicatorCLM ℂ 2 volume (measurable_const_smul r hs) F) =
      Lp.indicatorCLM ℂ 2 volume hs ((dilation₂ hr).symm F) :=
  Lp.smulCompₗᵢ_symm_indicatorCLM _ _ hs F

/-- Conjugation with the dilation `D₂(r)` maps the multiplication operator by the indicator
function of `s` to the multiplication operator by the indicator function of `{x | r • x ∈ s}`. -/
theorem dilation₂_comp_indicatorCLM_comp_symm (hr : 0 < r) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) :
    (dilation₂ hr : _ →L[ℂ] _) ∘L Lp.indicatorCLM ℂ 2 volume hs ∘L
        ((dilation₂ hr).symm :
          Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
      Lp.indicatorCLM ℂ 2 volume (measurable_const_smul r hs) := by
  ext1 F
  simp [dilation₂_indicatorCLM]

end Lp

end MeasureTheory
