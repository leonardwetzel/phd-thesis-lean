/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Multiplication by an indicator function as a continuous linear map on `Lp`

For a measurable set `s`, the map `f ↦ s.indicator f` is a contraction on `Lp E p μ`. We define it
as a continuous linear map, `MeasureTheory.Lp.indicatorCLM`, and prove its basic properties. On
`L²`, it is an orthogonal projection.

The map `MeasureTheory.LpToLpRestrictCLM` is closely related: it sends `f : Lp E p μ` to the same
function, considered as an element of `Lp E p (μ.restrict s)`.

## Main definitions

* `MeasureTheory.Lp.indicatorCLM 𝕜 p μ hs`: multiplication by the indicator function of the
  measurable set `s`, as a continuous `𝕜`-linear map on `Lp E p μ`.

## Main statements

* `MeasureTheory.Lp.coeFn_indicatorCLM`: `indicatorCLM 𝕜 p μ hs f` is almost everywhere equal to
  `s.indicator f`.
* `MeasureTheory.Lp.norm_indicatorCLM_le`: the operator norm of `indicatorCLM 𝕜 p μ hs` is at
  most `1`.
* `MeasureTheory.Lp.indicatorCLM_comp_indicatorCLM`: the composition of the operators associated
  with `s` and `t` is the operator associated with `s ∩ t`.
* `MeasureTheory.Lp.indicatorCLM_apply_eq_self_iff`,
  `MeasureTheory.Lp.indicatorCLM_apply_eq_zero_iff`: the operator `indicatorCLM 𝕜 p μ hs` fixes
  exactly the functions vanishing almost everywhere outside `s`, and it annihilates exactly the
  functions vanishing almost everywhere on `s`.
* `MeasureTheory.Lp.isStarProjection_indicatorCLM`: on `L²`, the operator `indicatorCLM 𝕜 2 μ hs`
  is a star projection.
* `MeasureTheory.Lp.inner_indicatorCLM_right`: on `L²`, the inner product of `f` and
  `indicatorCLM 𝕜 2 μ hs g` is `∫ x in s, ⟪f x, g x⟫ ∂μ`.

## Implementation notes

The scalar ring `𝕜` is an explicit argument of all lemmas about `MeasureTheory.Lp.indicatorCLM`,
since it cannot be inferred from their other arguments.
-/

@[expose] public section

open Set Filter
open scoped ENNReal InnerProductSpace InnerProduct

namespace MeasureTheory.Lp

variable {α : Type*} {m : MeasurableSpace α} {E : Type*} [NormedAddCommGroup E] {s t : Set α}

section NormedRing

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure α}

variable (p μ) in
/-- Multiplication by the indicator function of a measurable set `s`, as a continuous linear map
on `Lp E p μ`. -/
noncomputable def indicatorCLM (hs : MeasurableSet s) : Lp E p μ →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun f := ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
      map_add' f g := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, ← indicator_add']
        exact (coeFn_add f g).indicator
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact (coeFn_smul c f).indicator.trans (.of_eq (indicator_const_smul s c f)) }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_toLp, norm_def]
      exact ENNReal.toReal_mono (eLpNorm_ne_top f) (eLpNorm_indicator_le f hs.nullMeasurableSet)

theorem indicatorCLM_apply (hs : MeasurableSet s) (f : Lp E p μ) :
    indicatorCLM 𝕜 p μ hs f =
      ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f) :=
  rfl

/-- The function `indicatorCLM 𝕜 p μ hs f` is almost everywhere equal to `s.indicator f`. -/
theorem coeFn_indicatorCLM (hs : MeasurableSet s) (f : Lp E p μ) :
    ⇑(indicatorCLM 𝕜 p μ hs f) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet)

theorem indicatorCLM_toLp (hs : MeasurableSet s) {f : α → E} (hf : MemLp f p μ) :
    indicatorCLM 𝕜 p μ hs (hf.toLp f) =
      (hf.indicator hs.nullMeasurableSet).toLp (s.indicator f) := by
  rw [indicatorCLM_apply, MemLp.toLp_eq_toLp_iff]
  exact hf.coeFn_toLp.indicator

theorem norm_indicatorCLM_apply_le (hs : MeasurableSet s) (f : Lp E p μ) :
    ‖indicatorCLM 𝕜 p μ hs f‖ ≤ ‖f‖ :=
  norm_le_norm_of_ae_le <| (coeFn_indicatorCLM 𝕜 hs f).mono fun x hx ↦
    hx ▸ norm_indicator_le_norm_self _ x

/-- For `p = 2`, the squared norm of `indicatorCLM 𝕜 2 μ hs f` is the integral of `‖f x‖ ^ 2`
over `s`. -/
theorem norm_sq_indicatorCLM_apply (hs : MeasurableSet s) (f : Lp E 2 μ) :
    ‖indicatorCLM 𝕜 2 μ hs f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [indicatorCLM_apply, norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f).restrict]
  have h : 0 ≤ ∫ x in s, ‖f x‖ ^ 2 ∂μ := by positivity
  simpa using Real.rpow_inv_natCast_pow h two_ne_zero

/-! ### Algebraic properties -/

/-- The operator `indicatorCLM 𝕜 p μ hs` only depends on the set `s` up to a null set. -/
theorem indicatorCLM_congr_set (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s =ᵐ[μ] t) :
    (indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ) = indicatorCLM 𝕜 p μ ht := by
  ext f
  exact (coeFn_indicatorCLM 𝕜 hs f).trans <|
    (indicator_ae_eq_of_ae_eq_set hst).trans (coeFn_indicatorCLM 𝕜 ht f).symm

@[simp]
theorem indicatorCLM_indicatorCLM (hs : MeasurableSet s) (ht : MeasurableSet t) (f : Lp E p μ) :
    indicatorCLM 𝕜 p μ hs (indicatorCLM 𝕜 p μ ht f) = indicatorCLM 𝕜 p μ (hs.inter ht) f := by
  ext1
  calc ⇑(indicatorCLM 𝕜 p μ hs (indicatorCLM 𝕜 p μ ht f))
    _ =ᵐ[μ] s.indicator (indicatorCLM 𝕜 p μ ht f) := coeFn_indicatorCLM 𝕜 hs _
    _ =ᵐ[μ] s.indicator (t.indicator f) := (coeFn_indicatorCLM 𝕜 ht f).indicator
    _ = (s ∩ t).indicator f := indicator_indicator s t f
    _ =ᵐ[μ] ⇑(indicatorCLM 𝕜 p μ (hs.inter ht) f) := (coeFn_indicatorCLM 𝕜 _ f).symm

/-- The composition of the multiplication operators by the indicator functions of `s` and `t` is
the multiplication operator by the indicator function of `s ∩ t`. -/
@[simp]
theorem indicatorCLM_comp_indicatorCLM (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ) ∘L indicatorCLM 𝕜 p μ ht =
      indicatorCLM 𝕜 p μ (hs.inter ht) :=
  ContinuousLinearMap.ext (indicatorCLM_indicatorCLM 𝕜 hs ht)

theorem isIdempotentElem_indicatorCLM (hs : MeasurableSet s) :
    IsIdempotentElem (indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ) :=
  (indicatorCLM_comp_indicatorCLM 𝕜 hs hs).trans <|
    indicatorCLM_congr_set 𝕜 _ _ (.of_eq (inter_self s))

theorem commute_indicatorCLM (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ) (indicatorCLM 𝕜 p μ ht) :=
  (indicatorCLM_comp_indicatorCLM 𝕜 hs ht).trans <|
    (indicatorCLM_congr_set 𝕜 _ _ (.of_eq (inter_comm s t))).trans
      (indicatorCLM_comp_indicatorCLM 𝕜 ht hs).symm

@[simp]
theorem indicatorCLM_univ :
    indicatorCLM 𝕜 p μ MeasurableSet.univ = ContinuousLinearMap.id 𝕜 (Lp E p μ) := by
  ext f
  exact (coeFn_indicatorCLM 𝕜 .univ f).trans (.of_eq (indicator_univ f))

@[simp]
theorem indicatorCLM_empty :
    (indicatorCLM 𝕜 p μ MeasurableSet.empty : Lp E p μ →L[𝕜] Lp E p μ) = 0 := by
  ext f
  exact (coeFn_indicatorCLM 𝕜 .empty f).trans <|
    (EventuallyEq.of_eq (indicator_empty' f)).trans (coeFn_zero E p μ).symm

theorem indicatorCLM_compl (hs : MeasurableSet s) :
    indicatorCLM 𝕜 p μ hs.compl = ContinuousLinearMap.id 𝕜 (Lp E p μ) - indicatorCLM 𝕜 p μ hs := by
  ext f
  calc ⇑(indicatorCLM 𝕜 p μ hs.compl f)
    _ =ᵐ[μ] sᶜ.indicator f := coeFn_indicatorCLM 𝕜 hs.compl f
    _ = ⇑f - s.indicator f := indicator_compl s f
    _ =ᵐ[μ] ⇑f - ⇑(indicatorCLM 𝕜 p μ hs f) := .sub .rfl (coeFn_indicatorCLM 𝕜 hs f).symm
    _ =ᵐ[μ] ⇑(f - indicatorCLM 𝕜 p μ hs f) := (coeFn_sub _ _).symm

theorem indicatorCLM_union (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    (indicatorCLM 𝕜 p μ (hs.union ht) : Lp E p μ →L[𝕜] Lp E p μ) =
      indicatorCLM 𝕜 p μ hs + indicatorCLM 𝕜 p μ ht := by
  ext f
  calc ⇑(indicatorCLM 𝕜 p μ (hs.union ht) f)
    _ =ᵐ[μ] (s ∪ t).indicator f := coeFn_indicatorCLM 𝕜 _ f
    _ = s.indicator f + t.indicator f := indicator_union_of_disjoint hst f
    _ =ᵐ[μ] ⇑(indicatorCLM 𝕜 p μ hs f) + ⇑(indicatorCLM 𝕜 p μ ht f) :=
      .add (coeFn_indicatorCLM 𝕜 hs f).symm (coeFn_indicatorCLM 𝕜 ht f).symm
    _ =ᵐ[μ] ⇑(indicatorCLM 𝕜 p μ hs f + indicatorCLM 𝕜 p μ ht f) := (coeFn_add _ _).symm

theorem indicatorCLM_comp_indicatorCLM_of_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    (indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ) ∘L indicatorCLM 𝕜 p μ ht = 0 :=
  (indicatorCLM_comp_indicatorCLM 𝕜 hs ht).trans <|
    (indicatorCLM_congr_set 𝕜 _ _ (.of_eq hst.inter_eq)).trans (indicatorCLM_empty 𝕜)

/-! ### Fixed points and kernel -/

/-- A function `f` is fixed by `indicatorCLM 𝕜 p μ hs` if and only if it is almost everywhere
equal to `s.indicator f`, i.e. if and only if it vanishes almost everywhere outside `s`. -/
theorem indicatorCLM_apply_eq_self_iff (hs : MeasurableSet s) {f : Lp E p μ} :
    indicatorCLM 𝕜 p μ hs f = f ↔ ⇑f =ᵐ[μ] s.indicator f := by
  rw [eq_comm, Lp.ext_iff]
  exact (coeFn_indicatorCLM 𝕜 hs f).congr_right

/-- A function is annihilated by `indicatorCLM 𝕜 p μ hs` if and only if it vanishes almost
everywhere on `s`. -/
theorem indicatorCLM_apply_eq_zero_iff (hs : MeasurableSet s) {f : Lp E p μ} :
    indicatorCLM 𝕜 p μ hs f = 0 ↔ ⇑f =ᵐ[μ.restrict s] 0 := by
  rw [eq_zero_iff_ae_eq_zero, ae_eq_restrict_iff_indicator_ae_eq hs, indicator_zero']
  exact (coeFn_indicatorCLM 𝕜 hs f).congr_left

end NormedRing

section NormedField

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure α}

/-- The operator norm of `indicatorCLM 𝕜 p μ hs` is at most `1`. -/
theorem norm_indicatorCLM_le (hs : MeasurableSet s) :
    ‖(indicatorCLM 𝕜 p μ hs : Lp E p μ →L[𝕜] Lp E p μ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_indicatorCLM_apply_le 𝕜 hs f).trans_eq (one_mul _).symm

end NormedField

/-! ### The inner product space `L²` -/

section InnerProductSpace

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] {μ : Measure α}

/-- The inner product in `L²` of `indicatorCLM 𝕜 2 μ hs f` and `g` is the integral over `s` of the
pointwise inner product of `f` and `g`. -/
theorem inner_indicatorCLM_left (hs : MeasurableSet s) (f g : Lp E 2 μ) :
    ⟪indicatorCLM 𝕜 2 μ hs f, g⟫_𝕜 = ∫ x in s, ⟪f x, g x⟫_𝕜 ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  refine integral_congr_ae ((coeFn_indicatorCLM 𝕜 hs f).mono fun x hx ↦ ?_)
  by_cases hxs : x ∈ s <;> simp [hx, hxs]

/-- The inner product in `L²` of `f` and `indicatorCLM 𝕜 2 μ hs g` is the integral over `s` of the
pointwise inner product of `f` and `g`. -/
theorem inner_indicatorCLM_right (hs : MeasurableSet s) (f g : Lp E 2 μ) :
    ⟪f, indicatorCLM 𝕜 2 μ hs g⟫_𝕜 = ∫ x in s, ⟪f x, g x⟫_𝕜 ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  refine integral_congr_ae ((coeFn_indicatorCLM 𝕜 hs g).mono fun x hx ↦ ?_)
  by_cases hxs : x ∈ s <;> simp [hx, hxs]

theorem inner_indicatorCLM_left_eq_right (hs : MeasurableSet s) (f g : Lp E 2 μ) :
    ⟪indicatorCLM 𝕜 2 μ hs f, g⟫_𝕜 = ⟪f, indicatorCLM 𝕜 2 μ hs g⟫_𝕜 :=
  (inner_indicatorCLM_left 𝕜 hs f g).trans (inner_indicatorCLM_right 𝕜 hs f g).symm

theorem isSymmetric_indicatorCLM (hs : MeasurableSet s) :
    (indicatorCLM 𝕜 2 μ hs : Lp E 2 μ →L[𝕜] Lp E 2 μ).IsSymmetric :=
  inner_indicatorCLM_left_eq_right 𝕜 hs

theorem isPositive_indicatorCLM (hs : MeasurableSet s) :
    (indicatorCLM 𝕜 2 μ hs : Lp E 2 μ →L[𝕜] Lp E 2 μ).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).1 <|
    LinearMap.IsSymmetricProjection.isPositive
      ⟨ContinuousLinearMap.IsIdempotentElem.toLinearMap (isIdempotentElem_indicatorCLM 𝕜 hs),
        isSymmetric_indicatorCLM 𝕜 hs⟩

variable [CompleteSpace E]

theorem isSelfAdjoint_indicatorCLM (hs : MeasurableSet s) :
    IsSelfAdjoint (indicatorCLM 𝕜 2 μ hs : Lp E 2 μ →L[𝕜] Lp E 2 μ) :=
  (isSymmetric_indicatorCLM 𝕜 hs).isSelfAdjoint

@[simp]
theorem adjoint_indicatorCLM (hs : MeasurableSet s) :
    (indicatorCLM 𝕜 2 μ hs : Lp E 2 μ →L[𝕜] Lp E 2 μ)† = indicatorCLM 𝕜 2 μ hs :=
  (isSelfAdjoint_indicatorCLM 𝕜 hs).adjoint_eq

/-- On `L²`, multiplication by the indicator function of a measurable set is a star projection,
i.e. an orthogonal projection. -/
theorem isStarProjection_indicatorCLM (hs : MeasurableSet s) :
    IsStarProjection (indicatorCLM 𝕜 2 μ hs : Lp E 2 μ →L[𝕜] Lp E 2 μ) :=
  ⟨isIdempotentElem_indicatorCLM 𝕜 hs, isSelfAdjoint_indicatorCLM 𝕜 hs⟩

end InnerProductSpace

end MeasureTheory.Lp
