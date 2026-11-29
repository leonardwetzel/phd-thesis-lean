/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLM
public import EnhancedAreaLaws.Preliminaries.EntanglementEntropy
public import EnhancedAreaLaws.Preliminaries.LandauLevel

/-!
# Projections onto subspaces of the lowest Landau level (thesis, Sections 2.1.4 and 2.3.1)

For a measurable set `Γ ⊆ ℝ` of momenta, Proposition 2.1.2 of the thesis considers the subspace
`V_Γ = {∫_Γ ψ_k g(k) dk | g ∈ L²(ℝ)}` of the lowest Landau level and the orthogonal projection
`P_Γ` onto it. With the isometry `V = EnhancedAreaLaws.lllIsometry` (the adjoint of the operator `U`
of Lemma 2.1.3), `P_Γ = V 1_Γ V†`.

## Main definitions

* `EnhancedAreaLaws.lllProjection hB hΓ`: the projection `P_{B,Γ} = V 1_Γ V†` on `L²(ℝ²)`.
* `EnhancedAreaLaws.lllKernel B Γ`: the integral kernel
  `p_Γ (x, y) = ∫_Γ ψ_k (x) conj (ψ_k (y)) dk` of `P_{B,Γ}`, equation (2.26).
* `EnhancedAreaLaws.entanglementEntropy γ P hΛ`: the entanglement entropy
  `S_γ(P, Λ) = tr h_γ(1_Λ P 1_Λ)` of Definition 2.3.1, equation (2.67).

## Main statements

* `EnhancedAreaLaws.isStarProjection_lllProjection`: `P_Γ` is an orthogonal projection.
* `EnhancedAreaLaws.lllProjection_ae_eq`: `P_Γ` is the integral operator with kernel `p_Γ`.
* `EnhancedAreaLaws.lllKernel_univ`: equation (2.24), the explicit kernel of the projection onto
  the lowest Landau level.
* `EnhancedAreaLaws.lllProjection_comp_lllProjection_of_disjoint` and
  `EnhancedAreaLaws.lllProjection_union`: equation (2.27), `P_{Γ₁} P_{Γ₂} = 0` and
  `P_{Γ₁} + P_{Γ₂} = P_{Γ₁ ∪ Γ₂}` for disjoint `Γ₁`, `Γ₂`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace InnerProduct Real

namespace EnhancedAreaLaws

variable {B : ℝ} {Γ Γ₁ Γ₂ : Set ℝ}

/-- The orthogonal projection `P_{B,Γ} = V 1_Γ V†` of `L²(ℝ²)` onto the subspace
`V_Γ = {∫_Γ ψ_k g(k) dk | g ∈ L²(ℝ)}` of the lowest Landau level, see Proposition 2.1.2 and
Lemma 2.1.3 of the thesis. -/
noncomputable def lllProjection (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (lllIsometry hB).toContinuousLinearMap ∘L Lp.indicatorCLM ℂ 2 volume hΓ ∘L
    ((lllIsometry hB).toContinuousLinearMap)†

theorem lllProjection_comp_lllProjection (hB : 0 < B) (hΓ₁ : MeasurableSet Γ₁)
    (hΓ₂ : MeasurableSet Γ₂) :
    lllProjection hB hΓ₁ ∘L lllProjection hB hΓ₂ = lllProjection hB (hΓ₁.inter hΓ₂) := by
  simp only [lllProjection, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (((lllIsometry hB).toContinuousLinearMap)†),
    adjoint_lllIsometry_comp_self hB, ContinuousLinearMap.id_comp,
    ← ContinuousLinearMap.comp_assoc (Lp.indicatorCLM ℂ 2 volume hΓ₁),
    Lp.indicatorCLM_comp_indicatorCLM]

/-- Equation (2.27): `P_{Γ₁} P_{Γ₂} = 0` for disjoint `Γ₁` and `Γ₂`. -/
theorem lllProjection_comp_lllProjection_of_disjoint (hB : 0 < B) (hΓ₁ : MeasurableSet Γ₁)
    (hΓ₂ : MeasurableSet Γ₂) (h : Disjoint Γ₁ Γ₂) :
    lllProjection hB hΓ₁ ∘L lllProjection hB hΓ₂ = 0 := by
  simp only [lllProjection, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (((lllIsometry hB).toContinuousLinearMap)†),
    adjoint_lllIsometry_comp_self hB, ContinuousLinearMap.id_comp,
    ← ContinuousLinearMap.comp_assoc (Lp.indicatorCLM ℂ 2 volume hΓ₁),
    Lp.indicatorCLM_comp_indicatorCLM_of_disjoint ℂ hΓ₁ hΓ₂ h]
  simp

/-- Equation (2.27): `P_{Γ₁} + P_{Γ₂} = P_{Γ₁ ∪ Γ₂}` for disjoint `Γ₁` and `Γ₂`. -/
theorem lllProjection_union (hB : 0 < B) (hΓ₁ : MeasurableSet Γ₁) (hΓ₂ : MeasurableSet Γ₂)
    (h : Disjoint Γ₁ Γ₂) :
    lllProjection hB (hΓ₁.union hΓ₂) = lllProjection hB hΓ₁ + lllProjection hB hΓ₂ := by
  simp only [lllProjection, Lp.indicatorCLM_union ℂ hΓ₁ hΓ₂ h, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

theorem isIdempotentElem_lllProjection (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    IsIdempotentElem (lllProjection hB hΓ) := by
  rw [IsIdempotentElem, ContinuousLinearMap.mul_def, lllProjection_comp_lllProjection]
  simp only [lllProjection, Set.inter_self]

theorem isSelfAdjoint_lllProjection (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    IsSelfAdjoint (lllProjection hB hΓ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', lllProjection, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    Lp.adjoint_indicatorCLM, ContinuousLinearMap.comp_assoc]

/-- Proposition 2.1.2: `P_Γ` is an orthogonal projection. -/
theorem isStarProjection_lllProjection (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    IsStarProjection (lllProjection hB hΓ) :=
  ⟨isIdempotentElem_lllProjection hB hΓ, isSelfAdjoint_lllProjection hB hΓ⟩

/-- The integral kernel `p_Γ (x, y) = ∫_Γ ψ_k (x) conj (ψ_k (y)) dk` of the projection `P_Γ`, see
equation (2.26) of the thesis (where the complex conjugation is placed on the other factor). -/
noncomputable def lllKernel (B : ℝ) (Γ : Set ℝ) (x y : ℝ × ℝ) : ℂ :=
  ∫ k in Γ, landauWave B k x * starRingEnd ℂ (landauWave B k y)

/-- Equation (2.24): the integral kernel of the projection onto the lowest Landau level. -/
theorem lllKernel_univ (hB : 0 < B) (x y : ℝ × ℝ) :
    lllKernel B Set.univ x y =
      B / (2 * π) * Real.exp (-(B / 4) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) *
        Complex.exp (-Complex.I * (B / 2) * (y.2 - x.2) * (x.1 + y.1)) := by
  rw [lllKernel, Measure.restrict_univ]
  exact integral_landauWave_mul_conj hB x y

theorem integrable_norm_landauWave (hB : 0 < B) (x : ℝ × ℝ) :
    Integrable fun k ↦ ‖landauWave B k x‖ := by
  have h : Integrable fun k : ℝ ↦ Real.exp (-(B / 2) * (x.1 - k / B) ^ 2) :=
    ((integrable_exp_neg_mul_sq (b := B / 2) (by positivity)).comp_sub_left x.1).comp_div hB.ne'
  refine (h.const_mul ((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ))).congr
    (Filter.Eventually.of_forall fun k ↦ ?_)
  exact (norm_landauWave hB.le k x).symm

/-- Proposition 2.1.2: the projection `P_Γ` is the integral operator with integral kernel `p_Γ`.
The formula holds for integrable elements of `L²(ℝ²)`, for which the integral converges
absolutely. -/
theorem lllProjection_ae_eq (hB : 0 < B) (hΓ : MeasurableSet Γ)
    (φ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (hφ : Integrable φ) :
    lllProjection hB hΓ φ =ᵐ[volume] fun x ↦ ∫ y, lllKernel B Γ x y * φ y := by
  set u : Lp ℂ 2 (volume : Measure ℝ) := ((lllIsometry hB).toContinuousLinearMap†) φ with hu
  have hu_ae : u =ᵐ[volume] fun k ↦ ∫ y, starRingEnd ℂ (landauWave B k y) * φ y :=
    adjoint_lllIsometry_ae_eq hB φ hφ
  set w : Lp ℂ 2 (volume : Measure ℝ) := Lp.indicatorCLM ℂ 2 volume hΓ u with hw
  have hw_ae : w =ᵐ[volume]
      Γ.indicator fun k ↦ ∫ y, starRingEnd ℂ (landauWave B k y) * φ y := by
    refine (Lp.coeFn_indicatorCLM ℂ hΓ u).trans ?_
    filter_upwards [hu_ae] with k hk
    by_cases hkΓ : k ∈ Γ <;> simp [hkΓ, hk]
  have hP : lllProjection hB hΓ φ = lllIsometry hB w := rfl
  rw [hP]
  refine (lllIsometry_ae_eq hB w).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  change ∫ k, landauWave B k x * w k = ∫ y, lllKernel B Γ x y * φ y
  have h1 : ∫ k, landauWave B k x * w k =
      ∫ k in Γ, landauWave B k x * ∫ y, starRingEnd ℂ (landauWave B k y) * φ y := by
    rw [← integral_indicator hΓ]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with k hk
    rw [hk]
    by_cases hkΓ : k ∈ Γ <;> simp [hkΓ]
  have hint : Integrable (Function.uncurry fun (k : ℝ) (y : ℝ × ℝ) ↦
      landauWave B k x * starRingEnd ℂ (landauWave B k y) * φ y)
      ((volume.restrict Γ).prod volume) := by
    have hg : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
        ((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ) * ‖landauWave B p.1 x‖) * ‖φ p.2‖)
        ((volume.restrict Γ).prod volume) :=
      Integrable.mul_prod ((integrable_norm_landauWave hB x).const_mul _).restrict hφ.norm
    refine hg.mono' ?_ (Filter.Eventually.of_forall fun ⟨k, y⟩ ↦ ?_)
    · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      exact hφ.aestronglyMeasurable.comp_snd
    · simp only [Function.uncurry_apply_pair, norm_mul, RCLike.norm_conj]
      have h2 := norm_landauWave_le hB.le k y
      have h3 : 0 ≤ ‖landauWave B k x‖ := norm_nonneg _
      have h4 : 0 ≤ ‖φ y‖ := norm_nonneg _
      calc ‖landauWave B k x‖ * ‖landauWave B k y‖ * ‖φ y‖
          ≤ ‖landauWave B k x‖ * ((2 * π) ^ (-(1 / 2 : ℝ)) * (B / π) ^ (1 / 4 : ℝ)) *
            ‖φ y‖ := by gcongr
        _ = _ := by ring
  calc ∫ k, landauWave B k x * w k
      = ∫ k in Γ, landauWave B k x * ∫ y, starRingEnd ℂ (landauWave B k y) * φ y := h1
    _ = ∫ k in Γ, ∫ y, landauWave B k x * starRingEnd ℂ (landauWave B k y) * φ y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        change landauWave B k x * ∫ y, starRingEnd ℂ (landauWave B k y) * φ y =
          ∫ y, landauWave B k x * starRingEnd ℂ (landauWave B k y) * φ y
        rw [← integral_const_mul]
        simp only [mul_assoc]
    _ = ∫ y, ∫ k in Γ, landauWave B k x * starRingEnd ℂ (landauWave B k y) * φ y :=
        integral_integral_swap hint
    _ = ∫ y, lllKernel B Γ x y * φ y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact integral_mul_const _ _

/-- The entanglement entropy `S_γ(P, Λ) = tr h_γ(1_Λ P 1_Λ)` of the quasi-free state with
one-particle operator `P`, with respect to the spatial region `Λ`; see Definition 2.3.1 and
equation (2.67) of the thesis. For `γ = 1` this is the von Neumann entanglement entropy and for
`γ ≠ 1` the `γ`-Rényi entanglement entropy. -/
noncomputable def entanglementEntropy {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (γ : ℝ) (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {Λ : Set α} (hΛ : MeasurableSet Λ) : ℝ≥0∞ :=
  operatorEntropy γ (Lp.indicatorCLM ℂ 2 μ hΛ ∘L P ∘L Lp.indicatorCLM ℂ 2 μ hΛ)

end EnhancedAreaLaws
