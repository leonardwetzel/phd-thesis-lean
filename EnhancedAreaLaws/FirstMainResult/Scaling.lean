/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Isometry
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.SmulComp
public import EnhancedAreaLaws.MainResults.Statements

/-!
# Scaling covariance of the lowest Landau level (thesis, equation (4.171))

The proof that Theorem 3.1.3 implies Theorem 3.1.1 (thesis, Section 4.5) starts with a scaling
argument, which reduces a magnetic field of strength `B > 0` to the field strength `1`. For `r > 0`
let `D₁(r)` and `D₂(r)` be the unitary dilations on `L²(ℝ)` and on `L²(ℝ²)`,

`(D₁(r) g) (k) = √r * g (r * k)` and `(D₂(r) F) (x) = r * F (r * x)`.

The functions `ψ_{B,k}` of equation (2.22) satisfy `ψ_{B,√B k} (x) = B ^ (1/4) * ψ_{1,k} (√B x)`.
By the substitution `k ↦ √B k`, the isometries `V_B : L²(ℝ) → L²(ℝ²)` onto the lowest Landau level
(`EnhancedAreaLaws.lllIsometry`) therefore satisfy `V_B = D₂(√B) V_1 D₁(√B)`. Conjugation with a
dilation maps the multiplication operator by the indicator function of a set `s` to the
multiplication operator by the indicator function of `{x | r x ∈ s}`. Hence the projections
`P_{B,Γ} = V_B 1_Γ V_B†` and the operators `1_Λ P_{B,Γ} 1_Λ` with `Λ = [-L, L]²` are unitarily
equivalent to the corresponding operators for the field strength `1`, the set
`Γ' = {k | √B * k ∈ Γ}` and the square `Λ' = [-√B L, √B L]²`.

The weighted composition operators `MeasureTheory.Lp.smulCompₗᵢ` and the dilations
`MeasureTheory.Lp.dilation₁ hr` on `L²(ℝ)` and `MeasureTheory.Lp.dilation₂ hr` on `L²(ℝ²)`, with
their action on indicator operators, are in
`EnhancedAreaLaws/ForMathlib/MeasureTheory/Function/LpSpace/SmulComp.lean`.

## Main statements

* `EnhancedAreaLaws.lllIsometry_eq_dilation₂_comp`: `V_B = D₂(√B) V_1 D₁(√B)`.
* `EnhancedAreaLaws.lllProjection_eq_dilation₂_conj`: `P_{B,Γ} = D₂(√B) P_{1,Γ'} D₂(√B)⁻¹`.
* `EnhancedAreaLaws.boxOperator_eq_dilation₂_conj`,
  `EnhancedAreaLaws.boxBoundaryOperator_eq_dilation₂_conj`: equation (4.171),
  `1_Λ P_{B,Γ} 1_Λ = D₂(√B) (1_Λ' P_{1,Γ'} 1_Λ') D₂(√B)⁻¹`, and the same identity for the operators
  `1_{Λᶜ} P_{B,Γ} 1_Λ`.
* `EnhancedAreaLaws.finrank_eigenspace_boxOperator_scaling`,
  `EnhancedAreaLaws.eigenvalueSum_boxOperator_scaling`,
  `EnhancedAreaLaws.eigenvalueSummable_boxOperator_scaling`: the operators `1_Λ P_{B,Γ} 1_Λ` and
  `1_Λ' P_{1,Γ'} 1_Λ'` have the same eigenvalues with the same multiplicities. In particular,
  `tr h(1_Λ P_{B,Γ} 1_Λ) = tr h(1_Λ' P_{1,Γ'} 1_Λ')` for every function `h`.
* `EnhancedAreaLaws.eSchattenNorm_boxBoundaryOperator_scaling`: the operators `1_{Λᶜ} P_{B,Γ} 1_Λ`
  and `1_{Λ'ᶜ} P_{1,Γ'} 1_Λ'` have the same Schatten norms.
* `EnhancedAreaLaws.preimage_const_mul_dilate` and the statements with the suffix
  `_dilate_scaling`: for a dilated set `Γ = κ S` of momenta, `Γ' = (κ / √B) S`. This is the form in
  which the scaling is used in Section 4.5 of the thesis.

## Implementation notes

* The thesis defines the dilation in (4.170) by `V_r f (x) = r ^ (1/2) f (r x)`. On `L²(ℝ²)` the
  unitary normalization is `r f (r x)`, which is the operator `D₂(r)` of this file. Moreover,
  equation (4.171) holds with the roles of `V_{√B}` and of its adjoint exchanged, that is, in the
  form `D₂(√B)⁻¹ (1_Λ P_{B,κΓ} 1_Λ) D₂(√B) = 1_Λ' P_{1,(κ/√B)Γ} 1_Λ'`. The conclusions which the
  thesis draws from (4.171) only use that the two operators are unitarily equivalent.
* The dilations are special cases of the weighted composition operators
  `MeasureTheory.Lp.smulCompₗᵢ`, for the measurable equivalence `x ↦ r • x` of `ℝ` and of `ℝ × ℝ`.
  In both cases the scaling of the Lebesgue measure follows from
  `MeasureTheory.Measure.map_addHaar_smul`. Accordingly, preimages of subsets of `ℝ × ℝ` under the
  dilation are written as `(fun x ↦ r • x) ⁻¹' s`. The points `r • x` and `(r * x.1, r * x.2)` are
  definitionally equal.
* The set `Γ' = {k | √B * k ∈ Γ}` is written as `(fun k ↦ √B * k) ⁻¹' Γ`, and it is measurable by
  `hΓ.preimage (measurable_const_mul √B)`.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped ENNReal InnerProductSpace InnerProduct Real
open MeasureTheory.Lp (dilation₁ dilation₂ dilation₁_ae_eq dilation₂_ae_eq dilation₁_indicatorCLM
  dilation₂_indicatorCLM)

namespace EnhancedAreaLaws

variable {r B : ℝ} {Γ : Set ℝ}

/-- The square `[-L, L]²` is the preimage of the square `[-r * L, r * L]²` under the dilation
`x ↦ r • x`. -/
theorem preimage_smul_box (hr : 0 < r) (L : ℝ) :
    (fun x : ℝ × ℝ ↦ r • x) ⁻¹' box (r * L) = box L := by
  ext x
  simp only [box, mem_preimage, mem_prod, mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← mul_neg, mul_le_mul_iff_right₀ hr]

/-- The dilation `D₂(r)` intertwines the multiplication operators by the indicator functions of
the squares `[-r * L, r * L]²` and `[-L, L]²`. -/
theorem dilation₂_indicatorCLM_box (hr : 0 < r) (L : ℝ)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    dilation₂ hr (Lp.indicatorCLM ℂ 2 volume (measurableSet_box (r * L)) F) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) (dilation₂ hr F) := by
  rw [dilation₂_indicatorCLM, Lp.indicatorCLM_congr_set ℂ _ (measurableSet_box L)
    (.of_eq (preimage_smul_box hr L))]

theorem dilation₂_indicatorCLM_box_compl (hr : 0 < r) (L : ℝ)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    dilation₂ hr (Lp.indicatorCLM ℂ 2 volume (measurableSet_box (r * L)).compl F) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_box L).compl (dilation₂ hr F) := by
  rw [dilation₂_indicatorCLM, Lp.indicatorCLM_congr_set ℂ _ (measurableSet_box L).compl
    (.of_eq (by rw [preimage_compl, preimage_smul_box hr L]))]

theorem dilation₂_symm_indicatorCLM_box (hr : 0 < r) (L : ℝ)
    (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (dilation₂ hr).symm (Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) F) =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_box (r * L)) ((dilation₂ hr).symm F) := by
  rw [LinearIsometryEquiv.symm_apply_eq, dilation₂_indicatorCLM_box,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### Scaling of the isometry onto the lowest Landau level -/

/-- The scaling relation `ψ_{B,√B k} (x) = B ^ (1/4) * ψ_{1,k} (√B x)` of the functions `ψ_k` of
equation (2.22). -/
theorem landauWave_sqrt_mul (hB : 0 < B) (k : ℝ) (x : ℝ × ℝ) :
    landauWave B (√B * k) x = (√√B : ℂ) * landauWave 1 k (√B * x.1, √B * x.2) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ B = s ^ 2 :=
    ⟨√B, Real.sqrt_pos.2 hB, (Real.sq_sqrt hB.le).symm⟩
  have hc : (s ^ 2 / π) ^ (1 / 4 : ℝ) = √s * (1 / π) ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le, Real.sqrt_eq_rpow]
    norm_num
  have he : -(s ^ 2 / 2) * (x.1 - s * k / s ^ 2) ^ 2 = -(1 / 2) * (s * x.1 - k / 1) ^ 2 := by
    field_simp
  have hk : Complex.I * (((s * k : ℝ) : ℂ) * (x.2 : ℂ)) =
      Complex.I * ((k : ℂ) * ((s * x.2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [Real.sqrt_sq hs.le]
  simp only [landauWave]
  rw [hc, he, hk]
  push_cast
  ring

/-- The identity `V_B = D₂(√B) V_1 D₁(√B)`, applied to a function in `L²(ℝ)`. -/
theorem lllIsometry_apply_eq_dilation₂ (hB : 0 < B) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    lllIsometry hB g =
      dilation₂ (Real.sqrt_pos.2 hB) (lllIsometry one_pos (dilation₁ (Real.sqrt_pos.2 hB) g)) := by
  have hs : 0 < √B := Real.sqrt_pos.2 hB
  ext1
  refine (lllIsometry_ae_eq hB g).trans (.symm ?_)
  refine (dilation₂_ae_eq hs _).trans ?_
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (ℝ × ℝ)) hs.ne').ae_eq_comp
    (lllIsometry_ae_eq one_pos (dilation₁ hs g))] with x hx
  have hx' : lllIsometry one_pos (dilation₁ hs g) (√B * x.1, √B * x.2) =
      ∫ k, landauWave 1 k (√B * x.1, √B * x.2) * dilation₁ hs g k := hx
  have h1 : ∫ k, landauWave 1 k (√B * x.1, √B * x.2) * dilation₁ hs g k =
      ∫ k, landauWave 1 k (√B * x.1, √B * x.2) * ((√√B : ℂ) * g (√B * k)) := by
    refine integral_congr_ae ?_
    filter_upwards [dilation₁_ae_eq hs g] with k hk
    rw [hk]
  have h2 : ∫ k, landauWave B k x * g k =
      (√B : ℂ) * ∫ k, landauWave B (√B * k) x * g (√B * k) := by
    rw [Measure.integral_comp_mul_left (fun k ↦ landauWave B k x * g k) √B,
      abs_of_pos (inv_pos.2 hs), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  rw [hx', h1, h2]
  congr 2 with k
  rw [landauWave_sqrt_mul hB]
  ring

/-- **Scaling of the lowest Landau level**: `V_B = D₂(√B) V_1 D₁(√B)`, where `V_B` is the isometry
`lllIsometry` for the magnetic field strength `B`. -/
theorem lllIsometry_eq_dilation₂_comp (hB : 0 < B) :
    (lllIsometry hB).toContinuousLinearMap =
      (dilation₂ (Real.sqrt_pos.2 hB) : _ →L[ℂ] _) ∘L
        (lllIsometry one_pos).toContinuousLinearMap ∘L
          (dilation₁ (Real.sqrt_pos.2 hB) : _ →L[ℂ] _) :=
  ContinuousLinearMap.ext (lllIsometry_apply_eq_dilation₂ hB)

/-- The adjoint of the identity `V_B = D₂(√B) V_1 D₁(√B)`. -/
theorem adjoint_lllIsometry_eq_dilation₁_symm_comp (hB : 0 < B) :
    ((lllIsometry hB).toContinuousLinearMap)† =
      ((dilation₁ (Real.sqrt_pos.2 hB)).symm : _ →L[ℂ] _) ∘L
        ((lllIsometry one_pos).toContinuousLinearMap)† ∘L
          ((dilation₂ (Real.sqrt_pos.2 hB)).symm : _ →L[ℂ] _) := by
  rw [lllIsometry_eq_dilation₂_comp hB, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.adjoint_eq_symm, ContinuousLinearMap.comp_assoc]

/-! ### Scaling of the projections and of the operators `1_Λ P 1_Λ` -/

/-- **Scaling of the projections `P_{B,Γ}`**: `P_{B,Γ} = D₂(√B) P_{1,Γ'} D₂(√B)⁻¹` with
`Γ' = {k | √B * k ∈ Γ}`. -/
theorem lllProjection_eq_dilation₂_conj (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    lllProjection hB hΓ =
      (dilation₂ (Real.sqrt_pos.2 hB) : _ →L[ℂ] _) ∘L
        lllProjection one_pos (hΓ.preimage (measurable_const_mul √B)) ∘L
          ((dilation₂ (Real.sqrt_pos.2 hB)).symm : _ →L[ℂ] _) := by
  unfold lllProjection
  rw [adjoint_lllIsometry_eq_dilation₁_symm_comp hB, lllIsometry_eq_dilation₂_comp hB]
  ext1 F
  simp [dilation₁_indicatorCLM]

/-- **Scaling of the operators `1_Λ P_{B,Γ} 1_Λ`** (equation (4.171)): with `Λ = [-L, L]²`,
`Λ' = [-√B L, √B L]²` and `Γ' = {k | √B * k ∈ Γ}`,
`1_Λ P_{B,Γ} 1_Λ = D₂(√B) (1_Λ' P_{1,Γ'} 1_Λ') D₂(√B)⁻¹`. -/
theorem boxOperator_eq_dilation₂_conj (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    boxOperator hB hΓ L =
      (dilation₂ (Real.sqrt_pos.2 hB) : _ →L[ℂ] _) ∘L
        boxOperator one_pos (hΓ.preimage (measurable_const_mul √B)) (√B * L) ∘L
          ((dilation₂ (Real.sqrt_pos.2 hB)).symm : _ →L[ℂ] _) := by
  unfold boxOperator
  rw [lllProjection_eq_dilation₂_conj hB hΓ]
  ext1 F
  simp [dilation₂_indicatorCLM_box, dilation₂_symm_indicatorCLM_box]

/-- **Scaling of the operators `1_{Λᶜ} P_{B,Γ} 1_Λ`**: with `Λ = [-L, L]²`, `Λ' = [-√B L, √B L]²`
and `Γ' = {k | √B * k ∈ Γ}`, `1_{Λᶜ} P_{B,Γ} 1_Λ = D₂(√B) (1_{Λ'ᶜ} P_{1,Γ'} 1_Λ') D₂(√B)⁻¹`. -/
theorem boxBoundaryOperator_eq_dilation₂_conj (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    boxBoundaryOperator hB hΓ L =
      (dilation₂ (Real.sqrt_pos.2 hB) : _ →L[ℂ] _) ∘L
        boxBoundaryOperator one_pos (hΓ.preimage (measurable_const_mul √B)) (√B * L) ∘L
          ((dilation₂ (Real.sqrt_pos.2 hB)).symm : _ →L[ℂ] _) := by
  unfold boxBoundaryOperator
  rw [lllProjection_eq_dilation₂_conj hB hΓ]
  ext1 F
  simp [dilation₂_indicatorCLM_box_compl, dilation₂_symm_indicatorCLM_box]

/-! ### Consequences for eigenvalues and Schatten norms -/

/-- The operators `1_Λ P_{B,Γ} 1_Λ` and `1_Λ' P_{1,Γ'} 1_Λ'` have the same eigenvalues with the
same multiplicities, where `Λ = [-L, L]²`, `Λ' = [-√B L, √B L]²` and `Γ' = {k | √B * k ∈ Γ}`. -/
theorem finrank_eigenspace_boxOperator_scaling (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ)
    (μ : ℂ) :
    finrank ℂ (End.eigenspace
        (boxOperator hB hΓ L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) μ) =
      finrank ℂ (End.eigenspace
        (boxOperator one_pos (hΓ.preimage (measurable_const_mul √B)) (√B * L) :
          End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) μ) := by
  rw [boxOperator_eq_dilation₂_conj hB hΓ L]
  exact End.finrank_eigenspace_conj (dilation₂ (Real.sqrt_pos.2 hB)).toLinearEquiv _ μ

/-- `tr h(1_Λ P_{B,Γ} 1_Λ) = tr h(1_Λ' P_{1,Γ'} 1_Λ')` for every function `h`, where
`Λ = [-L, L]²`, `Λ' = [-√B L, √B L]²` and `Γ' = {k | √B * k ∈ Γ}`. -/
theorem eigenvalueSum_boxOperator_scaling {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) (h : ℝ → M) :
    (boxOperator hB hΓ L).eigenvalueSum h =
      (boxOperator one_pos (hΓ.preimage (measurable_const_mul √B)) (√B * L)).eigenvalueSum h := by
  rw [boxOperator_eq_dilation₂_conj hB hΓ L]
  exact ContinuousLinearMap.eigenvalueSum_conj
    (dilation₂ (Real.sqrt_pos.2 hB)).toContinuousLinearEquiv _ h

/-- The operator `h(1_Λ P_{B,Γ} 1_Λ)` is trace class in the sense of `EigenvalueSummable` if and
only if `h(1_Λ' P_{1,Γ'} 1_Λ')` is, where `Λ = [-L, L]²`, `Λ' = [-√B L, √B L]²` and
`Γ' = {k | √B * k ∈ Γ}`. -/
theorem eigenvalueSummable_boxOperator_scaling (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ)
    (h : ℝ → ℂ) :
    EigenvalueSummable (boxOperator hB hΓ L) h ↔ EigenvalueSummable
      (boxOperator one_pos (hΓ.preimage (measurable_const_mul √B)) (√B * L)) h := by
  simp only [EigenvalueSummable, finrank_eigenspace_boxOperator_scaling hB hΓ L]

/-- The operators `1_{Λᶜ} P_{B,Γ} 1_Λ` and `1_{Λ'ᶜ} P_{1,Γ'} 1_Λ'` have the same Schatten norms,
where `Λ = [-L, L]²`, `Λ' = [-√B L, √B L]²` and `Γ' = {k | √B * k ∈ Γ}`. -/
theorem eSchattenNorm_boxBoundaryOperator_scaling (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ)
    (p : ℝ≥0∞) :
    (boxBoundaryOperator hB hΓ L).eSchattenNorm p =
      (boxBoundaryOperator one_pos (hΓ.preimage (measurable_const_mul √B))
        (√B * L)).eSchattenNorm p := by
  rw [boxBoundaryOperator_eq_dilation₂_conj hB hΓ L,
    ContinuousLinearMap.eSchattenNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.eSchattenNorm_comp_linearIsometryEquiv]

/-! ### Dilated sets of momenta -/

/-- The preimage of the dilated set `κ S` under `k ↦ r * k` is the dilated set `(κ / r) S`. -/
theorem preimage_const_mul_dilate (r κ : ℝ) (S : Set ℝ) :
    (fun k ↦ r * k) ⁻¹' dilate κ S = dilate (κ / r) S := by
  ext k
  have h : (κ / r)⁻¹ * k = κ⁻¹ * (r * k) := by
    rw [inv_div]
    ring
  simp only [dilate, mem_preimage, h]

variable {S : Set ℝ}

/-- The operator `1_Λ P_{B,Γ} 1_Λ` for the set `Γ = {k | r * k ∈ κ S}` is the operator for the
set `Γ = (κ / r) S`. -/
theorem boxOperator_preimage_const_mul_dilate (hB : 0 < B) (r κ : ℝ) (hS : MeasurableSet S)
    (L : ℝ) :
    boxOperator hB ((measurableSet_dilate κ hS).preimage (measurable_const_mul r)) L =
      boxOperator hB (measurableSet_dilate (κ / r) hS) L := by
  simp only [preimage_const_mul_dilate]

/-- The operator `1_{Λᶜ} P_{B,Γ} 1_Λ` for the set `Γ = {k | r * k ∈ κ S}` is the operator for
the set `Γ = (κ / r) S`. -/
theorem boxBoundaryOperator_preimage_const_mul_dilate (hB : 0 < B) (r κ : ℝ)
    (hS : MeasurableSet S) (L : ℝ) :
    boxBoundaryOperator hB ((measurableSet_dilate κ hS).preimage (measurable_const_mul r)) L =
      boxBoundaryOperator hB (measurableSet_dilate (κ / r) hS) L := by
  simp only [preimage_const_mul_dilate]

/-- The operators `1_Λ P_{B,κS} 1_Λ` and `1_Λ' P_{1,(κ/√B)S} 1_Λ'` have the same eigenvalues with
the same multiplicities, where `Λ = [-L, L]²` and `Λ' = [-√B L, √B L]²`. -/
theorem finrank_eigenspace_boxOperator_dilate_scaling (hB : 0 < B) (κ : ℝ)
    (hS : MeasurableSet S) (L : ℝ) (μ : ℂ) :
    finrank ℂ (End.eigenspace (boxOperator hB (measurableSet_dilate κ hS) L :
        End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) μ) =
      finrank ℂ (End.eigenspace
        (boxOperator one_pos (measurableSet_dilate (κ / √B) hS) (√B * L) :
          End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) μ) := by
  rw [finrank_eigenspace_boxOperator_scaling hB (measurableSet_dilate κ hS) L μ,
    boxOperator_preimage_const_mul_dilate one_pos √B κ hS]

/-- `tr h(1_Λ P_{B,κS} 1_Λ) = tr h(1_Λ' P_{1,(κ/√B)S} 1_Λ')` for every function `h`, where
`Λ = [-L, L]²` and `Λ' = [-√B L, √B L]²`. -/
theorem eigenvalueSum_boxOperator_dilate_scaling {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (hB : 0 < B) (κ : ℝ) (hS : MeasurableSet S) (L : ℝ) (h : ℝ → M) :
    (boxOperator hB (measurableSet_dilate κ hS) L).eigenvalueSum h =
      (boxOperator one_pos (measurableSet_dilate (κ / √B) hS) (√B * L)).eigenvalueSum h := by
  rw [eigenvalueSum_boxOperator_scaling hB (measurableSet_dilate κ hS) L h,
    boxOperator_preimage_const_mul_dilate one_pos √B κ hS]

/-- The operator `h(1_Λ P_{B,κS} 1_Λ)` is trace class in the sense of `EigenvalueSummable` if and
only if `h(1_Λ' P_{1,(κ/√B)S} 1_Λ')` is, where `Λ = [-L, L]²` and `Λ' = [-√B L, √B L]²`. -/
theorem eigenvalueSummable_boxOperator_dilate_scaling (hB : 0 < B) (κ : ℝ)
    (hS : MeasurableSet S) (L : ℝ) (h : ℝ → ℂ) :
    EigenvalueSummable (boxOperator hB (measurableSet_dilate κ hS) L) h ↔ EigenvalueSummable
      (boxOperator one_pos (measurableSet_dilate (κ / √B) hS) (√B * L)) h := by
  rw [eigenvalueSummable_boxOperator_scaling hB (measurableSet_dilate κ hS) L h,
    boxOperator_preimage_const_mul_dilate one_pos √B κ hS]

/-- The operators `1_{Λᶜ} P_{B,κS} 1_Λ` and `1_{Λ'ᶜ} P_{1,(κ/√B)S} 1_Λ'` have the same Schatten
norms, where `Λ = [-L, L]²` and `Λ' = [-√B L, √B L]²`. -/
theorem eSchattenNorm_boxBoundaryOperator_dilate_scaling (hB : 0 < B) (κ : ℝ)
    (hS : MeasurableSet S) (L : ℝ) (p : ℝ≥0∞) :
    (boxBoundaryOperator hB (measurableSet_dilate κ hS) L).eSchattenNorm p =
      (boxBoundaryOperator one_pos (measurableSet_dilate (κ / √B) hS)
        (√B * L)).eSchattenNorm p := by
  rw [eSchattenNorm_boxBoundaryOperator_scaling hB (measurableSet_dilate κ hS) L p,
    boxBoundaryOperator_preimage_const_mul_dilate one_pos √B κ hS]

end EnhancedAreaLaws
