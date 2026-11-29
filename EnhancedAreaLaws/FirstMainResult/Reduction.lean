/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Defect
public import EnhancedAreaLaws.MainResults.Statements

/-!
# Reduction to an operator on `L²(ℝ)` (thesis, Lemma 4.1.1, in the corrected form of the erratum)

The first step in the proof of the first main result transfers the problem from `L²(ℝ²)` to
`L²(ℝ)`: with the isometry `V : L²(ℝ) → L²(ℝ²)` onto the lowest Landau level (`lllIsometry`), the
operator `1_Λ P_Γ 1_Λ` on `L²(ℝ²)` is `W W†` and the operator `1_Γ T_L 1_Γ` on `L²(ℝ)` is `W† W`,
where `W = 1_Λ V 1_Γ` and `T_L = V† 1_Λ V` with `Λ = [-L, L]²`. Hence the two operators have the
same non-zero eigenvalues with the same multiplicities.

As pointed out in the erratum to the thesis, `T_L` is not a projection. It is a positive
contraction, `0 ≤ T_L ≤ 1`.

## Main definitions

* `EnhancedAreaLaws.momentumBoxOperator hB L`: the operator `T_L = V† 1_{[-L,L]²} V` on `L²(ℝ)` of
  equation (4.3). In the notation of the thesis, `U = V†` and `T_L = U 1_{[-L,L]²} U*`.
* `EnhancedAreaLaws.boxCutoff hB L`: the operator `W_L = 1_{[-L,L]²} V : L²(ℝ) → L²(ℝ²)` of
  equation (E5) of the erratum, which satisfies `W_L† W_L = T_L`.
* `EnhancedAreaLaws.bandOperator hB hΓ L`: the operator `A_L = 1_Γ T_L 1_Γ` on `L²(ℝ)`.
* `EnhancedAreaLaws.bandBoundaryOperator hB hΓ L`: the operator `1_{Γᶜ} T_L 1_Γ` on `L²(ℝ)`.

## Main statements

* `EnhancedAreaLaws.isPositive_momentumBoxOperator`, `EnhancedAreaLaws.norm_momentumBoxOperator_le`,
  `EnhancedAreaLaws.isPositive_one_sub_momentumBoxOperator`: `0 ≤ T_L ≤ 1`.
* `EnhancedAreaLaws.isPositive_momentumBoxOperator_sub_comp_self`: `0 ≤ T_L - T_L²`.
* `EnhancedAreaLaws.boxOperator_sub_comp_self`: equation (3.11),
  `1_Λ P_Γ 1_Λ - (1_Λ P_Γ 1_Λ)² = |1_{Λᶜ} P_Γ 1_Λ|²`.
* `EnhancedAreaLaws.boxIntertwiner_comp_adjoint`, `EnhancedAreaLaws.adjoint_boxIntertwiner_comp`:
  the identities `W W† = 1_Λ P_Γ 1_Λ` and `W† W = 1_Γ T_L 1_Γ`.
* `EnhancedAreaLaws.eigenvalueSum_boxOperator`: for every function `h` with `h 0 = 0`,
  `tr h(1_Λ P_Γ 1_Λ) = tr h(1_Γ T_L 1_Γ)`, where both sides are eigenvalue sums.
* `EnhancedAreaLaws.bandOperator_sub_comp_self`: equation (4.19′) of the erratum,
  `A_L - A_L² = |1_{Γᶜ} T_L 1_Γ|² + 1_Γ (T_L - T_L²) 1_Γ`.

The integral kernel (4.4) of `T_L` is not computed in this file.

## Implementation notes

Since `T_L` is not a projection, the term `1_Γ (T_L - T_L²) 1_Γ` in equation (4.19′) does not
vanish. The same term is missing in equation (5.2) of the thesis: by `eigenvalueSum_boxOperator`
for `h t = t * (1 - t)` and by equation (4.19′),
`tr |1_{Λᶜ} P_Γ 1_Λ|² = tr |1_{Γᶜ} T_L 1_Γ|² + tr 1_Γ (T_L - T_L²) 1_Γ`,
whereas equation (5.2) states this identity without the last term. The last term is non-negative
and, by Lemma 1 of the erratum, of order `L`, so that the second main result is not affected.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace InnerProduct

/-- For a star projection `p` and a self-adjoint element `t` of a star ring, the compression
`a = p * t * p` satisfies `a - a * a = star (q * t * p) * (q * t * p) + p * (t - t * t) * p` with
`q = 1 - p`. -/
theorem IsStarProjection.mul_mul_sub_mul_self {R : Type*} [Ring R] [StarRing R] {p t : R}
    (hp : IsStarProjection p) (ht : IsSelfAdjoint t) :
    p * t * p - p * t * p * (p * t * p) =
      star ((1 - p) * t * p) * ((1 - p) * t * p) + p * (t - t * t) * p := by
  have h1 : (1 - p) * (1 - p) = 1 - p := hp.isIdempotentElem.one_sub.eq
  have h2 : p * p = p := hp.isIdempotentElem.eq
  have h3 : star ((1 - p) * t * p) = p * t * (1 - p) := by
    simp only [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, ht.star_eq, mul_assoc]
  have e1 : p * t * p * (p * t * p) = p * t * (p * p) * t * p := by noncomm_ring
  have e2 : p * t * (1 - p) * ((1 - p) * t * p) = p * t * ((1 - p) * (1 - p)) * t * p := by
    noncomm_ring
  rw [h3, e1, e2, h1, h2]
  noncomm_ring

namespace EnhancedAreaLaws

variable {B : ℝ} {Γ : Set ℝ}

/-- The operator `T_L = V† 1_{[-L,L]²} V` on `L²(ℝ)` of equation (4.3) of the thesis, where `V` is
the isometry `lllIsometry hB` onto the lowest Landau level. -/
noncomputable def momentumBoxOperator (hB : 0 < B) (L : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((lllIsometry hB).toContinuousLinearMap)† ∘L
    Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) ∘L (lllIsometry hB).toContinuousLinearMap

/-- The operator `T_L` is positive. -/
theorem isPositive_momentumBoxOperator (hB : 0 < B) (L : ℝ) :
    (momentumBoxOperator hB L).IsPositive :=
  (Lp.isPositive_indicatorCLM ℂ (measurableSet_box L)).adjoint_conj _

theorem isSelfAdjoint_momentumBoxOperator (hB : 0 < B) (L : ℝ) :
    IsSelfAdjoint (momentumBoxOperator hB L) :=
  (isPositive_momentumBoxOperator hB L).isSelfAdjoint

/-- The operator `1 - T_L` is positive, that is, `T_L ≤ 1`. -/
theorem isPositive_one_sub_momentumBoxOperator (hB : 0 < B) (L : ℝ) :
    (1 - momentumBoxOperator hB L).IsPositive := by
  have h : 1 - momentumBoxOperator hB L =
      ((lllIsometry hB).toContinuousLinearMap)† ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_box L).compl ∘L
          (lllIsometry hB).toContinuousLinearMap := by
    rw [Lp.indicatorCLM_compl, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.id_comp, adjoint_lllIsometry_comp_self, momentumBoxOperator]
    rfl
  rw [h]
  exact (Lp.isPositive_indicatorCLM ℂ (measurableSet_box L).compl).adjoint_conj _

/-- The operator `T_L` is a contraction. -/
theorem norm_momentumBoxOperator_le (hB : 0 < B) (L : ℝ) : ‖momentumBoxOperator hB L‖ ≤ 1 := by
  have h1 : ‖(lllIsometry hB).toContinuousLinearMap‖ ≤ 1 :=
    (lllIsometry hB).norm_toContinuousLinearMap_le
  have h2 : ‖((lllIsometry hB).toContinuousLinearMap)†‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact h1
  have h3 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure (ℝ × ℝ))) ℂ
    (measurableSet_box L)
  unfold momentumBoxOperator
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h3 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The operator `W_L = 1_{[-L,L]²} V : L²(ℝ) → L²(ℝ²)` of equation (E5) of the erratum. -/
noncomputable def boxCutoff (hB : 0 < B) (L : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) ∘L (lllIsometry hB).toContinuousLinearMap

theorem norm_boxCutoff_le (hB : 0 < B) (L : ℝ) : ‖boxCutoff hB L‖ ≤ 1 := by
  have h1 : ‖(lllIsometry hB).toContinuousLinearMap‖ ≤ 1 :=
    (lllIsometry hB).norm_toContinuousLinearMap_le
  have h2 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure (ℝ × ℝ))) ℂ
    (measurableSet_box L)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem adjoint_boxCutoff (hB : 0 < B) (L : ℝ) :
    (boxCutoff hB L)† = ((lllIsometry hB).toContinuousLinearMap)† ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) := by
  rw [boxCutoff, ContinuousLinearMap.adjoint_comp, Lp.adjoint_indicatorCLM]

/-- The identity `W_L† W_L = T_L` of equation (E6) of the erratum. -/
theorem adjoint_boxCutoff_comp (hB : 0 < B) (L : ℝ) :
    (boxCutoff hB L)† ∘L boxCutoff hB L = momentumBoxOperator hB L := by
  have h := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2)
    (μ := (volume : Measure (ℝ × ℝ))) ℂ (measurableSet_box L)).eq
  rw [adjoint_boxCutoff, boxCutoff, momentumBoxOperator]
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  rw [← mul_apply_eq_comp, h]

/-- The identity `W_L W_L† = 1_Λ P₀ 1_Λ` of equation (E6) of the erratum, where `P₀ = P_ℝ` is the
projection onto the lowest Landau level. -/
theorem boxCutoff_comp_adjoint (hB : 0 < B) (L : ℝ) :
    boxCutoff hB L ∘L (boxCutoff hB L)† = boxOperator hB MeasurableSet.univ L := by
  rw [adjoint_boxCutoff, boxCutoff, boxOperator, lllProjection, Lp.indicatorCLM_univ]
  rfl

/-- The operator `T_L - T_L²` is positive. -/
theorem isPositive_momentumBoxOperator_sub_comp_self (hB : 0 < B) (L : ℝ) :
    (momentumBoxOperator hB L -
      momentumBoxOperator hB L ∘L momentumBoxOperator hB L).IsPositive := by
  obtain ⟨S, hS, -⟩ :=
    ContinuousLinearMap.exists_adjoint_comp_self_eq_sub _ (norm_boxCutoff_le hB L)
  rw [← adjoint_boxCutoff_comp, ← hS]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self S

/-- **Equation (3.11)**: with `Λ = [-L, L]²`,
`1_Λ P_Γ 1_Λ - (1_Λ P_Γ 1_Λ)² = (1_{Λᶜ} P_Γ 1_Λ)† (1_{Λᶜ} P_Γ 1_Λ)`. -/
theorem boxOperator_sub_comp_self (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    boxOperator hB hΓ L - boxOperator hB hΓ L ∘L boxOperator hB hΓ L =
      (boxBoundaryOperator hB hΓ L)† ∘L boxBoundaryOperator hB hΓ L := by
  have hP := isStarProjection_lllProjection hB hΓ
  have h := (Lp.isStarProjection_indicatorCLM (E := ℂ) (μ := (volume : Measure (ℝ × ℝ))) ℂ
    (measurableSet_box L)).mul_mul_sub_mul_self hP.isSelfAdjoint
  rw [ContinuousLinearMap.star_eq_adjoint, hP.isIdempotentElem.eq, sub_self, mul_zero, zero_mul,
    add_zero] at h
  rw [boxOperator, boxBoundaryOperator, Lp.indicatorCLM_compl ℂ (measurableSet_box L)]
  simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def, ← mul_assoc] at h ⊢
  exact h

/-- The operator `W = 1_Λ V 1_Γ : L²(ℝ) → L²(ℝ²)` with `Λ = [-L, L]²`, which intertwines
`1_Γ T_L 1_Γ = W† W` and `1_Λ P_Γ 1_Λ = W W†`. -/
noncomputable def boxIntertwiner (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) ∘L (lllIsometry hB).toContinuousLinearMap ∘L
    Lp.indicatorCLM ℂ 2 volume hΓ

theorem norm_boxIntertwiner_le (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    ‖boxIntertwiner hB hΓ L‖ ≤ 1 := by
  have h1 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hΓ
  have h2 := norm_boxCutoff_le hB L
  have h : boxIntertwiner hB hΓ L = boxCutoff hB L ∘L Lp.indicatorCLM ℂ 2 volume hΓ := rfl
  rw [h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem adjoint_boxIntertwiner (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxIntertwiner hB hΓ L)† =
      Lp.indicatorCLM ℂ 2 volume hΓ ∘L ((lllIsometry hB).toContinuousLinearMap)† ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) := by
  rw [boxIntertwiner, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    Lp.adjoint_indicatorCLM, Lp.adjoint_indicatorCLM, ContinuousLinearMap.comp_assoc]

/-- The operator `A_L = 1_Γ T_L 1_Γ` on `L²(ℝ)`. -/
noncomputable def bandOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume hΓ ∘L momentumBoxOperator hB L ∘L Lp.indicatorCLM ℂ 2 volume hΓ

/-- The operator `1_{Γᶜ} T_L 1_Γ` on `L²(ℝ)`. -/
noncomputable def bandBoundaryOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.indicatorCLM ℂ 2 volume hΓ.compl ∘L momentumBoxOperator hB L ∘L
    Lp.indicatorCLM ℂ 2 volume hΓ

/-- The identity `W W† = 1_Λ P_Γ 1_Λ`. -/
theorem boxIntertwiner_comp_adjoint (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    boxIntertwiner hB hΓ L ∘L (boxIntertwiner hB hΓ L)† = boxOperator hB hΓ L := by
  have h := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ
    hΓ).eq
  rw [adjoint_boxIntertwiner, boxIntertwiner, boxOperator, lllProjection]
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  rw [← mul_apply_eq_comp, h]

/-- The identity `W† W = 1_Γ T_L 1_Γ`. -/
theorem adjoint_boxIntertwiner_comp (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxIntertwiner hB hΓ L)† ∘L boxIntertwiner hB hΓ L = bandOperator hB hΓ L := by
  have h := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2)
    (μ := (volume : Measure (ℝ × ℝ))) ℂ (measurableSet_box L)).eq
  rw [adjoint_boxIntertwiner, boxIntertwiner, bandOperator, momentumBoxOperator]
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  rw [← mul_apply_eq_comp, h]

/-- The operator `A_L = 1_Γ T_L 1_Γ` is positive. -/
theorem isPositive_bandOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (bandOperator hB hΓ L).IsPositive := by
  rw [← adjoint_boxIntertwiner_comp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- **Lemma 4.1.1** (reduction to `L²(ℝ)`): for every function `h` with `h 0 = 0`,
`tr h(1_Λ P_Γ 1_Λ) = tr h(1_Γ T_L 1_Γ)`, where `Λ = [-L, L]²` and both traces are sums over the
eigenvalues, counted with multiplicity. -/
theorem eigenvalueSum_boxOperator {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) {h : ℝ → M} (h0 : h 0 = 0) :
    (boxOperator hB hΓ L).eigenvalueSum h = (bandOperator hB hΓ L).eigenvalueSum h := by
  rw [← boxIntertwiner_comp_adjoint, ← adjoint_boxIntertwiner_comp]
  exact (ContinuousLinearMap.eigenvalueSum_adjoint_comp_self _ h0).symm

/-- **Equation (4.19′) of the erratum**: for `A_L = 1_Γ T_L 1_Γ`,
`A_L - A_L² = (1_{Γᶜ} T_L 1_Γ)† (1_{Γᶜ} T_L 1_Γ) + 1_Γ (T_L - T_L²) 1_Γ`. The last term does not
vanish, because `T_L` is not a projection. -/
theorem bandOperator_sub_comp_self (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    bandOperator hB hΓ L - bandOperator hB hΓ L ∘L bandOperator hB hΓ L =
      (bandBoundaryOperator hB hΓ L)† ∘L bandBoundaryOperator hB hΓ L +
        Lp.indicatorCLM ℂ 2 volume hΓ ∘L
          (momentumBoxOperator hB L - momentumBoxOperator hB L ∘L momentumBoxOperator hB L) ∘L
            Lp.indicatorCLM ℂ 2 volume hΓ := by
  have h := (Lp.isStarProjection_indicatorCLM (E := ℂ) (μ := (volume : Measure ℝ)) ℂ
    hΓ).mul_mul_sub_mul_self (isSelfAdjoint_momentumBoxOperator hB L)
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [bandOperator, bandBoundaryOperator, Lp.indicatorCLM_compl ℂ hΓ]
  simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def, ← mul_assoc] at h ⊢
  exact h

end EnhancedAreaLaws
