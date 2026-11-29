/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidt
public import EnhancedAreaLaws.MainResults.Sets
public import EnhancedAreaLaws.MainResults.TestFunctions
public import EnhancedAreaLaws.Preliminaries.LandauProjection

/-!
# Statements of the main results (thesis, Chapter 3)

This file contains the formal statements of the main results of the thesis, as propositions. They
are not proved here. Theorem 3.1.1 and Theorem 3.1.3 are proved in
`EnhancedAreaLaws.FirstMainResult.MainTheorem`, from the results which the thesis cites from the
literature, and Theorem 3.2.2 is proved in `EnhancedAreaLaws.SecondMainResult.AnomalousEnhancement`.

## Main definitions

* `EnhancedAreaLaws.box L`: the square `Λ = [-L, L]²`.
* `EnhancedAreaLaws.boxOperator hB hΓ L`: the operator `1_Λ P_{B,Γ} 1_Λ` with `Λ = [-L, L]²`.
* `EnhancedAreaLaws.boxBoundaryOperator hB hΓ L`: the operator `1_{Λᶜ} P_{B,Γ} 1_Λ`.
* `EnhancedAreaLaws.SzegoAsymptoticsDimensionless`: the statement of Theorem 3.1.3.
* `EnhancedAreaLaws.SzegoAsymptotics`: the statement of Theorem 3.1.1.
* `EnhancedAreaLaws.AnomalousEnhancement`: the statement of Theorem 3.2.2.

## Implementation notes

For an operator `A` and a test function `h`, the quantity `tr h(A)` is expressed as
`A.eigenvalueSum h`, the sum of `h` over the eigenvalues of `A` counted with multiplicity. The
statements include the summability of this sum, that is, the operators `h(A)` are trace class, for
every `L`; this is Remark 3.1.2(i) of the thesis. For `L ≤ 0` the square `[-L, L]²` is a null set
and the statement is trivial. The estimates of Chapter 4 give the trace class property for
`√B L ≥ 2`; for every `L` it is proved in `EnhancedAreaLaws.FirstMainResult.TraceClass`.

The trace `tr |1_{Λᶜ} P 1_Λ|²` in Theorem 3.2.2 is the square of the Hilbert-Schmidt norm of
`1_{Λᶜ} P 1_Λ`.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics Module
open scoped ENNReal Topology Real

namespace EnhancedAreaLaws

/-- The square `Λ = [-L, L]²` in the plane. -/
def box (L : ℝ) : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-L) L

@[measurability]
theorem measurableSet_box (L : ℝ) : MeasurableSet (box L) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The dilated set `κ Γ = {κ x | x ∈ Γ}` of momenta, for `κ ≠ 0`. -/
noncomputable def dilate (κ : ℝ) (Γ : Set ℝ) : Set ℝ := (fun x ↦ κ⁻¹ * x) ⁻¹' Γ

theorem measurableSet_dilate (κ : ℝ) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) :
    MeasurableSet (dilate κ Γ) :=
  (measurable_const_mul κ⁻¹) hΓ

/-- The operator `1_Λ P_{B,Γ} 1_Λ` on `L²(ℝ²)`, where `Λ = [-L, L]²`. -/
noncomputable def boxOperator {B : ℝ} (hB : 0 < B) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (L : ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) ∘L lllProjection hB hΓ ∘L
    Lp.indicatorCLM ℂ 2 volume (measurableSet_box L)

/-- The operator `1_{Λᶜ} P_{B,Γ} 1_Λ` on `L²(ℝ²)`, where `Λ = [-L, L]²`. -/
noncomputable def boxBoundaryOperator {B : ℝ} (hB : 0 < B) {Γ : Set ℝ} (hΓ : MeasurableSet Γ)
    (L : ℝ) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.indicatorCLM ℂ 2 volume (measurableSet_box L).compl ∘L lllProjection hB hΓ ∘L
    Lp.indicatorCLM ℂ 2 volume (measurableSet_box L)

/-- The operator `1_{Λᶜ} P_{B,Γ} 1_Λ` is a contraction. -/
theorem norm_boxBoundaryOperator_le {B : ℝ} (hB : 0 < B) {Γ : Set ℝ} (hΓ : MeasurableSet Γ)
    (L : ℝ) : ‖boxBoundaryOperator hB hΓ L‖ ≤ 1 := by
  have h1 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure (ℝ × ℝ))) ℂ
    (measurableSet_box L).compl
  have h2 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure (ℝ × ℝ))) ℂ
    (measurableSet_box L)
  have h3 : ‖lllProjection hB hΓ‖ ≤ 1 :=
    IsStarProjection.norm_le _ (isStarProjection_lllProjection hB hΓ)
  unfold boxBoundaryOperator
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The statement that `h(A)` is trace class, for an operator `A` and a function `h`, expressed
through the eigenvalues of `A`. -/
def EigenvalueSummable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (h : ℝ → ℂ) : Prop :=
  Summable fun μ : ℝ ↦ finrank ℂ (End.eigenspace (A : End ℂ E) (μ : ℂ)) • h μ

/-- **Theorem 3.1.3** (statement). For `Γ = ⋃ n, [2n, 2n + 1]`, `B = 1` and every test function
`h ∈ ℍ` with `h 1 = 0`, the operator `h(1_{[-l,l]²} P_Γ 1_{[-l,l]²})` is trace class for every
`l`, and
`tr h(1_{[-l,l]²} P_Γ 1_{[-l,l]²}) = I(h) l log l + o(l log l)` as `l → ∞`. -/
def SzegoAsymptoticsDimensionless : Prop :=
  ∀ h : ℝ → ℂ, IsTestFunction h → h 1 = 0 →
    (∀ l : ℝ, EigenvalueSummable (boxOperator one_pos measurableSet_bandSet l) h) ∧
    (fun l : ℝ ↦ (boxOperator one_pos measurableSet_bandSet l).eigenvalueSum h -
      asymptoticCoeff h * (l * Real.log l)) =o[atTop] fun l : ℝ ↦ l * Real.log l

/-- **Theorem 3.1.1** (statement). For `Γ = ⋃ n, [2n, 2n + 1]`, a magnetic field strength `B > 0`,
a momentum scale `κ > 0` and every test function `h ∈ ℍ`, the operator
`h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²})` is trace class for every `L`, and
`tr h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²}) = π⁻¹ h(1) B L² + I(h) (B / κ) L log (√B L) +
o(√B L log (√B L))` as `L → ∞`. -/
def SzegoAsymptotics : Prop :=
  ∀ (B κ : ℝ) (hB : 0 < B), 0 < κ → ∀ h : ℝ → ℂ, IsTestFunction h →
    (∀ L : ℝ, EigenvalueSummable
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L) h) ∧
    (fun L : ℝ ↦ (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L).eigenvalueSum h -
      ((π : ℂ)⁻¹ * h 1 * B * L ^ 2 +
        asymptoticCoeff h * (B / κ) * (L * Real.log (√B * L)))) =o[atTop]
      fun L : ℝ ↦ √B * L * Real.log (√B * L)

/-- **Theorem 3.2.2** (statement). For the sets `Γ_α`, `α ∈ [0, 1]`, and `B = 1`,
`tr |1_{ℝ² \ [-l,l]²} P_{Γ_α} 1_{[-l,l]²}|²` is of the order `l ^ (1 / (1 - α)) log l` if
`α < 1 / 2` and of the order `l ^ 2` if `1 / 2 ≤ α`, as `l → ∞`. -/
def AnomalousEnhancement : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1,
    (fun l : ℝ ↦ ((boxBoundaryOperator one_pos (measurableSet_decayingBandSet α)
      l).eSchattenNorm 2 ^ 2).toReal) =Θ[atTop]
      fun l : ℝ ↦ if α < 1 / 2 then l ^ (1 / (1 - α)) * Real.log l else l ^ 2

end EnhancedAreaLaws
