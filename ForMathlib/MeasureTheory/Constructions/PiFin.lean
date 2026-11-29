/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Splitting off the first or the last coordinate of a finite product

For a σ-finite measure `μ` on `X`, the product measure on `Fin (n + 1) → X` is the image of the
product of `μ` and the product measure on `Fin n → X` under `Fin.cons`, and under `Fin.snoc`.
Consequently, integrals over `Fin (n + 1) → X` can be computed by integrating over the first, or
the last, coordinate separately.

## Main statements

* `MeasureTheory.measurePreserving_finCons`, `MeasureTheory.measurePreserving_finSnoc`: the maps
  `(t, x) ↦ Fin.cons t x` and `(x, t) ↦ Fin.snoc x t` are measure preserving.
* `MeasureTheory.lintegral_pi_fin_succ_cons`, `MeasureTheory.lintegral_pi_fin_succ_snoc`: the
  resulting formulas for Lebesgue integrals.
* `MeasureTheory.integral_pi_fin_succ_cons`, `MeasureTheory.integral_pi_fin_succ_snoc`: the
  resulting formulas for Bochner integrals of integrable functions.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (n : ℕ)

/-- The measurable equivalence `(t, x) ↦ Fin.cons t x` between `X × (Fin n → X)` and
`Fin (n + 1) → X`. -/
noncomputable def finConsEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    X × (Fin n → X) ≃ᵐ (Fin (n + 1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0).symm

@[simp]
theorem finConsEquiv_apply (p : X × (Fin n → X)) : finConsEquiv X n p = Fin.cons p.1 p.2 := by
  simp [finConsEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero']

/-- The measurable equivalence `(x, t) ↦ Fin.snoc x t` between `(Fin n → X) × X` and
`Fin (n + 1) → X`. -/
noncomputable def finSnocEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    (Fin n → X) × X ≃ᵐ (Fin (n + 1) → X) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n)).symm

@[simp]
theorem finSnocEquiv_apply (p : (Fin n → X) × X) : finSnocEquiv X n p = Fin.snoc p.1 p.2 := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n)).symm
    (p.2, p.1) = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']

/-- The map `(t, x) ↦ Fin.cons t x` is measure preserving. -/
theorem measurePreserving_finConsEquiv :
    MeasurePreserving (finConsEquiv X n) (μ.prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm

/-- The map `(x, t) ↦ Fin.snoc x t` is measure preserving. -/
theorem measurePreserving_finSnocEquiv :
    MeasurePreserving (finSnocEquiv X n) ((Measure.pi fun _ : Fin n ↦ μ).prod μ)
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm.comp
    Measure.measurePreserving_swap

/-- The map `(t, x) ↦ Fin.cons t x` is measure preserving. -/
theorem measurePreserving_finCons :
    MeasurePreserving (fun p : X × (Fin n → X) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → X))
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have h := measurePreserving_finConsEquiv μ n
  have e : (finConsEquiv X n : X × (Fin n → X) → Fin (n + 1) → X) =
      fun p ↦ Fin.cons p.1 p.2 := funext (finConsEquiv_apply n)
  rwa [e] at h

/-- The map `(x, t) ↦ Fin.snoc x t` is measure preserving. -/
theorem measurePreserving_finSnoc :
    MeasurePreserving (fun p : (Fin n → X) × X ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → X))
      ((Measure.pi fun _ : Fin n ↦ μ).prod μ) (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have h := measurePreserving_finSnocEquiv μ n
  have e : (finSnocEquiv X n : (Fin n → X) × X → Fin (n + 1) → X) =
      fun p ↦ Fin.snoc p.1 p.2 := funext (finSnocEquiv_apply n)
  rwa [e] at h

/-- A Lebesgue integral over `Fin (n + 1) → X`, computed by integrating over the first coordinate
last. -/
theorem lintegral_pi_fin_succ_cons {F : (Fin (n + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ t, ∫⁻ x, F (Fin.cons t x) ∂(Measure.pi fun _ : Fin n ↦ μ) ∂μ := by
  have h := measurePreserving_finCons μ n
  rw [← h.lintegral_comp hF]
  exact lintegral_prod (fun p : X × (Fin n → X) ↦ F (Fin.cons p.1 p.2))
    (hF.comp h.measurable).aemeasurable

/-- A Lebesgue integral over `Fin (n + 1) → X`, computed by integrating over the last coordinate
first. -/
theorem lintegral_pi_fin_succ_snoc {F : (Fin (n + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ x, ∫⁻ t, F (Fin.snoc x t) ∂μ ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have h := measurePreserving_finSnoc μ n
  rw [← h.lintegral_comp hF]
  exact lintegral_prod (fun p : (Fin n → X) × X ↦ F (Fin.snoc p.1 p.2))
    (hF.comp h.measurable).aemeasurable

variable {E : Type*} [NormedAddCommGroup E] {F : (Fin (n + 1) → X) → E}

/-- A function on `Fin (n + 1) → X` is integrable if and only if its composition with
`(t, x) ↦ Fin.cons t x` is integrable for the product measure. -/
theorem integrable_comp_finCons_iff :
    Integrable (fun p : X × (Fin n → X) ↦ F (Fin.cons p.1 p.2))
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) ↔
      Integrable F (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have h := (measurePreserving_finConsEquiv μ n).integrable_comp_emb
    (finConsEquiv X n).measurableEmbedding (g := F)
  simpa only [Function.comp_def, finConsEquiv_apply] using h

/-- A function on `Fin (n + 1) → X` is integrable if and only if its composition with
`(x, t) ↦ Fin.snoc x t` is integrable for the product measure. -/
theorem integrable_comp_finSnoc_iff :
    Integrable (fun p : (Fin n → X) × X ↦ F (Fin.snoc p.1 p.2))
        ((Measure.pi fun _ : Fin n ↦ μ).prod μ) ↔
      Integrable F (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have h := (measurePreserving_finSnocEquiv μ n).integrable_comp_emb
    (finSnocEquiv X n).measurableEmbedding (g := F)
  simpa only [Function.comp_def, finSnocEquiv_apply] using h

variable [NormedSpace ℝ E]

/-- A Bochner integral over `Fin (n + 1) → X` as an integral over `X × (Fin n → X)`. -/
theorem integral_comp_finCons (F : (Fin (n + 1) → X) → E) :
    ∫ p : X × (Fin n → X), F (Fin.cons p.1 p.2) ∂μ.prod (Measure.pi fun _ : Fin n ↦ μ) =
      ∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have h := (measurePreserving_finConsEquiv μ n).integral_comp' F
  simpa only [finConsEquiv_apply] using h

/-- A Bochner integral over `Fin (n + 1) → X` as an integral over `(Fin n → X) × X`. -/
theorem integral_comp_finSnoc (F : (Fin (n + 1) → X) → E) :
    ∫ p : (Fin n → X) × X, F (Fin.snoc p.1 p.2) ∂(Measure.pi fun _ : Fin n ↦ μ).prod μ =
      ∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have h := (measurePreserving_finSnocEquiv μ n).integral_comp' F
  simpa only [finSnocEquiv_apply] using h

/-- A Bochner integral of an integrable function over `Fin (n + 1) → X`, computed by integrating
over the first coordinate last. -/
theorem integral_pi_fin_succ_cons (hF : Integrable F (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ t, ∫ x, F (Fin.cons t x) ∂(Measure.pi fun _ : Fin n ↦ μ) ∂μ := by
  rw [← integral_comp_finCons, integral_prod _ ((integrable_comp_finCons_iff μ n).2 hF)]

/-- A Bochner integral of an integrable function over `Fin (n + 1) → X`, computed by integrating
over the last coordinate first. -/
theorem integral_pi_fin_succ_snoc (hF : Integrable F (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ x, ∫ t, F (Fin.snoc x t) ∂μ ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [← integral_comp_finSnoc, integral_prod _ ((integrable_comp_finSnoc_iff μ n).2 hF)]

end MeasureTheory
