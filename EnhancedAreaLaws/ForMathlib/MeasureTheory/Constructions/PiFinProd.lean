/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Constructions.PiFin

/-!
# Lebesgue integrals of products over finite product spaces

This file contains versions of Tonelli's theorem for `ℝ≥0∞`-valued functions on `Fin n → X` which
are products of functions of one or two coordinates.

## Main statements

* `MeasureTheory.lintegral_fin_nat_prod_eq_prod`: the integral of `∏ i, f i (x i)` is the product
  of the integrals of the functions `f i`.
* `MeasureTheory.lintegral_pi_prod_mul_comp_perm`: the integral of `∏ i, ψ (x i) * χ (x (σ i))`
  for a permutation `σ` is the `n`-th power of the integral of `ψ * χ`.
* `MeasureTheory.lintegral_pi_fin_chain`: the integral of
  `φ (x 0, x (Fin.last _)) * ∏ j, ψ (x j.castSucc) * ψ (x j.succ)` over `Fin (m + 2) → X`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- **Tonelli's theorem** in `n` variables for a product of functions of the coordinates. -/
theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {f : Fin n → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → X, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ∏ i, ∫⁻ t, f i t ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hF : Measurable fun x : Fin (n + 1) → X ↦ ∏ i, f i (x i) :=
      Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
    have hG : Measurable fun x : Fin n → X ↦ ∏ i : Fin n, f i.succ (x i) :=
      Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_pi_fin_succ_cons μ n hF, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, lintegral_const_mul _ hG,
      ih fun i ↦ hf i.succ]
    rw [lintegral_mul_const _ (hf 0)]

/-- The integral of `∏ i, ψ (x i) * χ (x (σ i))` over `Fin n → X`, for a permutation `σ` of the
coordinates, is the `n`-th power of the integral of `ψ * χ`. -/
theorem lintegral_pi_prod_mul_comp_perm {n : ℕ} {ψ χ : X → ℝ≥0∞} (hψ : Measurable ψ)
    (hχ : Measurable χ) (σ : Equiv.Perm (Fin n)) :
    ∫⁻ x : Fin n → X, ∏ i, ψ (x i) * χ (x (σ i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫⁻ t, ψ t * χ t ∂μ) ^ n := by
  have h : ∀ x : Fin n → X, ∏ i, ψ (x i) * χ (x (σ i)) = ∏ i, ψ (x i) * χ (x i) := fun x ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ fun i ↦ χ (x i)]
  simp_rw [h]
  rw [lintegral_fin_nat_prod_eq_prod μ (f := fun _ t ↦ ψ t * χ t) fun _ ↦ hψ.mul hχ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [MeasurableSpace X] in
/-- The value of a chain product at `Fin.cons u y`. -/
theorem chain_prod_cons {M : Type*} [CommMonoid M] {m : ℕ} (ψ : X → M) (u : X)
    (y : Fin (m + 2) → X) :
    ∏ j : Fin (m + 2), ψ ((Fin.cons u y : Fin (m + 3) → X) j.castSucc) *
        ψ ((Fin.cons u y : Fin (m + 3) → X) j.succ) =
      ψ u * ψ (y 0) * ∏ j : Fin (m + 1), ψ (y j.castSucc) * ψ (y j.succ) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

private theorem measurable_chain {φ : X × X → ℝ≥0∞} {ψ : X → ℝ≥0∞} (hφ : Measurable φ)
    (hψ : Measurable ψ) (m : ℕ) :
    Measurable fun x : Fin (m + 2) → X ↦ φ (x 0, x (Fin.last (m + 1))) *
      ∏ j : Fin (m + 1), ψ (x j.castSucc) * ψ (x j.succ) :=
  (hφ.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
    (Finset.measurable_prod _ fun _ _ ↦ (hψ.comp (measurable_pi_apply _)).mul
      (hψ.comp (measurable_pi_apply _)))

/-- The integral over `Fin (m + 2) → X` of a function of the first and the last coordinate times
the chain product `∏ j, ψ (x j) * ψ (x (j + 1))`: every interior coordinate contributes a factor
`∫ ψ ^ 2`. -/
theorem lintegral_pi_fin_chain {φ : X × X → ℝ≥0∞} {ψ : X → ℝ≥0∞} (hφ : Measurable φ)
    (hψ : Measurable ψ) (m : ℕ) :
    ∫⁻ x : Fin (m + 2) → X, φ (x 0, x (Fin.last (m + 1))) *
        ∏ j : Fin (m + 1), ψ (x j.castSucc) * ψ (x j.succ)
        ∂(Measure.pi fun _ : Fin (m + 2) ↦ μ) =
      (∫⁻ t, ψ t ^ 2 ∂μ) ^ m * ∫⁻ u, ∫⁻ v, φ (u, v) * ψ u * ψ v ∂μ ∂μ := by
  induction m generalizing φ with
  | zero =>
    have hG : Measurable fun p : X × X ↦ φ p * ψ p.1 * ψ p.2 :=
      (hφ.mul (hψ.comp measurable_fst)).mul (hψ.comp measurable_snd)
    have h := (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).lintegral_comp hG
    rw [lintegral_prod _ hG.aemeasurable] at h
    rw [pow_zero, one_mul, ← h]
    refine lintegral_congr fun x ↦ ?_
    simp [Fin.last, mul_assoc]
  | succ m ih =>
    rw [lintegral_pi_fin_succ_cons μ (m + 2) (measurable_chain hφ hψ (m + 1))]
    have key : ∀ u : X, ∫⁻ y : Fin (m + 2) → X,
        φ ((Fin.cons u y : Fin (m + 3) → X) 0, (Fin.cons u y : Fin (m + 3) → X)
          (Fin.last (m + 2))) *
          ∏ j : Fin (m + 2), ψ ((Fin.cons u y : Fin (m + 3) → X) j.castSucc) *
            ψ ((Fin.cons u y : Fin (m + 3) → X) j.succ)
          ∂(Measure.pi fun _ : Fin (m + 2) ↦ μ) =
        ψ u * ((∫⁻ t, ψ t ^ 2 ∂μ) ^ (m + 1) * ∫⁻ v, φ (u, v) * ψ v ∂μ) := fun u ↦ by
      have hφu : Measurable fun p : X × X ↦ φ (u, p.2) * ψ p.1 :=
        (hφ.comp (measurable_const.prodMk measurable_snd)).mul (hψ.comp measurable_fst)
      have hv : Measurable fun v : X ↦ φ (u, v) * ψ v :=
        (hφ.comp (measurable_const.prodMk measurable_id)).mul hψ
      have h1 : ∀ y : Fin (m + 2) → X,
          φ ((Fin.cons u y : Fin (m + 3) → X) 0, (Fin.cons u y : Fin (m + 3) → X)
            (Fin.last (m + 2))) *
            ∏ j : Fin (m + 2), ψ ((Fin.cons u y : Fin (m + 3) → X) j.castSucc) *
              ψ ((Fin.cons u y : Fin (m + 3) → X) j.succ) =
          ψ u * (φ (u, y (Fin.last (m + 1))) * ψ (y 0) *
            ∏ j : Fin (m + 1), ψ (y j.castSucc) * ψ (y j.succ)) := fun y ↦ by
        rw [chain_prod_cons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
        ring
      have h2 : ∀ a : X, ∫⁻ b, φ (u, b) * ψ a * ψ a * ψ b ∂μ =
          ψ a ^ 2 * ∫⁻ b, φ (u, b) * ψ b ∂μ := fun a ↦ by
        rw [← lintegral_const_mul _ hv]
        exact lintegral_congr fun b ↦ by ring
      simp_rw [h1]
      rw [lintegral_const_mul _ (measurable_chain hφu hψ m), ih hφu]
      simp_rw [h2]
      rw [lintegral_mul_const _ (hψ.pow_const 2), pow_succ, mul_assoc]
    simp_rw [key]
    have h3 : ∀ u : X, ψ u * ((∫⁻ t, ψ t ^ 2 ∂μ) ^ (m + 1) * ∫⁻ v, φ (u, v) * ψ v ∂μ) =
        (∫⁻ t, ψ t ^ 2 ∂μ) ^ (m + 1) * ∫⁻ v, φ (u, v) * ψ u * ψ v ∂μ := fun u ↦ by
      have hv : Measurable fun v : X ↦ φ (u, v) * ψ v :=
        (hφ.comp (measurable_const.prodMk measurable_id)).mul hψ
      have h4 : ∫⁻ v, φ (u, v) * ψ u * ψ v ∂μ = ψ u * ∫⁻ v, φ (u, v) * ψ v ∂μ := by
        rw [← lintegral_const_mul _ hv]
        exact lintegral_congr fun v ↦ by ring
      rw [h4]
      ring
    simp_rw [h3]
    have hI' : Measurable fun u : X ↦ ∫⁻ v, φ (u, v) * ψ u * ψ v ∂μ :=
      Measurable.lintegral_prod_right' (f := fun p : X × X ↦ φ p * ψ p.1 * ψ p.2)
        ((hφ.mul (hψ.comp measurable_fst)).mul (hψ.comp measurable_snd))
    rw [lintegral_const_mul _ hI']

end MeasureTheory
