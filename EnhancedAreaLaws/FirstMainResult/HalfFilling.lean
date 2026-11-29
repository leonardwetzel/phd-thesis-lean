/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicator
public import EnhancedAreaLaws.MainResults.Statements

/-!
# The set `Γ` covers half of the line (thesis, equation (4.177))

The set `Γ = ⋃ n, [2n, 2n + 1]` and its reflection `-Γ` cover the real line and intersect only in
the integers. Hence the integral of an even function over `Γ`, or over a dilate `βΓ`, is half of
its integral over the line. For the function `f_l` this is equation (4.177) of the thesis, which
expresses that the lowest Landau level is half filled.

## Main statements

* `EnhancedAreaLaws.two_mul_setIntegral_eq_integral_of_even`: for an even integrable function `f`
  and a measurable set `S` with `S ∪ -S = ℝ` and `S ∩ -S` a null set, `2 ∫_S f = ∫ f`.
* `EnhancedAreaLaws.two_mul_setIntegral_dilate_bandSet`: the case `S = βΓ`.
* `EnhancedAreaLaws.setIntegral_dilate_bandSet_smoothedIndicator`: `∫_{βΓ} f_l = l`.
-/

public section

open MeasureTheory Set

namespace EnhancedAreaLaws

/-- For an even integrable function `f` and a measurable set `S` such that `S` and `-S` cover the
line and intersect in a null set, the integral of `f` over `S` is half of the integral of `f`. -/
theorem two_mul_setIntegral_eq_integral_of_even {S : Set ℝ} (hS : MeasurableSet S)
    (hcover : ∀ x, x ∈ S ∨ -x ∈ S) (hnull : volume (S ∩ Neg.neg ⁻¹' S) = 0) {f : ℝ → ℝ}
    (hf : Integrable f) (heven : ∀ x, f (-x) = f x) :
    2 * ∫ x in S, f x = ∫ x, f x := by
  have hT : MeasurableSet (Neg.neg ⁻¹' S) := measurable_neg hS
  have h1 : ∫ x in Neg.neg ⁻¹' S, f x = ∫ x in S, f x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f S
    simpa only [heven] using h
  have h2 : S ∪ Neg.neg ⁻¹' S = univ := eq_univ_of_forall fun x ↦ hcover x
  have h3 := setIntegral_union₀ (show AEDisjoint volume S (Neg.neg ⁻¹' S) from hnull)
    hT.nullMeasurableSet hf.integrableOn hf.integrableOn
  rw [h2, setIntegral_univ, h1] at h3
  rw [h3, two_mul]

theorem mem_bandSet_or_neg_mem_bandSet (x : ℝ) : x ∈ bandSet ∨ -x ∈ bandSet := by
  simp only [mem_bandSet]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' ⌊x⌋
  · refine Or.inl ⟨m, ?_, ?_⟩
    · have h := Int.floor_le x
      rw [hm] at h
      exact_mod_cast h
    · have h := (Int.lt_floor_add_one x).le
      rw [hm] at h
      exact_mod_cast h
  · refine Or.inr ⟨-m - 1, ?_, ?_⟩
    · have h := (Int.lt_floor_add_one x).le
      rw [hm] at h
      push_cast at h ⊢
      linarith
    · have h := Int.floor_le x
      rw [hm] at h
      push_cast at h ⊢
      linarith

theorem bandSet_inter_neg_subset : bandSet ∩ Neg.neg ⁻¹' bandSet ⊆ range ((↑) : ℤ → ℝ) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨n, hn₁, hn₂⟩ := mem_bandSet.mp hx
  obtain ⟨m, hm₁, hm₂⟩ := mem_bandSet.mp hx'
  have h1 : (n : ℝ) ≤ -m := by linarith
  have h2 : (-m : ℝ) ≤ n + 1 := by linarith
  have h1' : n ≤ -m := by exact_mod_cast h1
  have h2' : -m ≤ n + 1 := by exact_mod_cast h2
  obtain h | h : -m = n ∨ -m = n + 1 := by omega
  · refine ⟨2 * n, ?_⟩
    have h' : (-m : ℝ) = n := by exact_mod_cast h
    push_cast
    linarith
  · refine ⟨2 * n + 1, ?_⟩
    have h' : (-m : ℝ) = n + 1 := by exact_mod_cast h
    push_cast
    linarith

theorem volume_bandSet_inter_neg : volume (bandSet ∩ Neg.neg ⁻¹' bandSet) = 0 :=
  measure_mono_null bandSet_inter_neg_subset ((countable_range _).measure_zero _)

/-- The integral of an even function over a dilate `βΓ` of the set `Γ` is half of its integral
over the line. -/
theorem two_mul_setIntegral_dilate_bandSet {β : ℝ} (hβ : β ≠ 0) {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) : 2 * ∫ x in dilate β bandSet, f x = ∫ x, f x := by
  refine two_mul_setIntegral_eq_integral_of_even (measurableSet_dilate β measurableSet_bandSet)
    (fun x ↦ ?_) ?_ hf heven
  · have h := mem_bandSet_or_neg_mem_bandSet (β⁻¹ * x)
    rwa [← mul_neg] at h
  · have h : dilate β bandSet ∩ Neg.neg ⁻¹' dilate β bandSet =
        (fun x ↦ β⁻¹ * x) ⁻¹' (bandSet ∩ Neg.neg ⁻¹' bandSet) := by
      ext x
      simp [dilate, mul_neg]
    rw [h, Real.volume_preimage_mul_left (inv_ne_zero hβ), volume_bandSet_inter_neg, mul_zero]

/-- **Equation (4.177)**: the integral of `f_l` over `βΓ` is `l`, half of its integral over the
line. -/
theorem setIntegral_dilate_bandSet_smoothedIndicator {β : ℝ} (hβ : β ≠ 0) (l : ℝ) :
    ∫ x in dilate β bandSet, smoothedIndicator l x = l := by
  have h := two_mul_setIntegral_dilate_bandSet hβ (integrable_smoothedIndicator l)
    (smoothedIndicator_neg_right l)
  rw [integral_smoothedIndicator] at h
  linarith

end EnhancedAreaLaws
