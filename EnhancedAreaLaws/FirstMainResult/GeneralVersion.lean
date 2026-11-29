/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Closing
public import EnhancedAreaLaws.FirstMainResult.Scaling
public import EnhancedAreaLaws.FirstMainResult.TraceClass
public import EnhancedAreaLaws.FirstMainResult.TraceFormula
public import EnhancedAreaLaws.MainResults.TestFunctionShift

/-!
# The first main result, conditionally (thesis, Section 4.5)

This file proves the first main result of the thesis, Theorem 3.1.1, and its dimensionless
version, Theorem 3.1.3, from three inputs which enter as hypotheses:

* Theorem 4.2.1 (`EnhancedAreaLaws.PolynomialAsymptotics β`) and Theorem 4.3.1
  (`EnhancedAreaLaws.SchattenBound β`) for the dilated sets `βΓ`;
* the area-law bound of Leschke, Sobolev and Spitzer
  (`EnhancedAreaLaws.LowestLandauLevelAreaLawBound`).

Theorem 3.1.3 only needs the first two inputs for `β = 1`. Theorem 3.1.1 needs them for all
`β > 0`, namely for `β = κ / √B`; see the remark at the end of Section 4.5 of the thesis. The
trace class property in the statements is Remark 3.1.2 (i); it holds for every `L` and is taken
from `EnhancedAreaLaws.FirstMainResult.TraceClass`.

The two theorems are proved in `EnhancedAreaLaws.FirstMainResult.PolynomialAsymptotics` and
`EnhancedAreaLaws.FirstMainResult.SchattenBound`, and the resulting versions of the main results,
with the results from the literature as their only hypotheses, are in
`EnhancedAreaLaws.FirstMainResult.MainTheorem`.

## Main statements

* `EnhancedAreaLaws.isLittleO_eigenvalueSum_boxOperator_sub`: the dimensionless two-term
  asymptotics (4.172) for arbitrary test functions.
* `EnhancedAreaLaws.szegoAsymptoticsDimensionless_of_polynomialAsymptotics`: Theorem 3.1.3.
* `EnhancedAreaLaws.szegoAsymptotics_of_polynomialAsymptotics`: Theorem 3.1.1.
* `EnhancedAreaLaws.enhancedAreaLaw_of_polynomialAsymptotics`: the enhanced area law (3.7) for the
  entanglement entropies.
-/

public section

open MeasureTheory Set Filter Asymptotics Module End
open scoped ENNReal NNReal Real

namespace EnhancedAreaLaws

/-- The dimensionless two-term asymptotics for the set `βΓ`, equation (4.172). -/
theorem isLittleO_eigenvalueSum_boxOperator_sub {β : ℝ} (hβ : 0 < β)
    (hpoly : PolynomialAsymptotics β) (hS : SchattenBound β)
    (hLSS : LowestLandauLevelAreaLawBound) {h : ℝ → ℂ} (hh : IsTestFunction h) :
    (∀ l : ℝ, 2 ≤ l → EigenvalueSummable
      (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l) h) ∧
    (fun l : ℝ ↦ (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
        l).eigenvalueSum h -
      ((π : ℂ)⁻¹ * h 1 * l ^ 2 + asymptoticCoeff h / β * (l * Real.log l))) =o[atTop]
      fun l : ℝ ↦ l * Real.log l := by
  obtain ⟨hsumm, hO⟩ := isLittleO_eigenvalueSum_boxOperator hβ hpoly hS hLSS
    hh.sub_mul_apply_one (sub_mul_apply_one_apply_one h)
  rw [asymptoticCoeff_sub_mul_apply_one] at hO
  -- the eigenvalue sum of `h` in terms of the one of `h̃`
  have hdecomp : ∀ l : ℝ, 2 ≤ l →
      EigenvalueSummable (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l) h ∧
      (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l).eigenvalueSum h =
        (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l).eigenvalueSum
          (fun t ↦ h t - t * h 1) + ((l ^ 2 / π : ℝ) : ℂ) * h 1 := by
    intro l hl
    obtain ⟨hid, hid'⟩ := eigenvalueSum_id_boxOperator_dilate_bandSet hβ.ne' (l := l) (by linarith)
    have h2 := hsumm l hl
    rw [EigenvalueSummable] at h2
    have hpt : ∀ μ : ℝ, finrank ℂ (eigenspace
        (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l :
          End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) • h μ =
        finrank ℂ (eigenspace
          (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l :
            End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) • (h μ - μ * h 1) +
          finrank ℂ (eigenspace
            (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet) l :
              End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) • (μ : ℂ) * h 1 := fun μ ↦ by
      rw [smul_mul_assoc, ← smul_add, sub_add_cancel]
    refine ⟨(h2.add (hid.mul_right (h 1))).congr fun μ ↦ (hpt μ).symm, ?_⟩
    have h3 : (boxOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
        l).eigenvalueSum h = _ := tsum_congr hpt
    rw [h3, h2.tsum_add (hid.mul_right (h 1)), tsum_mul_right]
    congr 1
    rw [← hid']
    rfl
  refine ⟨fun l hl ↦ (hdecomp l hl).1, ?_⟩
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with l hl
  rw [(hdecomp l hl).2]
  push_cast
  ring

/-- The asymptotics of Theorem 3.1.1 for fixed `B` and `κ`, given Theorem 4.2.1 and Theorem 4.3.1
for all dilates `βΓ` and the area-law bound of Leschke, Sobolev and Spitzer. The proof uses the
scaling relation (4.171) to pass to `B = 1` and the set `(κ / √B) Γ`. -/
theorem isLittleO_eigenvalueSum_boxOperator_general
    (H : ∀ β : ℝ, 0 < β → PolynomialAsymptotics β ∧ SchattenBound β)
    (hLSS : LowestLandauLevelAreaLawBound) {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) {h : ℝ → ℂ}
    (hh : IsTestFunction h) :
    (∀ L : ℝ, EigenvalueSummable
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L) h) ∧
    (fun L : ℝ ↦ (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L).eigenvalueSum h -
      ((π : ℂ)⁻¹ * h 1 * B * L ^ 2 +
        asymptoticCoeff h * (B / κ) * (L * Real.log (√B * L)))) =o[atTop]
      fun L : ℝ ↦ √B * L * Real.log (√B * L) := by
  have hsB : 0 < √B := Real.sqrt_pos.mpr hB
  have hβ : 0 < κ / √B := div_pos hκ hsB
  obtain ⟨-, hO⟩ := isLittleO_eigenvalueSum_boxOperator_sub hβ (H _ hβ).1 (H _ hβ).2 hLSS hh
  have htend : Tendsto (fun L : ℝ ↦ √B * L) atTop atTop :=
    tendsto_id.const_mul_atTop hsB
  refine ⟨fun L ↦ hLSS.eigenvalueSummable_boxOperator hB _ L hh, ?_⟩
  · have h2 := hO.comp_tendsto htend
    refine (h2.congr (fun L ↦ ?_) fun L ↦ ?_)
    · simp only [Function.comp_apply]
      rw [eigenvalueSum_boxOperator_dilate_scaling hB κ measurableSet_bandSet L h]
      have h3 : ((√B : ℝ) : ℂ) ^ 2 = (B : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hB.le]
      have h4 : ((√B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsB.ne'
      have h5 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      push_cast
      field_simp
      linear_combination
        (-(h 1 * (L : ℂ) ^ 2 * κ + asymptoticCoeff h * L * Real.log (√B * L) * π)) * h3
    · rfl

theorem dilate_one (Γ : Set ℝ) : dilate 1 Γ = Γ := by
  ext x
  simp [dilate]

theorem boxOperator_congr {B : ℝ} (hB : 0 < B) {Γ Γ' : Set ℝ} (h : Γ = Γ')
    (hΓ : MeasurableSet Γ) (hΓ' : MeasurableSet Γ') (L : ℝ) :
    boxOperator hB hΓ L = boxOperator hB hΓ' L := by
  subst h
  rfl

/-- **Theorem 3.1.3**, given Theorem 4.2.1 and Theorem 4.3.1 for the set `Γ` and the area-law
bound of Leschke, Sobolev and Spitzer. -/
theorem szegoAsymptoticsDimensionless_of_polynomialAsymptotics (hpoly : PolynomialAsymptotics 1)
    (hS : SchattenBound 1) (hLSS : LowestLandauLevelAreaLawBound) :
    SzegoAsymptoticsDimensionless := by
  intro h hh h1
  obtain ⟨-, hO⟩ := isLittleO_eigenvalueSum_boxOperator one_pos hpoly hS hLSS hh h1
  have hop : ∀ l : ℝ, boxOperator one_pos (measurableSet_dilate 1 measurableSet_bandSet) l =
      boxOperator one_pos measurableSet_bandSet l := fun l ↦
    boxOperator_congr one_pos (dilate_one bandSet) _ _ l
  refine ⟨fun l ↦ hLSS.eigenvalueSummable_boxOperator one_pos measurableSet_bandSet l hh, ?_⟩
  simpa only [hop, Complex.ofReal_one, div_one] using hO

/-- **Theorem 3.1.1**, given Theorem 4.2.1 and Theorem 4.3.1 for all dilates `βΓ` and the
area-law bound of Leschke, Sobolev and Spitzer. -/
theorem szegoAsymptotics_of_polynomialAsymptotics
    (H : ∀ β : ℝ, 0 < β → PolynomialAsymptotics β ∧ SchattenBound β)
    (hLSS : LowestLandauLevelAreaLawBound) : SzegoAsymptotics :=
  fun _ _ hB hκ _ hh ↦ isLittleO_eigenvalueSum_boxOperator_general H hLSS hB hκ hh

/-- **The enhanced area law (3.7)** for the entanglement entropies, given Theorem 4.2.1 and
Theorem 4.3.1 for all dilates `βΓ` and the area-law bound of Leschke, Sobolev and Spitzer. -/
theorem enhancedAreaLaw_of_polynomialAsymptotics
    (H : ∀ β : ℝ, 0 < β → PolynomialAsymptotics β ∧ SchattenBound β)
    (hLSS : LowestLandauLevelAreaLawBound) : EnhancedAreaLaw :=
  (szegoAsymptotics_of_polynomialAsymptotics H hLSS).enhancedAreaLaw

end EnhancedAreaLaws
