/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Closing
public import EnhancedAreaLaws.FirstMainResult.Scaling
public import EnhancedAreaLaws.FirstMainResult.TraceDefect
public import EnhancedAreaLaws.MainResults.TestFunctionShift

/-!
# The trace class property for every `L` (thesis, Remark 3.1.2 (i))

Remark 3.1.2 (i) of the thesis asserts that all operators `h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²})`
with a test function `h ∈ ℍ` are trace class. The estimates of Chapter 4 give this for
`√B L ≥ 2`. This file proves the remark for every `L`, given the area-law bound of Leschke,
Sobolev and Spitzer; this is the trace class property in the formal statements of Theorem 3.1.1
and Theorem 3.1.3. No property of the set `Γ` is used: the statement holds for every measurable
set of momenta.

The argument is the following. For `l ≥ 1` the operator `T_l` belongs to every Schatten class,
with `‖T_l‖_q ^ q ≤ C l²`: by Lemma 1 of the erratum, `‖T_l - T_l²‖_r ^ r ≤ C l`, and
`‖T_l‖_r ^ r ≤ ‖T_l - T_l²‖_r ^ r + ‖T_l‖_{2r} ^ (2r)`, so that the exponent can be doubled until
it exceeds `1`, where `‖T_l‖_r ^ r ≤ tr T_l = 2 l² / π`. The Schatten norms of `T_l` are monotone
in `l`, because `W_l = 1_{[-l,l]²} W_l'` for `l ≤ l'` and `T_l = W_l† W_l`. Hence `T_l` belongs to
every Schatten class for every `l`, and then so do `1_{Γᶜ} T_l 1_Γ` and `T_l - T_l²`. By equation
(E20) of the erratum the sum of `(μ (1 - μ)) ^ r` over the eigenvalues `μ` of `1_Γ T_l 1_Γ` is
finite for every `r ∈ (0, 1]`, which gives the trace class property for test functions vanishing
at `1`. The general case follows because `1_Λ P_Γ 1_Λ` is trace class.

## Main statements

* `LowestLandauLevelAreaLawBound.exists_forall_eSchattenNorm_momentumBoxOperator_rpow_le`:
  the bound `‖T_l‖_q ^ q ≤ C l²` for every `q > 0` and `l ≥ 1`. It is also used in the proof of
  Theorem 4.3.1 for the dilates `βΓ` with `β < 1 / 2`.
* `EnhancedAreaLaws.eSchattenNorm_momentumBoxOperator_mono`: the Schatten norms of `T_l` are
  monotone in `l`.
* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound.eSchattenNorm_momentumBoxOperator_ne_top`:
  `T_l` belongs to every Schatten class.
* `EnhancedAreaLaws.LowestLandauLevelAreaLawBound.eigenvalueSummable_boxOperator`:
  Remark 3.1.2 (i), for every measurable set `Γ`, every `B > 0` and every `L`.
-/

public section

open MeasureTheory Set Module End
open scoped ENNReal NNReal Real InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

/-! ### A crude bound for the Schatten quasi-norms of `T_l` -/

section Crude

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a compact positive contraction `A` and `0 < r ≤ 1`,
`‖A‖_r ^ r ≤ ‖A - A²‖_r ^ r + ‖A‖_{2r} ^ (2r)`: the eigenvalues `t ∈ [0, 1]` satisfy
`t ^ r ≤ (t (1 - t)) ^ r + t ^ (2r)`. -/
theorem _root_.ContinuousLinearMap.IsPositive.eSchattenNorm_rpow_le_sub_add {A : H →L[ℂ] H}
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hA1 : ‖A‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    A.eSchattenNorm (ENNReal.ofReal r) ^ r ≤
      (A - A ∘L A).eSchattenNorm (ENNReal.ofReal r) ^ r +
        A.eSchattenNorm (ENNReal.ofReal (2 * r)) ^ (2 * r) := by
  have hp₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hp₀' : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h1 := ContinuousLinearMap.eSchattenNorm_rpow_eq_eigenvalueSum hA.isSelfAdjoint hc hp₀
    ENNReal.ofReal_ne_top
  have h2 := ContinuousLinearMap.eSchattenNorm_rpow_eq_eigenvalueSum hA.isSelfAdjoint hc hp₀'
    ENNReal.ofReal_ne_top
  have h3 := ContinuousLinearMap.eSchattenNorm_rpow_eq_eigenvalueSum_of_apply_eq
    hA.isSelfAdjoint hc (B := A - A ∘L A) (g := fun μ : ℝ ↦ ((μ * (1 - μ) : ℝ) : ℂ)) (by simp)
    (fun x μ hx ↦ by
      have hg : ((μ * (1 - μ) : ℝ) : ℂ) = (μ : ℂ) - (μ : ℂ) * (μ : ℂ) := by
        push_cast
        ring
      rw [sub_apply, ContinuousLinearMap.comp_apply, hx, map_smul, hx, smul_smul, ← sub_smul,
        hg]
      rfl)
    hp₀ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h1 h3
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  rw [h1, h2, h3, ← ContinuousLinearMap.eigenvalueSum_add]
  refine ContinuousLinearMap.eigenvalueSum_mono fun μ hμ ↦ ?_
  obtain ⟨h0, h1'⟩ := hA.eigenvalue_mem_Icc_of_norm_le hA1 hμ
  have h0' : 0 ≤ μ * (1 - μ) := mul_nonneg h0 (sub_nonneg.2 h1')
  change ‖μ‖ₑ ^ r ≤ ‖((μ * (1 - μ) : ℝ) : ℂ)‖ₑ ^ r + ‖μ‖ₑ ^ (2 * r)
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg h0', ENNReal.ofReal_rpow_of_nonneg h0 hr.le,
    ENNReal.ofReal_rpow_of_nonneg h0' hr.le, ENNReal.ofReal_rpow_of_nonneg h0 (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμr : 0 ≤ μ ^ r := Real.rpow_nonneg h0 r
  have h4 : 1 - μ ^ r ≤ (1 - μ) ^ r := by
    have h5 : μ ≤ μ ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' h0 h1' hr.le hr1
    have h6 : 1 - μ ≤ (1 - μ) ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.2 h1') (by linarith) hr.le hr1
    linarith
  calc μ ^ r = μ ^ r * (1 - μ ^ r) + μ ^ r * μ ^ r := by ring
    _ ≤ μ ^ r * (1 - μ) ^ r + μ ^ r * μ ^ r := by gcongr
    _ = (μ * (1 - μ)) ^ r + μ ^ (2 * r) := by
        rw [Real.mul_rpow h0 (sub_nonneg.2 h1'), two_mul, Real.rpow_add' h0 (by positivity)]

end Crude

/-- For exponents `r ≥ 1`, `‖T_l‖_r ^ r ≤ ‖T_l‖_1 = 2 l² / π`. -/
theorem eSchattenNorm_rpow_momentumBoxOperator_le_of_one_le {l r : ℝ} (hl : 0 ≤ l) (hr : 1 ≤ r) :
    (momentumBoxOperator one_pos l).eSchattenNorm (ENNReal.ofReal r) ^ r ≤
      ENNReal.ofReal (2 / π * l ^ 2) := by
  have h1 := ContinuousLinearMap.eSchattenNorm_rpow_le_eSchattenNorm_rpow
    (norm_momentumBoxOperator_le one_pos l) (p := 1) (q := ENNReal.ofReal r) one_ne_zero
    (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one, ENNReal.rpow_one,
    eSchattenNorm_one_momentumBoxOperator hl] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

/-- A crude bound for the Schatten quasi-norms of `T_l`, given the area-law bound of Leschke,
Sobolev and Spitzer: `‖T_l‖_q ^ q ≤ C l²` for all `q > 0` and `l ≥ 1`. It follows from Lemma 1 of
the erratum (`‖T_l - T_l²‖_r ^ r ≤ C l`) and `‖T_l‖_r ^ r ≤ ‖T_l - T_l²‖_r ^ r + ‖T_l‖_{2r} ^ (2r)`
by doubling the exponent until it exceeds `1`. -/
theorem LowestLandauLevelAreaLawBound.exists_forall_eSchattenNorm_momentumBoxOperator_rpow_le
    (h : LowestLandauLevelAreaLawBound) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      (momentumBoxOperator one_pos l).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * l ^ 2) := by
  have key : ∀ k : ℕ, ∀ r : ℝ, 0 < r → 1 ≤ 2 ^ k * r → ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      (momentumBoxOperator one_pos l).eSchattenNorm (ENNReal.ofReal r) ^ r ≤
        ENNReal.ofReal (C * l ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro r hr hr1
      rw [pow_zero, one_mul] at hr1
      exact ⟨2 / π, by positivity, fun l hl ↦
        eSchattenNorm_rpow_momentumBoxOperator_le_of_one_le (by linarith) hr1⟩
    | succ k ih =>
      intro r hr hr1
      obtain hr' | hr' := le_or_gt 1 r
      · exact ⟨2 / π, by positivity, fun l hl ↦
          eSchattenNorm_rpow_momentumBoxOperator_le_of_one_le (by linarith) hr'⟩
      obtain ⟨C', hC'0, hC'⟩ := ih (2 * r) (by positivity)
        (by rw [← mul_assoc, ← pow_succ]; exact hr1)
      obtain ⟨C₀, hC₀⟩ := h.exists_forall_eSchattenNorm_sub_le hr
      refine ⟨C₀ + C', by positivity, fun l hl ↦ ?_⟩
      have hT := (isPositive_momentumBoxOperator one_pos l).eSchattenNorm_rpow_le_sub_add
        (isCompactOperator_momentumBoxOperator one_pos l) (norm_momentumBoxOperator_le one_pos l)
        hr hr'.le
      refine hT.trans ((add_le_add (hC₀ l hl) (hC' l hl)).trans ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hl2 : l ≤ l ^ 2 := by nlinarith
      nlinarith [NNReal.coe_nonneg C₀]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / q) one_lt_two
  obtain ⟨C, -, hC⟩ := key k q hq (by rw [div_lt_iff₀ hq] at hk; exact hk.le)
  exact ⟨C, hC⟩

/-! ### The Schatten norms of `T_l` for every `l` -/

/-- The Schatten norms of `T_l` are monotone in `l`. -/
theorem eSchattenNorm_momentumBoxOperator_mono {B : ℝ} (hB : 0 < B) {l l' : ℝ} (hl : l ≤ l')
    (p : ℝ≥0∞) :
    (momentumBoxOperator hB l).eSchattenNorm p ≤ (momentumBoxOperator hB l').eSchattenNorm p := by
  have hbox : box l ∩ box l' = box l :=
    inter_eq_left.mpr (prod_mono (Icc_subset_Icc (neg_le_neg hl) hl)
      (Icc_subset_Icc (neg_le_neg hl) hl))
  have hind : (Lp.indicatorCLM ℂ 2 (volume : Measure (ℝ × ℝ)) (measurableSet_box l) :
      Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_box l') =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_box l) := by
    rw [Lp.indicatorCLM_comp_indicatorCLM]
    congr 1
  have hW : boxCutoff hB l =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_box l) ∘L boxCutoff hB l' := by
    rw [boxCutoff, boxCutoff, ← ContinuousLinearMap.comp_assoc, hind]
  have h1 : ‖(Lp.indicatorCLM ℂ 2 volume (measurableSet_box l) :
      Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2)
      (μ := (volume : Measure (ℝ × ℝ))) ℂ (measurableSet_box l))
  rw [← adjoint_boxCutoff_comp, ← adjoint_boxCutoff_comp,
    ContinuousLinearMap.eSchattenNorm_adjoint_comp_self,
    ContinuousLinearMap.eSchattenNorm_adjoint_comp_self]
  refine pow_le_pow_left' ?_ 2
  rw [hW]
  exact (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ _).trans (mul_le_of_le_one_left' h1)

/-- Given the area-law bound of Leschke, Sobolev and Spitzer, the operator `T_l` belongs to every
Schatten class, for every `l`. -/
theorem LowestLandauLevelAreaLawBound.eSchattenNorm_momentumBoxOperator_ne_top
    (h : LowestLandauLevelAreaLawBound) {q : ℝ} (hq : 0 < q) (l : ℝ) :
    (momentumBoxOperator one_pos l).eSchattenNorm (ENNReal.ofReal q) ≠ ∞ := by
  obtain ⟨C, hC⟩ := h.exists_forall_eSchattenNorm_momentumBoxOperator_rpow_le hq
  have key : (momentumBoxOperator one_pos (max l 1)).eSchattenNorm (ENNReal.ofReal q) ≠ ∞ := by
    intro htop
    have h1 := hC (max l 1) (le_max_right _ _)
    rw [htop, ENNReal.top_rpow_of_pos hq] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
  exact ne_top_of_le_ne_top key
    (eSchattenNorm_momentumBoxOperator_mono one_pos (le_max_left _ _) _)

/-! ### Remark 3.1.2 (i) -/

/-- Given the area-law bound of Leschke, Sobolev and Spitzer, the sum of `(μ (1 - μ)) ^ r` over
the eigenvalues `μ` of `A_l = 1_Γ T_l 1_Γ` is finite, for every measurable set `Γ`, every `l` and
every `0 < r ≤ 1`. -/
theorem LowestLandauLevelAreaLawBound.eigenvalueSum_bandOperator_rpow_ne_top
    (h : LowestLandauLevelAreaLawBound) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (l : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    (bandOperator one_pos hΓ l).eigenvalueSum (fun t ↦ ENNReal.ofReal ((t * (1 - t)) ^ r)) ≠
      ∞ := by
  have hΓ1 : ∀ {s : Set ℝ} (hs : MeasurableSet s), ‖(Lp.indicatorCLM ℂ 2 volume hs :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ₑ ≤ 1 := fun hs ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      (Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hs)
  have hT := h.eSchattenNorm_momentumBoxOperator_ne_top hr l
  have hT2 := h.eSchattenNorm_momentumBoxOperator_ne_top (q := 2 * r) (by positivity) l
  rw [eigenvalueSum_bandOperator_rpow' one_pos hΓ l hr]
  refine ne_top_of_le_ne_top ?_ (eSchattenNorm_bandOperator_sub_rpow_le one_pos hΓ l hr hr1)
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_,
    ENNReal.rpow_ne_top_of_nonneg hr.le ?_⟩
  · -- `1_{Γᶜ} T_l 1_Γ`
    refine ne_top_of_le_ne_top hT2 ?_
    rw [bandBoundaryOperator]
    refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ _).trans ?_
    refine (mul_le_of_le_one_left' (hΓ1 hΓ.compl)).trans ?_
    exact (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ _).trans
      (mul_le_of_le_one_right' (hΓ1 hΓ))
  · -- `T_l - T_l² = T_l (1 - T_l)`
    have hfact : momentumBoxOperator one_pos l -
        momentumBoxOperator one_pos l ∘L momentumBoxOperator one_pos l =
        momentumBoxOperator one_pos l ∘L (1 - momentumBoxOperator one_pos l) := by
      ext1 x
      simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub]
    rw [hfact]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hT eNorm_ne_top)
      (ContinuousLinearMap.eSchattenNorm_comp_le_right _ _ _)

/-- Given the area-law bound of Leschke, Sobolev and Spitzer: for `B = 1`, every measurable set
`Γ`, every `l` and every test function `h` with `h 1 = 0` the operator `h(1_Λ P_Γ 1_Λ)`,
`Λ = [-l, l]²`, is trace class. -/
theorem LowestLandauLevelAreaLawBound.eigenvalueSummable_boxOperator_of_apply_one_eq_zero
    (hLSS : LowestLandauLevelAreaLawBound) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (l : ℝ)
    {h : ℝ → ℂ} (hh : IsTestFunction h) (h1 : h 1 = 0) :
    EigenvalueSummable (boxOperator one_pos hΓ l) h := by
  have h2 : EigenvalueSummable (bandOperator one_pos hΓ l) h :=
    eigenvalueSummable_of_isTestFunction
      (fun μ hμ ↦ eigenvalue_bandOperator_mem_Icc one_pos hΓ l hμ)
      (fun r hr hr2 ↦ hLSS.eigenvalueSum_bandOperator_rpow_ne_top hΓ l hr (by linarith)) hh h1
  rw [EigenvalueSummable, ← adjoint_boxIntertwiner_comp] at h2
  rw [EigenvalueSummable, ← boxIntertwiner_comp_adjoint]
  exact (ContinuousLinearMap.summable_finrank_eigenspace_smul_comp_comm _ _ hh.map_zero).mp h2

/-- Given the area-law bound of Leschke, Sobolev and Spitzer: for `B = 1`, every measurable set
`Γ`, every `l` and every test function `h` the operator `h(1_Λ P_Γ 1_Λ)`, `Λ = [-l, l]²`, is trace
class. -/
theorem LowestLandauLevelAreaLawBound.eigenvalueSummable_boxOperator_one
    (hLSS : LowestLandauLevelAreaLawBound) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (l : ℝ)
    {h : ℝ → ℂ} (hh : IsTestFunction h) : EigenvalueSummable (boxOperator one_pos hΓ l) h := by
  have h2 := hLSS.eigenvalueSummable_boxOperator_of_apply_one_eq_zero hΓ l
    hh.sub_mul_apply_one (sub_mul_apply_one_apply_one h)
  obtain ⟨hid, -⟩ := (isPositive_boxOperator one_pos hΓ l).eigenvalueSum_id
    (isCompactOperator_boxOperator one_pos hΓ l) (eSchattenNorm_one_boxOperator_ne_top one_pos hΓ l)
  have hid' : Summable fun μ : ℝ ↦ finrank ℂ (eigenspace
      (boxOperator one_pos hΓ l : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) •
        (μ : ℂ) := by
    refine (Complex.summable_ofReal.mpr hid).congr fun μ ↦ ?_
    simp
  have hpt : ∀ μ : ℝ, finrank ℂ (eigenspace
      (boxOperator one_pos hΓ l : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) • h μ =
      finrank ℂ (eigenspace
        (boxOperator one_pos hΓ l : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) •
          (h μ - μ * h 1) +
        finrank ℂ (eigenspace
          (boxOperator one_pos hΓ l : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) •
            (μ : ℂ) * h 1 := fun μ ↦ by
    rw [smul_mul_assoc, ← smul_add, sub_add_cancel]
  rw [EigenvalueSummable] at h2 ⊢
  exact (h2.add (hid'.mul_right (h 1))).congr fun μ ↦ (hpt μ).symm

/-- **Remark 3.1.2 (i)**, given the area-law bound of Leschke, Sobolev and Spitzer: for every
magnetic field strength `B > 0`, every measurable set `Γ` of momenta, every `L` and every test
function `h ∈ ℍ` the operator `h(1_{[-L,L]²} P_{B,Γ} 1_{[-L,L]²})` is trace class. -/
theorem LowestLandauLevelAreaLawBound.eigenvalueSummable_boxOperator
    (hLSS : LowestLandauLevelAreaLawBound) {B : ℝ} (hB : 0 < B) {Γ : Set ℝ}
    (hΓ : MeasurableSet Γ) (L : ℝ) {h : ℝ → ℂ} (hh : IsTestFunction h) :
    EigenvalueSummable (boxOperator hB hΓ L) h := by
  rw [eigenvalueSummable_boxOperator_scaling hB hΓ L h]
  exact hLSS.eigenvalueSummable_boxOperator_one _ _ hh

end EnhancedAreaLaws
