/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.MainResults.Statements
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumReal
public import EnhancedAreaLaws.Preliminaries.EntanglementEntropy

/-!
# The enhanced area law for entanglement entropies (thesis, Remark 3.1.2 (iii))

The entropy functions `h_γ`, `γ > 0`, are admissible test functions. Therefore Theorem 3.1.1
implies the enhanced area law (3.7) for the entanglement entropies:
`S_γ(P_{B,κΓ}, [-L, L]²) = I(h_γ) (B / κ) L log (√B L) + o(√B L log (√B L))` as `L → ∞`.

## Main definitions

* `EnhancedAreaLaws.EnhancedAreaLaw`: the statement of the enhanced area law (3.7).

## Main statements

* `EnhancedAreaLaws.isTestFunction_entropyFun`: the entropy functions are test functions.
* `EnhancedAreaLaws.SzegoAsymptotics.enhancedAreaLaw`: the statement of Theorem 3.1.1 implies the
  enhanced area law (3.7).

## Implementation notes

The entanglement entropy is an element of `ℝ≥0∞`. The statement of the enhanced area law includes
that it is finite for every `L`.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics Module End
open scoped ENNReal Topology

namespace EnhancedAreaLaws

open Real

/-- The entropy functions `h_γ`, `γ > 0`, are admissible test functions, see Remark 3.1.2 (iii) of
the thesis. -/
theorem isTestFunction_entropyFun {γ : ℝ} (hγ : 0 < γ) :
    IsTestFunction fun t ↦ ((entropyFun γ t : ℝ) : ℂ) := by
  have hcont : ContinuousOn (fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_entropyFun hγ.le)
  obtain ⟨C, q, hq, hC⟩ : ∃ C q : ℝ, 0 < q ∧
      ∀ x ∈ Icc (0 : ℝ) 1, entropyFun γ x ≤ C * (x * (1 - x)) ^ q := by
    obtain rfl | hγ₁ := eq_or_ne γ 1
    · refine ⟨4, 1 / 2, by norm_num, fun x _ ↦ ?_⟩
      rw [← Real.sqrt_eq_rpow]
      exact entropyFun_one_le_four_mul_sqrt x
    · obtain ⟨C, hC⟩ := exists_entropyFun_le_mul_rpow hγ.le hγ₁
      exact ⟨C, min γ 1, lt_min hγ one_pos, hC⟩
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ, t * (1 - t) ≤ u →
      ‖((entropyFun γ t : ℝ) : ℂ)‖ ≤ |C| * ‖u ^ q‖ := fun t ht u hu ↦ by
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
    rw [Complex.norm_real, Real.norm_of_nonneg (entropyFun_nonneg γ ht.1.le ht.2.le),
      Real.norm_of_nonneg (Real.rpow_nonneg (h0.trans hu) q)]
    calc entropyFun γ t ≤ C * (t * (1 - t)) ^ q := hC t ⟨ht.1.le, ht.2.le⟩
      _ ≤ |C| * (t * (1 - t)) ^ q := by gcongr; exact le_abs_self C
      _ ≤ |C| * u ^ q := by gcongr
  refine ⟨?_, ⟨∅, ?_⟩, ?_, ?_, ⟨q, hq, ?_⟩, ⟨q, hq, ?_⟩⟩
  · simp [entropyFun_zero_right hγ.ne']
  · simpa using hcont
  · intro t ht
    refine ⟨_, (hcont t ⟨ht.1.le, ht.2⟩).tendsto.mono_left ?_⟩
    rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
    exact nhdsWithin_mono _ fun x hx ↦ ⟨hx.1.le, hx.2.le.trans ht.2⟩
  · intro t ht
    refine ⟨_, (hcont t ⟨ht.1, ht.2.le⟩).tendsto.mono_left ?_⟩
    rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
    exact nhdsWithin_mono _ fun x hx ↦ ⟨ht.1.trans hx.1.le, hx.2.le⟩
  · refine IsBigO.of_bound |C| ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact hbound t ht t (mul_le_of_le_one_right ht.1.le (by linarith [ht.1]))
  · refine IsBigO.of_bound |C| ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    simp only [entropyFun_one_right hγ.ne', Complex.ofReal_zero, sub_zero]
    exact hbound t ht (1 - t) (mul_le_of_le_one_left (sub_nonneg.mpr ht.2.le) ht.2.le)

/-- The operator `1_Λ P_{B,Γ} 1_Λ` is positive. -/
theorem isPositive_boxOperator {B : ℝ} (hB : 0 < B) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxOperator hB hΓ L).IsPositive := by
  have hP : (lllProjection hB hΓ).IsPositive :=
    (Lp.isPositive_indicatorCLM ℂ hΓ).conj_adjoint _
  have h := hP.conj_adjoint (Lp.indicatorCLM ℂ 2 (volume : Measure (ℝ × ℝ)) (measurableSet_box L))
  rwa [Lp.adjoint_indicatorCLM] at h

/-- The operator `1_Λ P_{B,Γ} 1_Λ` is a contraction. -/
theorem norm_boxOperator_le {B : ℝ} (hB : 0 < B) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (L : ℝ) :
    ‖boxOperator hB hΓ L‖ ≤ 1 := by
  have h2 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure (ℝ × ℝ))) ℂ
    (measurableSet_box L)
  have h3 : ‖lllProjection hB hΓ‖ ≤ 1 :=
    IsStarProjection.norm_le _ (isStarProjection_lllProjection hB hΓ)
  unfold boxOperator
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **The enhanced area law (3.7)** (statement). For `Γ = ⋃ n, [2n, 2n + 1]`, `B > 0`, `κ > 0`
and every `γ > 0`, the entanglement entropy `S_γ(P_{B,κΓ}, [-L, L]²)` is finite for every `L`,
and
`S_γ(P_{B,κΓ}, [-L, L]²) = I(h_γ) (B / κ) L log (√B L) + o(√B L log (√B L))` as `L → ∞`. -/
def EnhancedAreaLaw : Prop :=
  ∀ (B κ : ℝ) (hB : 0 < B), 0 < κ → ∀ γ : ℝ, 0 < γ →
    (∀ L : ℝ, entanglementEntropy γ
      (lllProjection hB (measurableSet_dilate κ measurableSet_bandSet))
      (measurableSet_box L) ≠ ∞) ∧
    (fun L : ℝ ↦ (entanglementEntropy γ
      (lllProjection hB (measurableSet_dilate κ measurableSet_bandSet))
      (measurableSet_box L)).toReal -
        (asymptoticCoeff fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).re * (B / κ) *
          (L * Real.log (√B * L))) =o[atTop] fun L : ℝ ↦ √B * L * Real.log (√B * L)

/-- The statement of Theorem 3.1.1 implies the enhanced area law (3.7) for the entanglement
entropies, see Remark 3.1.2 (iii) of the thesis. -/
theorem SzegoAsymptotics.enhancedAreaLaw (h : SzegoAsymptotics) : EnhancedAreaLaw := by
  intro B κ hB hκ γ hγ
  obtain ⟨hS, hO⟩ := h B κ hB hκ _ (isTestFunction_entropyFun hγ)
  set A : ℝ → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    fun L ↦ boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L with hA_def
  -- the entropy is the real eigenvalue sum
  have hsum : ∀ L, EigenvalueSummable (A L) (fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) →
      Summable fun μ : ℝ ↦
        finrank ℂ (eigenspace (A L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) •
          entropyFun γ μ := fun L h1 ↦ by
    rw [EigenvalueSummable] at h1
    rw [← Complex.summable_ofReal]
    refine h1.congr fun μ ↦ ?_
    simp only [nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hnn : ∀ L (μ : ℝ),
      HasEigenvalue (A L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ) →
        0 ≤ entropyFun γ μ := fun L μ hμ ↦ by
      have hmem := (isPositive_boxOperator hB (measurableSet_dilate κ measurableSet_bandSet)
        L).eigenvalue_mem_Icc_of_norm_le (norm_boxOperator_le hB _ L) hμ
      exact entropyFun_nonneg γ hmem.1 hmem.2
  have hent : ∀ L, EigenvalueSummable (A L) (fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) →
      entanglementEntropy γ (lllProjection hB (measurableSet_dilate κ measurableSet_bandSet))
        (measurableSet_box L) = ENNReal.ofReal ((A L).eigenvalueSum (entropyFun γ)) :=
    fun L h1 ↦ ContinuousLinearMap.eigenvalueSum_ofReal_eq_ofReal (hsum L h1) (hnn L)
  have hs0 : ∀ L, 0 ≤ (A L).eigenvalueSum (entropyFun γ) := fun L ↦
    tsum_nonneg fun μ ↦ by
      by_cases hμ :
          HasEigenvalue (A L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)
      · exact nsmul_nonneg (hnn L μ hμ) _
      · simp [ContinuousLinearMap.finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]
  refine ⟨fun L ↦ by rw [hent L (hS L)]; exact ENNReal.ofReal_ne_top, ?_⟩
  -- take real parts in the asymptotics of Theorem 3.1.1
  have hre := (Complex.reCLM.isBigO_comp _ atTop).trans_isLittleO hO
  refine hre.congr (fun L ↦ ?_) fun _ ↦ rfl
  have hL := hS L
  rw [hent L hL, ENNReal.toReal_ofReal (hs0 L), ContinuousLinearMap.eigenvalueSum_ofReal]
  simp only [Complex.reCLM_apply, entropyFun_one_right hγ.ne', Complex.ofReal_zero, mul_zero,
    zero_mul, zero_add, Complex.sub_re, Complex.ofReal_re]
  have h2 : (asymptoticCoeff fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) * ((B : ℂ) / κ) *
      ((L : ℂ) * (Real.log (√B * L) : ℝ)) =
      (asymptoticCoeff fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) *
        ((B / κ * (L * Real.log (√B * L)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2, Complex.re_mul_ofReal]
  ring

end EnhancedAreaLaws
