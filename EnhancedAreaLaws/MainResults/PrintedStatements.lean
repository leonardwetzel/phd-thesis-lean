/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenCalculus
public import EnhancedAreaLaws.FirstMainResult.Approximation
public import EnhancedAreaLaws.FirstMainResult.Compactness
public import EnhancedAreaLaws.MainResults.TestFunctionShift

/-!
# The main results as printed (thesis, Chapter 3)

In `EnhancedAreaLaws.MainResults.Statements` the quantity `tr h(A)` is expressed through the
eigenvalues of `A`: it is the sum of `h` over the eigenvalues of `A`, counted with multiplicity.
This file states the main results in the form in which they are printed in the thesis: `h(A)` is
the operator given by the functional calculus of the compact self-adjoint operator `A`
(`ContinuousLinearMap.eigenCalculus`), and `tr h(A)` is the trace of this operator
(`ContinuousLinearMap.trace`). Each printed statement is equivalent to the corresponding statement
of `EnhancedAreaLaws.MainResults.Statements`.

## Main definitions

* `EnhancedAreaLaws.SzegoAsymptoticsDimensionlessTrace`: Theorem 3.1.3.
* `EnhancedAreaLaws.SzegoAsymptoticsTrace`: Theorem 3.1.1, together with Remark 3.1.2 (i).
* `EnhancedAreaLaws.EnhancedAreaLawTrace`: the enhanced area law (3.7).
* `EnhancedAreaLaws.AnomalousEnhancementTrace`: Theorem 3.2.2.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff` and
  `EnhancedAreaLaws.trace_eigenCalculus_boxOperator`: for a test function `h` the operator
  `h(1_Λ P 1_Λ)` is trace class if and only if the eigenvalue sum of `h` converges absolutely,
  and then its trace is the eigenvalue sum.
* `EnhancedAreaLaws.entanglementEntropy_eq_eSchattenNorm_eigenCalculus`: the entanglement entropy
  `S_γ(P, Λ) = tr h_γ(1_Λ P 1_Λ)` of (2.67) is the trace norm of the positive operator
  `h_γ(1_Λ P 1_Λ)`.
* `EnhancedAreaLaws.eigenCalculus_boxOperator_mul_one_sub`: the identity (3.11),
  `h(1_Λ P 1_Λ) = |1_{Λᶜ} P 1_Λ|²` for `h(λ) = λ(1 - λ)`.
* `EnhancedAreaLaws.szegoAsymptoticsDimensionlessTrace_iff`,
  `EnhancedAreaLaws.szegoAsymptoticsTrace_iff`, `EnhancedAreaLaws.enhancedAreaLawTrace_iff` and
  `EnhancedAreaLaws.anomalousEnhancementTrace_iff`: the printed statements are equivalent to the
  statements of `EnhancedAreaLaws.MainResults.Statements`.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics Module End ContinuousLinearMap
open scoped ENNReal Topology Real InnerProduct

namespace EnhancedAreaLaws

/-! ### Test functions are bounded -/

/-- A test function is bounded on `[0, 1]`. -/
theorem IsTestFunction.exists_bound {h : ℝ → ℂ} (hh : IsTestFunction h) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ C := by
  obtain ⟨C, q, hq, hC⟩ :=
    hh.sub_mul_apply_one.exists_norm_le_mul_rpow (sub_mul_apply_one_apply_one h)
  refine ⟨|C| + ‖h 1‖, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h1 : (t * (1 - t)) ^ q ≤ 1 := Real.rpow_le_one h0 (by nlinarith [ht.1, ht.2]) hq.le
  calc ‖h t‖ = ‖(h t - t * h 1) + t * h 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖h t - t * h 1‖ + ‖(t : ℂ) * h 1‖ := norm_add_le _ _
    _ ≤ |C| * 1 + 1 * ‖h 1‖ := by
      gcongr
      · exact (hC t ht).trans (mul_le_mul (le_abs_self C) h1 (Real.rpow_nonneg h0 q)
          (abs_nonneg C))
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ = |C| + ‖h 1‖ := by rw [mul_one, one_mul]

/-! ### The operators `h(1_Λ P 1_Λ)` -/

section BoxOperator

variable {B : ℝ} {Γ : Set ℝ}

/-- The operator `1_Λ P 1_Λ` is self-adjoint. -/
theorem isSelfAdjoint_boxOperator (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    IsSelfAdjoint (boxOperator hB hΓ L) :=
  (isPositive_boxOperator hB hΓ L).isSelfAdjoint

/-- The eigenvalues of `1_Λ P 1_Λ` lie in `[0, 1]`. -/
theorem eigenvalue_boxOperator_mem_Icc (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) {μ : ℝ}
    (hμ : HasEigenvalue (boxOperator hB hΓ L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
      (μ : ℂ)) :
    μ ∈ Icc (0 : ℝ) 1 :=
  (isPositive_boxOperator hB hΓ L).eigenvalue_mem_Icc_of_norm_le (norm_boxOperator_le hB hΓ L) hμ

/-- A test function is bounded on the eigenvalues of `1_Λ P 1_Λ`, so that the operator
`h(1_Λ P 1_Λ)` is defined. -/
theorem IsTestFunction.boundedOnEigenvalues_boxOperator {h : ℝ → ℂ} (hh : IsTestFunction h)
    (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (boxOperator hB hΓ L).BoundedOnEigenvalues h := by
  obtain ⟨C, hC⟩ := hh.exists_bound
  exact ⟨C, fun μ hμ ↦ hC μ (eigenvalue_boxOperator_mem_Icc hB hΓ L hμ)⟩

/-- For a test function `h`, the operator `h(1_Λ P 1_Λ)` is trace class if and only if the sum of
`h` over the eigenvalues of `1_Λ P 1_Λ`, counted with multiplicity, converges absolutely. -/
theorem eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff {h : ℝ → ℂ}
    (hh : IsTestFunction h) (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    (eigenCalculus (boxOperator hB hΓ L) h).eSchattenNorm 1 ≠ ∞ ↔
      EigenvalueSummable (boxOperator hB hΓ L) h :=
  eSchattenNorm_one_eigenCalculus_ne_top_iff (isSelfAdjoint_boxOperator hB hΓ L)
    (isCompactOperator_boxOperator hB hΓ L) (hh.boundedOnEigenvalues_boxOperator hB hΓ L)
    hh.map_zero

/-- For a test function `h` such that `h(1_Λ P 1_Λ)` is trace class, the trace
`tr h(1_Λ P 1_Λ)` is the sum of `h` over the eigenvalues of `1_Λ P 1_Λ`, counted with
multiplicity. -/
theorem trace_eigenCalculus_boxOperator {h : ℝ → ℂ} (hh : IsTestFunction h) (hB : 0 < B)
    (hΓ : MeasurableSet Γ) (L : ℝ) (hs : EigenvalueSummable (boxOperator hB hΓ L) h) :
    (eigenCalculus (boxOperator hB hΓ L) h).trace = (boxOperator hB hΓ L).eigenvalueSum h :=
  trace_eigenCalculus (isSelfAdjoint_boxOperator hB hΓ L) (isCompactOperator_boxOperator hB hΓ L)
    (hh.boundedOnEigenvalues_boxOperator hB hΓ L) hh.map_zero
    ((eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff hh hB hΓ L).mpr hs)

/-- The entanglement entropy `S_γ(P, Λ) = tr h_γ(1_Λ P 1_Λ)` of (2.67): the operator
`h_γ(1_Λ P 1_Λ)` is positive, and its trace, with values in `[0, ∞]`, is its trace norm. -/
theorem entanglementEntropy_eq_eSchattenNorm_eigenCalculus {γ : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hΓ : MeasurableSet Γ) (L : ℝ) :
    entanglementEntropy γ (lllProjection hB hΓ) (measurableSet_box L) =
      (eigenCalculus (boxOperator hB hΓ L) fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).eSchattenNorm 1 := by
  have h := eSchattenNorm_rpow_eigenCalculus (isSelfAdjoint_boxOperator hB hΓ L)
    (isCompactOperator_boxOperator hB hΓ L)
    ((isTestFunction_entropyFun hγ).boundedOnEigenvalues_boxOperator hB hΓ L)
    (by simp [entropyFun_zero_right hγ.ne']) one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h
  rw [h]
  refine eigenvalueSum_congr fun μ hμ ↦ ?_
  have hμ' : μ ∈ Icc (0 : ℝ) 1 := eigenvalue_boxOperator_mem_Icc hB hΓ L hμ
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (entropyFun_nonneg γ hμ'.1 hμ'.2)]

/-- If the entanglement entropy `S_γ(P, Λ)` is finite, it is the trace of the operator
`h_γ(1_Λ P 1_Λ)`. -/
theorem trace_eigenCalculus_entropyFun_boxOperator {γ : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hΓ : MeasurableSet Γ) (L : ℝ)
    (hfin : entanglementEntropy γ (lllProjection hB hΓ) (measurableSet_box L) ≠ ∞) :
    (eigenCalculus (boxOperator hB hΓ L) fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).trace =
      ((entanglementEntropy γ (lllProjection hB hΓ) (measurableSet_box L)).toReal : ℂ) := by
  have hh := isTestFunction_entropyFun hγ
  have hs : EigenvalueSummable (boxOperator hB hΓ L) fun t ↦ ((entropyFun γ t : ℝ) : ℂ) := by
    rw [← eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff hh hB hΓ L,
      ← entanglementEntropy_eq_eSchattenNorm_eigenCalculus hγ hB hΓ L]
    exact hfin
  have hs' : Summable fun μ : ℝ ↦ finrank ℂ (eigenspace
      (boxOperator hB hΓ L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)) •
        entropyFun γ μ := by
    rw [← Complex.summable_ofReal]
    refine hs.congr fun μ ↦ ?_
    simp only [nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hnn : ∀ μ : ℝ,
      HasEigenvalue (boxOperator hB hΓ L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ) →
        0 ≤ entropyFun γ μ := fun μ hμ ↦ by
    have hμ' := eigenvalue_boxOperator_mem_Icc hB hΓ L hμ
    exact entropyFun_nonneg γ hμ'.1 hμ'.2
  have hent : entanglementEntropy γ (lllProjection hB hΓ) (measurableSet_box L) =
      ENNReal.ofReal ((boxOperator hB hΓ L).eigenvalueSum (entropyFun γ)) :=
    eigenvalueSum_ofReal_eq_ofReal hs' hnn
  have hs0 : 0 ≤ (boxOperator hB hΓ L).eigenvalueSum (entropyFun γ) :=
    tsum_nonneg fun μ ↦ by
      by_cases hμ :
          HasEigenvalue (boxOperator hB hΓ L : End ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (μ : ℂ)
      · exact nsmul_nonneg (hnn μ hμ) _
      · simp [finrank_eigenspace_eq_zero_of_not_hasEigenvalue hμ]
  rw [trace_eigenCalculus_boxOperator hh hB hΓ L hs, eigenvalueSum_ofReal, hent,
    ENNReal.toReal_ofReal hs0]

/-- For self-adjoint idempotents `i` and `p` in a star ring,
`(i p i) (1 - i p i) = ((1 - i) p i)⋆ ((1 - i) p i)`. -/
private theorem mul_one_sub_eq_star_mul_self {R : Type*} [Ring R] [StarRing R] {i p : R}
    (hi : IsIdempotentElem i) (hp : IsIdempotentElem p) (hi' : star i = i) (hp' : star p = p) :
    i * p * i * (1 - i * p * i) = star ((1 - i) * p * i) * ((1 - i) * p * i) := by
  have h1 : star ((1 - i) * p * i) = i * p * (1 - i) := by
    rw [star_mul, star_mul, star_sub, star_one, hi', hp', mul_assoc]
  have h2 : (1 - i) * (1 - i) = 1 - i := hi.one_sub.eq
  rw [h1]
  calc i * p * i * (1 - i * p * i) = i * p * i - i * p * (i * i) * p * i := by noncomm_ring
    _ = i * (p * p) * i - i * p * i * p * i := by rw [hi.eq, hp.eq]
    _ = i * p * ((1 - i) * (1 - i)) * p * i := by rw [h2]; noncomm_ring
    _ = i * p * (1 - i) * ((1 - i) * p * i) := by noncomm_ring

/-- The identity (3.11): for `h(λ) = λ (1 - λ)`,
`h(1_Λ P 1_Λ) = 1_Λ P 1_{Λᶜ} P 1_Λ = |1_{Λᶜ} P 1_Λ|²`. -/
theorem eigenCalculus_boxOperator_mul_one_sub (hB : 0 < B) (hΓ : MeasurableSet Γ) (L : ℝ) :
    eigenCalculus (boxOperator hB hΓ L) (fun t ↦ (t : ℂ) * (1 - t)) =
      (boxBoundaryOperator hB hΓ L).abs ^ 2 := by
  have hpoly := eigenCalculus_polynomial (isSelfAdjoint_boxOperator hB hΓ L)
    (isCompactOperator_boxOperator hB hΓ L) (Polynomial.X * (1 - Polynomial.X) : Polynomial ℂ)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    map_mul, Polynomial.aeval_X, map_sub, map_one] at hpoly
  rw [ContinuousLinearMap.abs_pow_two, ← star_eq_adjoint, ← mul_def]
  refine hpoly.trans ?_
  have hIc : (Lp.indicatorCLM ℂ 2 volume (measurableSet_box L).compl :
      Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
      1 - Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) :=
    Lp.indicatorCLM_compl ℂ (measurableSet_box L)
  have hA : boxOperator hB hΓ L = Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) *
      lllProjection hB hΓ * Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) := by
    rw [boxOperator, mul_assoc]
    rfl
  have hX : boxBoundaryOperator hB hΓ L = (1 - Lp.indicatorCLM ℂ 2 volume (measurableSet_box L)) *
      lllProjection hB hΓ * Lp.indicatorCLM ℂ 2 volume (measurableSet_box L) := by
    rw [boxBoundaryOperator, hIc, mul_assoc]
    rfl
  rw [hA, hX]
  exact mul_one_sub_eq_star_mul_self (Lp.isIdempotentElem_indicatorCLM ℂ (measurableSet_box L))
    (isStarProjection_lllProjection hB hΓ).isIdempotentElem
    (Lp.isSelfAdjoint_indicatorCLM ℂ (measurableSet_box L)).star_eq
    (isStarProjection_lllProjection hB hΓ).isSelfAdjoint.star_eq

end BoxOperator

/-! ### Asymptotics of real functions as complex functions -/

private theorem isLittleO_ofReal_left_iff {α : Type*} {l : Filter α} {f g : α → ℝ} :
    (fun x ↦ (f x : ℂ)) =o[l] g ↔ f =o[l] g := by
  rw [← isLittleO_norm_left, ← isLittleO_norm_left (f' := f)]
  simp only [Complex.norm_real]

private theorem isTheta_ofReal_left_iff {α : Type*} {l : Filter α} {f g : α → ℝ} :
    (fun x ↦ (f x : ℂ)) =Θ[l] g ↔ f =Θ[l] g := by
  rw [← isTheta_norm_left, ← isTheta_norm_left (f' := f)]
  simp only [Complex.norm_real]

/-- The functional `I` of (3.2) is real on real functions. -/
theorem asymptoticCoeff_ofReal (g : ℝ → ℝ) :
    asymptoticCoeff (fun t ↦ (g t : ℂ)) =
      (((π ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, (g t - t * g 1) / (t * (1 - t)) : ℝ) : ℂ) := by
  rw [asymptoticCoeff, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  rfl

/-! ### The printed statements -/

/-- **Theorem 3.1.3** as printed. For `Γ = ⋃ n, [2n, 2n + 1]`, `B = 1` and every test function
`h ∈ ℍ` with `h 1 = 0`, the operator `h(1_{[-l,l]²} P_Γ 1_{[-l,l]²})` of the functional calculus
is trace class for every `l`, and its trace satisfies
`tr h(1_{[-l,l]²} P_Γ 1_{[-l,l]²}) = I(h) l log l + o(l log l)` as `l → ∞`. -/
def SzegoAsymptoticsDimensionlessTrace : Prop :=
  ∀ h : ℝ → ℂ, IsTestFunction h → h 1 = 0 →
    (∀ l : ℝ, (eigenCalculus (boxOperator one_pos measurableSet_bandSet l) h).eSchattenNorm 1 ≠
      ∞) ∧
    (fun l : ℝ ↦ (eigenCalculus (boxOperator one_pos measurableSet_bandSet l) h).trace -
      asymptoticCoeff h * (l * Real.log l)) =o[atTop] fun l : ℝ ↦ l * Real.log l

/-- **Theorem 3.1.1** as printed, together with Remark 3.1.2 (i). For `Γ = ⋃ n, [2n, 2n + 1]`, a
magnetic field strength `B > 0`, a momentum scale `κ > 0` and every test function `h ∈ ℍ`, the
operator `h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²})` of the functional calculus is trace class for
every `L`, and its trace satisfies
`tr h(1_{[-L,L]²} P_{B,κΓ} 1_{[-L,L]²}) = π⁻¹ h(1) B L² + I(h) (B / κ) L log (√B L) +
o(√B L log (√B L))` as `L → ∞`. -/
def SzegoAsymptoticsTrace : Prop :=
  ∀ (B κ : ℝ) (hB : 0 < B), 0 < κ → ∀ h : ℝ → ℂ, IsTestFunction h →
    (∀ L : ℝ, (eigenCalculus
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L) h).eSchattenNorm 1 ≠ ∞) ∧
    (fun L : ℝ ↦ (eigenCalculus
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L) h).trace -
      ((π : ℂ)⁻¹ * h 1 * B * L ^ 2 +
        asymptoticCoeff h * (B / κ) * (L * Real.log (√B * L)))) =o[atTop]
      fun L : ℝ ↦ √B * L * Real.log (√B * L)

/-- **The enhanced area law (3.7)** as printed. For `Γ = ⋃ n, [2n, 2n + 1]`, `B > 0`, `κ > 0` and
every `γ > 0`, the entanglement entropy `S_γ(P_{B,κΓ}, [-L, L]²) = tr h_γ(1_Λ P_{B,κΓ} 1_Λ)`,
`Λ = [-L, L]²`, of (2.67) is the trace of a trace class operator for every `L`, and
`S_γ(P_{B,κΓ}, [-L, L]²) = I(h_γ) (B / κ) L log (√B L) + o(√B L log (√B L))` as `L → ∞`. -/
def EnhancedAreaLawTrace : Prop :=
  ∀ (B κ : ℝ) (hB : 0 < B), 0 < κ → ∀ γ : ℝ, 0 < γ →
    (∀ L : ℝ, (eigenCalculus (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L)
      fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).eSchattenNorm 1 ≠ ∞) ∧
    (fun L : ℝ ↦ (eigenCalculus (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L)
      fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).trace -
        asymptoticCoeff (fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) * (B / κ) *
          (L * Real.log (√B * L))) =o[atTop] fun L : ℝ ↦ √B * L * Real.log (√B * L)

/-- **Theorem 3.2.2** as printed. For the sets `Γ_α`, `α ∈ [0, 1]`, and `B = 1`, the trace
`tr |1_{ℝ² \ [-l,l]²} P_{Γ_α} 1_{[-l,l]²}|²` is of the order `l ^ (1 / (1 - α)) log l` if
`α < 1 / 2` and of the order `l ^ 2` if `1 / 2 ≤ α`, as `l → ∞`. -/
def AnomalousEnhancementTrace : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1,
    (fun l : ℝ ↦ ((boxBoundaryOperator one_pos (measurableSet_decayingBandSet α) l).abs ^ 2).trace)
      =Θ[atTop] fun l : ℝ ↦ if α < 1 / 2 then l ^ (1 / (1 - α)) * Real.log l else l ^ 2

/-! ### Equivalence with the statements through eigenvalue sums -/

/-- Theorem 3.1.3 as printed is equivalent to `SzegoAsymptoticsDimensionless`. -/
theorem szegoAsymptoticsDimensionlessTrace_iff :
    SzegoAsymptoticsDimensionlessTrace ↔ SzegoAsymptoticsDimensionless := by
  refine forall_congr' fun h ↦ forall_congr' fun hh ↦ forall_congr' fun _ ↦ ?_
  simp only [eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff hh]
  refine and_congr_right fun hs ↦ ?_
  have ht : ∀ l : ℝ, (eigenCalculus (boxOperator one_pos measurableSet_bandSet l) h).trace =
      (boxOperator one_pos measurableSet_bandSet l).eigenvalueSum h := fun l ↦
    trace_eigenCalculus_boxOperator hh one_pos measurableSet_bandSet l (hs l)
  simp only [ht]

/-- Theorem 3.1.1 as printed is equivalent to `SzegoAsymptotics`. -/
theorem szegoAsymptoticsTrace_iff : SzegoAsymptoticsTrace ↔ SzegoAsymptotics := by
  refine forall_congr' fun B ↦ forall_congr' fun κ ↦ forall_congr' fun hB ↦ forall_congr' fun _ ↦
    forall_congr' fun h ↦ forall_congr' fun hh ↦ ?_
  simp only [eSchattenNorm_one_eigenCalculus_boxOperator_ne_top_iff hh]
  refine and_congr_right fun hs ↦ ?_
  have ht : ∀ L : ℝ, (eigenCalculus
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L) h).trace =
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L).eigenvalueSum h :=
    fun L ↦ trace_eigenCalculus_boxOperator hh hB _ L (hs L)
  simp only [ht]

/-- The enhanced area law (3.7) as printed is equivalent to `EnhancedAreaLaw`. -/
theorem enhancedAreaLawTrace_iff : EnhancedAreaLawTrace ↔ EnhancedAreaLaw := by
  refine forall_congr' fun B ↦ forall_congr' fun κ ↦ forall_congr' fun hB ↦ forall_congr' fun _ ↦
    forall_congr' fun γ ↦ forall_congr' fun hγ ↦ ?_
  simp only [← entanglementEntropy_eq_eSchattenNorm_eigenCalculus hγ hB]
  refine and_congr_right fun hfin ↦ ?_
  have ht : ∀ L : ℝ, (eigenCalculus
      (boxOperator hB (measurableSet_dilate κ measurableSet_bandSet) L)
        fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).trace -
        asymptoticCoeff (fun t ↦ ((entropyFun γ t : ℝ) : ℂ)) * (B / κ) *
          (L * Real.log (√B * L)) =
      (((entanglementEntropy γ (lllProjection hB (measurableSet_dilate κ measurableSet_bandSet))
        (measurableSet_box L)).toReal -
          (asymptoticCoeff fun t ↦ ((entropyFun γ t : ℝ) : ℂ)).re * (B / κ) *
            (L * Real.log (√B * L)) : ℝ) : ℂ) := fun L ↦ by
    rw [trace_eigenCalculus_entropyFun_boxOperator hγ hB _ L (hfin L), asymptoticCoeff_ofReal,
      Complex.ofReal_re]
    push_cast
    ring
  simp only [ht]
  exact isLittleO_ofReal_left_iff

/-- Theorem 3.2.2 as printed is equivalent to `AnomalousEnhancement`. -/
theorem anomalousEnhancementTrace_iff : AnomalousEnhancementTrace ↔ AnomalousEnhancement := by
  refine forall₂_congr fun α _ ↦ ?_
  simp only [ContinuousLinearMap.abs_pow_two, trace_adjoint_comp_self]
  exact isTheta_ofReal_left_iff

end EnhancedAreaLaws
