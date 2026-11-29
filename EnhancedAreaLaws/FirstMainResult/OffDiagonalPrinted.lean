/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockReduction
public import EnhancedAreaLaws.FirstMainResult.TraceDefect

/-!
# The printed proof of Step (ii) of Lemma 4.2.2 (thesis, (4.21) to (4.40))

This file formalizes Step (ii) of the proof of Lemma 4.2.2 of the thesis as it is printed, that
is, the estimates (4.21) to (4.40), with the corrections of the erratum, and assembles Lemma 4.2.2
from it. The set is `Γ = ⋃ n : ℤ, [2n, 2n + 1]` (`B = 1`, `β = 1`), and `T_l` is the operator
(4.3) with the kernel `t_l = momentumKernel 1 l` of (4.4).

The thesis indexes the connected components `[n, n + 1]` of `Γ` by `n ∈ 2ℤ`. Here they are the
intervals `I_n = bandInterval 1 n = [2n, 2n + 1]` with `n : ℤ`, so that the printed index is `2n`.
Accordingly, the substitution `z ↦ z + n` of (4.27) becomes `z ↦ z + 2n`, and the summation
variables `μ = n - m`, `ν = n + m` of (4.34) become `μ = 2 (n - m)` and `ν = 2 (n + m)`. We write
`1_n` for the multiplication by the indicator function of `I_n`. The operator
`1_n T_l 1_{Γᶜ} T_l 1_m` is `(gapBlock 1 l n)† ∘L gapBlock 1 l m`, and the operator
`1_n T_l 1_m T_l 1_n` is `bandPairCut l n m ∘L bandPairCut l m n`. Sums over pairs `n ≠ m` are
written as `∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n}`.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_shift`: (4.26), (4.27).
* `EnhancedAreaLaws.setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_exp`: (4.28), (4.29).
* `EnhancedAreaLaws.setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_exp_smoothedIndicator`:
  (4.30) to (4.35).
* `EnhancedAreaLaws.eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_exp`: (4.36).
* `EnhancedAreaLaws.exists_forall_tsum_ofReal_smoothedIndicator_add_two_mul_div_four_le`: (4.37).
* `exists_forall_tsum_tsum_eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_tsum` (in the
  namespace `EnhancedAreaLaws`),
  `EnhancedAreaLaws.lintegral_compl_bandSet_le_tsum_gapSingularityIntegral`: (4.38).
* `EnhancedAreaLaws.gapSingularityIntegral_le_pi`: (4.39), `𝒥(μ, j) ≤ π`.
* `EnhancedAreaLaws.exists_forall_tsum_tsum_eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le`:
  (4.40), `∑_{n ≠ m} ‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁ ≤ C l` for `l ≥ 1`.
* `EnhancedAreaLaws.eSchattenNorm_one_bandPairCut_comp_bandPairCut_eq_lintegral`,
  `EnhancedAreaLaws.iUnion_bandInterval_one_prod_subset`,
  `EnhancedAreaLaws.exists_forall_tsum_tsum_eSchattenNorm_one_bandPairCut_le`: (4.23) to (4.25).
* `EnhancedAreaLaws.exists_hasSum_hasSum_bandCut_mul_one_sub_sub_apply`: (4.21) with the
  corrections (4.19′), (4.20′) of the erratum, as an iterated series in the strong operator
  topology.
* `EnhancedAreaLaws.eSchattenNorm_one_bandCut_mul_one_sub_sub_le`: (4.22) in the corrected form
  of the erratum, `‖s_1 (A_l) - s_1 (B_l)‖₁ ≤ ∑_{n ≠ m} ‖1_n T_l 1_m T_l 1_n‖₁ +
  ∑_{n ≠ m} ‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁ + 2 ‖T_l - T_l²‖₁`.
* `EnhancedAreaLaws.eSchattenNorm_one_bandCut_symm_sub_le_mul`: (4.17), (4.18).
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_bandCut_symm_sub_le`: **Lemma 4.2.2** for
  `Γ`, `‖s_J (A_l) - s_J (B_l)‖₁ ≤ C l` for `l ≥ 1`, without any hypothesis.

## Implementation notes

* The project proves Lemma 4.2.2 for all dilates `βΓ` by a rearranged argument, see
  `EnhancedAreaLaws.exists_forall_eSchattenNorm_one_symm_sub_le`. This file follows the printed
  argument instead; it uses the same operators `A_l = bandCut 1 l` and `B_l = blockOperator 1 l`.
* Squared `L²` norms of rows of `t_l`, integrals of nonnegative functions and sums of trace norms
  are lower Lebesgue integrals and sums in `ℝ≥0∞`. In this way no integrability or summability has
  to be checked, and Tonelli's theorem is `MeasureTheory.lintegral_tsum`.
* The constants `C` of (4.29), (4.35) and (4.36) are explicit: `e / π ^ 2`, `4 e ^ 2 / π ^ 2` and
  `2 e ^ (3 / 2) / π ^ 2`. Lemma A.3.1 (i) is applied in the scaled form
  `e ^ (-(x - y) ^ 2 / 2) ≤ e * e ^ (-y ^ 2 / 4)` for `x ∈ [0, 1]`.
* The double series in (4.21) are iterated series which converge in the strong operator topology
  (the sum over `m` inside the sum over `n`). The trace norm of such a series is at most the sum
  of the trace norms (`ContinuousLinearMap.eSchattenNorm_one_le_tsum_of_hasSum`), which gives
  (4.22). The corrections (4.19′), (4.20′) of the erratum enter through
  `EnhancedAreaLaws.bandCut_mul_one_sub`, `EnhancedAreaLaws.blockOperator_mul_one_sub_eq_add` and
  `EnhancedAreaLaws.eSchattenNorm_one_defectCut_sub_le`.
* The inclusion (4.24) holds with `Ω = {(x, y) : |x - y| ≥ 1}`; with the printed strict
  inequality it is false (`EnhancedAreaLaws.not_iUnion_bandInterval_one_prod_subset_lt`).
* Lemma A.1.1 (ii) is stated for `l ≥ 1`; accordingly (4.37) is proved for `l ≥ 1`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal NNReal InnerProduct

namespace EnhancedAreaLaws

/-! ### The set `Γ` and its complement -/

/-- The set `βΓ` for `β = 1` is `Γ`. -/
private theorem dilate_one_bandSet_eq : dilate 1 bandSet = bandSet := by
  ext x
  simp [dilate]

/-- The complement of `Γ` is invariant under translations by even integers. -/
private theorem add_two_mul_intCast_mem_compl_bandSet {z : ℝ} (k : ℤ) :
    z + 2 * k ∈ bandSetᶜ ↔ z ∈ bandSetᶜ := by
  simp only [mem_compl_iff, add_two_mul_intCast_mem_bandSet]

/-- The interval `[0, 1]` is contained in `Γ`. -/
private theorem Icc_zero_one_subset_bandSet : Icc (0 : ℝ) 1 ⊆ bandSet := fun x hx ↦
  mem_bandSet.2 ⟨0, by simpa using hx.1, by simpa using hx.2⟩

/-- A point of `Γᶜ` does not lie in `[0, 1]`. -/
private theorem notMem_Icc_zero_one_of_mem_compl_bandSet {z : ℝ} (hz : z ∈ bandSetᶜ) :
    z ∉ Icc (0 : ℝ) 1 := fun h ↦ hz (Icc_zero_one_subset_bandSet h)

/-- For `z ∉ [0, 1]` the factor `z (z - 1)` of (4.29) is positive. -/
private theorem mul_sub_one_pos_of_notMem_Icc_zero_one {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1) :
    0 < z * (z - 1) := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with hz | hz
  · nlinarith
  · nlinarith

/-! ### Lemma 4.2.3 for the off-diagonal terms, (4.26) and (4.27) -/

/-- The first line of **estimate (4.27)**: Lemma 4.2.3, applied to the operator
`1_n T_l 1_{Γᶜ} T_l 1_m = (1_{Γᶜ} T_l 1_n)† (1_{Γᶜ} T_l 1_m)` with the kernel (4.26), gives
`‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁ ≤ ∫_{Γᶜ} ‖t_l (·, z) 1_n‖₂ ‖t_l (·, z) 1_m‖₂ dz`. The bound holds for all
`n` and `m`. -/
theorem eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le {l : ℝ} (hl : 0 ≤ l) (n m : ℤ) :
    ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 ≤
      ∫⁻ z in bandSetᶜ,
        (∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in bandInterval 1 m, ‖momentumKernel 1 l (x, z)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have h := eSchattenNorm_one_adjoint_indicatorCLM_comp_integralOperator_comp_indicatorCLM_le
    (memLp_momentumKernel one_pos hl) (measurableSet_dilate_bandSet 1).compl
    (measurableSet_bandInterval 1 n) (measurableSet_bandInterval 1 m)
  unfold gapBlock momentumCut
  rw [momentumBoxOperator_eq_integralOperator one_pos hl]
  refine h.trans_eq ?_
  rw [dilate_one_bandSet_eq]
  refine lintegral_congr fun z ↦ ?_
  simp only [momentumKernel_comm 1 l _ z]

/-- The translation invariance of `Γᶜ` under even integers, which gives the equality in
(4.27). -/
theorem setLIntegral_compl_bandSet_comp_add_two_mul (g : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ z in bandSetᶜ, g (z + 2 * k) = ∫⁻ z in bandSetᶜ, g z := by
  have h := (measurePreserving_add_right volume (2 * (k : ℝ))).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) g bandSetᶜ
  have hpre : (fun z ↦ z + 2 * (k : ℝ)) ⁻¹' bandSetᶜ = bandSetᶜ := by
    ext z
    exact add_two_mul_intCast_mem_compl_bandSet k
  rw [hpre] at h
  exact h

/-- **Estimate (4.27)**: `‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁` is at most the integral over `z ∈ Γᶜ` of
`‖t_l (·, z + 2n) 1_n‖₂ ‖t_l (·, z + 2n) 1_m‖₂`, where `2n` is the left endpoint of `I_n` (the
index `n` of the thesis). -/
theorem eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_shift {l : ℝ} (hl : 0 ≤ l)
    (n m : ℤ) :
    ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 ≤
      ∫⁻ z in bandSetᶜ,
        (∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in bandInterval 1 m, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
  (eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le hl n m).trans_eq
    (setLIntegral_compl_bandSet_comp_add_two_mul (fun z ↦
      (∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in bandInterval 1 m, ‖momentumKernel 1 l (x, z)‖ₑ ^ 2) ^ (1 / 2 : ℝ)) n).symm

/-! ### The first row norm, (4.28) and (4.29) -/

/-- The square of the kernel (4.4) away from the diagonal,
`t_l (x, y) ^ 2 = sin² (l (x - y)) / (π² (x - y)²) e ^ (-(x - y)² / 2) f_l ((x + y) / 2)²`. This is
the integrand in the first lines of (4.28) and (4.30). -/
theorem norm_momentumKernel_one_sq_of_ne (l : ℝ) {x y : ℝ} (h : x ≠ y) :
    ‖momentumKernel 1 l (x, y)‖ ^ 2 = sin (l * (x - y)) ^ 2 / (π ^ 2 * (x - y) ^ 2) *
      exp (-(x - y) ^ 2 / 2) * smoothedIndicator l ((x + y) / 2) ^ 2 := by
  have he : exp (-(x - y) ^ 2 / 4) ^ 2 = exp (-(x - y) ^ 2 / 2) := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [momentumKernel_one_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sineKernel_of_ne l (sub_ne_zero.2 h), mul_pow, mul_pow, he, div_pow, mul_pow]

/-- The bound `sin² ≤ 1` for the square of the kernel (4.4), which is used in the second lines
of (4.28) and (4.30). -/
theorem norm_momentumKernel_one_sq_le_inv_mul_exp (l : ℝ) {x y : ℝ} (h : x ≠ y) :
    ‖momentumKernel 1 l (x, y)‖ ^ 2 ≤ 1 / (π ^ 2 * (x - y) ^ 2) * exp (-(x - y) ^ 2 / 2) *
      smoothedIndicator l ((x + y) / 2) ^ 2 := by
  rw [norm_momentumKernel_one_sq_of_ne l h]
  gcongr
  exact sin_sq_le_one _

/-- The substitution `x ↦ x + 2n`, which maps `[0, 1]` onto `I_n = [2n, 2n + 1]`, as in (4.28)
and (4.30). -/
theorem setLIntegral_bandInterval_one_eq_Icc (g : ℝ → ℝ≥0∞) (n : ℤ) :
    ∫⁻ x in bandInterval 1 n, g x = ∫⁻ x in Icc (0 : ℝ) 1, g (x + 2 * n) := by
  have h := (measurePreserving_add_right volume (2 * (n : ℝ))).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) g (bandInterval 1 n)
  have hpre : (fun x ↦ x + 2 * (n : ℝ)) ⁻¹' bandInterval 1 n = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_bandInterval, mem_Icc, mul_one]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hpre] at h
  exact h.symm

/-- The square of the extended norm of a complex number. -/
private theorem eNorm_sq_eq_ofReal_norm_sq_aux (w : ℂ) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- The first lines of (4.28) and (4.30): for `z ∈ Γᶜ`, the squared `L²` norm of
`t_l (·, z + 2n) 1_m` is the integral over `y ∈ I_m` of
`sin² (l (y - z - 2n)) / (π² (y - z - 2n)²) e ^ (-(y - z - 2n)² / 2) f_l ((y + z + 2n) / 2)²`. -/
theorem setLIntegral_bandInterval_eNorm_momentumKernel_sq_eq (l : ℝ) (n m : ℤ) {z : ℝ}
    (hz : z ∈ bandSetᶜ) :
    ∫⁻ y in bandInterval 1 m, ‖momentumKernel 1 l (y, z + 2 * n)‖ₑ ^ 2 =
      ∫⁻ y in bandInterval 1 m, ENNReal.ofReal (sin (l * (y - z - 2 * n)) ^ 2 /
        (π ^ 2 * (y - z - 2 * n) ^ 2) * exp (-(y - z - 2 * n) ^ 2 / 2) *
          smoothedIndicator l ((y + z + 2 * n) / 2) ^ 2) := by
  refine setLIntegral_congr_fun (measurableSet_bandInterval 1 m) fun y hy ↦ ?_
  have hyz : y ≠ z + 2 * n := by
    intro h
    have h₁ : y ∈ bandSet := by
      rw [← dilate_one_bandSet_eq]
      exact bandInterval_subset_dilate_bandSet one_pos m hy
    exact (add_two_mul_intCast_mem_compl_bandSet n).2 hz (h ▸ h₁)
  rw [eNorm_sq_eq_ofReal_norm_sq_aux, norm_momentumKernel_one_sq_of_ne l hyz,
    show y - (z + 2 * n) = y - z - 2 * n by ring, show y + (z + 2 * n) = y + z + 2 * n by ring]

/-- **Estimate (4.28)**, with the exponent `-(x - z)² / 2` as corrected in the erratum: for
`z ∈ Γᶜ`, `‖t_l (·, z + 2n) 1_n‖₂² ≤ ∫_0^1 e ^ (-(x - z)² / 2) / (π² (x - z)²) dx`. -/
theorem setLIntegral_bandInterval_eNorm_momentumKernel_sq_le (l : ℝ) (n : ℤ) {z : ℝ}
    (hz : z ∈ bandSetᶜ) :
    ∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2 ≤
      ∫⁻ x in Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 / (π ^ 2 * (x - z) ^ 2) * exp (-(x - z) ^ 2 / 2)) := by
  rw [setLIntegral_bandInterval_one_eq_Icc _ n]
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
  have hxz : x + 2 * n ≠ z + 2 * n := fun h ↦
    notMem_Icc_zero_one_of_mem_compl_bandSet hz (by rwa [add_right_cancel h] at hx)
  rw [eNorm_sq_eq_ofReal_norm_sq_aux]
  refine ENNReal.ofReal_le_ofReal ((norm_momentumKernel_one_sq_le_inv_mul_exp l hxz).trans ?_)
  have e : x + 2 * n - (z + 2 * n) = x - z := by ring
  rw [e]
  have h₂ := abs_smoothedIndicator_lt_one l ((x + 2 * n + (z + 2 * n)) / 2)
  have h₃ : smoothedIndicator l ((x + 2 * n + (z + 2 * n)) / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h₂.le
  calc 1 / (π ^ 2 * (x - z) ^ 2) * exp (-(x - z) ^ 2 / 2) *
        smoothedIndicator l ((x + 2 * n + (z + 2 * n)) / 2) ^ 2
    _ ≤ 1 / (π ^ 2 * (x - z) ^ 2) * exp (-(x - z) ^ 2 / 2) * 1 := by gcongr
    _ = 1 / (π ^ 2 * (x - z) ^ 2) * exp (-(x - z) ^ 2 / 2) := mul_one _

/-- Lemma A.3.1 (i) in the form used in (4.29) and (4.31): `e ^ (-(x - y)² / 2) ≤ e e ^ (-y² / 4)`
for `x ∈ [0, 1]` and all `y`. This is (A.48) for `x / √2`, `y / √2` and `r = 1 / √2`. -/
theorem exp_neg_sub_sq_div_two_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    exp (-(x - y) ^ 2 / 2) ≤ exp 1 * exp (-y ^ 2 / 4) := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hx' : |x / √2| ≤ 1 / √2 := by
    rw [abs_div, abs_of_pos hs, abs_of_nonneg hx.1]
    gcongr
    exact hx.2
  have h := exp_neg_sub_sq_le_of_abs_le hx' (y / √2)
  have e₁ : (x / √2 - y / √2) ^ 2 = (x - y) ^ 2 / 2 := by
    rw [← sub_div, div_pow, sq_sqrt zero_le_two]
  have e₂ : 2 * (1 / √2) ^ 2 = 1 := by
    rw [div_pow, sq_sqrt zero_le_two]
    norm_num
  have e₃ : (y / √2) ^ 2 / 2 = y ^ 2 / 4 := by
    rw [div_pow, sq_sqrt zero_le_two]
    ring
  rw [e₁, e₂, neg_div, e₃] at h
  calc exp (-(x - y) ^ 2 / 2) = exp (-((x - y) ^ 2 / 2)) := by rw [neg_div]
    _ ≤ exp 1 * exp (-(y ^ 2 / 4)) := h
    _ = exp 1 * exp (-y ^ 2 / 4) := by rw [neg_div]

/-- The integral `∫_0^1 (x - z) ^ (-2) dx = 1 / (z (z - 1))` for `z ∉ [0, 1]`, see (4.29) and
(4.35). -/
theorem lintegral_Icc_zero_one_inv_sub_sq {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1) :
    ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (x - z) ^ 2) =
      ENNReal.ofReal (1 / (z * (z - 1))) := by
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, z - x ≠ 0 := fun x hx h ↦ hz (by rwa [sub_eq_zero.1 h])
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ 1 / (z - x)) (1 / (x - z) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h := ((hasDerivAt_id x).const_sub z).inv (hne x hx)
    simp only [one_div]
    convert h using 1
    · ext y
      simp
    · rw [sub_sq_comm]
      simp
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (x - z) ^ 2) (Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_
    exact pow_ne_zero 2 (sub_ne_zero.2 fun h ↦ hz (h ▸ hx))
  have hint : IntegrableOn (fun x : ℝ ↦ 1 / (x - z) ^ 2) (Icc 0 1) :=
    hcont.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ by positivity)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hint)]
  have h0 : z ≠ 0 := fun h ↦ hz (by rw [h]; exact ⟨le_rfl, zero_le_one⟩)
  have h1 : z - 1 ≠ 0 := fun h ↦ hz (by rw [sub_eq_zero.1 h]; exact ⟨zero_le_one, le_rfl⟩)
  field_simp
  ring

/-- **Estimate (4.29)**, with `dx` instead of `dz` (erratum) and the constant `C = e / π²`: for
`z ∈ Γᶜ`, `‖t_l (·, z + 2n) 1_n‖₂² ≤ C e ^ (-z² / 4) / (z (z - 1))`. -/
theorem setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_exp (l : ℝ) (n : ℤ) {z : ℝ}
    (hz : z ∈ bandSetᶜ) :
    ∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2 ≤
      ENNReal.ofReal (exp 1 / π ^ 2 * exp (-z ^ 2 / 4) * (1 / (z * (z - 1)))) := by
  have hz' := notMem_Icc_zero_one_of_mem_compl_bandSet hz
  refine (setLIntegral_bandInterval_eNorm_momentumKernel_sq_le l n hz).trans ?_
  calc ∫⁻ x in Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 / (π ^ 2 * (x - z) ^ 2) * exp (-(x - z) ^ 2 / 2))
    _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (exp 1 / π ^ 2 * exp (-z ^ 2 / 4)) *
          ENNReal.ofReal (1 / (x - z) ^ 2) := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := exp_neg_sub_sq_div_two_le hx z
      calc 1 / (π ^ 2 * (x - z) ^ 2) * exp (-(x - z) ^ 2 / 2)
        _ ≤ 1 / (π ^ 2 * (x - z) ^ 2) * (exp 1 * exp (-z ^ 2 / 4)) := by gcongr
        _ = exp 1 / π ^ 2 * exp (-z ^ 2 / 4) * (1 / (x - z) ^ 2) := by
          generalize x - z = q
          ring
    _ = ENNReal.ofReal (exp 1 / π ^ 2 * exp (-z ^ 2 / 4)) *
          ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (x - z) ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      rw [lintegral_Icc_zero_one_inv_sub_sq hz', ← ENNReal.ofReal_mul (by positivity)]

/-! ### The second row norm, (4.30) to (4.35) -/

/-- **Estimate (4.30)**: for `z ∈ Γᶜ`, `‖t_l (·, z + 2n) 1_m‖₂²` is at most
`∫_0^1 e ^ (-(y - z - 2n + 2m)² / 2) / (π² (y - z - 2n + 2m)²) f_l ((y + z + 2n + 2m) / 2)² dy`. -/
theorem setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_smoothedIndicator (l : ℝ) (n m : ℤ)
    {z : ℝ} (hz : z ∈ bandSetᶜ) :
    ∫⁻ y in bandInterval 1 m, ‖momentumKernel 1 l (y, z + 2 * n)‖ₑ ^ 2 ≤
      ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (π ^ 2 * (y - z - 2 * n + 2 * m) ^ 2) *
        exp (-(y - z - 2 * n + 2 * m) ^ 2 / 2) *
          smoothedIndicator l ((y + z + 2 * n + 2 * m) / 2) ^ 2) := by
  rw [setLIntegral_bandInterval_one_eq_Icc _ m]
  refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
  have hyz : y + 2 * m ≠ z + 2 * n := by
    intro h
    have h₁ : y + 2 * (m : ℝ) ∈ bandSet :=
      (add_two_mul_intCast_mem_bandSet m).2 (Icc_zero_one_subset_bandSet hy)
    have h₂ : z + 2 * (n : ℝ) ∈ bandSetᶜ := (add_two_mul_intCast_mem_compl_bandSet n).2 hz
    exact h₂ (h ▸ h₁)
  rw [eNorm_sq_eq_ofReal_norm_sq_aux]
  refine ENNReal.ofReal_le_ofReal ((norm_momentumKernel_one_sq_le_inv_mul_exp l hyz).trans_eq ?_)
  have e₁ : y + 2 * m - (z + 2 * n) = y - z - 2 * n + 2 * m := by ring
  have e₂ : (y + 2 * m + (z + 2 * n)) / 2 = (y + z + 2 * n + 2 * m) / 2 := by ring
  rw [e₁, e₂]

/-- **Estimate (4.31)**, with `μ = 2n - 2m`: `e ^ (-(y - z - μ)² / 2) ≤ e e ^ (-(z + μ)² / 4)` for
`y ∈ [0, 1]`. -/
theorem exp_neg_sub_sub_sq_div_two_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (z μ : ℝ) :
    exp (-(y - z - μ) ^ 2 / 2) ≤ exp 1 * exp (-(z + μ) ^ 2 / 4) := by
  have h := exp_neg_sub_sq_div_two_le hy (z + μ)
  rwa [show y - (z + μ) = y - z - μ by ring] at h

/-- The first line of (4.32), with the sign of the mixed term corrected as in the erratum:
`e ^ (-(z + μ)² / 4) = e ^ (-z² / 4) e ^ (-μ² / 4) e ^ (-z μ / 2)`. -/
theorem exp_neg_add_sq_div_four_eq (z μ : ℝ) :
    exp (-(z + μ) ^ 2 / 4) = exp (-z ^ 2 / 4) * exp (-μ ^ 2 / 4) * exp (-(z * μ) / 2) := by
  rw [← exp_add, ← exp_add]
  congr 1
  ring

/-- **Estimate (4.32)**: `e ^ (-(z + μ)² / 4) ≤ e ^ (z² / 8) e ^ (-μ² / 12)`, by the elementary
inequality `2ab ≤ 3/2 a² + 2/3 b²` with `a = z / 2` and `b = μ / 2`. -/
theorem exp_neg_add_sq_div_four_le (z μ : ℝ) :
    exp (-(z + μ) ^ 2 / 4) ≤ exp (z ^ 2 / 8) * exp (-μ ^ 2 / 12) := by
  have h : -(z * μ) / 2 ≤ 3 / 8 * z ^ 2 + 1 / 6 * μ ^ 2 := by
    nlinarith [sq_nonneg (z / 2 + 2 / 3 * (μ / 2))]
  rw [exp_neg_add_sq_div_four_eq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith

/-- **Estimate (4.33)**: Lemma A.3.1 (ii) with `r = 1 / 2` gives
`f_l ((y + w) / 2) ≤ 2 e ^ (1 / 2) f_l (w / 4)` for `y ∈ [0, 1]`; in (4.33), `w = z + n + m`. -/
theorem smoothedIndicator_add_div_two_le {l : ℝ} (hl : 0 ≤ l) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (w : ℝ) :
    smoothedIndicator l ((y + w) / 2) ≤ 2 * exp (1 / 2) * smoothedIndicator l (w / 4) := by
  have hy' : |y / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2]
  have h := smoothedIndicator_add_le hl hy' (w / 2)
  rw [show y / 2 + w / 2 = (y + w) / 2 by ring, show w / 2 / 2 = w / 4 by ring,
    show 2 * (1 / 2 : ℝ) ^ 2 = 1 / 2 by norm_num] at h
  exact h

/-- **Estimate (4.35)**, with the constant `C = 4 e² / π²` and the summation variables
`μ = 2 (n - m)`, `ν = 2 (n + m)` of (4.34): for `z ∈ Γᶜ`,
`‖t_l (·, z + 2n) 1_m‖₂² ≤ C e ^ (z² / 8) e ^ (-μ² / 12) f_l ((z + ν) / 4)² / ((z + μ) (z + μ - 1))`
by (4.30) to (4.33). -/
theorem setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_exp_smoothedIndicator
    {l : ℝ} (hl : 0 ≤ l) (n m : ℤ) {z : ℝ} (hz : z ∈ bandSetᶜ) :
    ∫⁻ y in bandInterval 1 m, ‖momentumKernel 1 l (y, z + 2 * n)‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * exp 2 / π ^ 2 * exp (z ^ 2 / 8) * exp (-(2 * (n - m)) ^ 2 / 12) *
        smoothedIndicator l ((z + 2 * (n + m)) / 4) ^ 2 *
          (1 / ((z + 2 * (n - m)) * (z + 2 * (n - m) - 1)))) := by
  have h₀ := setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_smoothedIndicator l n m hz
  set μ : ℝ := 2 * (n - m) with hμ
  set ν : ℝ := 2 * (n + m) with hν
  set c : ℝ := 4 * exp 2 / π ^ 2 * exp (z ^ 2 / 8) * exp (-μ ^ 2 / 12) *
    smoothedIndicator l ((z + ν) / 4) ^ 2 with hc
  have hf₀ := smoothedIndicator_nonneg hl ((z + ν) / 4)
  have hc₀ : 0 ≤ c := by positivity
  have hzμ : z + μ ∈ bandSetᶜ := by
    rw [hμ, show z + 2 * ((n : ℝ) - m) = z + 2 * ((n - m : ℤ) : ℝ) by push_cast; ring]
    exact (add_two_mul_intCast_mem_compl_bandSet _).2 hz
  refine h₀.trans ?_
  calc ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (π ^ 2 * (y - z - 2 * n + 2 * m) ^ 2) *
        exp (-(y - z - 2 * n + 2 * m) ^ 2 / 2) *
          smoothedIndicator l ((y + z + 2 * n + 2 * m) / 2) ^ 2)
    _ ≤ ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal c * ENNReal.ofReal (1 / (y - (z + μ)) ^ 2) := by
      refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
      rw [← ENNReal.ofReal_mul hc₀]
      refine ENNReal.ofReal_le_ofReal ?_
      have e₁ : y - z - 2 * n + 2 * m = y - z - μ := by
        rw [hμ]
        ring
      have e₂ : (y + z + 2 * n + 2 * m) / 2 = (y + (z + ν)) / 2 := by
        rw [hν]
        ring
      rw [e₁, e₂]
      have h₁ := exp_neg_sub_sub_sq_div_two_le hy z μ
      have h₂ := exp_neg_add_sq_div_four_le z μ
      have h₃ := smoothedIndicator_add_div_two_le hl hy (z + ν)
      have h₄ := smoothedIndicator_nonneg hl ((y + (z + ν)) / 2)
      have h₅ : smoothedIndicator l ((y + (z + ν)) / 2) ^ 2 ≤
          4 * exp 1 * smoothedIndicator l ((z + ν) / 4) ^ 2 := by
        have e : (2 * exp (1 / 2)) ^ 2 = 4 * exp 1 := by
          rw [mul_pow, ← exp_natCast_mul]
          norm_num
        calc smoothedIndicator l ((y + (z + ν)) / 2) ^ 2
          _ ≤ (2 * exp (1 / 2) * smoothedIndicator l ((z + ν) / 4)) ^ 2 :=
            pow_le_pow_left₀ h₄ h₃ 2
          _ = 4 * exp 1 * smoothedIndicator l ((z + ν) / 4) ^ 2 := by rw [mul_pow, e]
      have e₃ : (y - z - μ) ^ 2 = (y - (z + μ)) ^ 2 := by ring
      have e₄ : exp 2 = exp 1 * exp 1 := by
        rw [← exp_add]
        norm_num
      calc 1 / (π ^ 2 * (y - z - μ) ^ 2) * exp (-(y - z - μ) ^ 2 / 2) *
            smoothedIndicator l ((y + (z + ν)) / 2) ^ 2
        _ ≤ 1 / (π ^ 2 * (y - z - μ) ^ 2) * (exp 1 * (exp (z ^ 2 / 8) * exp (-μ ^ 2 / 12))) *
            (4 * exp 1 * smoothedIndicator l ((z + ν) / 4) ^ 2) := by
          gcongr
          exact h₁.trans (by gcongr)
        _ = c * (1 / (y - (z + μ)) ^ 2) := by
          rw [hc, e₃, e₄]
          generalize y - (z + μ) = q
          ring
    _ = ENNReal.ofReal c * ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (y - (z + μ)) ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (c * (1 / ((z + μ) * (z + μ - 1)))) := by
      rw [lintegral_Icc_zero_one_inv_sub_sq (notMem_Icc_zero_one_of_mem_compl_bandSet hzμ),
        ← ENNReal.ofReal_mul hc₀]

/-! ### The bound for a single pair, (4.36) -/

/-- The pointwise bound behind (4.36): the product of the square roots of the bounds (4.29) and
(4.35). -/
private theorem rpow_mul_rpow_le_of_mem_compl_bandSet {l : ℝ} (hl : 0 ≤ l) (n m : ℤ) {z : ℝ}
    (hz : z ∈ bandSetᶜ) :
    (∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in bandInterval 1 m, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * exp (3 / 2) / π ^ 2 * exp (-(2 * (n - m)) ^ 2 / 24)) *
        ENNReal.ofReal (exp (-z ^ 2 / 16) /
          √(z * (z - 1) * (z + 2 * (n - m)) * (z + 2 * (n - m) - 1)) *
            smoothedIndicator l ((z + 2 * (n + m)) / 4)) := by
  have h₁ := setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_exp l n hz
  have h₂ := setLIntegral_bandInterval_eNorm_momentumKernel_sq_le_exp_smoothedIndicator hl n m hz
  set μ : ℝ := 2 * (n - m) with hμ
  set f : ℝ := smoothedIndicator l ((z + 2 * (n + m)) / 4) with hf
  have hzμ : z + μ ∈ bandSetᶜ := by
    rw [hμ, show z + 2 * ((n : ℝ) - m) = z + 2 * ((n - m : ℤ) : ℝ) by push_cast; ring]
    exact (add_two_mul_intCast_mem_compl_bandSet _).2 hz
  have hp₁ := mul_sub_one_pos_of_notMem_Icc_zero_one (notMem_Icc_zero_one_of_mem_compl_bandSet hz)
  have hp₂ := mul_sub_one_pos_of_notMem_Icc_zero_one (notMem_Icc_zero_one_of_mem_compl_bandSet hzμ)
  have hP : 0 < z * (z - 1) * (z + μ) * (z + μ - 1) := by
    have h := mul_pos hp₁ hp₂
    rwa [← mul_assoc] at h
  have hf₀ : 0 ≤ f := smoothedIndicator_nonneg hl _
  set A : ℝ := exp 1 / π ^ 2 * exp (-z ^ 2 / 4) * (1 / (z * (z - 1))) with hA
  set B : ℝ := 4 * exp 2 / π ^ 2 * exp (z ^ 2 / 8) * exp (-μ ^ 2 / 12) * f ^ 2 *
    (1 / ((z + μ) * (z + μ - 1))) with hB
  set K : ℝ := 2 * exp (3 / 2) / π ^ 2 * exp (-μ ^ 2 / 24) with hK
  set G : ℝ := exp (-z ^ 2 / 16) / √(z * (z - 1) * (z + μ) * (z + μ - 1)) * f with hG
  have hA₀ : 0 ≤ A := mul_nonneg (by positivity) (one_div_nonneg.2 hp₁.le)
  have hB₀ : 0 ≤ B := mul_nonneg (by positivity) (one_div_nonneg.2 hp₂.le)
  have hK₀ : 0 ≤ K := by positivity
  have hG₀ : 0 ≤ G := mul_nonneg (div_nonneg (exp_pos _).le (sqrt_nonneg _)) hf₀
  have hE₁ : exp (3 / 2) ^ 2 = exp 1 * exp 2 := by
    rw [← exp_natCast_mul, ← exp_add]
    norm_num
  have hE₂ : exp (-μ ^ 2 / 24) ^ 2 = exp (-μ ^ 2 / 12) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hE₃ : exp (-z ^ 2 / 16) ^ 2 = exp (-z ^ 2 / 4) * exp (z ^ 2 / 8) := by
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have hK2 : K ^ 2 = 4 / π ^ 4 * (exp 1 * exp 2) * exp (-μ ^ 2 / 12) := by
    rw [hK]
    simp only [mul_pow, div_pow, hE₁, hE₂]
    ring
  have hG2 : G ^ 2 = exp (-z ^ 2 / 4) * exp (z ^ 2 / 8) * f ^ 2 *
      (1 / (z * (z - 1) * (z + μ) * (z + μ - 1))) := by
    rw [hG]
    simp only [mul_pow, div_pow, hE₃, sq_sqrt hP.le]
    ring
  have hAB : A * B = (K * G) ^ 2 := by
    rw [mul_pow, hK2, hG2, hA, hB, show z * (z - 1) * (z + μ) * (z + μ - 1) =
      z * (z - 1) * ((z + μ) * (z + μ - 1)) by ring]
    generalize z * (z - 1) = a
    generalize (z + μ) * (z + μ - 1) = b
    ring
  rw [← ENNReal.ofReal_mul hK₀]
  calc (∫⁻ x in bandInterval 1 n, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in bandInterval 1 m, ‖momentumKernel 1 l (x, z + 2 * n)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    _ ≤ ENNReal.ofReal A ^ (1 / 2 : ℝ) * ENNReal.ofReal B ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal (A * B) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_mul hA₀]
    _ = ENNReal.ofReal (K * G) := by
      rw [hAB, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← sqrt_eq_rpow,
        sqrt_sq (mul_nonneg hK₀ hG₀)]

/-- **Estimate (4.36)**, with the constant `C = 2 e ^ (3 / 2) / π²` and `μ = 2 (n - m)`,
`ν = 2 (n + m)`: the trace norm `‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁` is at most
`C e ^ (-μ² / 24) ∫_{Γᶜ} e ^ (-z² / 16) / √(z (z - 1) (z + μ) (z + μ - 1)) f_l ((z + ν) / 4) dz`. -/
theorem eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_exp {l : ℝ} (hl : 0 ≤ l)
    (n m : ℤ) :
    ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 ≤
      ENNReal.ofReal (2 * exp (3 / 2) / π ^ 2 * exp (-(2 * (n - m)) ^ 2 / 24)) *
        ∫⁻ z in bandSetᶜ, ENNReal.ofReal (exp (-z ^ 2 / 16) /
          √(z * (z - 1) * (z + 2 * (n - m)) * (z + 2 * (n - m) - 1)) *
            smoothedIndicator l ((z + 2 * (n + m)) / 4)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_shift hl n m).trans
    (setLIntegral_mono' measurableSet_bandSet.compl fun z hz ↦
      rpow_mul_rpow_le_of_mem_compl_bandSet hl n m hz)

/-! ### The sum over `ν`, (4.37) -/

/-- Every point of `Γᶜ` lies in one of the gaps `(2j + 1, 2j + 2)`. -/
private theorem exists_mem_Ioo_of_mem_compl_bandSet {z : ℝ} (hz : z ∈ bandSetᶜ) :
    ∃ j : ℤ, z ∈ Ioo (2 * j + 1 : ℝ) (2 * j + 2) := by
  rw [← dilate_one_bandSet_eq, compl_dilate_bandSet one_pos, mem_iUnion] at hz
  obtain ⟨j, hj⟩ := hz
  simp only [mul_one] at hj
  exact ⟨j, hj⟩

/-- For `z ∈ Γᶜ` there is a unique `ν_z = 2k ∈ 2ℤ` such that `ẑ = z - ν_z ∈ (-1, 0)`, see
(4.37). -/
theorem existsUnique_sub_two_mul_mem_Ioo_of_mem_compl_bandSet {z : ℝ} (hz : z ∈ bandSetᶜ) :
    ∃! k : ℤ, z - 2 * k ∈ Ioo (-1 : ℝ) 0 := by
  obtain ⟨j, hj₁, hj₂⟩ := exists_mem_Ioo_of_mem_compl_bandSet hz
  refine ⟨j + 1, ⟨by push_cast; linarith, by push_cast; linarith⟩, fun k ⟨hk₁, hk₂⟩ ↦ ?_⟩
  have h₁ : (k : ℝ) < j + 1 + 1 / 2 := by linarith
  have h₂ : (j : ℝ) + 1 - 1 / 2 < k := by linarith
  have h₃ : k < j + 2 := by
    have : (k : ℝ) < j + 2 := by linarith
    exact_mod_cast this
  have h₄ : j < k := by
    have : (j : ℝ) < k := by linarith
    exact_mod_cast this
  omega

/-- The identity in (4.37): for every `k₀ : ℤ` and `ẑ = z - 2k₀`,
`∑_{ν ∈ 2ℤ} f_l ((z + ν) / 4) = ∑_{ν ∈ ℤ} ∑_{σ ∈ {0, 1}} f_l (ẑ / 4 + σ / 2 + ν)`. In (4.37),
`2k₀ = ν_z`. -/
theorem tsum_ofReal_smoothedIndicator_add_two_mul_div_four_eq (l z : ℝ) (k₀ : ℤ) :
    ∑' k : ℤ, ENNReal.ofReal (smoothedIndicator l ((z + 2 * k) / 4)) =
      ∑' ν : ℤ, ∑ σ : Fin 2,
        ENNReal.ofReal (smoothedIndicator l ((z - 2 * k₀) / 4 + ((σ : ℕ) : ℝ) / 2 + ν)) := by
  rw [← (Equiv.subRight k₀).tsum_eq, ← (Int.divModEquiv 2).symm.tsum_eq, tsum_prod']
  refine tsum_congr fun ν ↦ ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 2
  simp only [Equiv.subRight_apply, Int.divModEquiv_symm_apply]
  push_cast
  ring

/-- **Estimate (4.37)**: there is a constant `C` such that `∑_{ν ∈ 2ℤ} f_l ((z + ν) / 4) ≤ C l`
for all `l ≥ 1` and all `z ∈ Γᶜ`. The two sums over `ν` with `σ = 0` and `σ = 1` are bounded by
Lemma A.1.1 (ii) with `q = 1` and `r = 1`. -/
theorem exists_forall_tsum_ofReal_smoothedIndicator_add_two_mul_div_four_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l → ∀ z ∈ bandSetᶜ,
      ∑' k : ℤ, ENNReal.ofReal (smoothedIndicator l ((z + 2 * k) / 4)) ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_smoothedIndicator_rpow_le_mul one_pos 1
  refine ⟨2 * |C|, by positivity, fun l hl z hz ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  obtain ⟨k₀, ⟨hk₁, hk₂⟩, -⟩ := existsUnique_sub_two_mul_mem_Ioo_of_mem_compl_bandSet hz
  rw [tsum_ofReal_smoothedIndicator_add_two_mul_div_four_eq l z k₀,
    Summable.tsum_finsetSum fun σ _ ↦ CompleteLattice.summable]
  have key : ∀ σ : Fin 2, ∑' ν : ℤ,
      ENNReal.ofReal (smoothedIndicator l ((z - 2 * k₀) / 4 + ((σ : ℕ) : ℝ) / 2 + ν)) ≤
        ENNReal.ofReal (|C| * l) := by
    intro σ
    have hσ : ((σ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 σ.isLt
    have hσ₀ : (0 : ℝ) ≤ ((σ : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨hs, hle⟩ := hC l (fun ν ↦ (z - 2 * k₀) / 4 + ((σ : ℕ) : ℝ) / 2 + ν) hl fun ν ↦ by
      rw [add_sub_cancel_right, abs_le]
      constructor <;> linarith
    simp only [rpow_one] at hs hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ν ↦ smoothedIndicator_nonneg hl₀ _) hs]
    exact ENNReal.ofReal_le_ofReal (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hl₀))
  calc ∑ σ : Fin 2, ∑' ν : ℤ,
        ENNReal.ofReal (smoothedIndicator l ((z - 2 * k₀) / 4 + ((σ : ℕ) : ℝ) / 2 + ν))
    _ ≤ ∑ _σ : Fin 2, ENNReal.ofReal (|C| * l) := Finset.sum_le_sum fun σ _ ↦ key σ
    _ = ENNReal.ofReal (2 * |C| * l) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_ofNat]

/-! ### The integral `𝒥(μ, j)`, (4.39) -/

/-- The integral
`𝒥(μ, j) = ∫_0^1 dz / √((z - j) (z - j - 1) (z - j + μ) (z - j + μ - 1))` of (4.39), as a lower
Lebesgue integral. -/
noncomputable def gapSingularityIntegral (μ j : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (1 / √((z - j) * (z - j - 1) * (z - j + μ) * (z - j + μ - 1)))

/-- `∫_0^1 dz / √(z (1 - z)) = π`, the largest of the four integrals in the proof of (4.39). A
primitive of the integrand is `z ↦ arcsin (2z - 1)`. -/
theorem lintegral_Ioo_zero_one_inv_sqrt_mul_one_sub :
    ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / √(z * (1 - z))) = ENNReal.ofReal π := by
  have hcont : ContinuousOn (fun z : ℝ ↦ arcsin (2 * z - 1)) (Icc 0 1) :=
    (continuous_arcsin.comp (by fun_prop)).continuousOn
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ arcsin (2 * z - 1)) (1 / √(z * (1 - z))) z := by
    intro z hz
    have h₁ : 2 * z - 1 ≠ -1 := by linarith [hz.1]
    have h₂ : 2 * z - 1 ≠ 1 := by linarith [hz.2]
    have h := (hasDerivAt_arcsin h₁ h₂).comp z (((hasDerivAt_id z).const_mul 2).sub_const 1)
    have hw : 0 < √(z * (1 - z)) := sqrt_pos.2 (mul_pos hz.1 (by linarith [hz.2]))
    have e : 1 / √(1 - (2 * z - 1) ^ 2) * (2 * 1) = 1 / √(z * (1 - z)) := by
      rw [show 1 - (2 * z - 1) ^ 2 = 2 ^ 2 * (z * (1 - z)) by ring, sqrt_mul (by norm_num),
        sqrt_sq (by norm_num)]
      field_simp
    rw [e] at h
    exact h
  have hpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 / √(z * (1 - z)) := fun z _ ↦ by positivity
  have hint : IntegrableOn (fun z : ℝ ↦ 1 / √(z * (1 - z))) (Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z _ ↦ by positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint)]
  norm_num [arcsin_one, arcsin_neg_one]

/-- An odd singularity `2k + 1` has distance at least `1 - z` from `z ∈ (0, 1)`, and distance at
least `1` unless it lies at `1`. -/
private theorem one_sub_le_abs_sub_two_mul_add_one {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    1 - z ≤ |z - (2 * k + 1)| ∧ (k ≠ 0 → 1 ≤ |z - (2 * k + 1)|) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have h : 1 ≤ z - (2 * k + 1) := by linarith
    rw [abs_of_pos (by linarith)]
    exact ⟨by linarith, fun _ ↦ h⟩
  · simp only [Int.cast_zero, mul_zero, zero_add, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
    rw [abs_sub_comm, abs_of_pos (by linarith)]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h : 1 ≤ (2 * k + 1) - z := by linarith
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact ⟨by linarith, fun _ ↦ h⟩

/-- An even singularity `2k` has distance at least `z` from `z ∈ (0, 1)`, and distance at least
`1` unless it lies at `0`. -/
private theorem le_abs_sub_two_mul {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    z ≤ |z - 2 * k| ∧ (k ≠ 0 → 1 ≤ |z - 2 * k|) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have h : 1 ≤ z - 2 * k := by linarith
    rw [abs_of_pos (by linarith)]
    exact ⟨by linarith, fun _ ↦ h⟩
  · simp only [Int.cast_zero, mul_zero, sub_zero, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
    rw [abs_of_pos hz₀]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h : 1 ≤ 2 * k - z := by linarith
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact ⟨by linarith, fun _ ↦ h⟩

/-- For `z ∈ (0, 1)` and an odd integer `a`, the product `(z - a) (z - a - 1)` is positive. -/
private theorem sub_mul_sub_sub_one_pos {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    0 < (z - (2 * k + 1)) * (z - (2 * k + 1) - 1) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  rcases le_or_gt 0 k with hk | hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    exact mul_pos (by linarith) (by linarith)

/-- The inspection of the singularities in the proof of (4.39), for `j = 2i + 1` and `μ = 2d`
with `d ≠ 0`: the four singularities `j`, `j + 1`, `j - μ`, `j - μ + 1` are integers, the odd ones
`j ≠ j - μ` can only lie at `1` and the even ones `j + 1 ≠ j - μ + 1` only at `0`, and all
others have distance at least `1` from `[0, 1]`. Hence the radicand of `𝒥(μ, j)` is at least
`z (1 - z)` on `(0, 1)`. -/
private theorem mul_one_sub_le_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {d : ℤ} (hd : d ≠ 0)
    (i : ℤ) :
    z * (1 - z) ≤ (z - (2 * i + 1)) * (z - (2 * i + 1) - 1) * (z - (2 * i + 1) + 2 * d) *
      (z - (2 * i + 1) + 2 * d - 1) := by
  -- the four singularities `j`, `j + 1`, `j - μ`, `j - μ + 1` with `j = 2 i + 1`, `μ = 2 d`
  have e₂ : z - (2 * i + 1) - 1 = z - 2 * ((i + 1 : ℤ) : ℝ) := by push_cast; ring
  have e₃ : z - (2 * i + 1) + 2 * d = z - (2 * ((i - d : ℤ) : ℝ) + 1) := by push_cast; ring
  have e₄ : z - (2 * i + 1) + 2 * d - 1 = z - 2 * ((i - d + 1 : ℤ) : ℝ) := by push_cast; ring
  obtain ⟨o₁, o₁'⟩ := one_sub_le_abs_sub_two_mul_add_one hz i
  obtain ⟨o₃, o₃'⟩ := one_sub_le_abs_sub_two_mul_add_one hz (i - d)
  obtain ⟨v₂, v₂'⟩ := le_abs_sub_two_mul hz (i + 1)
  obtain ⟨v₄, v₄'⟩ := le_abs_sub_two_mul hz (i - d + 1)
  have hz₀ := hz.1
  have hz₁ : 0 ≤ 1 - z := by linarith [hz.2]
  -- the two odd singularities `j` and `j - μ` cannot both lie at `1`
  have hodd : 1 - z ≤ |z - (2 * i + 1)| * |z - (2 * ((i - d : ℤ) : ℝ) + 1)| := by
    by_cases hi : i = 0
    · have h := o₃' (by omega)
      calc 1 - z = (1 - z) * 1 := (mul_one _).symm
        _ ≤ |z - (2 * i + 1)| * |z - (2 * ((i - d : ℤ) : ℝ) + 1)| :=
          mul_le_mul o₁ h zero_le_one (abs_nonneg _)
    · have h := o₁' hi
      calc 1 - z = 1 * (1 - z) := (one_mul _).symm
        _ ≤ |z - (2 * i + 1)| * |z - (2 * ((i - d : ℤ) : ℝ) + 1)| :=
          mul_le_mul h o₃ hz₁ (abs_nonneg _)
  -- the two even singularities `j + 1` and `j - μ + 1` cannot both lie at `0`
  have heven : z ≤ |z - 2 * ((i + 1 : ℤ) : ℝ)| * |z - 2 * ((i - d + 1 : ℤ) : ℝ)| := by
    by_cases hi : i + 1 = 0
    · have h := v₄' (by omega)
      calc z = z * 1 := (mul_one _).symm
        _ ≤ |z - 2 * ((i + 1 : ℤ) : ℝ)| * |z - 2 * ((i - d + 1 : ℤ) : ℝ)| :=
          mul_le_mul v₂ h zero_le_one (abs_nonneg _)
    · have h := v₂' hi
      calc z = 1 * z := (one_mul _).symm
        _ ≤ |z - 2 * ((i + 1 : ℤ) : ℝ)| * |z - 2 * ((i - d + 1 : ℤ) : ℝ)| :=
          mul_le_mul h v₄ hz₀.le (abs_nonneg _)
  have hp₁ := sub_mul_sub_sub_one_pos hz i
  have hp₂ := sub_mul_sub_sub_one_pos hz (i - d)
  have hp₂' : 0 < (z - (2 * i + 1) + 2 * d) * (z - (2 * i + 1) + 2 * d - 1) := by
    have e : (z - (2 * i + 1) + 2 * d) * (z - (2 * i + 1) + 2 * d - 1) =
        (z - (2 * ((i - d : ℤ) : ℝ) + 1)) * (z - (2 * ((i - d : ℤ) : ℝ) + 1) - 1) := by
      push_cast
      ring
    rw [e]
    exact hp₂
  calc z * (1 - z) = (1 - z) * z := mul_comm _ _
    _ ≤ (|z - (2 * i + 1)| * |z - (2 * ((i - d : ℤ) : ℝ) + 1)|) *
        (|z - 2 * ((i + 1 : ℤ) : ℝ)| * |z - 2 * ((i - d + 1 : ℤ) : ℝ)|) :=
      mul_le_mul hodd heven hz₀.le (by positivity)
    _ = |(z - (2 * i + 1)) * (z - (2 * i + 1) - 1)| *
        |(z - (2 * i + 1) + 2 * d) * (z - (2 * i + 1) + 2 * d - 1)| := by
      rw [abs_mul, abs_mul, e₂, e₄, e₃]
      ring
    _ = (z - (2 * i + 1)) * (z - (2 * i + 1) - 1) * (z - (2 * i + 1) + 2 * d) *
        (z - (2 * i + 1) + 2 * d - 1) := by
      rw [abs_of_pos hp₁, abs_of_pos hp₂']
      ring

/-- **Estimate (4.39)**: `𝒥(μ, j) ≤ π` for `0 ≠ μ ∈ 2ℤ` and `j ∈ 2ℤ + 1`. -/
theorem gapSingularityIntegral_le_pi {d : ℤ} (hd : d ≠ 0) (i : ℤ) :
    gapSingularityIntegral (2 * d) (2 * i + 1) ≤ ENNReal.ofReal π := by
  rw [gapSingularityIntegral, ← lintegral_Ioo_zero_one_inv_sqrt_mul_one_sub]
  refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  have hw : 0 < z * (1 - z) := mul_pos hz.1 (by linarith [hz.2])
  exact one_div_le_one_div_of_le (sqrt_pos.2 hw)
    (sqrt_le_sqrt (mul_one_sub_le_of_mem_Ioo hz hd i))

/-! ### The sum over the pairs of blocks, (4.38) and (4.40) -/

/-- The second inequality of (4.38): splitting `Γᶜ` into the gaps `(-j, -j + 1)`, `j ∈ 2ℤ + 1`,
and Lemma A.3.1 (i) give `∫_{Γᶜ} e ^ (-z² / 16) / √(z (z - 1) (z + μ) (z + μ - 1)) dz` is at most
`∑_j e ^ (1 / 8) e ^ (-j² / 32) 𝒥(μ, j)`. -/
theorem lintegral_compl_bandSet_le_tsum_gapSingularityIntegral (μ : ℝ) :
    ∫⁻ z in bandSetᶜ, ENNReal.ofReal (exp (-z ^ 2 / 16) / √(z * (z - 1) * (z + μ) * (z + μ - 1))) ≤
      ∑' i : ℤ, ENNReal.ofReal (exp (1 / 8) * exp (-(2 * i + 1) ^ 2 / 32)) *
        gapSingularityIntegral μ (2 * i + 1) := by
  have hsub : bandSetᶜ ⊆ ⋃ i : ℤ, Ioo (-(2 * i + 1 : ℝ)) (-(2 * i + 1) + 1) := by
    intro z hz
    obtain ⟨j, hj₁, hj₂⟩ := exists_mem_Ioo_of_mem_compl_bandSet hz
    refine mem_iUnion.2 ⟨-j - 1, ?_, ?_⟩ <;> push_cast <;> linarith
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans (tsum_le_tsum fun i ↦ ?_))
  set j : ℝ := 2 * i + 1 with hj
  have hpre : (fun z ↦ z - j) ⁻¹' Ioo (-j) (-j + 1) = Ioo 0 1 := by
    ext z
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hsubst := (measurePreserving_sub_right volume j).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight j)
    (fun z ↦ ENNReal.ofReal (exp (-z ^ 2 / 16) / √(z * (z - 1) * (z + μ) * (z + μ - 1))))
    (Ioo (-j) (-j + 1))
  rw [hpre] at hsubst
  rw [← hsubst, gapSingularityIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Lemma A.3.1 (i): `exp (-(z - j) ^ 2 / 16) ≤ exp (1 / 8) * exp (-j ^ 2 / 32)` for `z ∈ [0, 1]`
  have hz' : |z / 4| ≤ 1 / 4 := by
    rw [abs_of_pos (by linarith [hz.1])]
    linarith [hz.2]
  have h := exp_neg_sub_sq_le_of_abs_le hz' (j / 4)
  have e₁ : (z / 4 - j / 4) ^ 2 = (z - j) ^ 2 / 16 := by ring
  have e₂ : (j / 4) ^ 2 / 2 = j ^ 2 / 32 := by ring
  rw [e₁, show 2 * (1 / 4 : ℝ) ^ 2 = 1 / 8 by norm_num, neg_div (2 : ℝ), e₂, ← neg_div,
    ← neg_div] at h
  calc exp (-(z - j) ^ 2 / 16) /
        √((z - j) * (z - j - 1) * (z - j + μ) * (z - j + μ - 1))
    _ ≤ exp (1 / 8) * exp (-j ^ 2 / 32) /
        √((z - j) * (z - j - 1) * (z - j + μ) * (z - j + μ - 1)) := by gcongr
    _ = exp (1 / 8) * exp (-j ^ 2 / 32) *
        (1 / √((z - j) * (z - j - 1) * (z - j + μ) * (z - j + μ - 1))) := by ring

/-- The first inequality of **(4.38)**: summing (4.36) over all pairs `n ≠ m`, with the theorem of
Tonelli and with (4.37), gives for `l ≥ 1` and `μ = 2d` the bound
`∑_{n ≠ m} ‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁ ≤
C l ∑_{μ ∈ 2ℤ, μ ≠ 0} e ^ (-μ² / 24) ∫_{Γᶜ} e ^ (-z² / 16) / √(z (z - 1) (z + μ) (z + μ - 1))`. -/
theorem exists_forall_tsum_tsum_eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_tsum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n}, ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 ≤
        ENNReal.ofReal (C * l) * ∑' d : {d : ℤ // d ≠ 0}, ENNReal.ofReal (exp (-(2 * d) ^ 2 / 24)) *
          ∫⁻ z in bandSetᶜ, ENNReal.ofReal (exp (-z ^ 2 / 16) /
            √(z * (z - 1) * (z + 2 * d) * (z + 2 * d - 1))) := by
  obtain ⟨C₂, hC₂₀, hC₂⟩ := exists_forall_tsum_ofReal_smoothedIndicator_add_two_mul_div_four_le
  set C₁ : ℝ := 2 * exp (3 / 2) / π ^ 2 with hC₁
  have hC₁₀ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ * C₂, mul_nonneg hC₁₀ hC₂₀, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  -- the integrand of (4.36) without the factor `f_l`
  set F : ℤ → ℝ → ℝ≥0∞ := fun d z ↦ ENNReal.ofReal (exp (-z ^ 2 / 16) /
    √(z * (z - 1) * (z + 2 * d) * (z + 2 * d - 1))) with hF
  have hFm : ∀ d, Measurable (F d) := fun d ↦ by
    simp only [hF]
    fun_prop
  have hfm : ∀ k : ℤ, Measurable fun z : ℝ ↦
      ENNReal.ofReal (smoothedIndicator l ((z + 2 * k) / 4)) := fun k ↦
    ENNReal.measurable_ofReal.comp ((continuous_smoothedIndicator l).measurable.comp (by fun_prop))
  -- the bound (4.36), written in the summation variables `d = n - m` and `2 n - d = n + m`
  set B : ℤ → ℤ → ℝ≥0∞ := fun n d ↦ ENNReal.ofReal (C₁ * exp (-(2 * (d : ℝ)) ^ 2 / 24)) *
    ∫⁻ z in bandSetᶜ,
      F d z * ENNReal.ofReal (smoothedIndicator l ((z + 2 * ((2 * n - d : ℤ) : ℝ)) / 4)) with hB
  have step₁ : ∀ n m : ℤ, ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 ≤ B n (n - m) := by
    intro n m
    refine (eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_exp hl₀ n m).trans_eq ?_
    simp only [hB, hF]
    congr 1
    · push_cast
      rfl
    · refine lintegral_congr fun z ↦ ?_
      rw [← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le (sqrt_nonneg _))]
      congr 2
      · push_cast
        rfl
      · push_cast
        congr 1
        ring
  -- the sum over `n` for fixed `d`, with Tonelli's theorem and (4.37)
  have step₂ : ∀ d : ℤ, ∑' n : ℤ, B n d ≤ ENNReal.ofReal (C₁ * C₂ * l) *
      (ENNReal.ofReal (exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ∫⁻ z in bandSetᶜ, F d z) := by
    intro d
    simp only [hB]
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum (f := fun n z ↦ F d z *
      ENNReal.ofReal (smoothedIndicator l ((z + 2 * ((2 * n - d : ℤ) : ℝ)) / 4)))
      fun n ↦ ((hFm d).mul (hfm _)).aemeasurable]
    calc ENNReal.ofReal (C₁ * exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ∫⁻ z in bandSetᶜ, ∑' n : ℤ,
          F d z * ENNReal.ofReal (smoothedIndicator l ((z + 2 * ((2 * n - d : ℤ) : ℝ)) / 4))
      _ ≤ ENNReal.ofReal (C₁ * exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ∫⁻ z in bandSetᶜ,
          F d z * ENNReal.ofReal (C₂ * l) := by
        refine mul_le_mul_right ?_ _
        refine setLIntegral_mono' measurableSet_bandSet.compl fun z hz ↦ ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        have hinj : Function.Injective fun n : ℤ ↦ 2 * n - d := fun a b h ↦ by
          simp only at h
          omega
        exact (tsum_comp_le_tsum_of_injective hinj
          (fun k : ℤ ↦ ENNReal.ofReal (smoothedIndicator l ((z + 2 * (k : ℝ)) / 4)))).trans
            (hC₂ l hl z hz)
      _ = ENNReal.ofReal (C₁ * C₂ * l) *
          (ENNReal.ofReal (exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ∫⁻ z in bandSetᶜ, F d z) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC₁₀,
          ENNReal.ofReal_mul (mul_nonneg hC₁₀ hC₂₀), ENNReal.ofReal_mul hC₁₀,
          ENNReal.ofReal_mul hC₂₀]
        ring
  -- the change of the summation variables `(n, m) ↦ (n - m, n)`
  have e : ∀ n : ℤ, ∑' m : {m : ℤ // m ≠ n}, B n (n - m) = ∑' d : {d : ℤ // d ≠ 0}, B n d := by
    intro n
    let e : {m : ℤ // m ≠ n} ≃ {d : ℤ // d ≠ 0} :=
      (Equiv.subLeft n).subtypeEquiv fun m ↦ by
        simp only [Equiv.subLeft_apply, ne_eq, sub_eq_zero]
        exact ⟨fun h h' ↦ h h'.symm, fun h h' ↦ h h'.symm⟩
    exact e.tsum_eq (fun d ↦ B n d)
  calc ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n}, ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1
    _ ≤ ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n}, B n (n - m) :=
      tsum_le_tsum fun n ↦ tsum_le_tsum fun m ↦ step₁ n m
    _ = ∑' d : {d : ℤ // d ≠ 0}, ∑' n : ℤ, B n d := by
      rw [tsum_congr e, tsum_comm]
    _ ≤ ∑' d : {d : ℤ // d ≠ 0}, ENNReal.ofReal (C₁ * C₂ * l) *
        (ENNReal.ofReal (exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ∫⁻ z in bandSetᶜ, F d z) :=
      tsum_le_tsum fun d ↦ step₂ d
    _ = _ := by rw [ENNReal.tsum_mul_left]

/-- **Estimate (4.40)**: there is a constant `C` such that
`∑_{n ≠ m} ‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁ ≤ C l` for all `l ≥ 1`, where the sum runs over all pairs of
distinct connected components of `Γ`. It follows from (4.38) and (4.39). -/
theorem exists_forall_tsum_tsum_eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n}, ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_forall_tsum_tsum_eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le_tsum
  have hs₁ : Summable fun d : ℤ ↦ exp (-(2 * (d : ℝ)) ^ 2 / 24) :=
    (summable_exp_neg_mul_int_sub_sq (by norm_num : (0 : ℝ) < 1 / 6) 0).congr fun d ↦ by
      congr 1
      ring
  have hs₂ : Summable fun i : ℤ ↦ exp (-(2 * (i : ℝ) + 1) ^ 2 / 32) :=
    (summable_exp_neg_mul_int_sub_sq (by norm_num : (0 : ℝ) < 1 / 8) (-(1 / 2))).congr fun i ↦ by
      congr 1
      ring
  set S₁ : ℝ := ∑' d : ℤ, exp (-(2 * (d : ℝ)) ^ 2 / 24) with hS₁
  set S₂ : ℝ := ∑' i : ℤ, exp (-(2 * (i : ℝ) + 1) ^ 2 / 32) with hS₂
  have hS₁₀ : 0 ≤ S₁ := tsum_nonneg fun d ↦ (exp_pos _).le
  have hS₂₀ : 0 ≤ S₂ := tsum_nonneg fun i ↦ (exp_pos _).le
  set K : ℝ := exp (1 / 8) * S₂ * π with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨C * S₁ * K, by positivity, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  -- the second line of (4.38) together with (4.39)
  have key : ∀ d : {d : ℤ // d ≠ 0}, ∫⁻ z in bandSetᶜ, ENNReal.ofReal (exp (-z ^ 2 / 16) /
      √(z * (z - 1) * (z + 2 * ((d : ℤ) : ℝ)) * (z + 2 * ((d : ℤ) : ℝ) - 1))) ≤
        ENNReal.ofReal K := by
    intro d
    refine (lintegral_compl_bandSet_le_tsum_gapSingularityIntegral (2 * ((d : ℤ) : ℝ))).trans ?_
    calc ∑' i : ℤ, ENNReal.ofReal (exp (1 / 8) * exp (-(2 * i + 1) ^ 2 / 32)) *
          gapSingularityIntegral (2 * ((d : ℤ) : ℝ)) (2 * i + 1)
      _ ≤ ∑' i : ℤ, ENNReal.ofReal (exp (1 / 8) * exp (-(2 * i + 1) ^ 2 / 32)) *
          ENNReal.ofReal π :=
        tsum_le_tsum fun i ↦ mul_le_mul_right (gapSingularityIntegral_le_pi d.property i) _
      _ = ENNReal.ofReal K := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
          (hs₂.mul_left _), ← ENNReal.ofReal_mul (tsum_nonneg fun i ↦ by positivity),
          tsum_mul_left]
  calc ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n}, ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1
    _ ≤ ENNReal.ofReal (C * l) * ∑' d : {d : ℤ // d ≠ 0},
          ENNReal.ofReal (exp (-(2 * ((d : ℤ) : ℝ)) ^ 2 / 24)) *
            ∫⁻ z in bandSetᶜ, ENNReal.ofReal (exp (-z ^ 2 / 16) /
              √(z * (z - 1) * (z + 2 * ((d : ℤ) : ℝ)) * (z + 2 * ((d : ℤ) : ℝ) - 1))) :=
      hC l hl
    _ ≤ ENNReal.ofReal (C * l) * ∑' d : {d : ℤ // d ≠ 0},
          ENNReal.ofReal (exp (-(2 * ((d : ℤ) : ℝ)) ^ 2 / 24)) * ENNReal.ofReal K :=
      mul_le_mul_right (tsum_le_tsum fun d ↦ mul_le_mul_right (key d) _) _
    _ ≤ ENNReal.ofReal (C * l) * ∑' d : ℤ,
          ENNReal.ofReal (exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ENNReal.ofReal K :=
      mul_le_mul_right (tsum_comp_le_tsum_of_injective Subtype.val_injective
        fun d : ℤ ↦ ENNReal.ofReal (exp (-(2 * (d : ℝ)) ^ 2 / 24)) * ENNReal.ofReal K) _
    _ = ENNReal.ofReal (C * S₁ * K * l) := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ (exp_pos _).le) hs₁,
        ← ENNReal.ofReal_mul hS₁₀, ← ENNReal.ofReal_mul (mul_nonneg hC₀ hl₀)]
      congr 1
      ring

/-! ### The first sum in (4.22), (4.23) to (4.25) -/

/-- The operator `1_n T_l 1_m` for two connected components `I_n = [2n, 2n + 1]` and
`I_m = [2m, 2m + 1]` of `Γ`. The operator `1_n T_l 1_m T_l 1_n` of (4.22) is
`bandPairCut l n m ∘L bandPairCut l m n`. -/
noncomputable def bandPairCut (l : ℝ) (n m : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  momentumCut l (measurableSet_bandInterval 1 n) (measurableSet_bandInterval 1 m)

/-- The adjoint of `1_n T_l 1_m` is `1_m T_l 1_n`. -/
theorem adjoint_bandPairCut (l : ℝ) (n m : ℤ) : (bandPairCut l n m)† = bandPairCut l m n :=
  adjoint_momentumCut l _ _

/-- The first equality of (4.23): `‖1_n T_l 1_m T_l 1_n‖₁ = ‖1_m T_l 1_n‖₂²`. -/
theorem eSchattenNorm_one_bandPairCut_comp_bandPairCut (l : ℝ) (n m : ℤ) :
    (bandPairCut l n m ∘L bandPairCut l m n).eSchattenNorm 1 =
      (bandPairCut l m n).eSchattenNorm 2 ^ 2 := by
  rw [← adjoint_bandPairCut l m n, ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

/-- **Equation (4.23)**: `‖1_n T_l 1_m T_l 1_n‖₁ = ∫_{I_n × I_m} t_l (x, y)² dx dy`. -/
theorem eSchattenNorm_one_bandPairCut_comp_bandPairCut_eq_lintegral {l : ℝ} (hl : 0 ≤ l)
    (n m : ℤ) :
    (bandPairCut l n m ∘L bandPairCut l m n).eSchattenNorm 1 =
      ∫⁻ x in bandInterval 1 n, ∫⁻ y in bandInterval 1 m, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 := by
  rw [eSchattenNorm_one_bandPairCut_comp_bandPairCut, bandPairCut,
    eSchattenNorm_two_sq_momentumCut hl,
    lintegral_lintegral_swap (((measurable_momentumKernel 1 l).eNorm.pow_const 2).aemeasurable)]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rw [momentumKernel_comm]

/-- **The inclusion (4.24)**, with `Ω = {(x, y) : |x - y| ≥ 1}`. The thesis has the strict
inequality `|x - y| > 1`, for which the inclusion fails, see
`EnhancedAreaLaws.not_iUnion_bandInterval_one_prod_subset_lt`; the difference is a null set. -/
theorem iUnion_bandInterval_one_prod_subset :
    ⋃ (n : ℤ) (m : {m : ℤ // m ≠ n}), bandInterval 1 n ×ˢ bandInterval 1 m ⊆
      {p : ℝ × ℝ | 1 ≤ |p.1 - p.2|} := by
  intro p hp
  simp only [mem_iUnion, mem_prod] at hp
  obtain ⟨n, m, hx, hy⟩ := hp
  exact le_abs_sub_of_mem_bandInterval one_pos (Ne.symm m.property) hx hy

/-- The inclusion (4.24) as printed, with `Ω = {(x, y) : |x - y| > 1}`, is false: the point
`(1, 2)` lies in `[0, 1] × [2, 3]`. -/
theorem not_iUnion_bandInterval_one_prod_subset_lt :
    ¬ ⋃ (n : ℤ) (m : {m : ℤ // m ≠ n}), bandInterval 1 n ×ˢ bandInterval 1 m ⊆
      {p : ℝ × ℝ | 1 < |p.1 - p.2|} := by
  intro h
  have hp : ((1 : ℝ), (2 : ℝ)) ∈
      ⋃ (n : ℤ) (m : {m : ℤ // m ≠ n}), bandInterval 1 n ×ˢ bandInterval 1 m := by
    simp only [mem_iUnion, mem_prod]
    exact ⟨0, ⟨1, one_ne_zero⟩, by norm_num [mem_bandInterval], by norm_num [mem_bandInterval]⟩
  have h' := h hp
  norm_num at h'

/-- **Estimates (4.24) and (4.25)**: there is a constant `C` such that
`∑_{n ≠ m} ‖1_n T_l 1_m T_l 1_n‖₁ ≤ C l` for all `l ≥ 0`. The integral of `t_l²` over `Ω` is
estimated by `EnhancedAreaLaws.exists_forall_lintegral_momentumKernel_sq_of_le_abs_sub_le`, which
is (4.25). -/
theorem exists_forall_tsum_tsum_eSchattenNorm_one_bandPairCut_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l →
      ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n},
        (bandPairCut l n m ∘L bandPairCut l m n).eSchattenNorm 1 ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_momentumKernel_sq_of_le_abs_sub_le one_pos
  refine ⟨|C|, abs_nonneg C, fun l hl ↦ ?_⟩
  set Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ |p.1 - p.2|} with hΩ
  set H : ℝ × ℝ → ℝ≥0∞ := Ω.indicator fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2 with hH
  have hΩm : MeasurableSet Ω := measurableSet_le measurable_const (by fun_prop)
  have hHm : Measurable H := Measurable.indicator (by fun_prop) hΩm
  have hd : ∀ n : ℤ, Pairwise (Function.onFun Disjoint fun m : {m : ℤ // m ≠ n} ↦
      bandInterval 1 m) := fun n a b hab ↦
    pairwise_disjoint_bandInterval one_pos (Subtype.val_injective.ne hab)
  calc ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n},
        (bandPairCut l n m ∘L bandPairCut l m n).eSchattenNorm 1
    _ = ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n},
        ∫⁻ x in bandInterval 1 n, ∫⁻ y in bandInterval 1 m, ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 :=
      tsum_congr fun n ↦ tsum_congr fun m ↦
        eSchattenNorm_one_bandPairCut_comp_bandPairCut_eq_lintegral hl n m
    _ ≤ ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n},
        ∫⁻ x in bandInterval 1 n, ∫⁻ y in bandInterval 1 m, H (x, y) := by
      -- the inclusion (4.24)
      refine tsum_le_tsum fun n ↦ tsum_le_tsum fun m ↦ ?_
      refine setLIntegral_mono' (measurableSet_bandInterval 1 n) fun x hx ↦ ?_
      refine setLIntegral_mono' (measurableSet_bandInterval 1 m) fun y hy ↦ ?_
      have h : (x, y) ∈ Ω := iUnion_bandInterval_one_prod_subset
        (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, mk_mem_prod hx hy⟩⟩)
      rw [hH, indicator_of_mem h]
    _ = ∑' n : ℤ, ∫⁻ x in bandInterval 1 n, ∫⁻ y in ⋃ m : {m : ℤ // m ≠ n},
        bandInterval 1 m, H (x, y) := by
      refine tsum_congr fun n ↦ ?_
      rw [← lintegral_tsum fun m ↦ hHm.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_iUnion (fun m : {m : ℤ // m ≠ n} ↦ measurableSet_bandInterval 1 m) (hd n)]
    _ ≤ ∑' n : ℤ, ∫⁻ x in bandInterval 1 n, ∫⁻ y, H (x, y) :=
      tsum_le_tsum fun n ↦ lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in ⋃ n : ℤ, bandInterval 1 n, ∫⁻ y, H (x, y) :=
      (lintegral_iUnion (measurableSet_bandInterval 1) (pairwise_disjoint_bandInterval one_pos)
        _).symm
    _ ≤ ∫⁻ x, ∫⁻ y, H (x, y) := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (C * l) := hC l hl
    _ ≤ ENNReal.ofReal (|C| * l) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

/-! ### Step (ii): the estimate (4.22) with the corrections of the erratum -/

/-- `1_n T_l 1_{Γᶜ} T_l 1_{Γ \ I_n} = ∑_{m ≠ n} 1_n T_l 1_{Γᶜ} T_l 1_m` in the strong operator
topology, because `1_{Γ \ I_n} = ∑_{m ≠ n} 1_m`. -/
theorem hasSum_adjoint_gapBlock_comp_gapBlock_apply (l : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun m : {m : ℤ // m ≠ n} ↦ ((gapBlock 1 l n)† ∘L gapBlock 1 l m) u)
      (((gapBlock 1 l n)† ∘L gapRest 1 l n) u) := by
  have hd : Pairwise (Function.onFun Disjoint fun m : {m : ℤ // m ≠ n} ↦ bandInterval 1 m) :=
    fun a b hab ↦ pairwise_disjoint_bandInterval one_pos (Subtype.val_injective.ne hab)
  have h := Lp.hasSum_indicatorCLM_apply ℂ
    (fun m : {m : ℤ // m ≠ n} ↦ measurableSet_bandInterval 1 m) hd u
  rw [Lp.indicatorCLM_congr_set ℂ _
    ((measurableSet_dilate_bandSet 1).diff (measurableSet_bandInterval 1 n))
    (.of_eq (dilate_bandSet_diff_bandInterval one_pos n).symm)] at h
  exact ((gapBlock 1 l n)† ∘L (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet 1).compl ∘L
    momentumBoxOperator one_pos l)).hasSum h

/-- The trace norm of `1_n T_l 1_{Γᶜ} T_l 1_{Γ \ I_n}` is at most
`∑_{m ≠ n} ‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁`. -/
theorem eSchattenNorm_one_adjoint_gapBlock_comp_gapRest_le_tsum (l : ℝ) (n : ℤ) :
    ((gapBlock 1 l n)† ∘L gapRest 1 l n).eSchattenNorm 1 ≤
      ∑' m : {m : ℤ // m ≠ n}, ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 :=
  ContinuousLinearMap.eSchattenNorm_one_le_tsum_of_hasSum
    (hasSum_adjoint_gapBlock_comp_gapBlock_apply l n)

/-- Multiplication by an indicator function is idempotent. -/
private theorem indicatorCLM_indicatorCLM_self {s : Set ℝ} (hs : MeasurableSet s)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.indicatorCLM ℂ 2 volume hs (Lp.indicatorCLM ℂ 2 volume hs f) =
      Lp.indicatorCLM ℂ 2 volume hs f :=
  congrArg (fun X : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) ↦ X f)
    (Lp.isIdempotentElem_indicatorCLM ℂ hs)

/-- `1_n T_l 1_{Γ \ I_n} T_l 1_n = ∑_{m ≠ n} 1_n T_l 1_m T_l 1_n` in the strong operator topology,
the third equality of (4.21). -/
theorem hasSum_bandPairCut_comp_bandPairCut_apply (l : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun m : {m : ℤ // m ≠ n} ↦ (bandPairCut l n m ∘L bandPairCut l m n) u)
      (((offBlock 1 l n)† ∘L offBlock 1 l n) u) := by
  have hd : Pairwise (Function.onFun Disjoint fun m : {m : ℤ // m ≠ n} ↦ bandInterval 1 m) :=
    fun a b hab ↦ pairwise_disjoint_bandInterval one_pos (Subtype.val_injective.ne hab)
  have hD := (measurableSet_dilate_bandSet 1).diff (measurableSet_bandInterval 1 n)
  set w := momentumBoxOperator one_pos l
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) u) with hw
  have h := Lp.hasSum_indicatorCLM_apply ℂ
    (fun m : {m : ℤ // m ≠ n} ↦ measurableSet_bandInterval 1 m) hd w
  rw [Lp.indicatorCLM_congr_set ℂ _ hD
    (.of_eq (dilate_bandSet_diff_bandInterval one_pos n).symm)] at h
  have h' := (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
    momentumBoxOperator one_pos l).hasSum h
  have e₁ : (fun m : {m : ℤ // m ≠ n} ↦ (bandPairCut l n m ∘L bandPairCut l m n) u) =
      fun m : {m : ℤ // m ≠ n} ↦ (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
        momentumBoxOperator one_pos l)
          (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 (m : ℤ)) w) := by
    funext m
    simp only [bandPairCut, momentumCut, ContinuousLinearMap.comp_apply, hw]
    rw [indicatorCLM_indicatorCLM_self]
  have e₂ : ((offBlock 1 l n)† ∘L offBlock 1 l n) u =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval 1 n) ∘L
        momentumBoxOperator one_pos l) (Lp.indicatorCLM ℂ 2 volume hD w) := by
    rw [offBlock, adjoint_momentumCut]
    simp only [momentumCut, ContinuousLinearMap.comp_apply, hw]
    rw [indicatorCLM_indicatorCLM_self]
  rw [e₁, e₂]
  exact h'

/-- **Equation (4.21)** with the corrections (4.19′) and (4.20′) of the erratum, in the strong
operator topology: for every `u`, the vector `(s_1 (A_l) - s_1 (B_l)) u` is
`∑ n, ∑_{m ≠ n} (1_n T_l 1_{Γᶜ} T_l 1_m - 1_n T_l 1_m T_l 1_n) u +
(1_Γ (T_l - T_l²) 1_Γ - ∑ n, 1_n (T_l - T_l²) 1_n) u`, as an iterated series. -/
theorem exists_hasSum_hasSum_bandCut_mul_one_sub_sub_apply (l : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ v : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ n : ℤ, HasSum (fun m : {m : ℤ // m ≠ n} ↦
        ((gapBlock 1 l n)† ∘L gapBlock 1 l m - bandPairCut l n m ∘L bandPairCut l m n) u) (v n)) ∧
      HasSum v ((bandCut 1 l * (1 - bandCut 1 l) - blockOperator 1 l * (1 - blockOperator 1 l) -
        (defectCut 1 l - ∑' n, defectBlock 1 l n)) u) := by
  refine ⟨fun n ↦ ((gapBlock 1 l n)† ∘L gapRest 1 l n - (offBlock 1 l n)† ∘L offBlock 1 l n) u,
    fun n ↦ ?_, ?_⟩
  · simp only [sub_apply]
    exact (hasSum_adjoint_gapBlock_comp_gapBlock_apply l n u).sub
      (hasSum_bandPairCut_comp_bandPairCut_apply l n u)
  · have hsplit : bandCut 1 l * (1 - bandCut 1 l) - blockOperator 1 l * (1 - blockOperator 1 l) -
        (defectCut 1 l - ∑' n, defectBlock 1 l n) =
          (gapCut 1 l)† ∘L gapCut 1 l - ∑' n, (boundaryBlock 1 l n)† ∘L boundaryBlock 1 l n := by
      rw [bandCut_mul_one_sub, blockOperator_mul_one_sub_eq_add one_pos]
      abel
    rw [hsplit]
    exact hasSum_adjoint_gapBlock_comp_gapRest_sub_apply one_pos l u

/-- `‖1_{Γ \ I_n} T_l 1_n‖₂² = ∑_{m ≠ n} ‖1_n T_l 1_m T_l 1_n‖₁`. -/
theorem eSchattenNorm_two_sq_offBlock_eq_tsum {l : ℝ} (hl : 0 ≤ l) (n : ℤ) :
    (offBlock 1 l n).eSchattenNorm 2 ^ 2 =
      ∑' m : {m : ℤ // m ≠ n}, (bandPairCut l n m ∘L bandPairCut l m n).eSchattenNorm 1 := by
  have hd : Pairwise (Function.onFun Disjoint fun m : {m : ℤ // m ≠ n} ↦ bandInterval 1 m) :=
    fun a b hab ↦ pairwise_disjoint_bandInterval one_pos (Subtype.val_injective.ne hab)
  rw [eSchattenNorm_two_sq_offBlock 1 hl n, dilate_bandSet_diff_bandInterval one_pos n,
    lintegral_iUnion (fun m : {m : ℤ // m ≠ n} ↦ measurableSet_bandInterval 1 m) hd]
  refine tsum_congr fun m ↦ ?_
  rw [eSchattenNorm_one_bandPairCut_comp_bandPairCut, bandPairCut,
    eSchattenNorm_two_sq_momentumCut hl]

/-- **Estimate (4.22)** in the corrected form of the erratum: by (4.19′), (4.20′) and (4.21),
`‖s_1 (A_l) - s_1 (B_l)‖₁ ≤ ∑_{n ≠ m} ‖1_n T_l 1_m T_l 1_n‖₁ + ∑_{n ≠ m} ‖1_n T_l 1_{Γᶜ} T_l 1_m‖₁ +
2 ‖T_l - T_l²‖₁`, where `A_l = 1_Γ T_l 1_Γ`, `B_l = ∑ n, 1_n T_l 1_n` and `s_1 (λ) = λ (1 - λ)`. -/
theorem eSchattenNorm_one_bandCut_mul_one_sub_sub_le {l : ℝ} (hl : 0 ≤ l) :
    (bandCut 1 l * (1 - bandCut 1 l) -
        blockOperator 1 l * (1 - blockOperator 1 l)).eSchattenNorm 1 ≤
      ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n},
          (bandPairCut l n m ∘L bandPairCut l m n).eSchattenNorm 1 +
        ∑' n : ℤ, ∑' m : {m : ℤ // m ≠ n},
          ((gapBlock 1 l n)† ∘L gapBlock 1 l m).eSchattenNorm 1 +
        2 * (momentumDefect l).eSchattenNorm 1 := by
  have hsplit : bandCut 1 l * (1 - bandCut 1 l) - blockOperator 1 l * (1 - blockOperator 1 l) =
      ((gapCut 1 l)† ∘L gapCut 1 l - ∑' n, (boundaryBlock 1 l n)† ∘L boundaryBlock 1 l n) +
        (defectCut 1 l - ∑' n, defectBlock 1 l n) := by
    rw [bandCut_mul_one_sub, blockOperator_mul_one_sub_eq_add one_pos]
    abel
  rw [hsplit]
  refine (ContinuousLinearMap.eSchattenNorm_one_add_le _ _).trans
    (add_le_add ?_ (eSchattenNorm_one_defectCut_sub_le one_pos l))
  refine (eSchattenNorm_one_adjoint_gapCut_comp_sub_le one_pos l).trans ?_
  rw [tsum_add, add_comm]
  refine add_le_add (le_of_eq (tsum_congr fun n ↦ eSchattenNorm_two_sq_offBlock_eq_tsum hl n))
    (tsum_le_tsum fun n ↦ eSchattenNorm_one_adjoint_gapBlock_comp_gapRest_le_tsum l n)

/-- **Lemma 4.2.2** for `J = 1`, by the printed Step (ii): the estimates (4.22), (4.25) and (4.40),
together with Lemma 1 of the erratum for `p = 1` (`EnhancedAreaLaws.traceDefectBound`). -/
theorem exists_forall_eSchattenNorm_one_bandCut_mul_one_sub_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      (bandCut 1 l * (1 - bandCut 1 l) -
        blockOperator 1 l * (1 - blockOperator 1 l)).eSchattenNorm 1 ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := exists_forall_tsum_tsum_eSchattenNorm_one_bandPairCut_le
  obtain ⟨C₂, hC₂₀, hC₂⟩ :=
    exists_forall_tsum_tsum_eSchattenNorm_one_adjoint_gapBlock_comp_gapBlock_le
  obtain ⟨C₃, hC₃⟩ := traceDefectBound
  refine ⟨C₁ + C₂ + 2 * C₃, by positivity, fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  refine (eSchattenNorm_one_bandCut_mul_one_sub_sub_le hl₀).trans ?_
  calc _ ≤ ENNReal.ofReal (C₁ * l) + ENNReal.ofReal (C₂ * l) + 2 * (C₃ * ENNReal.ofReal l) := by
        gcongr
        exacts [hC₁ l hl₀, hC₂ l hl, hC₃ l hl]
    _ = ENNReal.ofReal ((C₁ + C₂ + 2 * C₃) * l) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₃.coe_nonneg,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-! ### Step (i) and Lemma 4.2.2 -/

/-- **Estimate (4.18)**: `‖s_J (A_l) - s_J (B_l)‖₁ ≤ J ‖s_1 (A_l) - s_1 (B_l)‖₁`, by the telescoping
identity (4.17) and the bounds (4.13). -/
theorem eSchattenNorm_one_bandCut_symm_sub_le_mul (l : ℝ) (J : ℕ) :
    ((bandCut 1 l * (1 - bandCut 1 l)) ^ J -
      (blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).eSchattenNorm 1 ≤
        J * (bandCut 1 l * (1 - bandCut 1 l) -
          blockOperator 1 l * (1 - blockOperator 1 l)).eSchattenNorm 1 := by
  have h1 : ‖bandCut 1 l * (1 - bandCut 1 l)‖₊ ≤ 1 := norm_bandCut_mul_one_sub_le 1 l
  have h2 : ‖blockOperator 1 l * (1 - blockOperator 1 l)‖₊ ≤ 1 :=
    norm_blockOperator_mul_one_sub_le one_pos l
  refine (ContinuousLinearMap.eSchattenNorm_one_pow_sub_pow_le h1 h2 J).trans_eq ?_
  rw [ENNReal.coe_one, one_pow, mul_one]

/-- **Lemma 4.2.2**, by the printed proof: for every `J` there is a constant `C ≥ 0` such that
`‖s_J (A_l) - s_J (B_l)‖₁ ≤ C l` for all `l ≥ 1`, where `s_J (λ) = (λ (1 - λ)) ^ J`,
`A_l = 1_Γ T_l 1_Γ` and `B_l = ∑ n, 1_n T_l 1_n`. -/
theorem exists_forall_eSchattenNorm_one_bandCut_symm_sub_le (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l →
      ((bandCut 1 l * (1 - bandCut 1 l)) ^ J -
        (blockOperator 1 l * (1 - blockOperator 1 l)) ^ J).eSchattenNorm 1 ≤
          ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC₀, hC⟩ := exists_forall_eSchattenNorm_one_bandCut_mul_one_sub_sub_le
  refine ⟨J * C, by positivity, fun l hl ↦ ?_⟩
  refine (eSchattenNorm_one_bandCut_symm_sub_le_mul l J).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hC l hl) _

end EnhancedAreaLaws
