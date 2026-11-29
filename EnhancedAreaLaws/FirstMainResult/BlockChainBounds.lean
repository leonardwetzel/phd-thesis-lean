/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BlockChainIntegrand
public import EnhancedAreaLaws.FirstMainResult.BoundaryWeight
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Constructions.PiFinProd

/-!
# The remainder terms in the proof of Lemma 4.2.7 (thesis, (4.55)-(4.63), (4.66)-(4.70))

The remainder terms (4.55) and (4.66) in the proof of Lemma 4.2.7 of the thesis are integrals over
`ℝ ^ J × ℝ ^ J`, respectively `ℝ ^ (J + 1) × ℝ ^ J`, of products of kernels along a chain. Here they
appear as the integrals of the absolute value of the integrand (4.54), respectively (4.65), times
the linear weight `1 + ∑ |Q_j|`, where the `Q_j` are the midpoints `(x_j + z_j) / 2` and
`(z_j + x_{j+1}) / 2` of consecutive points of the chain. This file shows, following the
computation of the thesis, that they are of order `(log l) ^ J`, respectively `(log l) ^ (J + 1)`:

* the Gaussian factors of the kernels `s_l` absorb the linear weight (equations (4.55)-(4.57),
  respectively (4.66), (4.67)), so that it remains to integrate the product of the absolute values
  of the sine kernels `k_l` along the chain;
* by Tonelli's theorem, the integral over each variable `z_j ∈ ℝ ∖ [0, β]` is bounded by
  `(18 l / π²) √(h (l x_j) h (l x_{j+1}))` with `h = h_{βl}` (equations (4.58), (4.59));
* the remaining integral over `x ∈ [0, β] ^ J` factorizes into one-dimensional integrals, which are
  evaluated by (4.63). For (4.66), the kernel `k_l (x_{J+1} - x_1)` which closes the chain is
  bounded by (4.68), and the remaining double integral is estimated by (4.70).

## Main definitions

* `EnhancedAreaLaws.sineChainIntegrand β l J`: the integrand on the left of (4.58).
* `EnhancedAreaLaws.sineChainIntegrandSucc β l J`: the integrand on the left of (4.67).

## Main statements

* `EnhancedAreaLaws.exists_forall_abs_blockChainIntegrand_mul_le`: equations (4.55)-(4.57).
* `EnhancedAreaLaws.lintegral_sineChainIntegrand_le`: equations (4.58)-(4.63).
* `EnhancedAreaLaws.exists_forall_lintegral_abs_blockChainIntegrand_mul_le`: the remainder term
  (4.55) is of order `(log l) ^ J`.
* `EnhancedAreaLaws.exists_forall_abs_blockChainIntegrandSucc_mul_le`: equations (4.66), (4.67).
* `EnhancedAreaLaws.lintegral_sineChainIntegrandSucc_le`: equations (4.67)-(4.70).
* `EnhancedAreaLaws.exists_forall_lintegral_abs_blockChainIntegrandSucc_mul_le`: the remainder
  term (4.66) is of order `(log l) ^ (J + 1)`.

## Implementation notes

All integrals over `ℝ ^ J × ℝ ^ J` and `ℝ ^ (J + 1) × ℝ ^ J` are Lebesgue integrals of functions
with values in `ℝ≥0∞`, so that Tonelli's theorem applies without integrability conditions. The
function `ψ (u) = 1_{[0, β]} (u) √(18 l / π² h (l u))` is `chainWeight β l`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace EnhancedAreaLaws

/-! ### The integrands -/

/-- The integrand on the left of (4.58): the product of the absolute values of the sine kernels
along the chain, for `x ∈ [0, β] ^ J` and `z ∈ (ℝ \ [0, β]) ^ J`. -/
noncomputable def sineChainIntegrand (β l : ℝ) (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) : ℝ :=
  (∏ j, (Icc 0 β).indicator 1 (p.1 j)) * (∏ j, (Icc 0 β)ᶜ.indicator 1 (p.2 j)) *
    ∏ j, |sineKernel l (p.1 j - p.2 j)| * |sineKernel l (p.2 j - p.1 (finRotate J j))|

/-- The integrand on the left of (4.67). -/
noncomputable def sineChainIntegrandSucc (β l : ℝ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) : ℝ :=
  (∏ i, (Icc 0 β).indicator 1 (p.1 i)) * (∏ j, (Icc 0 β)ᶜ.indicator 1 (p.2 j)) *
    (|sineKernel l (p.1 (Fin.last J) - p.1 0)| *
      ∏ j : Fin J, |sineKernel l (p.1 j.castSucc - p.2 j)| * |sineKernel l (p.2 j - p.1 j.succ)|)

private theorem indicator_one_nonneg (s : Set ℝ) (t : ℝ) : 0 ≤ s.indicator (1 : ℝ → ℝ) t :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t

private theorem abs_indicator_one (s : Set ℝ) (t : ℝ) :
    |s.indicator (1 : ℝ → ℝ) t| = s.indicator 1 t :=
  abs_of_nonneg (indicator_one_nonneg s t)

/-- The integrand on the left of (4.58) is nonnegative. -/
theorem sineChainIntegrand_nonneg (β l : ℝ) (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    0 ≤ sineChainIntegrand β l J p :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ indicator_one_nonneg _ _)
    (Finset.prod_nonneg fun _ _ ↦ indicator_one_nonneg _ _))
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The integrand on the left of (4.67) is nonnegative. -/
theorem sineChainIntegrandSucc_nonneg (β l : ℝ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) : 0 ≤ sineChainIntegrandSucc β l J p :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ indicator_one_nonneg _ _)
    (Finset.prod_nonneg fun _ _ ↦ indicator_one_nonneg _ _))
    (mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- The integrand on the left of (4.58) is measurable. -/
theorem measurable_sineChainIntegrand (β l : ℝ) (J : ℕ) :
    Measurable (sineChainIntegrand β l J) := by
  have h₁ : Measurable ((Icc (0 : ℝ) β).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc
  have h₂ : Measurable ((Icc (0 : ℝ) β)ᶜ.indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc.compl
  have hk : Measurable fun q ↦ |sineKernel l q| := (continuous_sineKernel l).abs.measurable
  have hx : ∀ j : Fin J, Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) ↦ p.1 j := fun j ↦
    (measurable_pi_apply j).comp measurable_fst
  have hz : ∀ j : Fin J, Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) ↦ p.2 j := fun j ↦
    (measurable_pi_apply j).comp measurable_snd
  unfold sineChainIntegrand
  exact ((Finset.measurable_prod _ fun j _ ↦ h₁.comp (hx j)).mul
    (Finset.measurable_prod _ fun j _ ↦ h₂.comp (hz j))).mul
      (Finset.measurable_prod _ fun j _ ↦
        (hk.comp ((hx j).sub (hz j))).mul (hk.comp ((hz j).sub (hx _))))

/-- The integrand on the left of (4.67) is measurable. -/
theorem measurable_sineChainIntegrandSucc (β l : ℝ) (J : ℕ) :
    Measurable (sineChainIntegrandSucc β l J) := by
  have h₁ : Measurable ((Icc (0 : ℝ) β).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc
  have h₂ : Measurable ((Icc (0 : ℝ) β)ᶜ.indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc.compl
  have hk : Measurable fun q ↦ |sineKernel l q| := (continuous_sineKernel l).abs.measurable
  have hx : ∀ i : Fin (J + 1), Measurable fun p : (Fin (J + 1) → ℝ) × (Fin J → ℝ) ↦ p.1 i :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hz : ∀ j : Fin J, Measurable fun p : (Fin (J + 1) → ℝ) × (Fin J → ℝ) ↦ p.2 j := fun j ↦
    (measurable_pi_apply j).comp measurable_snd
  unfold sineChainIntegrandSucc
  exact ((Finset.measurable_prod _ fun i _ ↦ h₁.comp (hx i)).mul
    (Finset.measurable_prod _ fun j _ ↦ h₂.comp (hz j))).mul
      ((hk.comp ((hx _).sub (hx _))).mul
        (Finset.measurable_prod _ fun j _ ↦
          (hk.comp ((hx _).sub (hz j))).mul (hk.comp ((hz j).sub (hx _)))))

private theorem sineChainIntegrand_of_notMem {β l : ℝ} {J : ℕ}
    {p : (Fin J → ℝ) × (Fin J → ℝ)} {j : Fin J} (hj : p.1 j ∉ Icc 0 β) :
    sineChainIntegrand β l J p = 0 := by
  rw [sineChainIntegrand, Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj 1),
    zero_mul, zero_mul]

private theorem sineChainIntegrandSucc_of_notMem {β l : ℝ} {J : ℕ}
    {p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)} {i : Fin (J + 1)} (hi : p.1 i ∉ Icc 0 β) :
    sineChainIntegrandSucc β l J p = 0 := by
  rw [sineChainIntegrandSucc,
    Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi 1), zero_mul, zero_mul]

/-! ### The Gaussian factors absorb the linear weight, equations (4.55)-(4.57) -/

/-- The absolute value of the integrand (4.54) is the integrand on the left of (4.58) times the
Gaussian factors of the kernels `s_l`. -/
theorem abs_blockChainIntegrand_one_eq (β l : ℝ) (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    |blockChainIntegrand β l 1 J p| = sineChainIntegrand β l J p *
      ∏ j, Real.exp (-(p.1 j - p.2 j) ^ 2 / 4) *
        Real.exp (-(p.2 j - p.1 (finRotate J j)) ^ 2 / 4) := by
  simp only [blockChainIntegrand, sineChainIntegrand, weightedGaussSineKernel_one,
    gaussSineKernel, abs_mul, Finset.abs_prod, abs_indicator_one, Real.abs_exp,
    Finset.prod_mul_distrib]
  ring

/-- The absolute value of the integrand (4.65) is the integrand on the left of (4.67) times the
Gaussian factors of the kernels `s_l`. -/
theorem abs_blockChainIntegrandSucc_one_eq (β l : ℝ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    |blockChainIntegrandSucc β l 1 J p| = sineChainIntegrandSucc β l J p *
      (Real.exp (-(p.1 (Fin.last J) - p.1 0) ^ 2 / 4) *
        ∏ j : Fin J, Real.exp (-(p.1 j.castSucc - p.2 j) ^ 2 / 4) *
          Real.exp (-(p.2 j - p.1 j.succ) ^ 2 / 4)) := by
  simp only [blockChainIntegrandSucc, sineChainIntegrandSucc, weightedGaussSineKernel_one,
    gaussSineKernel, abs_mul, Finset.abs_prod, abs_indicator_one, Real.abs_exp,
    Finset.prod_mul_distrib]
  ring

private theorem gaussFactor_le_one (q : ℝ) : Real.exp (-q ^ 2 / 4) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q])

/-- A product of factors in `[0, 1]` is at most each of its factors. -/
private theorem prod_le_of_le_one {ι : Type*} [Fintype ι] {f : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h₁ : ∀ i, f i ≤ 1) (i : ι) : ∏ j, f j ≤ f i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (h₀ i) (Finset.prod_le_one₀ (fun j _ ↦ h₀ j) fun j _ ↦ h₁ j)

/-- For `x ∈ [0, β]`, the summand `|x_j + z_j| / 2 + |z_j + x_{j+1}| / 2` of the linear weight is
at most `β + |z_j|`. -/
private theorem abs_add_div_two_add_abs_add_div_two_le {β x y z : ℝ} (hx : x ∈ Icc 0 β)
    (hy : y ∈ Icc 0 β) : |x + z| / 2 + |z + y| / 2 ≤ β + |z| := by
  have h₁ := abs_add_le x z
  have h₂ := abs_add_le z y
  rw [abs_of_nonneg hx.1] at h₁
  rw [abs_of_nonneg hy.1] at h₂
  linarith [hx.2, hy.2]

/-- **Equations (4.56), (4.57)** for the integrand (4.54): for `x ∈ [0, β] ^ J`, the product of
the Gaussian factors times the linear weight is bounded. -/
private theorem prod_exp_mul_weight_le {β C₀ : ℝ} (hβ : 0 ≤ β)
    (hC₀ : ∀ x ∈ Icc (0 : ℝ) β, ∀ z : ℝ, (1 + |z|) * Real.exp (-(x - z) ^ 2 / 4) ≤ C₀)
    {J : ℕ} {x z : Fin J → ℝ} (hx : ∀ j, x j ∈ Icc 0 β) :
    (∏ j, Real.exp (-(x j - z j) ^ 2 / 4) * Real.exp (-(z j - x (finRotate J j)) ^ 2 / 4)) *
        (1 + ∑ j, (|x j + z j| / 2 + |z j + x (finRotate J j)| / 2)) ≤
      1 + J * ((β + 1) * C₀) := by
  have h₀ : ∀ j, 0 ≤ Real.exp (-(x j - z j) ^ 2 / 4) *
      Real.exp (-(z j - x (finRotate J j)) ^ 2 / 4) := fun j ↦ by positivity
  have h₁ : ∀ j, Real.exp (-(x j - z j) ^ 2 / 4) *
      Real.exp (-(z j - x (finRotate J j)) ^ 2 / 4) ≤ 1 := fun j ↦
    (mul_le_of_le_one_right (Real.exp_pos _).le (gaussFactor_le_one _)).trans
      (gaussFactor_le_one _)
  set E := ∏ j, Real.exp (-(x j - z j) ^ 2 / 4) * Real.exp (-(z j - x (finRotate J j)) ^ 2 / 4)
  have hE₀ : 0 ≤ E := Finset.prod_nonneg fun j _ ↦ h₀ j
  have hE₁ : E ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ h₀ j) fun j _ ↦ h₁ j
  have hterm : ∀ j, E * (β + |z j|) ≤ (β + 1) * C₀ := fun j ↦
    calc E * (β + |z j|)
      _ ≤ Real.exp (-(x j - z j) ^ 2 / 4) * ((β + 1) * (1 + |z j|)) :=
        mul_le_mul ((prod_le_of_le_one h₀ h₁ j).trans
          (mul_le_of_le_one_right (Real.exp_pos _).le (gaussFactor_le_one _)))
          (by nlinarith [mul_nonneg hβ (abs_nonneg (z j))]) (by positivity) (Real.exp_pos _).le
      _ = (β + 1) * ((1 + |z j|) * Real.exp (-(x j - z j) ^ 2 / 4)) := by ring
      _ ≤ (β + 1) * C₀ := mul_le_mul_of_nonneg_left (hC₀ _ (hx j) _) (by positivity)
  calc E * (1 + ∑ j, (|x j + z j| / 2 + |z j + x (finRotate J j)| / 2))
    _ ≤ E * (1 + ∑ j, (β + |z j|)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
        abs_add_div_two_add_abs_add_div_two_le (hx j) (hx _))) hE₀
    _ = E + ∑ j, E * (β + |z j|) := by rw [mul_add, mul_one, Finset.mul_sum]
    _ ≤ 1 + ∑ _j : Fin J, (β + 1) * C₀ :=
      add_le_add hE₁ (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = 1 + J * ((β + 1) * C₀) := by simp

/-- **Equations (4.66), (4.67)**: for `x ∈ [0, β] ^ (J + 1)`, the product of the Gaussian factors
times the linear weight is bounded. -/
private theorem exp_mul_prod_exp_mul_weight_le {β C₀ : ℝ} (hβ : 0 ≤ β)
    (hC₀ : ∀ x ∈ Icc (0 : ℝ) β, ∀ z : ℝ, (1 + |z|) * Real.exp (-(x - z) ^ 2 / 4) ≤ C₀)
    {J : ℕ} {x : Fin (J + 1) → ℝ} {z : Fin J → ℝ} (hx : ∀ i, x i ∈ Icc 0 β) :
    (Real.exp (-(x (Fin.last J) - x 0) ^ 2 / 4) *
        ∏ j : Fin J, Real.exp (-(x j.castSucc - z j) ^ 2 / 4) *
          Real.exp (-(z j - x j.succ) ^ 2 / 4)) *
        (1 + (|x (Fin.last J) + x 0| / 2 +
          ∑ j : Fin J, (|x j.castSucc + z j| / 2 + |z j + x j.succ| / 2))) ≤
      1 + β + J * ((β + 1) * C₀) := by
  have h₀ : ∀ j : Fin J, 0 ≤ Real.exp (-(x j.castSucc - z j) ^ 2 / 4) *
      Real.exp (-(z j - x j.succ) ^ 2 / 4) := fun j ↦ by positivity
  have h₁ : ∀ j : Fin J, Real.exp (-(x j.castSucc - z j) ^ 2 / 4) *
      Real.exp (-(z j - x j.succ) ^ 2 / 4) ≤ 1 := fun j ↦
    (mul_le_of_le_one_right (Real.exp_pos _).le (gaussFactor_le_one _)).trans
      (gaussFactor_le_one _)
  set P := ∏ j : Fin J, Real.exp (-(x j.castSucc - z j) ^ 2 / 4) *
    Real.exp (-(z j - x j.succ) ^ 2 / 4)
  have hP₀ : 0 ≤ P := Finset.prod_nonneg fun j _ ↦ h₀ j
  have hP₁ : P ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ h₀ j) fun j _ ↦ h₁ j
  set E := Real.exp (-(x (Fin.last J) - x 0) ^ 2 / 4) * P
  have hE₀ : 0 ≤ E := mul_nonneg (Real.exp_pos _).le hP₀
  have hE₁ : E ≤ 1 :=
    (mul_le_of_le_one_right (Real.exp_pos _).le hP₁).trans (gaussFactor_le_one _)
  have hEj : ∀ j : Fin J, E ≤ Real.exp (-(x j.castSucc - z j) ^ 2 / 4) := fun j ↦
    calc E
      _ ≤ 1 * P := mul_le_mul_of_nonneg_right (gaussFactor_le_one _) hP₀
      _ = P := one_mul P
      _ ≤ Real.exp (-(x j.castSucc - z j) ^ 2 / 4) * Real.exp (-(z j - x j.succ) ^ 2 / 4) :=
        prod_le_of_le_one h₀ h₁ j
      _ ≤ Real.exp (-(x j.castSucc - z j) ^ 2 / 4) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (gaussFactor_le_one _)
  have hlast : |x (Fin.last J) + x 0| / 2 ≤ β := by
    rw [abs_of_nonneg (add_nonneg (hx _).1 (hx 0).1)]
    linarith [(hx (Fin.last J)).2, (hx 0).2]
  have hterm : ∀ j : Fin J, E * (β + |z j|) ≤ (β + 1) * C₀ := fun j ↦
    calc E * (β + |z j|)
      _ ≤ Real.exp (-(x j.castSucc - z j) ^ 2 / 4) * ((β + 1) * (1 + |z j|)) :=
        mul_le_mul (hEj j) (by nlinarith [mul_nonneg hβ (abs_nonneg (z j))]) (by positivity)
          (Real.exp_pos _).le
      _ = (β + 1) * ((1 + |z j|) * Real.exp (-(x j.castSucc - z j) ^ 2 / 4)) := by ring
      _ ≤ (β + 1) * C₀ := mul_le_mul_of_nonneg_left (hC₀ _ (hx _) _) (by positivity)
  calc E * (1 + (|x (Fin.last J) + x 0| / 2 +
        ∑ j : Fin J, (|x j.castSucc + z j| / 2 + |z j + x j.succ| / 2)))
    _ ≤ E * (1 + (β + ∑ j : Fin J, (β + |z j|))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hlast (Finset.sum_le_sum
        fun j _ ↦ abs_add_div_two_add_abs_add_div_two_le (hx _) (hx _)))) hE₀
    _ = E * (1 + β) + ∑ j : Fin J, E * (β + |z j|) := by rw [← Finset.mul_sum]; ring
    _ ≤ 1 * (1 + β) + ∑ _j : Fin J, (β + 1) * C₀ :=
      add_le_add (mul_le_mul_of_nonneg_right hE₁ (by positivity))
        (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = 1 + β + J * ((β + 1) * C₀) := by simp

/-- **Equations (4.55)-(4.57)**: the Gaussian factors absorb the weight `1 + ∑ |Q_j|`. -/
theorem exists_forall_abs_blockChainIntegrand_mul_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (p : (Fin J → ℝ) × (Fin J → ℝ)),
      |blockChainIntegrand β l 1 J p| *
          (1 + ∑ j, (|p.1 j + p.2 j| / 2 + |p.2 j + p.1 (finRotate J j)| / 2)) ≤
        C * sineChainIntegrand β l J p := by
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_forall_one_add_abs_mul_exp_le β
  refine ⟨1 + J * ((β + 1) * C₀), by positivity, fun l p ↦ ?_⟩
  rw [abs_blockChainIntegrand_one_eq, mul_assoc]
  by_cases hx : ∀ j, p.1 j ∈ Icc 0 β
  · rw [mul_comm _ (sineChainIntegrand β l J p)]
    exact mul_le_mul_of_nonneg_left (prod_exp_mul_weight_le hβ.le hC₀' hx)
      (sineChainIntegrand_nonneg β l J p)
  · obtain ⟨j, hj⟩ := not_forall.1 hx
    simp [sineChainIntegrand_of_notMem hj]

/-- **Equation (4.66) → (4.67)**. -/
theorem exists_forall_abs_blockChainIntegrandSucc_mul_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)),
      |blockChainIntegrandSucc β l 1 J p| *
          (1 + (|p.1 (Fin.last J) + p.1 0| / 2 +
            ∑ j : Fin J, (|p.1 j.castSucc + p.2 j| / 2 + |p.2 j + p.1 j.succ| / 2))) ≤
        C * sineChainIntegrandSucc β l J p := by
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_forall_one_add_abs_mul_exp_le β
  refine ⟨1 + β + J * ((β + 1) * C₀), by positivity, fun l p ↦ ?_⟩
  rw [abs_blockChainIntegrandSucc_one_eq, mul_assoc]
  by_cases hx : ∀ i, p.1 i ∈ Icc 0 β
  · rw [mul_comm _ (sineChainIntegrandSucc β l J p)]
    exact mul_le_mul_of_nonneg_left (exp_mul_prod_exp_mul_weight_le hβ.le hC₀' hx)
      (sineChainIntegrandSucc_nonneg β l J p)
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    simp [sineChainIntegrandSucc_of_notMem hi]

/-! ### The integral over the variables outside `[0, β]`, equations (4.58), (4.59) -/

/-- The function `ψ (u) = 1_{[0, β]} (u) √(18 l / π² h (l u))`, `h = h_{βl}`, with values in
`ℝ≥0∞`. -/
private noncomputable def chainWeight (β l : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc 0 β).indicator fun u ↦
    ENNReal.ofReal (√(18 * l / π ^ 2 * boundaryWeight (β * l) (l * u)))

private theorem measurable_chainWeight (β l : ℝ) : Measurable (chainWeight β l) :=
  (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Icc

private theorem chainWeight_of_mem {β l u : ℝ} (hu : u ∈ Icc 0 β) :
    chainWeight β l u = ENNReal.ofReal (√(18 * l / π ^ 2 * boundaryWeight (β * l) (l * u))) :=
  Set.indicator_of_mem hu _

private theorem chainWeight_of_notMem {β l u : ℝ} (hu : u ∉ Icc 0 β) : chainWeight β l u = 0 :=
  Set.indicator_of_notMem hu _

private theorem mul_mem_Icc_mul {β l u : ℝ} (hl : 0 ≤ l) (hu : u ∈ Icc 0 β) :
    l * u ∈ Icc 0 (β * l) :=
  ⟨mul_nonneg hl hu.1, by rw [mul_comm β]; exact mul_le_mul_of_nonneg_left hu.2 hl⟩

private theorem ofReal_indicator_one_mul (s : Set ℝ) (g : ℝ → ℝ) (t : ℝ) :
    ENNReal.ofReal (s.indicator 1 t * g t) = s.indicator (fun t ↦ ENNReal.ofReal (g t)) t := by
  by_cases ht : t ∈ s
  · simp [Set.indicator_of_mem ht]
  · simp [Set.indicator_of_notMem ht]

/-- The integral over `z ∈ ℝ ∖ [0, β]` of the two sine kernels adjacent to `z`, as a Lebesgue
integral. -/
private theorem lintegral_indicator_compl_Icc_eq (β l u v : ℝ) :
    ∫⁻ t, (Icc 0 β)ᶜ.indicator
        (fun t ↦ ENNReal.ofReal (|sineKernel l (u - t)| * |sineKernel l (t - v)|)) t =
      ENNReal.ofReal (∫ t in (Icc 0 β)ᶜ, |sineKernel l (u - t)| * |sineKernel l (t - v)|) := by
  rw [lintegral_indicator measurableSet_Icc.compl, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_compl_Icc_abs_sineKernel_mul l β u v)
    (Eventually.of_forall fun t ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]

/-- **Equations (4.58), (4.59)** in the form `W (u, v) ≤ ψ (u) ψ (v)`. -/
private theorem ofReal_integral_compl_Icc_le_chainWeight_mul {β l u v : ℝ} (hl : 0 < l)
    (hu : u ∈ Icc 0 β) (hv : v ∈ Icc 0 β) :
    ENNReal.ofReal (∫ t in (Icc 0 β)ᶜ, |sineKernel l (u - t)| * |sineKernel l (t - v)|) ≤
      chainWeight β l u * chainWeight β l v := by
  have hc : 0 ≤ 18 * l / π ^ 2 := by positivity
  have hhu := (boundaryWeight_pos (mul_mem_Icc_mul hl.le hu)).le
  rw [chainWeight_of_mem hu, chainWeight_of_mem hv, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc,
    ← Real.sqrt_mul hhu]
  exact ENNReal.ofReal_le_ofReal (integral_compl_Icc_abs_sineKernel_mul_le hl hu hv)

private theorem sineChainIntegrand_eq_prod {β l : ℝ} {J : ℕ} {x : Fin J → ℝ}
    (hx : ∀ j, x j ∈ Icc 0 β) (z : Fin J → ℝ) :
    sineChainIntegrand β l J (x, z) = ∏ j, (Icc 0 β)ᶜ.indicator 1 (z j) *
      (|sineKernel l (x j - z j)| * |sineKernel l (z j - x (finRotate J j))|) := by
  have h₁ : ∏ j, (Icc 0 β).indicator (1 : ℝ → ℝ) (x j) = 1 :=
    Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hx j) 1
  simp only [sineChainIntegrand]
  rw [h₁, one_mul]
  exact Finset.prod_mul_distrib.symm

private theorem sineChainIntegrandSucc_eq_mul_prod {β l : ℝ} {J : ℕ} {x : Fin (J + 1) → ℝ}
    (hx : ∀ i, x i ∈ Icc 0 β) (z : Fin J → ℝ) :
    sineChainIntegrandSucc β l J (x, z) = |sineKernel l (x (Fin.last J) - x 0)| *
      ∏ j : Fin J, (Icc 0 β)ᶜ.indicator 1 (z j) *
        (|sineKernel l (x j.castSucc - z j)| * |sineKernel l (z j - x j.succ)|) := by
  have h₁ : ∏ i, (Icc 0 β).indicator (1 : ℝ → ℝ) (x i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hx i) 1
  simp only [sineChainIntegrandSucc]
  rw [h₁, one_mul, Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun j : Fin J ↦ (Icc 0 β)ᶜ.indicator (1 : ℝ → ℝ) (z j))]
  ring

/-- **Equations (4.58), (4.59)**: the integral over `z ∈ (ℝ ∖ [0, β]) ^ J` of the integrand on the
left of (4.58) is at most `∏ j, ψ (x_j) ψ (x_{j+1})`. -/
private theorem lintegral_ofReal_sineChainIntegrand_le {β l : ℝ} (hl : 0 < l) {J : ℕ}
    (x : Fin J → ℝ) :
    ∫⁻ z, ENNReal.ofReal (sineChainIntegrand β l J (x, z)) ≤
      ∏ j, chainWeight β l (x j) * chainWeight β l (x (finRotate J j)) := by
  by_cases hx : ∀ j, x j ∈ Icc 0 β
  · have hθ : ∀ j, Measurable ((Icc 0 β)ᶜ.indicator fun t ↦
        ENNReal.ofReal (|sineKernel l (x j - t)| * |sineKernel l (t - x (finRotate J j))|)) :=
      fun j ↦ (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Icc.compl
    have h : ∀ z : Fin J → ℝ, ENNReal.ofReal (sineChainIntegrand β l J (x, z)) =
        ∏ j, (Icc 0 β)ᶜ.indicator (fun t ↦ ENNReal.ofReal
          (|sineKernel l (x j - t)| * |sineKernel l (t - x (finRotate J j))|)) (z j) := by
      intro z
      rw [sineChainIntegrand_eq_prod hx, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg (indicator_one_nonneg _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact Finset.prod_congr rfl fun j _ ↦ ofReal_indicator_one_mul _
        (fun t ↦ |sineKernel l (x j - t)| * |sineKernel l (t - x (finRotate J j))|) (z j)
    calc ∫⁻ z, ENNReal.ofReal (sineChainIntegrand β l J (x, z))
      _ = ∫⁻ z : Fin J → ℝ, ∏ j, (Icc 0 β)ᶜ.indicator (fun t ↦ ENNReal.ofReal
          (|sineKernel l (x j - t)| * |sineKernel l (t - x (finRotate J j))|)) (z j) :=
        lintegral_congr h
      _ = ∏ j, ∫⁻ t, (Icc 0 β)ᶜ.indicator (fun t ↦ ENNReal.ofReal
          (|sineKernel l (x j - t)| * |sineKernel l (t - x (finRotate J j))|)) t :=
        lintegral_fin_nat_prod_eq_prod volume hθ
      _ ≤ ∏ j, chainWeight β l (x j) * chainWeight β l (x (finRotate J j)) := by
        refine Finset.prod_le_prod fun j _ ↦ ?_
        rw [lintegral_indicator_compl_Icc_eq]
        exact ofReal_integral_compl_Icc_le_chainWeight_mul hl (hx j) (hx _)
  · obtain ⟨j, hj⟩ := not_forall.1 hx
    have h : ∀ z, sineChainIntegrand β l J (x, z) = 0 := fun z ↦
      sineChainIntegrand_of_notMem (p := (x, z)) hj
    simp [h]

/-- **Equations (4.58), (4.59), (4.68)** for the integrand on the left of (4.67): the integral
over `z ∈ (ℝ ∖ [0, β]) ^ J` is at most
`(3 l / π) / (1 + l |x_{J+1} - x_1|) ∏ j, ψ (x_j) ψ (x_{j+1})`. -/
private theorem lintegral_ofReal_sineChainIntegrandSucc_le {β l : ℝ} (hl : 0 < l) {J : ℕ}
    (x : Fin (J + 1) → ℝ) :
    ∫⁻ z, ENNReal.ofReal (sineChainIntegrandSucc β l J (x, z)) ≤
      ENNReal.ofReal (3 * l / π / (1 + l * |x (Fin.last J) - x 0|)) *
        ∏ j : Fin J, chainWeight β l (x j.castSucc) * chainWeight β l (x j.succ) := by
  by_cases hx : ∀ i, x i ∈ Icc 0 β
  · have hθ : ∀ j : Fin J, Measurable ((Icc 0 β)ᶜ.indicator fun t ↦
        ENNReal.ofReal (|sineKernel l (x j.castSucc - t)| * |sineKernel l (t - x j.succ)|)) :=
      fun j ↦ (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Icc.compl
    have h : ∀ z : Fin J → ℝ, ENNReal.ofReal (sineChainIntegrandSucc β l J (x, z)) =
        ENNReal.ofReal |sineKernel l (x (Fin.last J) - x 0)| *
          ∏ j : Fin J, (Icc 0 β)ᶜ.indicator (fun t ↦ ENNReal.ofReal
            (|sineKernel l (x j.castSucc - t)| * |sineKernel l (t - x j.succ)|)) (z j) := by
      intro z
      rw [sineChainIntegrandSucc_eq_mul_prod hx, ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦
          mul_nonneg (indicator_one_nonneg _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ ofReal_indicator_one_mul _
        (fun t ↦ |sineKernel l (x j.castSucc - t)| * |sineKernel l (t - x j.succ)|) (z j))
    calc ∫⁻ z, ENNReal.ofReal (sineChainIntegrandSucc β l J (x, z))
      _ = ENNReal.ofReal |sineKernel l (x (Fin.last J) - x 0)| *
          ∫⁻ z : Fin J → ℝ, ∏ j : Fin J, (Icc 0 β)ᶜ.indicator (fun t ↦ ENNReal.ofReal
            (|sineKernel l (x j.castSucc - t)| * |sineKernel l (t - x j.succ)|)) (z j) := by
        rw [lintegral_congr h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal |sineKernel l (x (Fin.last J) - x 0)| *
          ∏ j : Fin J, ∫⁻ t, (Icc 0 β)ᶜ.indicator (fun t ↦ ENNReal.ofReal
            (|sineKernel l (x j.castSucc - t)| * |sineKernel l (t - x j.succ)|)) t := by
        rw [volume_pi, lintegral_fin_nat_prod_eq_prod volume hθ]
      _ ≤ ENNReal.ofReal (3 * l / π / (1 + l * |x (Fin.last J) - x 0|)) *
          ∏ j : Fin J, chainWeight β l (x j.castSucc) * chainWeight β l (x j.succ) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (abs_sineKernel_le_three_mul_div hl.le _))
          (Finset.prod_le_prod fun j _ ↦ ?_)
        rw [lintegral_indicator_compl_Icc_eq]
        exact ofReal_integral_compl_Icc_le_chainWeight_mul hl (hx _) (hx _)
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    have h : ∀ z, sineChainIntegrandSucc β l J (x, z) = 0 := fun z ↦
      sineChainIntegrandSucc_of_notMem (p := (x, z)) hi
    simp [h]

/-! ### The integrals over the variables in `[0, β]`, equations (4.60)-(4.63) and (4.68)-(4.70) -/

/-- **Equation (4.63)**: `∫ ψ² = (18 l / π²) ∫_0^β h (l u) du = (36 / π²) log (1 + β l / 2)`. -/
private theorem lintegral_chainWeight_mul_self {β l : ℝ} (hβ : 0 < β) (hl : 0 < l) :
    ∫⁻ u, chainWeight β l u * chainWeight β l u =
      ENNReal.ofReal (36 / π ^ 2 * Real.log (1 + β * l / 2)) := by
  have hc : 0 ≤ 18 * l / π ^ 2 := by positivity
  have hnn : ∀ u ∈ Icc 0 β, 0 ≤ 18 * l / π ^ 2 * boundaryWeight (β * l) (l * u) := fun u hu ↦
    mul_nonneg hc (boundaryWeight_pos (mul_mem_Icc_mul hl.le hu)).le
  have hcont : ContinuousOn (fun u ↦ 18 * l / π ^ 2 * boundaryWeight (β * l) (l * u))
      (Icc 0 β) :=
    continuousOn_const.mul ((continuousOn_boundaryWeight (β * l)).comp
      (continuous_const_mul l).continuousOn fun u hu ↦ mul_mem_Icc_mul hl.le hu)
  have h : ∀ u, chainWeight β l u * chainWeight β l u = (Icc 0 β).indicator
      (fun u ↦ ENNReal.ofReal (18 * l / π ^ 2 * boundaryWeight (β * l) (l * u))) u := by
    intro u
    by_cases hu : u ∈ Icc 0 β
    · rw [chainWeight_of_mem hu, Set.indicator_of_mem hu,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hnn u hu)]
    · rw [chainWeight_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]
  rw [lintegral_congr h, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hnn)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hβ.le,
    intervalIntegral.integral_const_mul, integral_boundaryWeight_mul hl hβ.le]
  congr 1
  field_simp
  ring

private theorem lintegral_chainWeight_sq {β l : ℝ} (hβ : 0 < β) (hl : 0 < l) :
    ∫⁻ u, chainWeight β l u ^ 2 = ENNReal.ofReal (36 / π ^ 2 * Real.log (1 + β * l / 2)) := by
  rw [← lintegral_chainWeight_mul_self hβ hl]
  exact lintegral_congr fun u ↦ sq _

private theorem ofReal_mul_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c = ENNReal.ofReal (a * b * c) := by
  rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]

/-- **Equation (4.70)**: the double integral of the kernel `(3 l / π) / (1 + l |u - v|)` against
`ψ (u) ψ (v)`. -/
private theorem lintegral_lintegral_chainWeight_le {β l : ℝ} (hβ : 0 < β) (hl : 0 < l) :
    ∫⁻ u, ∫⁻ v, ENNReal.ofReal (3 * l / π / (1 + l * |v - u|)) * chainWeight β l u *
        chainWeight β l v ≤
      ENNReal.ofReal (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2)) := by
  have hc : 0 ≤ 18 * l / π ^ 2 := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, ∀ p, F p = 3 * l / π / (1 + l * |p.2 - p.1|) *
      √(18 * l / π ^ 2 * boundaryWeight (β * l) (l * p.1)) *
      √(18 * l / π ^ 2 * boundaryWeight (β * l) (l * p.2)) := ⟨_, fun _ ↦ rfl⟩
  have hF₀ : ∀ p, 0 ≤ F p := fun p ↦ by rw [hF]; positivity
  have hg : ContinuousOn (fun u ↦ boundaryWeight (β * l) (l * u)) (Icc 0 β) :=
    (continuousOn_boundaryWeight (β * l)).comp (continuous_const_mul l).continuousOn
      fun u hu ↦ mul_mem_Icc_mul hl.le hu
  have hS : MeasurableSet (Icc (0 : ℝ) β ×ˢ Icc 0 β) := measurableSet_Icc.prod measurableSet_Icc
  have hFc : ContinuousOn F (Icc 0 β ×ˢ Icc 0 β) := by
    have h₁ : Continuous fun p : ℝ × ℝ ↦ 3 * l / π / (1 + l * |p.2 - p.1|) :=
      continuous_const.div (by fun_prop) fun p ↦ by positivity
    have h₂ : ContinuousOn (fun p : ℝ × ℝ ↦ boundaryWeight (β * l) (l * p.1))
        (Icc 0 β ×ˢ Icc 0 β) := hg.comp continuousOn_fst fun p hp ↦ hp.1
    have h₃ : ContinuousOn (fun p : ℝ × ℝ ↦ boundaryWeight (β * l) (l * p.2))
        (Icc 0 β ×ˢ Icc 0 β) := hg.comp continuousOn_snd fun p hp ↦ hp.2
    refine ContinuousOn.congr ?_ fun p _ ↦ hF p
    exact (h₁.continuousOn.mul (continuousOn_const.mul h₂).sqrt).mul
      (continuousOn_const.mul h₃).sqrt
  have hFi : IntegrableOn F (Icc 0 β ×ˢ Icc 0 β) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpt : ∀ u v, ENNReal.ofReal (3 * l / π / (1 + l * |v - u|)) * chainWeight β l u *
      chainWeight β l v =
        (Icc 0 β ×ˢ Icc 0 β).indicator (fun p ↦ ENNReal.ofReal (F p)) (u, v) := by
    intro u v
    by_cases hu : u ∈ Icc 0 β
    · by_cases hv : v ∈ Icc 0 β
      · rw [chainWeight_of_mem hu, chainWeight_of_mem hv,
          Set.indicator_of_mem (Set.mk_mem_prod hu hv), hF]
        exact ofReal_mul_mul (by positivity) (Real.sqrt_nonneg _)
      · have huv : (u, v) ∉ Icc 0 β ×ˢ Icc 0 β := fun h ↦ hv h.2
        rw [chainWeight_of_notMem hv, Set.indicator_of_notMem huv, mul_zero]
    · have huv : (u, v) ∉ Icc 0 β ×ˢ Icc 0 β := fun h ↦ hu h.1
      rw [chainWeight_of_notMem hu, Set.indicator_of_notMem huv, mul_zero, zero_mul]
  have hmeas : AEMeasurable ((Icc 0 β ×ˢ Icc 0 β).indicator fun p ↦ ENNReal.ofReal (F p))
      (volume.prod volume) :=
    (aemeasurable_indicator_iff hS).2 hFi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hreal : ∫ u in Icc 0 β, ∫ v in Icc 0 β, F (u, v) ≤
      216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2) := by
    have hF' : ∀ u v, F (u, v) = 3 * l / π * (√(18 * l / π ^ 2) * √(18 * l / π ^ 2)) *
        (√(boundaryWeight (β * l) (l * u)) * √(boundaryWeight (β * l) (l * v)) /
          (1 + l * |u - v|)) := by
      intro u v
      simp only [hF, Real.sqrt_mul hc, abs_sub_comm v u]
      ring
    have hI : ∫ u in Icc 0 β, ∫ v in Icc 0 β, F (u, v) =
        3 * l / π * (√(18 * l / π ^ 2) * √(18 * l / π ^ 2)) *
          ∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β,
            √(boundaryWeight (β * l) (l * u)) * √(boundaryWeight (β * l) (l * v)) /
              (1 + l * |u - v|) := by
      simp only [hF', integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hβ.le]
    rw [hI, Real.mul_self_sqrt hc]
    calc 3 * l / π * (18 * l / π ^ 2) * ∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β,
          √(boundaryWeight (β * l) (l * u)) * √(boundaryWeight (β * l) (l * v)) /
            (1 + l * |u - v|)
      _ ≤ 3 * l / π * (18 * l / π ^ 2) *
          (4 / l ^ 2 * Real.log (1 + β * l) * Real.log (1 + β * l / 2)) :=
        mul_le_mul_of_nonneg_left (integral_integral_sqrt_boundaryWeight_mul_div_le hl hβ.le)
          (by positivity)
      _ = 216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2) := by
        field_simp
        ring
  calc ∫⁻ u, ∫⁻ v, ENNReal.ofReal (3 * l / π / (1 + l * |v - u|)) * chainWeight β l u *
        chainWeight β l v
    _ = ∫⁻ u, ∫⁻ v, (Icc 0 β ×ˢ Icc 0 β).indicator (fun p ↦ ENNReal.ofReal (F p)) (u, v) :=
      lintegral_congr fun u ↦ lintegral_congr fun v ↦ hpt u v
    _ = ∫⁻ p, (Icc 0 β ×ˢ Icc 0 β).indicator (fun p ↦ ENNReal.ofReal (F p)) p
          ∂(volume.prod volume) := (lintegral_prod _ hmeas).symm
    _ = ∫⁻ p in Icc 0 β ×ˢ Icc 0 β, ENNReal.ofReal (F p) ∂(volume.prod volume) :=
      lintegral_indicator hS _
    _ = ENNReal.ofReal (∫ p in Icc 0 β ×ˢ Icc 0 β, F p ∂(volume.prod volume)) :=
      (ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF₀)).symm
    _ = ENNReal.ofReal (∫ u in Icc 0 β, ∫ v in Icc 0 β, F (u, v)) := by
      rw [setIntegral_prod _ hFi]
    _ ≤ ENNReal.ofReal (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2)) :=
      ENNReal.ofReal_le_ofReal hreal

/-- **Equations (4.58)-(4.63)**. -/
theorem lintegral_sineChainIntegrand_le {β : ℝ} (hβ : 0 < β) {l : ℝ} (hl : 0 < l) (J : ℕ) :
    ∫⁻ p, ENNReal.ofReal (sineChainIntegrand β l J p) ≤
      ENNReal.ofReal ((36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ J) := by
  have hlog : 0 ≤ 36 / π ^ 2 * Real.log (1 + β * l / 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mul_pos hβ hl]))
  rw [Measure.volume_eq_prod, lintegral_prod _
    (measurable_sineChainIntegrand β l J).ennreal_ofReal.aemeasurable,
    ENNReal.ofReal_pow hlog, ← lintegral_chainWeight_mul_self hβ hl]
  calc ∫⁻ x, ∫⁻ z, ENNReal.ofReal (sineChainIntegrand β l J (x, z))
    _ ≤ ∫⁻ x : Fin J → ℝ, ∏ j, chainWeight β l (x j) * chainWeight β l (x (finRotate J j)) :=
      lintegral_mono fun x ↦ lintegral_ofReal_sineChainIntegrand_le hl x
    _ = (∫⁻ u, chainWeight β l u * chainWeight β l u) ^ J :=
      lintegral_pi_prod_mul_comp_perm volume (measurable_chainWeight β l)
        (measurable_chainWeight β l) (finRotate J)

/-- **Equations (4.67)-(4.70)**. -/
theorem lintegral_sineChainIntegrandSucc_le {β : ℝ} (hβ : 0 < β) {l : ℝ} (hl : 0 < l) {J : ℕ}
    (hJ : J ≠ 0) :
    ∫⁻ p, ENNReal.ofReal (sineChainIntegrandSucc β l J p) ≤
      ENNReal.ofReal ((36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ (J - 1) *
        (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  have hlog : 0 ≤ 36 / π ^ 2 * Real.log (1 + β * l / 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mul_pos hβ hl]))
  have hφ : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (3 * l / π / (1 + l * |p.2 - p.1|)) := by
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _
    (measurable_sineChainIntegrandSucc β l (m + 1)).ennreal_ofReal.aemeasurable,
    Nat.add_sub_cancel, ENNReal.ofReal_mul (pow_nonneg hlog m), ENNReal.ofReal_pow hlog,
    ← lintegral_chainWeight_sq hβ hl]
  calc ∫⁻ x, ∫⁻ z, ENNReal.ofReal (sineChainIntegrandSucc β l (m + 1) (x, z))
    _ ≤ ∫⁻ x : Fin (m + 1 + 1) → ℝ,
          ENNReal.ofReal (3 * l / π / (1 + l * |x (Fin.last (m + 1)) - x 0|)) *
            ∏ j : Fin (m + 1), chainWeight β l (x j.castSucc) * chainWeight β l (x j.succ) :=
      lintegral_mono fun x ↦ lintegral_ofReal_sineChainIntegrandSucc_le hl x
    _ = (∫⁻ t, chainWeight β l t ^ 2) ^ m * ∫⁻ u, ∫⁻ v,
          ENNReal.ofReal (3 * l / π / (1 + l * |v - u|)) * chainWeight β l u *
            chainWeight β l v :=
      lintegral_pi_fin_chain volume hφ (measurable_chainWeight β l) m
    _ ≤ (∫⁻ t, chainWeight β l t ^ 2) ^ m *
          ENNReal.ofReal (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2)) :=
      mul_le_mul' le_rfl (lintegral_lintegral_chainWeight_le hβ hl)

/-! ### The remainder terms are of order `(log l) ^ J`, respectively `(log l) ^ (J + 1)` -/

/-- For `l ≥ 2` both logarithms `log (1 + β l / 2)` and `log (1 + β l)` are bounded by a constant
times `log l`. -/
private theorem exists_log_one_add_mul_le {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℝ, 2 ≤ l →
      Real.log (1 + β * l / 2) ≤ K * Real.log l ∧ Real.log (1 + β * l) ≤ K * Real.log l := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogβ : 0 ≤ Real.log (1 + β) := Real.log_nonneg (by linarith)
  refine ⟨1 + Real.log (1 + β) / Real.log 2, by positivity, fun l hl ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  have hβl : 0 ≤ β * l := mul_nonneg hβ hl₀.le
  have h₁ : Real.log (1 + β * l) ≤ Real.log (1 + β) + Real.log l := by
    rw [← Real.log_mul (by linarith) hl₀.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h₂ : Real.log (1 + β) ≤ Real.log (1 + β) / Real.log 2 * Real.log l := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog₂]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hl) hlogβ
  have h₃ : Real.log (1 + β * l / 2) ≤ Real.log (1 + β * l) :=
    Real.log_le_log (by linarith) (by linarith)
  constructor <;> nlinarith

/-- The remainder term (4.55) is of order `(log l) ^ J`. -/
theorem exists_forall_lintegral_abs_blockChainIntegrand_mul_le {β : ℝ} (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ∫⁻ p : (Fin J → ℝ) × (Fin J → ℝ), ENNReal.ofReal (|blockChainIntegrand β l 1 J p| *
          (1 + ∑ j, (|p.1 j + p.2 j| / 2 + |p.2 j + p.1 (finRotate J j)| / 2))) ≤
        ENNReal.ofReal (C * Real.log l ^ J) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_forall_abs_blockChainIntegrand_mul_le hβ J
  obtain ⟨K, hK, hKl⟩ := exists_log_one_add_mul_le hβ.le
  refine ⟨C₁ * (36 / π ^ 2 * K) ^ J, by positivity, fun l hl ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  have hA₀ : 0 ≤ 36 / π ^ 2 * Real.log (1 + β * l / 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mul_pos hβ hl₀]))
  have hA : 36 / π ^ 2 * Real.log (1 + β * l / 2) ≤ 36 / π ^ 2 * K * Real.log l := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKl l hl).1 (by positivity)
  calc ∫⁻ p, ENNReal.ofReal (|blockChainIntegrand β l 1 J p| *
        (1 + ∑ j, (|p.1 j + p.2 j| / 2 + |p.2 j + p.1 (finRotate J j)| / 2)))
    _ ≤ ∫⁻ p, ENNReal.ofReal C₁ * ENNReal.ofReal (sineChainIntegrand β l J p) :=
      lintegral_mono fun p ↦
        (ENNReal.ofReal_le_ofReal (hb l p)).trans_eq (ENNReal.ofReal_mul hC₁)
    _ = ENNReal.ofReal C₁ * ∫⁻ p, ENNReal.ofReal (sineChainIntegrand β l J p) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ((36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ J) :=
      mul_le_mul' le_rfl (lintegral_sineChainIntegrand_le hβ hl₀ J)
    _ = ENNReal.ofReal (C₁ * (36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ J) :=
      (ENNReal.ofReal_mul hC₁).symm
    _ ≤ ENNReal.ofReal (C₁ * (36 / π ^ 2 * K * Real.log l) ^ J) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀ hA J) hC₁)
    _ = ENNReal.ofReal (C₁ * (36 / π ^ 2 * K) ^ J * Real.log l ^ J) := by
      congr 1
      ring

/-- The remainder term (4.66) is of order `(log l) ^ (J + 1)`. -/
theorem exists_forall_lintegral_abs_blockChainIntegrandSucc_mul_le {β : ℝ} (hβ : 0 < β) {J : ℕ}
    (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l →
      ∫⁻ p : (Fin (J + 1) → ℝ) × (Fin J → ℝ), ENNReal.ofReal (|blockChainIntegrandSucc β l 1 J p| *
          (1 + (|p.1 (Fin.last J) + p.1 0| / 2 +
            ∑ j : Fin J, (|p.1 j.castSucc + p.2 j| / 2 + |p.2 j + p.1 j.succ| / 2)))) ≤
        ENNReal.ofReal (C * Real.log l ^ (J + 1)) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_forall_abs_blockChainIntegrandSucc_mul_le hβ J
  obtain ⟨K, hK, hKl⟩ := exists_log_one_add_mul_le hβ.le
  refine ⟨C₁ * ((36 / π ^ 2 * K) ^ (J - 1) * (216 / π ^ 3 * K * K)), by positivity,
    fun l hl ↦ ?_⟩
  have hl₀ : 0 < l := by linarith
  have hL : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
  have hL₁ : 0 ≤ Real.log (1 + β * l / 2) := Real.log_nonneg (by linarith [mul_pos hβ hl₀])
  have hL₂ : 0 ≤ Real.log (1 + β * l) := Real.log_nonneg (by linarith [mul_pos hβ hl₀])
  have hK₁ := (hKl l hl).1
  have hK₂ := (hKl l hl).2
  have hB : (36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ (J - 1) *
        (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2)) ≤
      (36 / π ^ 2 * K) ^ (J - 1) * (216 / π ^ 3 * K * K) * Real.log l ^ (J + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
    rw [Nat.add_sub_cancel]
    calc (36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ m *
          (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2))
      _ ≤ (36 / π ^ 2 * (K * Real.log l)) ^ m *
          (216 / π ^ 3 * (K * Real.log l) * (K * Real.log l)) := by
        gcongr
      _ = (36 / π ^ 2 * K) ^ m * (216 / π ^ 3 * K * K) * Real.log l ^ (m + 1 + 1) := by ring
  calc ∫⁻ p, ENNReal.ofReal (|blockChainIntegrandSucc β l 1 J p| *
        (1 + (|p.1 (Fin.last J) + p.1 0| / 2 +
          ∑ j : Fin J, (|p.1 j.castSucc + p.2 j| / 2 + |p.2 j + p.1 j.succ| / 2))))
    _ ≤ ∫⁻ p, ENNReal.ofReal C₁ * ENNReal.ofReal (sineChainIntegrandSucc β l J p) :=
      lintegral_mono fun p ↦
        (ENNReal.ofReal_le_ofReal (hb l p)).trans_eq (ENNReal.ofReal_mul hC₁)
    _ = ENNReal.ofReal C₁ * ∫⁻ p, ENNReal.ofReal (sineChainIntegrandSucc β l J p) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ((36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ (J - 1) *
          (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2))) :=
      mul_le_mul' le_rfl (lintegral_sineChainIntegrandSucc_le hβ hl₀ hJ)
    _ = ENNReal.ofReal (C₁ * ((36 / π ^ 2 * Real.log (1 + β * l / 2)) ^ (J - 1) *
          (216 / π ^ 3 * Real.log (1 + β * l) * Real.log (1 + β * l / 2)))) :=
      (ENNReal.ofReal_mul hC₁).symm
    _ ≤ ENNReal.ofReal (C₁ * ((36 / π ^ 2 * K) ^ (J - 1) * (216 / π ^ 3 * K * K) *
          Real.log l ^ (J + 1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB hC₁)
    _ = ENNReal.ofReal (C₁ * ((36 / π ^ 2 * K) ^ (J - 1) * (216 / π ^ 3 * K * K)) *
          Real.log l ^ (J + 1)) := by
      congr 1
      ring

end EnhancedAreaLaws
