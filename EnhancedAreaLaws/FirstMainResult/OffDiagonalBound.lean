/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.BandIntervals
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums

/-!
# The off-diagonal estimate in the proof of Lemma 4.2.2 (thesis, estimates (4.27) to (4.40))

Let `t_l (z, x) = k_l (z - x) * exp (-(z - x) ^ 2 / 4) * f_l ((z + x) / 2)` be the integral
kernel (4.4) of the operator `T_l`, where `k_l` is the sine kernel (`sineKernel l`) and `f_l` is
the Gaussian-smoothed indicator function of the interval `[-l, l]` (`smoothedIndicator l`).
Let `I_n = [2nβ, (2n + 1)β]`, `n : ℤ`, be the connected components of the set `βΓ`. The
complement of `βΓ` is the union of the gaps `G_j = ((2j + 1)β, (2j + 2)β)`, `j : ℤ`.

The proof of Lemma 4.2.2 bounds the trace norms of the operators `1_{I_n} T_l 1_{(βΓ)ᶜ} T_l 1_{I_m}`
with `n ≠ m` by integrals over `z ∈ (βΓ)ᶜ` of products of `L²` norms of the functions
`t_l (z, ·) 1_{I_n}` and `t_l (z, ·) 1_{I_m}`, see (4.27). This file contains the estimate of
these integrals, which is a statement about Lebesgue integrals only: the sum over `n` of the
integrals over `z ∈ (βΓ)ᶜ` of the product of the `L²` norms of `t_l (z, ·)` on `I_n` and on
`βΓ \ I_n` is at most `C * l`.

## Main statements

* `EnhancedAreaLaws.exists_forall_tsum_lintegral_compl_rpow_mul_rpow_le`: estimate (4.40) in
  integrated form, as described above. The constant depends only on `β`, and `l ≥ 1` is
  arbitrary.
* `EnhancedAreaLaws.smoothedIndicator_add_le_sqrt_two_mul_exp_sq_mul`: the Harnack-type
  inequality `f_l (y + w) ≤ √2 * exp (w ^ 2) * f_{l / √2} (y / √2)`.
* `EnhancedAreaLaws.norm_momentumKernel_one_sq_le_of_ne`: the pointwise bound
  `|t_l (z, x)| ^ 2 ≤ W_l (z) * exp (-(x - z) ^ 2 / 4) / (π ^ 2 * (x - z) ^ 2)` for `x ≠ z`,
  with the weight `W_l (z) = √2 * f_{l / √2} (z / √2)`.
* `EnhancedAreaLaws.setLIntegral_eNorm_momentumKernel_one_sq_le`: the integral of
  `|t_l (z, ·)| ^ 2` over a set whose points have distance at least `ρ` from `z` is at most
  `W_l (z) / π ^ 2 * (2 * exp (-ρ ^ 2 / 4) / ρ)`.
* `EnhancedAreaLaws.compl_dilate_bandSet`: the complement of `βΓ` is the union of the gaps.
* `EnhancedAreaLaws.exists_forall_tsum_rpow_setLIntegral_mul_rpow_setLIntegral_le`: for `z` in the
  gap `G_j`, the sum over `n` of the products of the `L²` norms of `t_l (z, ·)` on `I_n` and on
  `βΓ \ I_n` is at most `C * f_{l / √2} (z / √2) * (d₁ ^ (-1 / 2) + d₂ ^ (-1 / 2))`, where `d₁`
  and `d₂` are the distances of `z` to the two endpoints of the gap.
* `EnhancedAreaLaws.exists_forall_setLIntegral_Ioo_tsum_le`: the integral of this sum over the
  gap `G_j` is at most `C * f_{l / 2} (β / 2 + β * j)`.

## Implementation notes

* All integrals are lower Lebesgue integrals with values in `ℝ≥0∞`. In this way no
  integrability has to be verified.
* The thesis uses the translation invariance of `Γᶜ` to reduce the integral over `Γᶜ` to an
  integral over one gap, and evaluates the resulting integral (4.39). Here the integral over
  `(βΓ)ᶜ` is split into the integrals over the gaps `G_j`. For `z ∈ G_j` the function `f_l` is
  compared with its value at the left endpoint of the gap by the Harnack-type inequality, the
  singularities at the endpoints of the gap are bounded by `d₁ ^ (-1 / 2) + d₂ ^ (-1 / 2)`, which
  is integrable over the gap, and the sum over `j` is estimate (A.1) of Lemma A.1.1.
* The row norms are estimated by a single statement for sets at distance at least `ρ` from `z`,
  which is applied to `I_n` and to `βΓ \ I_n`. The factor `2` in this statement could be
  omitted for sets which lie on one side of `z`.
-/

public section

open MeasureTheory Set Real

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### A Harnack-type inequality for `f_l` -/

/-- A Harnack-type inequality for the function `f_l`: a shift of the argument by `w` costs the
factor `√2 * exp (w ^ 2)` and a rescaling by `√2`. In contrast to Lemma A.3.1 (ii), the
right-hand side keeps the Gaussian decay in the distance of `y` to the interval `[-l, l]`. -/
theorem smoothedIndicator_add_le_sqrt_two_mul_exp_sq_mul (hl : 0 ≤ l) (y w : ℝ) :
    smoothedIndicator l (y + w) ≤
      √2 * exp (w ^ 2) * smoothedIndicator (l / √2) (y / √2) := by
  have hc₁ : Continuous fun ξ : ℝ ↦ exp (-(ξ - (y + w)) ^ 2) := by fun_prop
  have hc₂ : Continuous fun ξ : ℝ ↦ exp (w ^ 2) * exp (-(ξ / √2 - y / √2) ^ 2) := by fun_prop
  -- the pointwise inequality `(a - w) ^ 2 ≥ a ^ 2 / 2 - w ^ 2` with `a = ξ - y`
  have key : ∫ ξ in -l..l, exp (-(ξ - (y + w)) ^ 2) ≤
      ∫ ξ in -l..l, exp (w ^ 2) * exp (-(ξ / √2 - y / √2) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc₁.intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _) fun ξ _ ↦ ?_
    have h : (ξ / √2 - y / √2) ^ 2 = (ξ - y) ^ 2 / 2 := by
      rw [← sub_div, div_pow, sq_sqrt zero_le_two]
    rw [← exp_add, exp_le_exp, h]
    nlinarith [sq_nonneg (ξ - y - 2 * w)]
  -- the substitution `ξ = √2 * η`
  have hsubst : ∫ ξ in -l..l, exp (-(ξ / √2 - y / √2) ^ 2) =
      √2 * ∫ η in -(l / √2)..l / √2, exp (-(η - y / √2) ^ 2) := by
    rw [intervalIntegral.integral_comp_div (fun η ↦ exp (-(η - y / √2) ^ 2))
      (by positivity : (√2 : ℝ) ≠ 0), neg_div, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hsubst] at key
  calc smoothedIndicator l (y + w)
    _ ≤ (√π)⁻¹ * (exp (w ^ 2) * (√2 * ∫ η in -(l / √2)..l / √2, exp (-(η - y / √2) ^ 2))) := by
      rw [smoothedIndicator]
      gcongr
    _ = √2 * exp (w ^ 2) * smoothedIndicator (l / √2) (y / √2) := by
      rw [smoothedIndicator]
      ring

/-! ### Pointwise bound for the kernel `t_l` -/

/-- Pointwise bound for the kernel `t_l` away from the diagonal: the sine kernel is bounded by
`1 / (π |x - z|)`, and one of the two factors `f_l ((z + x) / 2)` is bounded by `1`, the other
one by the Harnack-type inequality. The weight `√2 * f_{l / √2} (z / √2)` depends only on `z`. -/
theorem norm_momentumKernel_one_sq_le_of_ne (hl : 0 ≤ l) {z x : ℝ} (hx : x ≠ z) :
    ‖momentumKernel 1 l (z, x)‖ ^ 2 ≤ √2 * smoothedIndicator (l / √2) (z / √2) *
      (exp (-(x - z) ^ 2 / 4) / (π ^ 2 * (x - z) ^ 2)) := by
  have hq : z - x ≠ 0 := sub_ne_zero.2 hx.symm
  have hW := smoothedIndicator_add_le_sqrt_two_mul_exp_sq_mul hl z ((x - z) / 2)
  rw [show z + (x - z) / 2 = (z + x) / 2 by ring] at hW
  have h₀ := smoothedIndicator_nonneg hl ((z + x) / 2)
  have h₁ := smoothedIndicator_le_one l ((z + x) / 2)
  have hf : smoothedIndicator l ((z + x) / 2) ^ 2 ≤
      √2 * exp (((x - z) / 2) ^ 2) * smoothedIndicator (l / √2) (z / √2) := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ h₀]
  have hk : sineKernel l (z - x) ^ 2 ≤ 1 / (π ^ 2 * (x - z) ^ 2) := by
    have h := abs_sineKernel_le_one_div l hq
    calc sineKernel l (z - x) ^ 2
      _ = |sineKernel l (z - x)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (π * |z - x|)) ^ 2 := by gcongr
      _ = 1 / (π ^ 2 * (x - z) ^ 2) := by
        rw [div_pow, one_pow, mul_pow, sq_abs, sub_sq_comm]
  have he : exp (-(z - x) ^ 2 / 4) ^ 2 * exp (((x - z) / 2) ^ 2) = exp (-(x - z) ^ 2 / 4) := by
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [momentumKernel_one_apply, Complex.norm_real, norm_eq_abs, sq_abs]
  calc (sineKernel l (z - x) * exp (-(z - x) ^ 2 / 4) * smoothedIndicator l ((z + x) / 2)) ^ 2
    _ = sineKernel l (z - x) ^ 2 * exp (-(z - x) ^ 2 / 4) ^ 2 *
        smoothedIndicator l ((z + x) / 2) ^ 2 := by ring
    _ ≤ 1 / (π ^ 2 * (x - z) ^ 2) * exp (-(z - x) ^ 2 / 4) ^ 2 *
        (√2 * exp (((x - z) / 2) ^ 2) * smoothedIndicator (l / √2) (z / √2)) := by
      gcongr
    _ = √2 * smoothedIndicator (l / √2) (z / √2) *
        (exp (-(x - z) ^ 2 / 4) / (π ^ 2 * (x - z) ^ 2)) := by
      rw [← he]
      ring

/-- The pointwise bound `norm_momentumKernel_one_sq_le_of_ne` for the kernel `t_l` in terms of
the extended norm. -/
theorem eNorm_momentumKernel_one_sq_le_of_ne (hl : 0 ≤ l) {z x : ℝ} (hx : x ≠ z) :
    ‖momentumKernel 1 l (z, x)‖ₑ ^ 2 ≤
      ENNReal.ofReal (√2 * smoothedIndicator (l / √2) (z / √2) *
        (exp (-(x - z) ^ 2 / 4) / (π ^ 2 * (x - z) ^ 2))) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_momentumKernel_one_sq_le_of_ne hl hx)

/-! ### The `L²` norms of the rows of `t_l` away from the diagonal -/

/-- The integral of `u ↦ 1 / u ^ 2` over the half-line `[ρ, ∞)`. -/
private theorem lintegral_Ici_one_div_sq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ u in Ici ρ, ENNReal.ofReal (1 / u ^ 2) = ENNReal.ofReal (1 / ρ) := by
  have h₁ : ∫⁻ u in Ioi ρ, ENNReal.ofReal (u ^ (-2 : ℝ)) = ENNReal.ofReal (1 / ρ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hρ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        rpow_nonneg (hρ.le.trans (le_of_lt hu)) _),
      integral_Ioi_rpow_of_lt (by norm_num) hρ]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
    field_simp
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← h₁]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu' : 0 < u := hρ.trans hu
  simp only [rpow_neg hu'.le, rpow_two, one_div]

/-- The integral of `x ↦ 1 / (x - z) ^ 2` over the complement of the interval
`(z - ρ, z + ρ)` is at most `2 / ρ`. -/
private theorem lintegral_le_abs_sub_one_div_sq_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ENNReal.ofReal (1 / (x - z) ^ 2) ≤
      ENNReal.ofReal (2 / ρ) := by
  -- translation by `z`
  have h₁ : ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ENNReal.ofReal (1 / (x - z) ^ 2) =
      ∫⁻ u in {u : ℝ | ρ ≤ |u|}, ENNReal.ofReal (1 / u ^ 2) :=
    (measurePreserving_sub_right volume z).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subRight z) (fun u ↦ ENNReal.ofReal (1 / u ^ 2)) {u : ℝ | ρ ≤ |u|}
  have h₂ : {u : ℝ | ρ ≤ |u|} ⊆ Neg.neg ⁻¹' Ici ρ ∪ Ici ρ := by
    intro u hu
    have hu' : ρ ≤ |u| := hu
    rcases le_abs.1 hu' with h | h
    · exact Or.inr h
    · exact Or.inl h
  -- reflection at the origin
  have h₃ : ∫⁻ u in Neg.neg ⁻¹' Ici ρ, ENNReal.ofReal (1 / u ^ 2) =
      ∫⁻ u in Ici ρ, ENNReal.ofReal (1 / u ^ 2) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u ↦ ENNReal.ofReal (1 / u ^ 2)) (Ici ρ)
    simpa only [neg_sq] using h
  calc ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ENNReal.ofReal (1 / (x - z) ^ 2)
    _ = ∫⁻ u in {u : ℝ | ρ ≤ |u|}, ENNReal.ofReal (1 / u ^ 2) := h₁
    _ ≤ ∫⁻ u in Neg.neg ⁻¹' Ici ρ ∪ Ici ρ, ENNReal.ofReal (1 / u ^ 2) := lintegral_mono_set h₂
    _ ≤ (∫⁻ u in Neg.neg ⁻¹' Ici ρ, ENNReal.ofReal (1 / u ^ 2)) +
        ∫⁻ u in Ici ρ, ENNReal.ofReal (1 / u ^ 2) := lintegral_union_le _ _ _
    _ = ENNReal.ofReal (2 / ρ) := by
      rw [h₃, lintegral_Ici_one_div_sq hρ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The `L²` norms of the rows of `t_l` away from the diagonal: if every point of the set `S`
has distance at least `ρ > 0` from `z`, then the integral of `|t_l (z, ·)| ^ 2` over `S` is at
most `W_l (z) / π ^ 2 * (2 * exp (-ρ ^ 2 / 4) / ρ)` with the weight
`W_l (z) = √2 * f_{l / √2} (z / √2)`. The set `S` need not be measurable. -/
theorem setLIntegral_eNorm_momentumKernel_one_sq_le (hl : 0 ≤ l) {ρ z : ℝ} (hρ : 0 < ρ)
    {S : Set ℝ} (hS : ∀ x ∈ S, ρ ≤ |x - z|) :
    ∫⁻ x in S, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2 ≤
      ENNReal.ofReal (√2 * smoothedIndicator (l / √2) (z / √2) / π ^ 2 *
        (2 * exp (-ρ ^ 2 / 4) / ρ)) := by
  have hf₀ := smoothedIndicator_nonneg (div_nonneg hl (sqrt_nonneg 2)) (z / √2)
  set c : ℝ := √2 * smoothedIndicator (l / √2) (z / √2) / π ^ 2 * exp (-ρ ^ 2 / 4) with hc
  have hc₀ : 0 ≤ c := by positivity
  have hmeas : MeasurableSet {x : ℝ | ρ ≤ |x - z|} :=
    measurableSet_le measurable_const (by fun_prop)
  calc ∫⁻ x in S, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2
    _ ≤ ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2 := lintegral_mono_set hS
    _ ≤ ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ENNReal.ofReal c * ENNReal.ofReal (1 / (x - z) ^ 2) := by
      refine setLIntegral_mono' hmeas fun x hx ↦ ?_
      have hx' : ρ ≤ |x - z| := hx
      have hxz : x ≠ z := by
        rintro rfl
        rw [sub_self, abs_zero] at hx'
        exact absurd hx' (not_le.2 hρ)
      have hxz2 : 0 < (x - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hxz)
      rw [← ENNReal.ofReal_mul hc₀]
      refine (eNorm_momentumKernel_one_sq_le_of_ne hl hxz).trans (ENNReal.ofReal_le_ofReal ?_)
      -- the Gaussian is at most `exp (-ρ ^ 2 / 4)` on the domain of integration
      have hexp : exp (-(x - z) ^ 2 / 4) ≤ exp (-ρ ^ 2 / 4) := by
        rw [exp_le_exp]
        have : ρ ^ 2 ≤ (x - z) ^ 2 := by
          rw [← sq_abs (x - z)]
          exact pow_le_pow_left₀ hρ.le hx' 2
        linarith
      calc √2 * smoothedIndicator (l / √2) (z / √2) *
            (exp (-(x - z) ^ 2 / 4) / (π ^ 2 * (x - z) ^ 2))
        _ ≤ √2 * smoothedIndicator (l / √2) (z / √2) *
            (exp (-ρ ^ 2 / 4) / (π ^ 2 * (x - z) ^ 2)) := by gcongr
        _ = c * (1 / (x - z) ^ 2) := by
          rw [hc]
          field_simp
    _ = ENNReal.ofReal c * ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ENNReal.ofReal (1 / (x - z) ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 / ρ) := by
      gcongr
      exact lintegral_le_abs_sub_one_div_sq_le hρ z
    _ = ENNReal.ofReal (√2 * smoothedIndicator (l / √2) (z / √2) / π ^ 2 *
        (2 * exp (-ρ ^ 2 / 4) / ρ)) := by
      rw [← ENNReal.ofReal_mul hc₀]
      congr 1
      rw [hc]
      ring

/-- The integrals of `|t (z, ·)| ^ 2` over a fixed set depend measurably on `z`. -/
theorem measurable_setLIntegral_eNorm_momentumKernel_sq (B l : ℝ) (S : Set ℝ) :
    Measurable fun z : ℝ ↦ ∫⁻ x in S, ‖momentumKernel B l (z, x)‖ₑ ^ 2 := by
  have h : Measurable fun p : ℝ × ℝ ↦ ‖momentumKernel B l p‖ₑ ^ 2 := by fun_prop
  exact h.lintegral_prod_right'

/-! ### The gaps of `βΓ` -/

/-- The complement of `βΓ` is the union of the gaps `((2j + 1)β, (2j + 2)β)`, `j : ℤ`. -/
theorem compl_dilate_bandSet (hβ : 0 < β) :
    (dilate β bandSet)ᶜ = ⋃ j : ℤ, Ioo ((2 * j + 1) * β) ((2 * j + 2) * β) := by
  ext z
  simp only [dilate_bandSet hβ, mem_compl_iff, mem_iUnion, mem_bandInterval, mem_Ioo, not_exists,
    not_and, not_le]
  constructor
  · intro h
    refine ⟨⌊z / (2 * β)⌋, ?_, ?_⟩
    · have h₁ := Int.floor_le (z / (2 * β))
      rw [le_div_iff₀ (by positivity)] at h₁
      exact h _ (by linarith)
    · have h₂ := Int.lt_floor_add_one (z / (2 * β))
      rw [div_lt_iff₀ (by positivity)] at h₂
      linarith
  · rintro ⟨j, hj₁, hj₂⟩ n hn
    by_contra! hn'
    have h₁ : (n : ℝ) < j + 1 := by nlinarith
    have h₂ : (j : ℝ) < n := by nlinarith
    have h₃ : n < j + 1 := by exact_mod_cast h₁
    have h₄ : j < n := by exact_mod_cast h₂
    omega

/-- Lower bounds for the distance of a point `z` to the interval `[2mβ, (2m + 1)β]`. -/
private theorem le_abs_sub_of_mem_bandInterval' {m : ℤ} {x : ℝ} (hx : x ∈ bandInterval β m)
    (z : ℝ) : z - (2 * m + 1) * β ≤ |x - z| ∧ 2 * m * β - z ≤ |x - z| := by
  rw [mem_bandInterval] at hx
  refine ⟨?_, le_trans (by linarith) (le_abs_self _)⟩
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- The geometry of the intervals `I_n` as seen from a point `z` of the gap
`((2j + 1)β, (2j + 2)β)`, with the distances `d₁ = z - (2j + 1)β` and `d₂ = (2j + 2)β - z` of
`z` to the endpoints of the gap. For every `n` there are a lower bound `δ` for the distance of
`z` to `I_n` and a lower bound `ρ` for the distance of `z` to `βΓ \ I_n` such that the product
`δ * ρ` is at least `β / 2 * (1 / d₁ + 1 / d₂)⁻¹`, and such that `δ` grows linearly in the
distance of `n` to `j + 1 / 2`. For the two intervals adjacent to the gap we take
`{δ, ρ} = {d₁, d₂}`, for the other ones `ρ = min d₁ d₂` and `δ ≥ 2β`. -/
private theorem exists_forall_le_abs_sub_of_mem_Ioo (hβ : 0 < β) {j : ℤ} {z : ℝ}
    (hz : z ∈ Ioo ((2 * j + 1) * β) ((2 * j + 2) * β)) (n : ℤ) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ (∀ x ∈ bandInterval β n, δ ≤ |x - z|) ∧
      (∀ x ∈ dilate β bandSet \ bandInterval β n, ρ ≤ |x - z|) ∧
      1 / (δ * ρ) ≤ 2 / β * (1 / (z - (2 * j + 1) * β) + 1 / ((2 * j + 2) * β - z)) ∧
      2 * β ^ 2 * (n - (j + 1 / 2)) ^ 2 - β ^ 2 ≤ δ ^ 2 := by
  obtain ⟨hz₁, hz₂⟩ := hz
  set d₁ := z - (2 * j + 1) * β with hd₁
  set d₂ := (2 * j + 2) * β - z with hd₂
  have hd₁₀ : 0 < d₁ := sub_pos.2 hz₁
  have hd₂₀ : 0 < d₂ := sub_pos.2 hz₂
  have hd : d₁ + d₂ = β := by
    rw [hd₁, hd₂]
    ring
  -- the distance of `z` to the `m`-th interval
  have hleft : ∀ m : ℤ, ∀ x ∈ bandInterval β m, d₁ + 2 * β * (j - m) ≤ |x - z| := by
    intro m x hx
    have := (le_abs_sub_of_mem_bandInterval' hx z).1
    rw [hd₁]
    linarith
  have hright : ∀ m : ℤ, ∀ x ∈ bandInterval β m, d₂ + 2 * β * (m - (j + 1)) ≤ |x - z| := by
    intro m x hx
    have := (le_abs_sub_of_mem_bandInterval' hx z).2
    rw [hd₂]
    linarith
  -- every point of `βΓ` has distance at least `min d₁ d₂` from `z`
  have hall : ∀ x ∈ dilate β bandSet, min d₁ d₂ ≤ |x - z| := by
    intro x hx
    rw [dilate_bandSet hβ] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    rcases le_or_gt m j with hmj | hmj
    · have hmj' : (m : ℝ) ≤ j := by exact_mod_cast hmj
      have := mul_nonneg hβ.le (sub_nonneg.2 hmj')
      exact (min_le_left _ _).trans (le_trans (by linarith) (hleft m x hm))
    · have hmj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hmj
      have := mul_nonneg hβ.le (sub_nonneg.2 hmj')
      exact (min_le_right _ _).trans (le_trans (by linarith) (hright m x hm))
  have hmin : 1 / min d₁ d₂ ≤ 1 / d₁ + 1 / d₂ := by
    have h₁ : 0 ≤ 1 / d₁ := by positivity
    have h₂ : 0 ≤ 1 / d₂ := by positivity
    rcases min_choice d₁ d₂ with h | h <;> rw [h] <;> linarith
  -- the bound for the product `δ * ρ` for the intervals which are not adjacent to the gap
  have hfar : ∀ δ : ℝ, β / 2 ≤ δ →
      1 / (δ * min d₁ d₂) ≤ 2 / β * (1 / d₁ + 1 / d₂) := by
    intro δ hδ
    have hδ₀ : 0 < δ := (half_pos hβ).trans_le hδ
    have h₁ : 1 / δ ≤ 2 / β := by
      rw [div_le_div_iff₀ hδ₀ hβ]
      linarith
    rw [← one_div_mul_one_div]
    exact mul_le_mul h₁ hmin (by positivity) (by positivity)
  -- the bound for the product `δ * ρ` for the two intervals which are adjacent to the gap
  have hnear : 1 / (d₁ * d₂) ≤ 2 / β * (1 / d₁ + 1 / d₂) := by
    have h : 2 / β * (1 / d₁ + 1 / d₂) = 2 / (d₁ * d₂) := by
      rw [← hd]
      field_simp
      ring
    rw [h]
    gcongr
    norm_num
  rcases lt_trichotomy n j with hn | hn | hn
  · -- the interval lies to the left of `z` and is not adjacent to the gap
    have hn' : (n : ℝ) + 1 ≤ j := by exact_mod_cast hn
    have h₁ : 0 ≤ 2 * β * (j - n) := mul_nonneg (by positivity) (by linarith)
    have h₂ : 2 * β ≤ 2 * β * (j - n) := by nlinarith
    refine ⟨d₁ + 2 * β * (j - n), min d₁ d₂, by linarith, lt_min hd₁₀ hd₂₀, hleft n,
      fun x hx ↦ hall x hx.1, hfar _ (by linarith), ?_⟩
    have h₃ : (2 * β * (j - n)) ^ 2 ≤ (d₁ + 2 * β * (j - n)) ^ 2 :=
      pow_le_pow_left₀ h₁ (by linarith) 2
    nlinarith [sq_nonneg (β * ((j : ℝ) - n - 1 / 2))]
  · -- the interval is adjacent to the gap on the left
    subst hn
    refine ⟨d₁, d₂, hd₁₀, hd₂₀, fun x hx ↦ ?_, fun x hx ↦ ?_, hnear, ?_⟩
    · have := hleft n x hx
      linarith [sub_self (n : ℝ)]
    · rw [dilate_bandSet_diff_bandInterval hβ] at hx
      obtain ⟨⟨m, hmn⟩, hm⟩ := mem_iUnion.1 hx
      rcases lt_or_gt_of_ne hmn with hmn' | hmn'
      · have hmn'' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn'
        have := mul_nonneg hβ.le (sub_nonneg.2 hmn'')
        exact le_trans (by linarith) (hleft m x hm)
      · have hmn'' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn'
        have := mul_nonneg hβ.le (sub_nonneg.2 hmn'')
        exact le_trans (by linarith) (hright m x hm)
    · nlinarith [sq_nonneg d₁, sq_nonneg β]
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.2 hn) with hn₁ | hn₁
    · -- the interval is adjacent to the gap on the right
      subst hn₁
      refine ⟨d₂, d₁, hd₂₀, hd₁₀, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
      · have := hright (j + 1) x hx
        push_cast at this
        linarith
      · rw [dilate_bandSet_diff_bandInterval hβ] at hx
        obtain ⟨⟨m, hmn⟩, hm⟩ := mem_iUnion.1 hx
        rcases lt_or_gt_of_ne hmn with hmn' | hmn'
        · have hmn'' : (m : ℝ) ≤ j := by exact_mod_cast Int.lt_add_one_iff.1 hmn'
          have := mul_nonneg hβ.le (sub_nonneg.2 hmn'')
          exact le_trans (by linarith) (hleft m x hm)
        · have hmn'' : (j : ℝ) + 1 + 1 ≤ m := by exact_mod_cast hmn'
          have := mul_nonneg hβ.le (sub_nonneg.2 hmn'')
          exact le_trans (by linarith) (hright m x hm)
      · rw [mul_comm d₂ d₁]
        exact hnear
      · push_cast
        nlinarith [sq_nonneg d₂, sq_nonneg β]
    · -- the interval lies to the right of `z` and is not adjacent to the gap
      have hn' : (j : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hn₁
      have h₁ : 0 ≤ 2 * β * (n - (j + 1)) := mul_nonneg (by positivity) (by linarith)
      have h₂ : 2 * β ≤ 2 * β * (n - (j + 1)) := by nlinarith
      refine ⟨d₂ + 2 * β * (n - (j + 1)), min d₁ d₂, by linarith, lt_min hd₁₀ hd₂₀, hright n,
        fun x hx ↦ hall x hx.1, hfar _ (by linarith), ?_⟩
      have h₃ : (2 * β * (n - (j + 1))) ^ 2 ≤ (d₂ + 2 * β * (n - (j + 1))) ^ 2 :=
        pow_le_pow_left₀ h₁ (by linarith) 2
      nlinarith [sq_nonneg (β * ((n : ℝ) - j - 3 / 2))]

/-! ### The product of the two row norms for a point in a gap -/

/-- The product of the bounds for the two row norms, in terms of the quantities of
`exists_forall_le_abs_sub_of_mem_Ioo`: the singularity is at most
`(d₁ ^ (-1 / 2) + d₂ ^ (-1 / 2)) ^ 2`, and the Gaussian in `δ` is a Gaussian in `t`. -/
private theorem two_mul_exp_div_mul_two_mul_exp_div_le {δ ρ d₁ d₂ t : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hkey : 1 / (δ * ρ) ≤ 2 / β * (1 / d₁ + 1 / d₂))
    (hδt : 2 * β ^ 2 * t ^ 2 - β ^ 2 ≤ δ ^ 2) :
    2 * exp (-δ ^ 2 / 4) / δ * (2 * exp (-ρ ^ 2 / 4) / ρ) ≤
      (√(8 * exp (β ^ 2 / 4) / β) * (d₁ ^ (-(1 / 2) : ℝ) + d₂ ^ (-(1 / 2) : ℝ)) *
        exp (-(β ^ 2 / 4 * t ^ 2))) ^ 2 := by
  have h₁ : exp (-δ ^ 2 / 4) ≤ exp (β ^ 2 / 4) * exp (-(β ^ 2 / 4 * t ^ 2)) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith
  have h₂ : exp (-ρ ^ 2 / 4) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg ρ])
  have h₃ : 1 / d₁ + 1 / d₂ ≤ (d₁ ^ (-(1 / 2) : ℝ) + d₂ ^ (-(1 / 2) : ℝ)) ^ 2 := by
    have e : ∀ d : ℝ, 0 < d → (d ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / d := by
      intro d hd
      rw [← rpow_natCast, ← rpow_mul hd.le]
      norm_num [rpow_neg_one]
    have p₁ : 0 ≤ d₁ ^ (-(1 / 2) : ℝ) := rpow_nonneg hd₁.le _
    have p₂ : 0 ≤ d₂ ^ (-(1 / 2) : ℝ) := rpow_nonneg hd₂.le _
    nlinarith [mul_nonneg p₁ p₂, e d₁ hd₁, e d₂ hd₂]
  calc 2 * exp (-δ ^ 2 / 4) / δ * (2 * exp (-ρ ^ 2 / 4) / ρ)
    _ = 4 * exp (-δ ^ 2 / 4) * exp (-ρ ^ 2 / 4) * (1 / (δ * ρ)) := by
      field_simp
      ring
    _ ≤ 4 * (exp (β ^ 2 / 4) * exp (-(β ^ 2 / 4 * t ^ 2)) ^ 2) * 1 *
        (2 / β * (d₁ ^ (-(1 / 2) : ℝ) + d₂ ^ (-(1 / 2) : ℝ)) ^ 2) := by
      gcongr
      exact hkey.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = (√(8 * exp (β ^ 2 / 4) / β) * (d₁ ^ (-(1 / 2) : ℝ) + d₂ ^ (-(1 / 2) : ℝ)) *
        exp (-(β ^ 2 / 4 * t ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
      ring

/-- For a point `z` of the gap `((2j + 1)β, (2j + 2)β)`, the product of the `L²` norms of
`t_l (z, ·)` on `I_n` and on `βΓ \ I_n` has at most square-root singularities at the endpoints
of the gap, and it decays like a Gaussian in the distance of `n` to `j + 1 / 2`. -/
theorem rpow_setLIntegral_mul_rpow_setLIntegral_le (hβ : 0 < β) (hl : 0 ≤ l) {j : ℤ} {z : ℝ}
    (hz : z ∈ Ioo ((2 * j + 1) * β) ((2 * j + 2) * β)) (n : ℤ) :
    (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in dilate β bandSet \ bandInterval β n,
          ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (√2 * smoothedIndicator (l / √2) (z / √2) / π ^ 2 *
        (√(8 * exp (β ^ 2 / 4) / β) *
          ((z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) + ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ)) *
            exp (-(β ^ 2 / 4 * (n - (j + 1 / 2)) ^ 2)))) := by
  obtain ⟨δ, ρ, hδ, hρ, hA, hB, hkey, hδt⟩ := exists_forall_le_abs_sub_of_mem_Ioo hβ hz n
  have hX := setLIntegral_eNorm_momentumKernel_one_sq_le hl hδ hA
  have hY := setLIntegral_eNorm_momentumKernel_one_sq_le hl hρ hB
  have hR := two_mul_exp_div_mul_two_mul_exp_div_le hβ hδ hρ (sub_pos.2 hz.1) (sub_pos.2 hz.2)
    hkey hδt
  have hf₀ := smoothedIndicator_nonneg (div_nonneg hl (sqrt_nonneg 2)) (z / √2)
  have hd₁ : 0 ≤ (z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) := rpow_nonneg (sub_nonneg.2 hz.1.le) _
  have hd₂ : 0 ≤ ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ) := rpow_nonneg (sub_nonneg.2 hz.2.le) _
  set c : ℝ := √2 * smoothedIndicator (l / √2) (z / √2) / π ^ 2 with hc
  set Z : ℝ := √(8 * exp (β ^ 2 / 4) / β) *
    ((z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) + ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ)) *
      exp (-(β ^ 2 / 4 * (n - (j + 1 / 2)) ^ 2)) with hZ
  have hc₀ : 0 ≤ c := by positivity
  have hZ₀ : 0 ≤ Z := by positivity
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc ((∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) *
        ∫⁻ x in dilate β bandSet \ bandInterval β n,
          ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    _ ≤ (ENNReal.ofReal (c * (2 * exp (-δ ^ 2 / 4) / δ)) *
        ENNReal.ofReal (c * (2 * exp (-ρ ^ 2 / 4) / ρ))) ^ (1 / 2 : ℝ) := by
      gcongr
    _ ≤ ENNReal.ofReal ((c * Z) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
      calc c * (2 * exp (-δ ^ 2 / 4) / δ) * (c * (2 * exp (-ρ ^ 2 / 4) / ρ))
        _ = c ^ 2 * (2 * exp (-δ ^ 2 / 4) / δ * (2 * exp (-ρ ^ 2 / 4) / ρ)) := by ring
        _ ≤ c ^ 2 * Z ^ 2 := by gcongr
        _ = (c * Z) ^ 2 := by ring
    _ = ENNReal.ofReal (c * Z) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← sqrt_eq_rpow,
        sqrt_sq (by positivity)]

/-- For a point `z` of the gap `((2j + 1)β, (2j + 2)β)`, the sum over `n` of the products of the
`L²` norms of `t_l (z, ·)` on `I_n` and on `βΓ \ I_n` is bounded by a constant multiple of
`f_{l / √2} (z / √2) * (d₁ ^ (-1 / 2) + d₂ ^ (-1 / 2))`, where `d₁` and `d₂` are the distances
of `z` to the endpoints of the gap. The constant depends only on `β`. -/
theorem exists_forall_tsum_rpow_setLIntegral_mul_rpow_setLIntegral_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (j : ℤ) (z : ℝ), 0 ≤ l →
      z ∈ Ioo ((2 * j + 1) * β) ((2 * j + 2) * β) →
      ∑' n : ℤ, (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in dilate β bandSet \ bandInterval β n,
          ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C * smoothedIndicator (l / √2) (z / √2) *
        ((z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) + ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ))) := by
  have hκ : 0 < β ^ 2 / 4 := by positivity
  have hT : 0 ≤ ∑' n : ℤ, exp (-(β ^ 2 / 4 / 2 * n ^ 2)) := tsum_nonneg fun n ↦ (exp_pos _).le
  refine ⟨√2 / π ^ 2 * √(8 * exp (β ^ 2 / 4) / β) *
    (exp (2 * (β ^ 2 / 4)) * ∑' n : ℤ, exp (-(β ^ 2 / 4 / 2 * n ^ 2))), by positivity,
    fun l j z hl hz ↦ ?_⟩
  -- the Gaussian sum over `n` is bounded uniformly in `j`
  have hs := summable_exp_neg_mul_int_sub_sq hκ (j + 1 / 2)
  have hle := tsum_exp_neg_mul_int_sub_sq_le hκ (j + 1 / 2)
  have hf₀ := smoothedIndicator_nonneg (div_nonneg hl (sqrt_nonneg 2)) (z / √2)
  have hd₁ : 0 ≤ (z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) := rpow_nonneg (sub_nonneg.2 hz.1.le) _
  have hd₂ : 0 ≤ ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ) := rpow_nonneg (sub_nonneg.2 hz.2.le) _
  set D : ℝ := (z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) + ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ)
    with hD
  have hD₀ : 0 ≤ D := add_nonneg hd₁ hd₂
  set c : ℝ := √2 * smoothedIndicator (l / √2) (z / √2) / π ^ 2 * √(8 * exp (β ^ 2 / 4) / β) * D
    with hc
  have hc₀ : 0 ≤ c := by positivity
  calc ∑' n : ℤ, (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in dilate β bandSet \ bandInterval β n,
          ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (c * exp (-(β ^ 2 / 4 * (n - (j + 1 / 2)) ^ 2))) :=
      tsum_le_tsum fun n ↦ (rpow_setLIntegral_mul_rpow_setLIntegral_le hβ hl hz n).trans_eq (by
        congr 1
        rw [hc]
        ring)
    _ = ENNReal.ofReal (∑' n : ℤ, c * exp (-(β ^ 2 / 4 * (n - (j + 1 / 2)) ^ 2))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hs.mul_left _)).symm
    _ ≤ _ := by
      rw [tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal ?_
      calc c * ∑' n : ℤ, exp (-(β ^ 2 / 4 * (n - (j + 1 / 2)) ^ 2))
        _ ≤ c * (exp (2 * (β ^ 2 / 4)) * ∑' n : ℤ, exp (-(β ^ 2 / 4 / 2 * n ^ 2))) := by gcongr
        _ = _ := by
          rw [hc]
          ring

/-! ### The integral over a gap -/

/-- In the gap `((2j + 1)β, (2j + 2)β)`, the weight `f_{l / √2} (z / √2)` is bounded by a
multiple of the value of `f_{l / 2}` at the rescaled left endpoint of the gap. -/
private theorem smoothedIndicator_div_sqrt_two_le_of_mem_Ioo (hl : 0 ≤ l) {j : ℤ} {z : ℝ}
    (hz : z ∈ Ioo ((2 * j + 1) * β) ((2 * j + 2) * β)) :
    smoothedIndicator (l / √2) (z / √2) ≤
      √2 * exp (β ^ 2 / 2) * smoothedIndicator (l / 2) (β / 2 + β * j) := by
  have h := smoothedIndicator_add_le_sqrt_two_mul_exp_sq_mul (div_nonneg hl (sqrt_nonneg 2))
    ((2 * j + 1) * β / √2) ((z - (2 * j + 1) * β) / √2)
  have e₁ : (2 * j + 1) * β / √2 + (z - (2 * j + 1) * β) / √2 = z / √2 := by ring
  have e₂ : l / √2 / √2 = l / 2 := by rw [div_div, mul_self_sqrt zero_le_two]
  have e₃ : (2 * j + 1) * β / √2 / √2 = β / 2 + β * j := by
    rw [div_div, mul_self_sqrt zero_le_two]
    ring
  have e₄ : ((z - (2 * j + 1) * β) / √2) ^ 2 = (z - (2 * j + 1) * β) ^ 2 / 2 := by
    rw [div_pow, sq_sqrt zero_le_two]
  rw [e₁, e₂, e₃, e₄] at h
  refine h.trans ?_
  have h₀ := smoothedIndicator_nonneg (by positivity : 0 ≤ l / 2) (β / 2 + β * j)
  obtain ⟨h₁, h₂⟩ := hz
  have h₃ : (z - (2 * j + 1) * β) ^ 2 ≤ β ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  gcongr

/-- The integral of the square-root singularities at the two endpoints of an interval. -/
theorem lintegral_Ioo_rpow_neg_half_add_rpow_neg_half {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ z in Ioo a b, ENNReal.ofReal ((z - a) ^ (-(1 / 2) : ℝ) + (b - z) ^ (-(1 / 2) : ℝ)) =
      ENNReal.ofReal (4 * √(b - a)) := by
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hi₁ : IntervalIntegrable (fun z : ℝ ↦ (z - a) ^ (-(1 / 2) : ℝ)) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hr).comp_sub_right a
    simpa using h
  have hi₂ : IntervalIntegrable (fun z : ℝ ↦ (b - z) ^ (-(1 / 2) : ℝ)) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hr).comp_sub_left b
    simpa using h.symm
  have e₀ : ∫ x in (0 : ℝ)..(b - a), x ^ (-(1 / 2) : ℝ) = 2 * √(b - a) := by
    rw [integral_rpow (Or.inl hr), show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
      zero_rpow (by norm_num), sub_zero, sqrt_eq_rpow]
    ring
  have e₁ : ∫ z in a..b, (z - a) ^ (-(1 / 2) : ℝ) = 2 * √(b - a) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (-(1 / 2) : ℝ)) a, sub_self, e₀]
  have e₂ : ∫ z in a..b, (b - z) ^ (-(1 / 2) : ℝ) = 2 * √(b - a) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (-(1 / 2) : ℝ)) b, sub_self, e₀]
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hi₁.add hi₂))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦
      add_nonneg (rpow_nonneg (sub_nonneg.2 hz.1.le) _) (rpow_nonneg (sub_nonneg.2 hz.2) _)),
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add hi₁ hi₂, e₁, e₂]
  congr 1
  ring

/-- The integral over the gap `((2j + 1)β, (2j + 2)β)` of the sum over `n` of the products of
the `L²` norms of `t_l (z, ·)` on `I_n` and on `βΓ \ I_n` is bounded by a constant multiple of
`f_{l / 2} (β / 2 + β * j)`. The constant depends only on `β`. -/
theorem exists_forall_setLIntegral_Ioo_tsum_le (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (j : ℤ), 0 ≤ l →
      ∫⁻ z in Ioo ((2 * j + 1) * β) ((2 * j + 2) * β),
        ∑' n : ℤ, (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C * smoothedIndicator (l / 2) (β / 2 + β * j)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_forall_tsum_rpow_setLIntegral_mul_rpow_setLIntegral_le hβ
  refine ⟨C * (√2 * exp (β ^ 2 / 2)) * (4 * √β), by positivity, fun l j hl ↦ ?_⟩
  have h₀ := smoothedIndicator_nonneg (by positivity : 0 ≤ l / 2) (β / 2 + β * j)
  have hab : (2 * j + 1) * β ≤ (2 * j + 2) * β := by nlinarith
  calc ∫⁻ z in Ioo ((2 * j + 1) * β) ((2 * j + 2) * β),
        ∑' n : ℤ, (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    _ ≤ ∫⁻ z in Ioo ((2 * j + 1) * β) ((2 * j + 2) * β),
        ENNReal.ofReal (C * (√2 * exp (β ^ 2 / 2) * smoothedIndicator (l / 2) (β / 2 + β * j))) *
          ENNReal.ofReal ((z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) +
            ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ)) := by
      refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (hC l j z hl hz).trans (ENNReal.ofReal_le_ofReal ?_)
      have hW := smoothedIndicator_div_sqrt_two_le_of_mem_Ioo hl hz
      have hD : 0 ≤ (z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) +
          ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ) :=
        add_nonneg (rpow_nonneg (sub_nonneg.2 hz.1.le) _) (rpow_nonneg (sub_nonneg.2 hz.2.le) _)
      gcongr
    _ = ENNReal.ofReal (C * (√2 * exp (β ^ 2 / 2) * smoothedIndicator (l / 2) (β / 2 + β * j))) *
        ∫⁻ z in Ioo ((2 * j + 1) * β) ((2 * j + 2) * β),
          ENNReal.ofReal ((z - (2 * j + 1) * β) ^ (-(1 / 2) : ℝ) +
            ((2 * j + 2) * β - z) ^ (-(1 / 2) : ℝ)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C * (√2 * exp (β ^ 2 / 2)) * (4 * √β) *
        smoothedIndicator (l / 2) (β / 2 + β * j)) := by
      rw [lintegral_Ioo_rpow_neg_half_add_rpow_neg_half hab, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (2 * j + 2) * β - (2 * j + 1) * β = β by ring]
      ring

/-! ### The sum over the gaps -/

/-- The lattice sum of the values of `f_{l / 2}` at the rescaled left endpoints of the gaps, a
special case of estimate (A.1). -/
private theorem exists_forall_tsum_smoothedIndicator_half_le (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l →
      Summable (fun j : ℤ ↦ smoothedIndicator (l / 2) (β / 2 + β * j)) ∧
        ∑' j : ℤ, smoothedIndicator (l / 2) (β / 2 + β * j) ≤ l / β + C := by
  obtain ⟨C, hC⟩ := exists_forall_abs_tsum_prod_smoothedIndicator_sub_le hβ Unit
  refine ⟨C * (1 + |β / 2|), fun l hl ↦ ?_⟩
  obtain ⟨hs, h⟩ := hC (l / 2) (fun _ ↦ β / 2) (by positivity)
  simp only [Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton] at hs h
  refine ⟨hs, ?_⟩
  have h' := (abs_le.1 h).2
  have e : 2 * (l / 2) / β = l / β := by ring
  linarith

/-- Estimate (4.40) of the thesis, in integrated form: the sum over the blocks of the integral
over `z ∈ (βΓ)ᶜ` of the product of the `L²` norms of `t_l (z, ·)` on the `n`-th block and on the
other blocks is of order `l`. -/
theorem exists_forall_tsum_lintegral_compl_rpow_mul_rpow_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, ∫⁻ z in (dilate β bandSet)ᶜ,
        (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := exists_forall_setLIntegral_Ioo_tsum_le hβ
  obtain ⟨C₂, hC₂⟩ := exists_forall_tsum_smoothedIndicator_half_le hβ
  refine ⟨C₁ * (1 / β + |C₂|), fun l hl ↦ ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  obtain ⟨hs, hsum⟩ := hC₂ l hl₀
  have hmeas := measurable_setLIntegral_eNorm_momentumKernel_sq 1 l
  calc ∑' n : ℤ, ∫⁻ z in (dilate β bandSet)ᶜ,
        (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    -- the sum over `n` and the integral over `z` are interchanged
    _ = ∫⁻ z in (dilate β bandSet)ᶜ, ∑' n : ℤ,
        (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
      (lintegral_tsum fun n ↦
        (((hmeas _).pow_const _).mul ((hmeas _).pow_const _)).aemeasurable).symm
    -- the integral over the complement of `βΓ` is split into the integrals over the gaps
    _ ≤ ∑' j : ℤ, ∫⁻ z in Ioo ((2 * j + 1) * β) ((2 * j + 2) * β), ∑' n : ℤ,
        (∫⁻ x in bandInterval β n, ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x in dilate β bandSet \ bandInterval β n,
            ‖momentumKernel 1 l (z, x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [compl_dilate_bandSet hβ]
      exact lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (C₁ * smoothedIndicator (l / 2) (β / 2 + β * j)) :=
      tsum_le_tsum fun j ↦ hC₁ l j hl₀
    _ = ENNReal.ofReal (∑' j : ℤ, C₁ * smoothedIndicator (l / 2) (β / 2 + β * j)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hC₁₀
        (smoothedIndicator_nonneg (by positivity) _)) (hs.mul_left _)).symm
    _ ≤ ENNReal.ofReal (C₁ * (1 / β + |C₂|) * l) := by
      rw [tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ := le_abs_self C₂
      have h₂ := mul_le_mul_of_nonneg_left hl (abs_nonneg C₂)
      calc C₁ * ∑' j : ℤ, smoothedIndicator (l / 2) (β / 2 + β * j)
        _ ≤ C₁ * (l / β + C₂) := by gcongr
        _ ≤ C₁ * ((1 / β + |C₂|) * l) := by
          gcongr
          rw [add_mul, one_div_mul_eq_div]
          linarith
        _ = C₁ * (1 / β + |C₂|) * l := by ring

end EnhancedAreaLaws
