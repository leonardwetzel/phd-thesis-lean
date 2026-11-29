/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums
public import EnhancedAreaLaws.FirstMainResult.GaussSineKernel
public import EnhancedAreaLaws.FirstMainResult.KernelBounds
public import EnhancedAreaLaws.FirstMainResult.OffDiagonalBound

/-!
# Double integrals of the kernel `s_l` (thesis, Lemma 4.2.7 and Lemma 4.2.11)

The function `s_l (q) = k_l (q) * exp (-q ^ 2 / 4)` of equation (4.47) of the thesis
(`gaussSineKernel l`) is the product of the sine kernel `k_l` (`sineKernel l`) and a Gaussian,
and the integral kernel (4.4) of the operator `T_l` is
`t_l (x, y) = s_l (x - y) * f_l ((x + y) / 2)`, where `f_l` is the Gaussian-smoothed indicator
function of the interval `[-l, l]` (`smoothedIndicator l`). This file contains the estimates for
double Lebesgue integrals of these kernels which are behind Lemma 4.2.7 (on the connected
components `I_n = [2nβ, (2n + 1)β]` of `βΓ` inside of `[-l, l]`, the kernel `t_l` is close to
`s_l`) and behind Lemma 4.2.11 (the comparison of `s_l` with the sine kernel on an interval
`[a, a + β]` and its neighbourhood; in the thesis `β = 1` and `a = 0`). All statements are
estimates of real analysis, no operator theory is needed.

## Main statements

* `EnhancedAreaLaws.exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_le`: the sum
  over all `n` with `|2nβ| ≤ l` of the `L²` norms of the functions
  `(x, y) ↦ (t_l (x, y) - s_l (x - y)) * 1_{I_n} (y)` is at most `C * √l`.
* `EnhancedAreaLaws.exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_sq_le`: the
  sum of the squares of these `L²` norms is at most `C * l`.
* `EnhancedAreaLaws.exists_forall_lintegral_compl_Ioo_sineKernel_sq_le`: estimate (4.84), the
  integrals of `k_l (x - y) ^ 2` and of `s_l (x - y) ^ 2` over `y ∈ [a, a + β]` and
  `x ∉ (a - β, a + 2β)` are bounded uniformly in `l` and `a`.
* `EnhancedAreaLaws.exists_forall_lintegral_neighbours_row_mul_row_le`: estimate (4.87), the
  integral over `z ∈ (a - β, a) ∪ (a + β, a + 2β)` of the product of the `L²` norms on
  `[a, a + β]` of the rows `k_l (z - ·)` (or `s_l (z - ·)`) and `s_l (z - ·) - k_l (z - ·)` is
  bounded uniformly in `l` and `a`.
* `EnhancedAreaLaws.exists_forall_lintegral_Icc_sub_sq_le`: estimate (4.91), the integral of
  `(s_l (x - y) - k_l (x - y)) ^ 2` over the square `[a, a + β] ×ˢ [a, a + β]` is bounded
  uniformly in `l` and `a`.
* `EnhancedAreaLaws.exists_forall_lintegral_compl_Icc_gaussSineKernel_sq_le`: the integral of
  `s_l (x - y) ^ 2` over `y ∈ [a, a + β]` and `x ∉ [a, a + β]` is at most `C * log l` for
  `2 ≤ l`.

All constants depend only on `β`. The estimates (4.84), (4.87) and (4.91) hold for every real
`l`, since they only use the bounds `|k_l (q)| ≤ 1 / (π |q|)` and `|s_l| ≤ |k_l|`.

## Implementation notes

* The integrals are lower Lebesgue integrals with values in `ℝ≥0∞`. In this way no integrability
  has to be verified, and the bounds include the statement that the integrals are finite.
* For the first two statements we write `t_l (x, y) - s_l (x - y) =
  -s_l (q) * (1 - f_l (y + q / 2))` with `q = x - y`. Let `y ∈ I_n` and `R = l - |2nβ| ≥ 0`. If
  `|q| ≤ R`, then the point `y + q / 2` lies inside of `[-l, l]` at distance at least
  `R / 2 - β` from the boundary, where `1 - f_l` is small. If `|q| > R`, then the Gaussian factor
  of `s_l` is small. In both cases
  `|t_l (x, y) - s_l (x - y)| ^ 2 ≤ exp (2 * β ^ 2) * exp (-R ^ 2 / 4) * k_l (x - y) ^ 2`, and
  the sum over `n : ℤ` of these Gaussians in `R` is bounded uniformly in `l`.
* In estimate (4.87), the integral of `k_l (z - x) ^ 2` over `x ∈ [a, a + β]` is not computed as
  in the thesis, but bounded by `2 / (π ^ 2 * d)`, where `d` is the distance of `z` to the
  interval `[a, a + β]`. Its square root is integrable over the two neighbouring intervals.
* Some elementary lemmas on the sine kernel, on Gaussian sums and on the integral of
  `x ↦ 1 / x ^ 2` are private in the files `BlockKernelBounds.lean`, `KernelBounds.lean` and
  `OffDiagonalBound.lean`. They are repeated here.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace EnhancedAreaLaws

variable {β l : ℝ}

/-! ### Pointwise bounds for the sine kernel and for `s_l` -/

/-- The bound `|k_l (q) * q| ≤ 1 / π`, which also holds for `q = 0` and for every real `l`. -/
private theorem sineKernel_mul_self_sq_le (l q : ℝ) : (sineKernel l q * q) ^ 2 ≤ 1 / π ^ 2 := by
  have h : sineKernel l q * q = sin (l * q) / π := by
    rw [sineKernel, ← mul_sinc (l * q)]
    ring
  rw [h, div_pow]
  gcongr
  exact sin_sq_le_one _

/-- The bound `k_l (q) ^ 2 ≤ 1 / (π q) ^ 2` away from the origin. -/
private theorem sineKernel_sq_le_one_div (l : ℝ) {q : ℝ} (hq : q ≠ 0) :
    sineKernel l q ^ 2 ≤ 1 / (π ^ 2 * q ^ 2) := by
  have h := sineKernel_mul_self_sq_le l q
  rw [le_div_iff₀ (by positivity)]
  calc sineKernel l q ^ 2 * (π ^ 2 * q ^ 2)
    _ = (sineKernel l q * q) ^ 2 * π ^ 2 := by ring
    _ ≤ 1 / π ^ 2 * π ^ 2 := by gcongr
    _ = 1 := by field_simp

/-- At distance at least `β` from the origin, the square of the sine kernel is bounded by a
multiple of the integrable function `q ↦ (1 + q ^ 2)⁻¹`, uniformly in `l`. -/
private theorem sineKernel_sq_le_mul_inv_of_le_abs (hβ : 0 < β) (l : ℝ) {q : ℝ} (hq : β ≤ |q|) :
    sineKernel l q ^ 2 ≤ (1 + β ^ 2) / (π ^ 2 * β ^ 2) * (1 + q ^ 2)⁻¹ := by
  have h := sineKernel_mul_self_sq_le l q
  have hq2 : β ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ hβ.le hq 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc sineKernel l q ^ 2 * (1 + q ^ 2) * (π ^ 2 * β ^ 2)
    _ = π ^ 2 * (sineKernel l q ^ 2 * β ^ 2 + (sineKernel l q * q) ^ 2 * β ^ 2) := by ring
    _ ≤ π ^ 2 * (sineKernel l q ^ 2 * q ^ 2 + (sineKernel l q * q) ^ 2 * β ^ 2) := by gcongr
    _ = π ^ 2 * (sineKernel l q * q) ^ 2 * (1 + β ^ 2) := by ring
    _ ≤ π ^ 2 * (1 / π ^ 2) * (1 + β ^ 2) := by gcongr
    _ = 1 + β ^ 2 := by field_simp

/-- The function `s_l` differs from the sine kernel by at most `|q| / (4 π)`, uniformly in `l`:
we have `(s_l - k_l) (q) = k_l (q) * (exp (-q ^ 2 / 4) - 1)` and `1 - exp (-ξ) ≤ ξ`. -/
private theorem gaussSineKernel_sub_sineKernel_sq_le (l q : ℝ) :
    (gaussSineKernel l q - sineKernel l q) ^ 2 ≤ q ^ 2 / (16 * π ^ 2) := by
  have h := sineKernel_mul_self_sq_le l q
  have he₁ : exp (-q ^ 2 / 4) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg q])
  have he₂ : 1 - exp (-q ^ 2 / 4) ≤ q ^ 2 / 4 := by linarith [add_one_le_exp (-q ^ 2 / 4)]
  calc (gaussSineKernel l q - sineKernel l q) ^ 2
    _ = sineKernel l q ^ 2 * (1 - exp (-q ^ 2 / 4)) ^ 2 := by
      rw [gaussSineKernel]
      ring
    _ ≤ sineKernel l q ^ 2 * (q ^ 2 / 4) ^ 2 := by gcongr
    _ = (sineKernel l q * q) ^ 2 * (q ^ 2 / 16) := by ring
    _ ≤ 1 / π ^ 2 * (q ^ 2 / 16) := by gcongr
    _ = q ^ 2 / (16 * π ^ 2) := by ring

private theorem eNorm_ofReal_sq (r : ℝ) : ‖(r : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg r),
    sq_abs]

/-- The function `s_l` is bounded by the sine kernel. -/
private theorem eNorm_gaussSineKernel_sq_le (l q : ℝ) :
    ‖((gaussSineKernel l q : ℝ) : ℂ)‖ₑ ^ 2 ≤ ‖((sineKernel l q : ℝ) : ℂ)‖ₑ ^ 2 := by
  rw [eNorm_ofReal_sq, eNorm_ofReal_sq]
  exact ENNReal.ofReal_le_ofReal (gaussSineKernel_sq_le_sineKernel_sq l q)

/-- The difference of `s_l` and the sine kernel is bounded on bounded sets, uniformly in `l`. -/
private theorem eNorm_gaussSineKernel_sub_sineKernel_sq_le (l : ℝ) {q r : ℝ} (hq : |q| ≤ r) :
    ‖((gaussSineKernel l q : ℝ) : ℂ) - ((sineKernel l q : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (r ^ 2 / (16 * π ^ 2)) := by
  have hq2 : q ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [← Complex.ofReal_sub, eNorm_ofReal_sq]
  refine ENNReal.ofReal_le_ofReal ((gaussSineKernel_sub_sineKernel_sq_le l q).trans ?_)
  gcongr

/-! ### Reduction of the double integrals to integrals over the difference variable -/

/-- If `F x y ≤ g (x - y)` for all `x ∈ A` and all `y ∈ B`, then the double integral of `F` over
`A ×ˢ B` is at most `|B|` times the integral of `g`. -/
private theorem setLIntegral_setLIntegral_le_volume_mul_lintegral {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {F : ℝ → ℝ → ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ x ∈ A, ∀ y ∈ B, F x y ≤ g (x - y)) :
    ∫⁻ x in A, ∫⁻ y in B, F x y ≤ volume B * ∫⁻ q, g q := by
  calc ∫⁻ x in A, ∫⁻ y in B, F x y
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, g (x - y) :=
      setLIntegral_mono' hA fun x hx ↦ setLIntegral_mono' hB fun y hy ↦ h x hx y hy
    _ ≤ ∫⁻ x, ∫⁻ y in B, g (x - y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in B, ∫⁻ x, g (x - y) :=
      lintegral_lintegral_swap (hg.comp (measurable_fst.sub measurable_snd)).aemeasurable
    _ = ∫⁻ _ in B, ∫⁻ q, g q := by
      simp only [lintegral_sub_right_eq_self]
    _ = volume B * ∫⁻ q, g q := by
      rw [setLIntegral_const, mul_comm]

private theorem lintegral_inv_one_add_sq :
    ∫⁻ q : ℝ, ENNReal.ofReal ((1 + q ^ 2)⁻¹) = ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
    (ae_of_all _ fun q ↦ by positivity), integral_univ_inv_one_add_sq]

/-! ### Gaussian sums over the connected components -/

/-- A Gaussian in the distance of `|2nβ|` to `l` is a Gaussian in the distance of `n` to one of
the points `± l / (2β)`. -/
private theorem exp_neg_mul_abs_sub_sq_le (hβ : 0 < β) (c l : ℝ) (n : ℤ) :
    exp (-(c * (|2 * n * β| - l) ^ 2)) ≤
      exp (-(4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2)) +
        exp (-(4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2)) := by
  have h : |2 * (n : ℝ) * β| = |(n : ℝ)| * (2 * β) := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hβ]
    ring
  rw [h]
  rcases abs_cases (n : ℝ) with ⟨hn, _⟩ | ⟨hn, _⟩ <;> rw [hn]
  · have e : c * (n * (2 * β) - l) ^ 2 = 4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (exp_pos _).le
  · have e : c * (-n * (2 * β) - l) ^ 2 = 4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- The sum over all `n : ℤ` of a Gaussian in the distance of `|2nβ|` to `l` is bounded
uniformly in `l`. -/
private theorem exists_forall_tsum_exp_neg_mul_abs_sub_sq_le (hβ : 0 < β) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ l : ℝ, Summable (fun n : ℤ ↦ exp (-(c * (|2 * n * β| - l) ^ 2))) ∧
      ∑' n : ℤ, exp (-(c * (|2 * n * β| - l) ^ 2)) ≤ C := by
  have hκ : 0 < 4 * c * β ^ 2 := by positivity
  refine ⟨2 * (exp (2 * (4 * c * β ^ 2)) * ∑' n : ℤ, exp (-(4 * c * β ^ 2 / 2 * n ^ 2))),
    fun l ↦ ?_⟩
  have hs₁ := summable_exp_neg_mul_int_sub_sq hκ (l / (2 * β))
  have hs₂ := summable_exp_neg_mul_int_sub_sq hκ (-(l / (2 * β)))
  have hs : Summable fun n : ℤ ↦ exp (-(c * (|2 * n * β| - l) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n ↦ (exp_pos _).le)
      (fun n ↦ exp_neg_mul_abs_sub_sq_le hβ c l n) (hs₁.add hs₂)
  refine ⟨hs, ?_⟩
  calc ∑' n : ℤ, exp (-(c * (|2 * n * β| - l) ^ 2))
    _ ≤ ∑' n : ℤ, (exp (-(4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2)) +
        exp (-(4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2))) :=
      hs.tsum_le_tsum (fun n ↦ exp_neg_mul_abs_sub_sq_le hβ c l n) (hs₁.add hs₂)
    _ = (∑' n : ℤ, exp (-(4 * c * β ^ 2 * (n - l / (2 * β)) ^ 2))) +
        ∑' n : ℤ, exp (-(4 * c * β ^ 2 * (n - -(l / (2 * β))) ^ 2)) := hs₁.tsum_add hs₂
    _ ≤ _ := by
      linarith [tsum_exp_neg_mul_int_sub_sq_le hκ (l / (2 * β)),
        tsum_exp_neg_mul_int_sub_sq_le hκ (-(l / (2 * β)))]

/-! ### The integral of the square of the sine kernel -/

private theorem sineKernel_sq_le (hl : 0 ≤ l) (q : ℝ) : sineKernel l q ^ 2 ≤ l ^ 2 / π ^ 2 := by
  rw [← div_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sineKernel_le hl q) 2

/-- The bounds `|k_l (q)| ≤ l / π` and `|k_l (q)| ≤ 1 / (π |q|)`, combined into one bound by an
integrable function. -/
private theorem sineKernel_sq_le_mul_inv (hl : 0 ≤ l) (q : ℝ) :
    sineKernel l q ^ 2 ≤ 2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹ := by
  have h₁ := sineKernel_sq_le hl q
  have h₂ := sineKernel_mul_self_sq_le l q
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc sineKernel l q ^ 2 * (1 + (l * q) ^ 2)
    _ = sineKernel l q ^ 2 + l ^ 2 * (sineKernel l q * q) ^ 2 := by ring
    _ ≤ l ^ 2 / π ^ 2 + l ^ 2 * (1 / π ^ 2) := by gcongr
    _ = 2 * l ^ 2 / π ^ 2 := by ring

/-- The integral of the square of the sine kernel is of order `l`. -/
private theorem lintegral_sineKernel_sq_le (hl : 0 < l) :
    ∫⁻ q, ENNReal.ofReal (sineKernel l q ^ 2) ≤ ENNReal.ofReal (2 * l / π) := by
  have hi : Integrable fun q : ℝ ↦ 2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hl.ne').const_mul _
  have hint : ∫ q : ℝ, 2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹ = 2 * l / π := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) l,
      integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 hl), smul_eq_mul]
    field_simp
  calc ∫⁻ q, ENNReal.ofReal (sineKernel l q ^ 2)
    _ ≤ ∫⁻ q, ENNReal.ofReal (2 * l ^ 2 / π ^ 2 * (1 + (l * q) ^ 2)⁻¹) :=
      lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (sineKernel_sq_le_mul_inv hl.le q)
    _ = ENNReal.ofReal (2 * l / π) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun q ↦ by positivity), hint]

/-! ### The kernel of `T_l` is close to `s_l` on the blocks inside of `[-l, l]` -/

private theorem abs_sub_le_of_mem_bandInterval (hβ : 0 < β) {n : ℤ} {y : ℝ}
    (hy : y ∈ bandInterval β n) : |y - 2 * n * β| ≤ β := by
  rw [mem_bandInterval] at hy
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

/-- The inequality behind `exp_mul_one_sub_smoothedIndicator_sq_le`, for real numbers `q`, `Q`,
`R` and `f` in place of `x - y`, `(x + y) / 2`, `l - |2nβ|` and `f_l ((x + y) / 2)`. If
`|q| ≤ R`, then `Q` lies inside of `[-l, l]` at distance at least `R / 2 - β` from the boundary,
where `1 - f` is small. If `|q| > R`, then the Gaussian in `q` is small. -/
private theorem exp_mul_one_sub_sq_le {q Q R f : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) (hf₀ : 0 ≤ f)
    (hf₁ : f ≤ 1) (hQ : |Q| ≤ l - R + β + |q| / 2)
    (hf : |Q| ≤ l → 1 - f ≤ exp (-(l - |Q|) ^ 2)) :
    exp (-q ^ 2 / 2) * (1 - f) ^ 2 ≤ exp (2 * β ^ 2) * exp (-(1 / 4 * R ^ 2)) := by
  have hd₀ : 0 ≤ 1 - f := by linarith
  have hd₁ : (1 - f) ^ 2 ≤ 1 := pow_le_one₀ hd₀ (by linarith)
  have hq₀ : exp (-q ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg q])
  rw [← exp_add]
  obtain hq | hq := le_or_gt |q| R
  · obtain hu | hu := le_or_gt R (2 * β)
    · -- the trivial bounds suffice if `R` is small
      calc exp (-q ^ 2 / 2) * (1 - f) ^ 2
        _ ≤ 1 * 1 := by gcongr
        _ ≤ exp (2 * β ^ 2 + -(1 / 4 * R ^ 2)) := by
          rw [mul_one, one_le_exp_iff]
          nlinarith [mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ 2 * β + R),
            sq_nonneg β]
    · -- otherwise `Q` lies inside of `[-l, l]`, where `1 - f` has Gaussian decay
      have hQl : |Q| ≤ l := by linarith
      have hD : R / 2 - β ≤ l - |Q| := by linarith
      have h₁ : (1 - f) ^ 2 ≤ exp (-(l - |Q|) ^ 2) ^ 2 := pow_le_pow_left₀ hd₀ (hf hQl) 2
      calc exp (-q ^ 2 / 2) * (1 - f) ^ 2
        _ ≤ 1 * exp (-(l - |Q|) ^ 2) ^ 2 := by gcongr
        _ ≤ exp (2 * β ^ 2 + -(1 / 4 * R ^ 2)) := by
          rw [one_mul, sq, ← exp_add, exp_le_exp]
          nlinarith [mul_nonneg (sub_nonneg.2 hD)
            (by linarith : (0 : ℝ) ≤ l - |Q| + (R / 2 - β)), sq_nonneg (R / 2 - 2 * β)]
  · -- away from the diagonal the Gaussian in `q` is small
    have hqR : R ^ 2 ≤ q ^ 2 := by
      rw [← sq_abs q]
      exact pow_le_pow_left₀ hR hq.le 2
    calc exp (-q ^ 2 / 2) * (1 - f) ^ 2
      _ ≤ exp (-q ^ 2 / 2) * 1 := by gcongr
      _ ≤ exp (2 * β ^ 2 + -(1 / 4 * R ^ 2)) := by
        rw [mul_one, exp_le_exp]
        nlinarith [sq_nonneg β, sq_nonneg R]

/-- For `y` in a connected component `I_n` with `|2nβ| ≤ l`, the product of the Gaussian in
`x - y` and of `(1 - f_l ((x + y) / 2)) ^ 2` is bounded by a Gaussian in the distance of `|2nβ|`
to `l`. -/
private theorem exp_mul_one_sub_smoothedIndicator_sq_le (hβ : 0 < β) {n : ℤ}
    (hn : |2 * n * β| ≤ l) (x : ℝ) {y : ℝ} (hy : y ∈ bandInterval β n) :
    exp (-(x - y) ^ 2 / 2) * (1 - smoothedIndicator l ((x + y) / 2)) ^ 2 ≤
      exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) := by
  have hl : 0 ≤ l := (abs_nonneg _).trans hn
  have hy' := abs_sub_le_of_mem_bandInterval hβ hy
  have hQ : |(x + y) / 2| ≤ l - (l - |2 * n * β|) + β + |x - y| / 2 := by
    have e : (x + y) / 2 = 2 * n * β + (y - 2 * n * β) + (x - y) / 2 := by ring
    rw [e]
    calc |2 * n * β + (y - 2 * n * β) + (x - y) / 2|
      _ ≤ |2 * n * β + (y - 2 * n * β)| + |(x - y) / 2| := abs_add_le _ _
      _ ≤ |2 * n * β| + |y - 2 * n * β| + |(x - y) / 2| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ l - (l - |2 * n * β|) + β + |x - y| / 2 := by
        rw [abs_div, abs_two]
        linarith
  have h := exp_mul_one_sub_sq_le (q := x - y) hβ (sub_nonneg.2 hn)
    (smoothedIndicator_nonneg hl ((x + y) / 2)) (smoothedIndicator_le_one l ((x + y) / 2)) hQ
    fun hQl ↦ one_sub_smoothedIndicator_le_exp_of_abs_le hQl
  rwa [sub_sq_comm l] at h

/-- A pointwise bound for the difference of the kernel `t_l` and the function `s_l`: for `y` in
a connected component `I_n` with `|2nβ| ≤ l`, it is bounded by the sine kernel times a Gaussian
in the distance of `|2nβ|` to `l`. -/
private theorem norm_momentumKernel_one_sub_gaussSineKernel_sq_le (hβ : 0 < β) {n : ℤ}
    (hn : |2 * n * β| ≤ l) (x : ℝ) {y : ℝ} (hy : y ∈ bandInterval β n) :
    ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ ^ 2 ≤
      exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) * sineKernel l (x - y) ^ 2 := by
  have h := exp_mul_one_sub_smoothedIndicator_sq_le hβ hn x hy
  rw [momentumKernel_one_eq_gaussSineKernel_mul, ← Complex.ofReal_sub, Complex.norm_real,
    norm_eq_abs, sq_abs]
  calc (gaussSineKernel l (x - y) * smoothedIndicator l ((x + y) / 2) -
        gaussSineKernel l (x - y)) ^ 2
    _ = gaussSineKernel l (x - y) ^ 2 * (1 - smoothedIndicator l ((x + y) / 2)) ^ 2 := by ring
    _ = sineKernel l (x - y) ^ 2 *
        (exp (-(x - y) ^ 2 / 2) * (1 - smoothedIndicator l ((x + y) / 2)) ^ 2) := by
      rw [gaussSineKernel_sq]
      ring
    _ ≤ sineKernel l (x - y) ^ 2 *
        (exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) := by gcongr
    _ = exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) * sineKernel l (x - y) ^ 2 := by
      ring

private theorem eNorm_sq_eq_ofReal_norm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-- If `|2nβ| ≤ l`, then the square of the `L²` norm of
`(x, y) ↦ (t_l (x, y) - s_l (x - y)) * 1_{I_n} (y)` is bounded by `l` times a Gaussian in the
distance of `|2nβ|` to `l`. -/
private theorem lintegral_lintegral_eNorm_momentumKernel_sub_gaussSineKernel_sq_le (hβ : 0 < β)
    (hl : 0 < l) {n : ℤ} (hn : |2 * n * β| ≤ l) :
    ∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (β * (2 * l / π) * exp (2 * β ^ 2) *
        exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) := by
  have hb : 0 ≤ exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) := by positivity
  have hk : Measurable fun q : ℝ ↦ ENNReal.ofReal (sineKernel l q ^ 2) := by fun_prop
  have h := setLIntegral_setLIntegral_le_volume_mul_lintegral MeasurableSet.univ
    (measurableSet_bandInterval β n)
    (F := fun x y ↦ ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2)
    (g := fun q ↦ ENNReal.ofReal (exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) *
      ENNReal.ofReal (sineKernel l q ^ 2)) (hk.const_mul _)
    fun x _ y hy ↦ by
      rw [eNorm_sq_eq_ofReal_norm_sq, ← ENNReal.ofReal_mul hb]
      exact ENNReal.ofReal_le_ofReal
        (norm_momentumKernel_one_sub_gaussSineKernel_sq_le hβ hn x hy)
  rw [Measure.restrict_univ] at h
  refine h.trans ?_
  rw [volume_bandInterval, lintegral_const_mul _ hk]
  calc ENNReal.ofReal β *
        (ENNReal.ofReal (exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) *
          ∫⁻ q, ENNReal.ofReal (sineKernel l q ^ 2))
    _ ≤ ENNReal.ofReal β *
        (ENNReal.ofReal (exp (2 * β ^ 2) * exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) *
          ENNReal.ofReal (2 * l / π)) := by
      gcongr
      exact lintegral_sineKernel_sq_le hl
    _ = ENNReal.ofReal (β * (2 * l / π) * exp (2 * β ^ 2) *
        exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) := by
      rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hβ.le]
      congr 1
      ring

/-- The estimate `lintegral_lintegral_eNorm_momentumKernel_sub_gaussSineKernel_sq_le` for the
`L²` norm itself instead of its square. -/
private theorem rpow_lintegral_lintegral_eNorm_momentumKernel_sub_gaussSineKernel_sq_le
    (hβ : 0 < β) (hl : 0 < l) {n : ℤ} (hn : |2 * n * β| ≤ l) :
    (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^
          (1 / 2 : ℝ) ≤
      ENNReal.ofReal (√(β * (2 / π) * exp (2 * β ^ 2)) * √l *
        exp (-(1 / 8 * (|2 * n * β| - l) ^ 2))) := by
  refine (ENNReal.rpow_le_rpow
    (lintegral_lintegral_eNorm_momentumKernel_sub_gaussSineKernel_sq_le hβ hl hn)
    (by norm_num)).trans_eq ?_
  have e : exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) =
      exp (-(1 / 8 * (|2 * n * β| - l) ^ 2)) ^ 2 := by
    rw [sq (exp _), ← exp_add]
    congr 1
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← sqrt_eq_rpow, e,
    show β * (2 * l / π) * exp (2 * β ^ 2) * exp (-(1 / 8 * (|2 * n * β| - l) ^ 2)) ^ 2 =
      β * (2 / π) * exp (2 * β ^ 2) * l * exp (-(1 / 8 * (|2 * n * β| - l) ^ 2)) ^ 2 by ring,
    sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq (exp_pos _).le]

/-- On the connected components `I_n = [2nβ, (2n + 1)β]` of `βΓ` with `|2nβ| ≤ l`, the kernel
`t_l (x, y) = s_l (x - y) * f_l ((x + y) / 2)` of `T_l` is close to `s_l (x - y)`: the sum over
these `n` of the `L²` norms of the functions `(x, y) ↦ (t_l (x, y) - s_l (x - y)) * 1_{I_n} (y)`
is at most a constant multiple of `√l`, although the number of summands is of order `l` and each
of the two kernels alone has an `L²` norm of order `√l`. The constant depends only on `β`. -/
theorem exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑ n ∈ relevantBlocks β l, (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * √l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_exp_neg_mul_abs_sub_sq_le hβ (c := 1 / 8) (by norm_num)
  refine ⟨√(β * (2 / π) * exp (2 * β ^ 2)) * C, fun l hl ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC l
  have hl₀ : 0 < l := by linarith
  have h₂ : ∑ n ∈ relevantBlocks β l, exp (-(1 / 8 * (|2 * n * β| - l) ^ 2)) ≤ C :=
    (hsum.sum_le_tsum _ fun n _ ↦ (exp_pos _).le).trans hle
  calc ∑ n ∈ relevantBlocks β l, (∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    _ ≤ ∑ n ∈ relevantBlocks β l, ENNReal.ofReal (√(β * (2 / π) * exp (2 * β ^ 2)) * √l *
          exp (-(1 / 8 * (|2 * n * β| - l) ^ 2))) :=
      Finset.sum_le_sum fun n hn ↦
        rpow_lintegral_lintegral_eNorm_momentumKernel_sub_gaussSineKernel_sq_le hβ hl₀
          ((mem_relevantBlocks hβ).1 hn)
    _ = ENNReal.ofReal (∑ n ∈ relevantBlocks β l, √(β * (2 / π) * exp (2 * β ^ 2)) * √l *
          exp (-(1 / 8 * (|2 * n * β| - l) ^ 2))) :=
      (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal (√(β * (2 / π) * exp (2 * β ^ 2)) * C * √l) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum]
      calc √(β * (2 / π) * exp (2 * β ^ 2)) * √l *
            ∑ n ∈ relevantBlocks β l, exp (-(1 / 8 * (|2 * n * β| - l) ^ 2))
        _ ≤ √(β * (2 / π) * exp (2 * β ^ 2)) * √l * C := by gcongr
        _ = √(β * (2 / π) * exp (2 * β ^ 2)) * C * √l := by ring

/-- The estimate `exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_le` for the
squares of the `L²` norms: the sum over all `n` with `|2nβ| ≤ l` of the integrals of
`‖t_l (x, y) - s_l (x - y)‖ ^ 2` over `ℝ ×ˢ I_n` is at most a constant multiple of `l`. The
constant depends only on `β`. -/
theorem exists_forall_sum_relevantBlocks_lintegral_sub_gaussSineKernel_sq_le {β : ℝ}
    (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑ n ∈ relevantBlocks β l, ∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (C * l) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_exp_neg_mul_abs_sub_sq_le hβ (c := 1 / 4) (by norm_num)
  refine ⟨β * (2 / π) * exp (2 * β ^ 2) * C, fun l hl ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC l
  have hl₀ : 0 < l := by linarith
  have h₂ : ∑ n ∈ relevantBlocks β l, exp (-(1 / 4 * (|2 * n * β| - l) ^ 2)) ≤ C :=
    (hsum.sum_le_tsum _ fun n _ ↦ (exp_pos _).le).trans hle
  calc ∑ n ∈ relevantBlocks β l, ∫⁻ x, ∫⁻ y in bandInterval β n,
        ‖momentumKernel 1 l (x, y) - ((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2
    _ ≤ ∑ n ∈ relevantBlocks β l, ENNReal.ofReal (β * (2 * l / π) * exp (2 * β ^ 2) *
          exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) :=
      Finset.sum_le_sum fun n hn ↦
        lintegral_lintegral_eNorm_momentumKernel_sub_gaussSineKernel_sq_le hβ hl₀
          ((mem_relevantBlocks hβ).1 hn)
    _ = ENNReal.ofReal (∑ n ∈ relevantBlocks β l, β * (2 * l / π) * exp (2 * β ^ 2) *
          exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))) :=
      (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal (β * (2 / π) * exp (2 * β ^ 2) * C * l) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum]
      calc β * (2 * l / π) * exp (2 * β ^ 2) *
            ∑ n ∈ relevantBlocks β l, exp (-(1 / 4 * (|2 * n * β| - l) ^ 2))
        _ ≤ β * (2 * l / π) * exp (2 * β ^ 2) * C := by gcongr
        _ = β * (2 / π) * exp (2 * β ^ 2) * C * l := by ring

/-! ### The far part: estimate (4.84) -/

/-- **Estimate (4.84)** and its analogue for the sine kernel: the integrals of
`k_l (x - y) ^ 2` and of `s_l (x - y) ^ 2` over `y` in an interval `[a, a + β]` and `x` outside
of the neighbourhood `(a - β, a + 2β)` of this interval are bounded uniformly in `l` and `a`. -/
theorem exists_forall_lintegral_compl_Ioo_sineKernel_sq_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l a : ℝ,
      (∫⁻ x in (Ioo (a - β) (a + 2 * β))ᶜ, ∫⁻ y in Icc a (a + β),
          ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal C) ∧
        ∫⁻ x in (Ioo (a - β) (a + 2 * β))ᶜ, ∫⁻ y in Icc a (a + β),
          ‖((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  refine ⟨β * ((1 + β ^ 2) / (π ^ 2 * β ^ 2) * π), fun l a ↦ ?_⟩
  have hc : 0 ≤ (1 + β ^ 2) / (π ^ 2 * β ^ 2) := by positivity
  have key : ∫⁻ x in (Ioo (a - β) (a + 2 * β))ᶜ, ∫⁻ y in Icc a (a + β),
      ‖((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (β * ((1 + β ^ 2) / (π ^ 2 * β ^ 2) * π)) := by
    refine (setLIntegral_setLIntegral_le_volume_mul_lintegral measurableSet_Ioo.compl
      measurableSet_Icc
      (g := fun q ↦ ENNReal.ofReal ((1 + β ^ 2) / (π ^ 2 * β ^ 2) * (1 + q ^ 2)⁻¹))
      (by fun_prop) fun x hx y hy ↦ ?_).trans_eq ?_
    · -- the points `x` and `y` have distance at least `β`
      have hxy : β ≤ |x - y| := by
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hx
        rcases hx with hx | hx
        · rw [abs_sub_comm]
          exact le_trans (by linarith [hy.1]) (le_abs_self _)
        · exact le_trans (by linarith [hy.2]) (le_abs_self _)
      rw [eNorm_ofReal_sq]
      exact ENNReal.ofReal_le_ofReal (sineKernel_sq_le_mul_inv_of_le_abs hβ l hxy)
    · have h₁ : Measurable fun q : ℝ ↦ ENNReal.ofReal ((1 + q ^ 2)⁻¹) := by fun_prop
      simp only [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul _ h₁, lintegral_inv_one_add_sq, Real.volume_Icc,
        add_sub_cancel_left, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hβ.le]
  exact ⟨key, le_trans (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    eNorm_gaussSineKernel_sq_le l (x - y)) key⟩

/-! ### The rows on the neighbouring intervals: estimate (4.87) -/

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

/-- The `L²` norms of the rows of the sine kernel away from the diagonal: if every point of the
set `S` has distance at least `ρ > 0` from `z`, then the integral of `k_l (z - x) ^ 2` over
`x ∈ S` is at most `2 / (π ^ 2 * ρ)`, uniformly in `l`. The set `S` need not be measurable. -/
private theorem setLIntegral_eNorm_sineKernel_sq_le (l : ℝ) {ρ z : ℝ} (hρ : 0 < ρ) {S : Set ℝ}
    (hS : ∀ x ∈ S, ρ ≤ |x - z|) :
    ∫⁻ x in S, ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 / (π ^ 2 * ρ)) := by
  have hmeas : MeasurableSet {x : ℝ | ρ ≤ |x - z|} :=
    measurableSet_le measurable_const (by fun_prop)
  calc ∫⁻ x in S, ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2
    _ ≤ ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2 :=
      lintegral_mono_set hS
    _ ≤ ∫⁻ x in {x : ℝ | ρ ≤ |x - z|},
          ENNReal.ofReal (1 / π ^ 2) * ENNReal.ofReal (1 / (x - z) ^ 2) := by
      refine setLIntegral_mono' hmeas fun x hx ↦ ?_
      have hx' : ρ ≤ |x - z| := hx
      have hxz : z - x ≠ 0 := by
        intro h0
        rw [show x - z = 0 by linarith, abs_zero] at hx'
        exact absurd hx' (not_le.2 hρ)
      rw [eNorm_ofReal_sq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((sineKernel_sq_le_one_div l hxz).trans_eq ?_)
      rw [show (z - x) ^ 2 = (x - z) ^ 2 by ring]
      field_simp
    _ = ENNReal.ofReal (1 / π ^ 2) *
          ∫⁻ x in {x : ℝ | ρ ≤ |x - z|}, ENNReal.ofReal (1 / (x - z) ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / π ^ 2) * ENNReal.ofReal (2 / ρ) := by
      gcongr
      exact lintegral_le_abs_sub_one_div_sq_le hρ z
    _ = ENNReal.ofReal (2 / (π ^ 2 * ρ)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-- The product of the square roots of a bound `2 / (π ^ 2 * ρ)` for a row of the sine kernel at
distance `ρ` from the diagonal and of a constant bound `c` has a square-root singularity in
`ρ`. -/
private theorem rpow_mul_rpow_le_ofReal_mul_rpow {X Y : ℝ≥0∞} {ρ c : ℝ} (hρ : 0 < ρ)
    (hc : 0 ≤ c) (hX : X ≤ ENNReal.ofReal (2 / (π ^ 2 * ρ))) (hY : Y ≤ ENNReal.ofReal c) :
    X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (√(2 * c) / π * ρ ^ (-(1 / 2) : ℝ)) := by
  have e : (ρ ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / ρ := by
    rw [← rpow_natCast, ← rpow_mul hρ.le]
    norm_num [rpow_neg_one]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (X * Y) ^ (1 / 2 : ℝ)
    _ ≤ (ENNReal.ofReal (2 / (π ^ 2 * ρ)) * ENNReal.ofReal c) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal ((√(2 * c) / π * ρ ^ (-(1 / 2) : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_pow, div_pow, sq_sqrt (by positivity), e]
      field_simp
    _ = ENNReal.ofReal (√(2 * c) / π * ρ ^ (-(1 / 2) : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← sqrt_eq_rpow,
        sqrt_sq (by positivity)]

/-- The integral over the two intervals of length `β` next to `[a, a + β]` of a function which
has at most square-root singularities at the endpoints `a` and `a + β`. -/
private theorem lintegral_neighbours_le_of_le_rpow (hβ : 0 < β) {a c : ℝ} (hc : 0 ≤ c)
    {Φ : ℝ → ℝ≥0∞}
    (h₁ : ∀ z ∈ Ioo (a - β) a, Φ z ≤ ENNReal.ofReal (c * (a - z) ^ (-(1 / 2) : ℝ)))
    (h₂ : ∀ z ∈ Ioo (a + β) (a + 2 * β),
      Φ z ≤ ENNReal.ofReal (c * (z - (a + β)) ^ (-(1 / 2) : ℝ))) :
    ∫⁻ z in Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β), Φ z ≤ ENNReal.ofReal (c * (8 * √β)) := by
  have e₁ : ∫⁻ z in Ioo (a - β) a, Φ z ≤ ENNReal.ofReal (c * (4 * √β)) := by
    calc ∫⁻ z in Ioo (a - β) a, Φ z
      _ ≤ ∫⁻ z in Ioo (a - β) a, ENNReal.ofReal c *
            ENNReal.ofReal ((z - (a - β)) ^ (-(1 / 2) : ℝ) + (a - z) ^ (-(1 / 2) : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul hc]
        refine (h₁ z hz).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (rpow_nonneg (sub_nonneg.2 hz.1.le) _)) hc
      _ = ENNReal.ofReal c * ∫⁻ z in Ioo (a - β) a,
            ENNReal.ofReal ((z - (a - β)) ^ (-(1 / 2) : ℝ) + (a - z) ^ (-(1 / 2) : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (c * (4 * √β)) := by
        rw [lintegral_Ioo_rpow_neg_half_add_rpow_neg_half (by linarith),
          ← ENNReal.ofReal_mul hc, sub_sub_cancel]
  have e₂ : ∫⁻ z in Ioo (a + β) (a + 2 * β), Φ z ≤ ENNReal.ofReal (c * (4 * √β)) := by
    calc ∫⁻ z in Ioo (a + β) (a + 2 * β), Φ z
      _ ≤ ∫⁻ z in Ioo (a + β) (a + 2 * β), ENNReal.ofReal c *
            ENNReal.ofReal ((z - (a + β)) ^ (-(1 / 2) : ℝ) +
              (a + 2 * β - z) ^ (-(1 / 2) : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul hc]
        refine (h₂ z hz).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (rpow_nonneg (sub_nonneg.2 hz.2.le) _)) hc
      _ = ENNReal.ofReal c * ∫⁻ z in Ioo (a + β) (a + 2 * β),
            ENNReal.ofReal ((z - (a + β)) ^ (-(1 / 2) : ℝ) +
              (a + 2 * β - z) ^ (-(1 / 2) : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (c * (4 * √β)) := by
        rw [lintegral_Ioo_rpow_neg_half_add_rpow_neg_half (by linarith),
          ← ENNReal.ofReal_mul hc, show a + 2 * β - (a + β) = β by ring]
  calc ∫⁻ z in Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β), Φ z
    _ ≤ (∫⁻ z in Ioo (a - β) a, Φ z) + ∫⁻ z in Ioo (a + β) (a + 2 * β), Φ z :=
      lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (c * (4 * √β)) + ENNReal.ofReal (c * (4 * √β)) := add_le_add e₁ e₂
    _ = ENNReal.ofReal (c * (8 * √β)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- For `z` in the neighbourhood `(a - β, a + 2β)` of the interval `[a, a + β]`, the integral of
`(s_l (z - y) - k_l (z - y)) ^ 2` over `y ∈ [a, a + β]` is bounded uniformly in `l`. -/
private theorem setLIntegral_eNorm_gaussSineKernel_sub_sineKernel_sq_le (hβ : 0 < β) (l : ℝ)
    {a z : ℝ} (hz : z ∈ Ioo (a - β) (a + 2 * β)) :
    ∫⁻ y in Icc a (a + β),
        ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) - ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (β * ((2 * β) ^ 2 / (16 * π ^ 2))) := by
  calc ∫⁻ y in Icc a (a + β),
        ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) - ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2
    _ ≤ ∫⁻ _ in Icc a (a + β), ENNReal.ofReal ((2 * β) ^ 2 / (16 * π ^ 2)) := by
      refine setLIntegral_mono' measurableSet_Icc fun y hy ↦
        eNorm_gaussSineKernel_sub_sineKernel_sq_le l ?_
      rw [abs_le]
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
    _ = ENNReal.ofReal (β * ((2 * β) ^ 2 / (16 * π ^ 2))) := by
      rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, mul_comm,
        ← ENNReal.ofReal_mul hβ.le]

/-- **Estimate (4.87)**: for `z` in the two intervals of length `β` next to `[a, a + β]`, the
product of the `L²` norms on `[a, a + β]` of the row `k_l (z - ·)` of the sine kernel (or of the
row `s_l (z - ·)`) and of the row `s_l (z - ·) - k_l (z - ·)` is integrable in `z`, with a bound
which is uniform in `l` and `a`. The norm of the row of `k_l` (or of `s_l`) has at most a
square-root singularity at the endpoints of `[a, a + β]`, and the norm of the row of
`s_l - k_l` is bounded. -/
theorem exists_forall_lintegral_neighbours_row_mul_row_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l a : ℝ,
      (∫⁻ z in Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β),
          (∫⁻ x in Icc a (a + β), ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
            (∫⁻ y in Icc a (a + β), ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) -
              ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C) ∧
        ∫⁻ z in Ioo (a - β) a ∪ Ioo (a + β) (a + 2 * β),
          (∫⁻ y in Icc a (a + β), ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) -
              ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
            (∫⁻ x in Icc a (a + β), ‖((gaussSineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2) ^
              (1 / 2 : ℝ) ≤ ENNReal.ofReal C := by
  have hc : 0 ≤ β * ((2 * β) ^ 2 / (16 * π ^ 2)) := by positivity
  refine ⟨√(2 * (β * ((2 * β) ^ 2 / (16 * π ^ 2)))) / π * (8 * √β), fun l a ↦ ?_⟩
  -- the rows of the sine kernel on the left and on the right neighbouring interval
  have hX₁ : ∀ z ∈ Ioo (a - β) a, ∫⁻ x in Icc a (a + β),
      ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 / (π ^ 2 * (a - z))) :=
    fun z hz ↦ setLIntegral_eNorm_sineKernel_sq_le l (sub_pos.2 hz.2) fun x hx ↦
      le_trans (by linarith [hx.1]) (le_abs_self _)
  have hX₂ : ∀ z ∈ Ioo (a + β) (a + 2 * β), ∫⁻ x in Icc a (a + β),
      ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 / (π ^ 2 * (z - (a + β)))) :=
    fun z hz ↦ setLIntegral_eNorm_sineKernel_sq_le l (sub_pos.2 hz.1) fun x hx ↦ by
      rw [abs_sub_comm]
      exact le_trans (by linarith [hx.2]) (le_abs_self _)
  -- the rows of `s_l` are bounded by the rows of the sine kernel
  have hX : ∀ z : ℝ, ∫⁻ x in Icc a (a + β), ‖((gaussSineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2 ≤
      ∫⁻ x in Icc a (a + β), ‖((sineKernel l (z - x) : ℝ) : ℂ)‖ₑ ^ 2 :=
    fun z ↦ lintegral_mono fun x ↦ eNorm_gaussSineKernel_sq_le l (z - x)
  have hY₁ : ∀ z ∈ Ioo (a - β) a, ∫⁻ y in Icc a (a + β),
      ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) - ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (β * ((2 * β) ^ 2 / (16 * π ^ 2))) :=
    fun z hz ↦ setLIntegral_eNorm_gaussSineKernel_sub_sineKernel_sq_le hβ l
      ⟨hz.1, by linarith [hz.2]⟩
  have hY₂ : ∀ z ∈ Ioo (a + β) (a + 2 * β), ∫⁻ y in Icc a (a + β),
      ‖((gaussSineKernel l (z - y) : ℝ) : ℂ) - ((sineKernel l (z - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (β * ((2 * β) ^ 2 / (16 * π ^ 2))) :=
    fun z hz ↦ setLIntegral_eNorm_gaussSineKernel_sub_sineKernel_sq_le hβ l
      ⟨by linarith [hz.1], hz.2⟩
  constructor
  · exact lintegral_neighbours_le_of_le_rpow hβ (by positivity)
      (fun z hz ↦ rpow_mul_rpow_le_ofReal_mul_rpow (sub_pos.2 hz.2) hc (hX₁ z hz) (hY₁ z hz))
      (fun z hz ↦ rpow_mul_rpow_le_ofReal_mul_rpow (sub_pos.2 hz.1) hc (hX₂ z hz) (hY₂ z hz))
  · exact lintegral_neighbours_le_of_le_rpow hβ (by positivity)
      (fun z hz ↦ (mul_comm _ _).trans_le (rpow_mul_rpow_le_ofReal_mul_rpow (sub_pos.2 hz.2) hc
        ((hX z).trans (hX₁ z hz)) (hY₁ z hz)))
      (fun z hz ↦ (mul_comm _ _).trans_le (rpow_mul_rpow_le_ofReal_mul_rpow (sub_pos.2 hz.1) hc
        ((hX z).trans (hX₂ z hz)) (hY₂ z hz)))

/-! ### The diagonal block: estimate (4.91) -/

/-- **Estimate (4.91)**: the integral of `(s_l (x - y) - k_l (x - y)) ^ 2` over the square
`[a, a + β] ×ˢ [a, a + β]` is bounded uniformly in `l` and `a`. -/
theorem exists_forall_lintegral_Icc_sub_sq_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l a : ℝ,
      ∫⁻ x in Icc a (a + β), ∫⁻ y in Icc a (a + β),
        ‖((gaussSineKernel l (x - y) : ℝ) : ℂ) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤
          ENNReal.ofReal C := by
  refine ⟨β * (β * (β ^ 2 / (16 * π ^ 2))), fun l a ↦ ?_⟩
  calc ∫⁻ x in Icc a (a + β), ∫⁻ y in Icc a (a + β),
        ‖((gaussSineKernel l (x - y) : ℝ) : ℂ) - ((sineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2
    _ ≤ ∫⁻ _ in Icc a (a + β), ∫⁻ _ in Icc a (a + β),
          ENNReal.ofReal (β ^ 2 / (16 * π ^ 2)) := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦
        setLIntegral_mono' measurableSet_Icc fun y hy ↦
          eNorm_gaussSineKernel_sub_sineKernel_sq_le l ?_
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    _ = ENNReal.ofReal (β * (β * (β ^ 2 / (16 * π ^ 2)))) := by
      rw [setLIntegral_const, setLIntegral_const, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_mul hβ.le]
      ring

/-! ### The logarithmic bound for `s_l` -/

/-- The integral of `s_l (x - y) ^ 2` over `x` in the complement of an interval of length `β`
and `y` in this interval is bounded by a constant multiple of `log l`, uniformly in the position
of the interval. -/
theorem exists_forall_lintegral_compl_Icc_gaussSineKernel_sq_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l → ∀ a : ℝ,
      ∫⁻ x in (Icc a (a + β))ᶜ, ∫⁻ y in Icc a (a + β),
        ‖((gaussSineKernel l (x - y) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (C * Real.log l) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_compl_Icc_sineKernel_sq_le hβ
  exact ⟨C, fun l hl a ↦ le_trans (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    eNorm_gaussSineKernel_sq_le l (x - y)) (hC l hl a)⟩

end EnhancedAreaLaws
