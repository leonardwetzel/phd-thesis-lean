/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SineKernelIntegral
public import EnhancedAreaLaws.SecondMainResult.BandGapIntegral

/-!
# The lower bound of the second main result (thesis, Lemma 5.1.1)

By equation (5.4) of the thesis, the squared Hilbert-Schmidt norm of `1_{Γ_α} T_l 1_{Γ_αᶜ}` is the
sum over `(n, m) ∈ ℤ × ℤ` of the integrals `𝒳_{n,m}(l) = bandGapIntegral α l n m` of the squared
modulus of the kernel of `T_l` over the product of the band `I_n` and the gap `J_m`. This file
proves Lemma 5.1.1 of the thesis, the lower bound for this sum: for all sufficiently large `l` it
is at least `C * l ^ (1 / (1 - α)) * log l` if `0 ≤ α < 1 / 2`, and at least `C * l ^ 2` if
`1 / 2 ≤ α ≤ 1`.

All terms are nonnegative, so that it suffices to bound the sum over a subfamily of pairs of
natural numbers from below. We write `a_n = bandSum α n` and `ξ_n = n ^ (-α)`, so that
`I_n = [2 a_n, 2 a_n + ξ_{n+1}]` and `J_n = [2 a_n + ξ_{n+1}, 2 a_{n+1}]` for natural numbers `n`.

* For `α ≤ 1 / 2` we keep the diagonal terms `𝒳_{n,n}(l)` with `n + 1 ≤ l ^ (1 / (1 - α)) / 64`.
  For these `n` the intervals `I_n` and `J_n` lie in `[0, l]`, where `f_l ≥ 1 / 4`, and the
  Gaussian is at least `exp (-2)` on `I_n × J_n`. The remaining integral of the squared sine
  kernel over the two adjacent intervals of length `ξ_{n+1}` is `g (l * ξ_{n+1})`, where
  `g = sineKernelIntegral` is the function of equation (5.10), which grows logarithmically.
* For `1 / 2 < α ≤ 1` we keep the terms `𝒳_{n,n+ν}(l)` with `8 * l ≤ n ^ α`,
  `1 ≤ ν ≤ n ^ α / (4 * l)` and `2 * a_{n+1} + 1 ≤ l`. For these terms `0 ≤ l * (y - x) ≤ 1` for
  all `x ∈ I_n` and `y ∈ J_{n+ν}`, so that the squared sine kernel is at least
  `4 * l ^ 2 / π ^ 4` by Jordan's inequality. Each of these `n` contributes at least a constant
  times `l * ξ_{n+1}`, and the sum of the lengths `ξ_{n+1}` of these bands is of order `l`.

## Main statements

* `EnhancedAreaLaws.exists_forall_le_tsum_bandGapIntegral`: Lemma 5.1.1.
* `EnhancedAreaLaws.le_tsum_bandGapIntegral_of_le_half`: the case `α ≤ 1 / 2`, with explicit
  constants and for all `l ≥ 128`.
* `EnhancedAreaLaws.exists_forall_le_tsum_bandGapIntegral_of_half_lt`: the case `1 / 2 < α ≤ 1`,
  with an explicit constant.
* `EnhancedAreaLaws.bandGapSineIntegral_natCast_self`: the integral of the squared sine kernel
  over `I_n × J_n` is `g (l * ξ_{n+1})`, see (5.9) and (5.10).
* `EnhancedAreaLaws.ofReal_log_le_bandGapIntegral_self`: the logarithmic lower bound for the
  diagonal terms `𝒳_{n,n}(l)`.
* `EnhancedAreaLaws.ofReal_le_bandGapIntegral_of_lt`: the lower bound (5.21) for `𝒳_{n,m}(l)`,
  `n < m`, if `l * (y - x) ≤ 1` on `I_n × J_m`.
* `EnhancedAreaLaws.ofReal_le_sum_bandGapIntegral`: the lower bound (5.22) for the sum of
  `𝒳_{n,n+ν}(l)` over `ν`.

## Implementation notes

* The thesis states Lemma 5.1.1 for `0 < α ≤ 1`. The proof for `α ≤ 1 / 2` also covers the
  decay exponent `α = 0`.
* The numerical constants differ from those of the thesis. In particular, Lemma A.3.2 is used
  with the corrected constant `1 / (4 * π ^ 2)`, see `log_div_le_sineKernelIntegral`.
* In (5.17) of the thesis a factor `2` is missing: for `x ∈ I_n` and `y ∈ J_{n+ν}` we have
  `y - x ≤ 2 * a_{n+ν+1} - 2 * a_n`, which is twice the sum of `k ^ (-α)` over
  `n + 1 ≤ k ≤ n + ν + 1`. This only changes the bound `l * (y - x) ≤ 1 / 2` to
  `l * (y - x) ≤ 1`, which is still below `π / 2`.
* The substitution (5.6) maps `I_n` to `[-ξ_{n+1}, 0]` and `J_n` to `[0, ξ_{n+1}]`, whereas in
  (5.7) the variable `x` ranges over `[0, ξ_{n+1}]` and `y` over `[-ξ_{n+1}, 0]`. Both integrals
  agree, since the integrand is symmetric in `x` and `y`. We arrive at the domain of integration
  of (5.10) by a reflection, see `bandGapSineIntegral_natCast_self`.
* The thesis sums over `(4 * l) ^ (1 / α) ≤ n` and `ν < n ^ α / (4 * l)`. For `n ^ α = 4 * l`
  there is no such natural number `ν ≥ 1`, so that the term-by-term estimate behind (5.22) fails
  for this `n`. We therefore restrict the sum to `8 * l ≤ n ^ α`, for which the number of
  admissible `ν` is at least `n ^ α / (8 * l)`.
* The thesis requires `2 * a_{2n+1} ≤ l` in the case `1 / 2 < α ≤ 1` and distinguishes the cases
  `α < 1` and `α = 1` at the end of the proof, using upper bounds for `a_{2n+1}` of the form
  `r * n ^ (1 - α)` and `C * log n`, respectively. We only require `2 * a_{n+1} + 1 ≤ l` and
  treat both cases at once: there is a natural number `M` with
  `(l - 3) / 2 < a_M ≤ (l - 1) / 2`, since the partial sums `a_n` are unbounded and increase in
  steps of size at most `1`. The lengths `ξ_{n+1}` of the bands `I_n` with
  `(8 * l) ^ (1 / α) ≤ n < M` add up to `a_M - a_A`, where `A` is the smallest natural number
  with `(8 * l) ^ (1 / α) ≤ A`, and `a_A ≤ 2 * √A ≤ l / 8` for large `l`, because `1 / α < 2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace EnhancedAreaLaws

/-! ### Pointwise lower bounds -/

/-- For `1 ≤ l` the function `f_l` is at least `1 / 4` on the interval `[-l, l]`. -/
private theorem one_div_four_le_smoothedIndicator {l z : ℝ} (hl : 1 ≤ l) (hz : |z| ≤ l) :
    1 / 4 ≤ smoothedIndicator l z := by
  have hl0 : 0 ≤ l := by linarith
  have h₁ : smoothedIndicator l l ≤ smoothedIndicator l z := by
    rw [← smoothedIndicator_abs_right l z]
    exact antitoneOn_smoothedIndicator hl0 (mem_Ici.2 (abs_nonneg z)) (mem_Ici.2 hl0) hz
  have h₂ := one_sub_smoothedIndicator_le_of_abs_le (l := l) (x := l) (abs_of_nonneg hl0).le
  have h₃ : Real.exp (-(l + l) ^ 2) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by nlinarith [Real.add_one_le_exp ((l + l) ^ 2)])
  rw [sub_self, zero_pow two_ne_zero, neg_zero, Real.exp_zero] at h₂
  linarith

/-- Jordan's inequality `2 / π * t ≤ sin t` for `0 ≤ t ≤ π / 2`, in terms of `Real.sinc`. -/
private theorem two_div_pi_le_sinc {t : ℝ} (ht : |t| ≤ π / 2) : 2 / π ≤ Real.sinc t := by
  wlog h : 0 ≤ t generalizing t
  · simpa [Real.sinc_neg] using this (t := -t) (by rwa [abs_neg]) (by linarith)
  rcases h.eq_or_lt with rfl | h
  · rw [Real.sinc_zero, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  · rw [Real.sinc_of_ne_zero h.ne', le_div_iff₀ h]
    exact Real.mul_le_sin h.le (by rwa [abs_of_pos h] at ht)

/-- A lower bound for the squared modulus of the kernel `t_l` of `T_l` by the squared sine
kernel: the Gaussian `exp (-(x - y) ^ 2 / 2)` is at least `exp (-r ^ 2 / 2)` if `|x - y| ≤ r`,
and `f_l ((x + y) / 2) ^ 2` is at least `1 / 16` if `|(x + y) / 2| ≤ l` and `1 ≤ l`. -/
private theorem ofReal_sineKernel_sq_mul_le_eNorm_momentumKernel_one_sq {l r x y : ℝ}
    (hl : 1 ≤ l) (hxy : |x - y| ≤ r) (h : |(x + y) / 2| ≤ l) :
    ENNReal.ofReal (sineKernel l (x - y) ^ 2 * (Real.exp (-r ^ 2 / 2) / 16)) ≤
      ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 := by
  rw [eNorm_momentumKernel_one_sq]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := one_div_four_le_smoothedIndicator hl h
  have h₂ : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-(x - y) ^ 2 / 2) := by
    have : (x - y) ^ 2 ≤ r ^ 2 := sq_le_sq' (neg_le_of_abs_le hxy) (le_of_abs_le hxy)
    gcongr
  have h₃ : 1 / 16 ≤ smoothedIndicator l ((x + y) / 2) ^ 2 := by nlinarith
  calc sineKernel l (x - y) ^ 2 * (Real.exp (-r ^ 2 / 2) / 16)
    _ = sineKernel l (x - y) ^ 2 * Real.exp (-r ^ 2 / 2) * (1 / 16) := by ring
    _ ≤ sineKernel l (x - y) ^ 2 * Real.exp (-(x - y) ^ 2 / 2) *
        smoothedIndicator l ((x + y) / 2) ^ 2 := by gcongr

/-! ### Bands and gaps with natural numbers as indices -/

/-- The partial sums `a_n(α)` are monotone in `n`. -/
private theorem monotone_bandSum (α : ℝ) : Monotone (bandSum α) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [bandSum_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- The band `I_n` has length `ξ_{n+1}`. -/
private theorem volume_decayingBand_natCast (α : ℝ) (n : ℕ) :
    volume (decayingBand α n) = ENNReal.ofReal (((n : ℝ) + 1) ^ (-α)) := by
  rw [decayingBand_natCast, Real.volume_Icc, add_sub_cancel_left]

/-- The gap `J_n` has length `ξ_{n+1}`. -/
private theorem volume_decayingGap_natCast (α : ℝ) (n : ℕ) :
    volume (decayingGap α n) = ENNReal.ofReal (((n : ℝ) + 1) ^ (-α)) := by
  rw [decayingGap_natCast, Real.volume_Icc, bandSum_succ]
  congr 1
  push_cast
  ring

/-! ### Sums over subfamilies -/

/-- The sum over `ℤ × ℤ` is at least the sum over finitely many diagonal terms `(n, n)` with
`n : ℕ`. -/
private theorem sum_diag_le_tsum (f : ℤ → ℤ → ℝ≥0∞) (s : Finset ℕ) :
    ∑ n ∈ s, f n n ≤ ∑' p : ℤ × ℤ, f p.1 p.2 :=
  calc ∑ n ∈ s, f n n
    _ ≤ ∑' n : ℕ, f n n := sum_le_tsum s
    _ ≤ ∑' p : ℤ × ℤ, f p.1 p.2 :=
      tsum_comp_le_tsum_of_injective (f := fun n : ℕ ↦ ((n : ℤ), (n : ℤ)))
        (fun a b h ↦ by simpa using congrArg Prod.fst h) fun p ↦ f p.1 p.2

/-- The sum over `ℤ × ℤ` is at least the sum over finitely many terms `(n, n + ν)` with
`n ν : ℕ`. -/
private theorem sum_sum_le_tsum (f : ℤ → ℤ → ℝ≥0∞) (s : Finset ℕ) (t : ℕ → Finset ℕ) :
    ∑ n ∈ s, ∑ ν ∈ t n, f n (n + ν : ℕ) ≤ ∑' p : ℤ × ℤ, f p.1 p.2 := by
  rw [tsum_prod]
  calc ∑ n ∈ s, ∑ ν ∈ t n, f n (n + ν : ℕ)
    _ ≤ ∑ n ∈ s, ∑' m : ℤ, f n m :=
      Finset.sum_le_sum fun n _ ↦ (sum_le_tsum (t n)).trans
        (tsum_comp_le_tsum_of_injective (f := fun ν : ℕ ↦ ((n + ν : ℕ) : ℤ))
          (fun a b h ↦ by simpa using h) fun m ↦ f n m)
    _ ≤ ∑' n : ℕ, ∑' m : ℤ, f n m := sum_le_tsum s
    _ ≤ ∑' n : ℤ, ∑' m : ℤ, f n m :=
      tsum_comp_le_tsum_of_injective Nat.cast_injective fun n : ℤ ↦ ∑' m : ℤ, f n m

/-! ### The squared sine kernel on two adjacent intervals -/

/-- The lower Lebesgue integral of a nonnegative continuous function over a compact interval in
terms of the interval integral. -/
private theorem setLIntegral_Icc_ofReal {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc (ae_of_all _ h0)]

/-- The integral of the squared sine kernel over the product of two adjacent intervals of length
`ξ` is `g (l * ξ)`: we substitute `x = a + ξ - ξ * u` and `y = a + ξ - ξ * v` with `u ∈ [0, 1]`
and `v ∈ [-1, 0]` and use that the sine kernel is even. -/
private theorem integral_integral_sineKernel_sq (l a : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in a..(a + ξ), ∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (x - y) ^ 2 =
      sineKernelIntegral (l * ξ) := by
  have h₁ (x : ℝ) : ξ * ∫ v in (-1 : ℝ)..0, sineKernel l (x - (a + ξ - ξ * v)) ^ 2 =
      ∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (x - y) ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_mul (fun y ↦ sineKernel l (x - y) ^ 2) hξ (a + ξ),
      smul_eq_mul, mul_inv_cancel_left₀ hξ]
    congr 1 <;> ring
  have h₂ : ξ * ∫ u in (0 : ℝ)..1,
      ∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (a + ξ - ξ * u - y) ^ 2 =
      ∫ x in a..(a + ξ), ∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (x - y) ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_mul
      (fun x ↦ ∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (x - y) ^ 2) hξ (a + ξ),
      smul_eq_mul, mul_inv_cancel_left₀ hξ]
    congr 1 <;> ring
  rw [← h₂, sineKernelIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← h₁, integral_sin_sq_div_sq_eq_integral_sinc_sq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [show a + ξ - ξ * u - (a + ξ - ξ * v) = -(ξ * (u - v)) by ring, sineKernel_neg, sineKernel,
    ← mul_assoc]
  field_simp

/-- The integral of the squared sine kernel `k_l (x - y) ^ 2` over the product of two adjacent
intervals of length `ξ` is `g (l * ξ)`, where `g = sineKernelIntegral` is the function of
equation (5.10), see (5.9). -/
private theorem setLIntegral_setLIntegral_sineKernel_sq (l a : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∫⁻ x in Icc a (a + ξ), ∫⁻ y in Icc (a + ξ) (a + 2 * ξ),
        ENNReal.ofReal (sineKernel l (x - y) ^ 2) =
      ENNReal.ofReal (sineKernelIntegral (l * ξ)) := by
  have hc : Continuous fun x ↦ ∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (x - y) ^ 2 := by
    fun_prop
  have h₁ (x : ℝ) : ∫⁻ y in Icc (a + ξ) (a + 2 * ξ), ENNReal.ofReal (sineKernel l (x - y) ^ 2) =
      ENNReal.ofReal (∫ y in (a + ξ)..(a + 2 * ξ), sineKernel l (x - y) ^ 2) :=
    setLIntegral_Icc_ofReal (by fun_prop) (fun y ↦ sq_nonneg _) (by linarith)
  simp_rw [h₁]
  rw [setLIntegral_Icc_ofReal hc (fun x ↦ intervalIntegral.integral_nonneg (by linarith)
    fun y _ ↦ sq_nonneg _) (by linarith), integral_integral_sineKernel_sq l a hξ.ne']

/-- **Equations (5.9) and (5.10)**: for a natural number `n`, the integral `g_{l,n,n}` of the
squared sine kernel over `I_n × J_n` is `g (l * ξ_{n+1})`, where `g = sineKernelIntegral`. -/
theorem bandGapSineIntegral_natCast_self (α l : ℝ) (n : ℕ) :
    bandGapSineIntegral α l n n =
      ENNReal.ofReal (sineKernelIntegral (l * ((n : ℝ) + 1) ^ (-α))) := by
  have h : 2 * bandSum α (n + 1) = 2 * bandSum α n + 2 * ((n : ℝ) + 1) ^ (-α) := by
    rw [bandSum_succ]
    push_cast
    ring
  rw [bandGapSineIntegral, decayingBand_natCast, decayingGap_natCast, h]
  exact setLIntegral_setLIntegral_sineKernel_sq l (2 * bandSum α n) (by positivity)

/-! ### The case `α ≤ 1 / 2`: the diagonal terms -/

/-- **Estimates (5.7)-(5.9)** together with Lemma A.3.2: if `2 * a_{n+1} ≤ l`, that is, if the
band `I_n` and the gap `J_n` lie in `[0, l]`, and if `8 ≤ l * ξ_{n+1}`, then `𝒳_{n,n}(l)` is at
least `exp (-2) / (64 * π ^ 2) * log (l * ξ_{n+1})`. -/
theorem ofReal_log_le_bandGapIntegral_self {α l : ℝ} {n : ℕ} (hα : 0 ≤ α) (hl : 1 ≤ l)
    (h₁ : 2 * bandSum α (n + 1) ≤ l) (h₂ : 8 ≤ l * ((n : ℝ) + 1) ^ (-α)) :
    ENNReal.ofReal (Real.exp (-2) / (64 * π ^ 2) * Real.log (l * ((n : ℝ) + 1) ^ (-α))) ≤
      bandGapIntegral α l n n := by
  have hξ₀ : 0 ≤ ((n : ℝ) + 1) ^ (-α) := by positivity
  have hξ₁ : ((n : ℝ) + 1) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 hα)
  have hn := bandSum_succ α n
  push_cast at hn
  -- the pointwise bound for the kernel on `I_n × J_n`
  have key : ∀ x ∈ decayingBand α n, ∀ y ∈ decayingGap α n,
      ENNReal.ofReal (Real.exp (-2) / 16) * ENNReal.ofReal (sineKernel l (x - y) ^ 2) ≤
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 := by
    intro x hx y hy
    rw [decayingBand_natCast] at hx
    rw [decayingGap_natCast] at hy
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨hy₁, hy₂⟩ := hy
    have hx0 : 0 ≤ x := by linarith [bandSum_nonneg α n]
    have habs : |x - y| ≤ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hz : |(x + y) / 2| ≤ l := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      (ofReal_sineKernel_sq_mul_le_eNorm_momentumKernel_one_sq hl habs hz)
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num]
    ring
  calc ENNReal.ofReal (Real.exp (-2) / (64 * π ^ 2) * Real.log (l * ((n : ℝ) + 1) ^ (-α)))
    _ ≤ ENNReal.ofReal (Real.exp (-2) / 16) *
          ENNReal.ofReal (sineKernelIntegral (l * ((n : ℝ) + 1) ^ (-α))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc Real.exp (-2) / (64 * π ^ 2) * Real.log (l * ((n : ℝ) + 1) ^ (-α))
        _ = Real.exp (-2) / 16 * (Real.log (l * ((n : ℝ) + 1) ^ (-α)) / (4 * π ^ 2)) := by ring
        _ ≤ Real.exp (-2) / 16 * sineKernelIntegral (l * ((n : ℝ) + 1) ^ (-α)) := by
          gcongr
          exact log_div_le_sineKernelIntegral h₂
    _ = ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α n,
          ENNReal.ofReal (Real.exp (-2) / 16) * ENNReal.ofReal (sineKernel l (x - y) ^ 2) := by
      rw [← bandGapSineIntegral_natCast_self, bandGapSineIntegral,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ bandGapIntegral α l n n :=
      setLIntegral_mono' (measurableSet_decayingBand α n) fun x hx ↦
        setLIntegral_mono' (measurableSet_decayingGap α n) fun y hy ↦ key x hx y hy

/-- The natural numbers `n` with `n + 1 ≤ l ^ (1 / (1 - α)) / 64` satisfy the assumptions of
`ofReal_log_le_bandGapIntegral_self`, see (5.12)-(5.14), and for these `n` the logarithm
`log (l * ξ_{n+1})` is bounded from below as in (5.15). Note that
`2 - 1 / (1 - α) = (1 - 2 * α) / (1 - α)`. -/
private theorem diagonal_aux {α l : ℝ} {n : ℕ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2) (hl : 8 ≤ l)
    (hn : (n : ℝ) + 1 ≤ l ^ (1 / (1 - α)) / 64) :
    2 * bandSum α (n + 1) ≤ l ∧ 8 ≤ l * ((n : ℝ) + 1) ^ (-α) ∧
      (2 - 1 / (1 - α)) * Real.log l + α * Real.log 64 ≤
        Real.log (l * ((n : ℝ) + 1) ^ (-α)) := by
  have hl0 : 0 < l := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (1 - α) := ⟨_, rfl⟩
  rw [← hβ] at hn ⊢
  have hβ1 : β * (1 - α) = 1 := by
    rw [hβ]
    field_simp
  have hβ₂ : β ≤ 2 := by nlinarith
  -- we take logarithms: `log (n + 1) ≤ β * log l - log 64`
  have hlog : Real.log ((n : ℝ) + 1) ≤ β * Real.log l - Real.log 64 := by
    have h := Real.log_le_log hn0 hn
    rwa [Real.log_div (by positivity) (by norm_num), Real.log_rpow hl0] at h
  have hlog64 : Real.log 64 = 2 * Real.log 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hL : Real.log 8 ≤ Real.log l := Real.log_le_log (by norm_num) hl
  have hL8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h₃ : (2 - β) * Real.log l + α * Real.log 64 ≤ Real.log (l * ((n : ℝ) + 1) ^ (-α)) := by
    rw [Real.log_mul hl0.ne' (by positivity), Real.log_rpow hn0]
    nlinarith [mul_le_mul_of_nonneg_left hlog hα₀]
  refine ⟨?_, ?_, h₃⟩
  · -- `a_{n+1} ≤ (n + 1) ^ (1 - α) / (1 - α) ≤ 2 * (l / 8)`
    have h := (rpow_div_sub_bandSum_mem_Icc hα₀ (by linarith) (n + 1)).1
    have hpow : ((n : ℝ) + 1) ^ (1 - α) ≤ l / 8 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hn0,
        Real.log_div hl0.ne' (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hlog h1α.le]
    push_cast at h
    rw [div_eq_mul_one_div, ← hβ] at h
    nlinarith
  · -- `log 8 ≤ (2 - β) * log l + α * log 64`, since `1 ≤ 2 - β + 2 * α`
    rw [← Real.log_le_log_iff (by norm_num) (by positivity)]
    refine le_trans ?_ h₃
    have h₅ : 0 ≤ 1 - β + 2 * α := by nlinarith [mul_nonneg hα₀ (sub_nonneg.2 hβ₂)]
    nlinarith [mul_le_mul_of_nonneg_left hL (sub_nonneg.2 hβ₂), mul_nonneg h₅ hL8.le]

/-- **Lemma 5.1.1** for `α ≤ 1 / 2`, see (5.13) and (5.15): for `128 ≤ l` the sum of the diagonal
terms `𝒳_{n,n}(l)` over the natural numbers `n` with `n + 1 ≤ l ^ (1 / (1 - α)) / 64` is at least
`exp (-2) / (2 ^ 13 * π ^ 2) * l ^ (1 / (1 - α)) * ((1 - 2 * α) / (1 - α) * log l + α * log 64)`.
Here `(1 - 2 * α) / (1 - α)` is written as `2 - 1 / (1 - α)`. -/
theorem le_tsum_bandGapIntegral_of_le_half {α l : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hl : 128 ≤ l) :
    ENNReal.ofReal (Real.exp (-2) / (2 ^ 13 * π ^ 2) * l ^ (1 / (1 - α)) *
        ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64)) ≤
      ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := by
  have hl0 : 0 < l := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hβ₁ : 1 ≤ 1 / (1 - α) := by
    rw [le_div_iff₀ h1α]
    linarith
  have hβ₂ : 1 / (1 - α) ≤ 2 := by
    rw [div_le_iff₀ h1α]
    linarith
  have hlβ : l ≤ l ^ (1 / (1 - α)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ l) hβ₁
  have hΛ : 0 ≤ (2 - 1 / (1 - α)) * Real.log l + α * Real.log 64 :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hβ₂) (Real.log_nonneg (by linarith)))
      (mul_nonneg hα₀ (Real.log_nonneg (by norm_num)))
  -- the number of terms is at least `l ^ (1 / (1 - α)) / 128`
  have hK₁ : (⌊l ^ (1 / (1 - α)) / 64⌋₊ : ℝ) ≤ l ^ (1 / (1 - α)) / 64 :=
    Nat.floor_le (by positivity)
  have hK₂ : l ^ (1 / (1 - α)) / 128 ≤ ⌊l ^ (1 / (1 - α)) / 64⌋₊ := by
    linarith [Nat.lt_floor_add_one (l ^ (1 / (1 - α)) / 64)]
  calc ENNReal.ofReal (Real.exp (-2) / (2 ^ 13 * π ^ 2) * l ^ (1 / (1 - α)) *
        ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64))
    _ ≤ ENNReal.ofReal (∑ _n ∈ Finset.range ⌊l ^ (1 / (1 - α)) / 64⌋₊,
          Real.exp (-2) / (64 * π ^ 2) *
            ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc Real.exp (-2) / (2 ^ 13 * π ^ 2) * l ^ (1 / (1 - α)) *
            ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64)
        _ = l ^ (1 / (1 - α)) / 128 * (Real.exp (-2) / (64 * π ^ 2) *
              ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64)) := by ring
        _ ≤ (⌊l ^ (1 / (1 - α)) / 64⌋₊ : ℝ) * (Real.exp (-2) / (64 * π ^ 2) *
              ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64)) := by gcongr
    _ = ∑ _n ∈ Finset.range ⌊l ^ (1 / (1 - α)) / 64⌋₊, ENNReal.ofReal
          (Real.exp (-2) / (64 * π ^ 2) *
            ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64)) :=
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.range ⌊l ^ (1 / (1 - α)) / 64⌋₊, bandGapIntegral α l n n := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn' : (n : ℝ) + 1 ≤ l ^ (1 / (1 - α)) / 64 := by
        refine le_trans ?_ hK₁
        exact_mod_cast Finset.mem_range.1 hn
      obtain ⟨h₁, h₂, h₃⟩ := diagonal_aux hα₀ hα (by linarith) hn'
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (ofReal_log_le_bandGapIntegral_self hα₀ (by linarith) h₁ h₂)
      gcongr
    _ ≤ ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := sum_diag_le_tsum _ _

/-! ### The case `1 / 2 < α ≤ 1`: the terms close to the diagonal -/

/-- **Estimate (5.21)** together with the lower bounds for the Gaussian and for `f_l`: let
`n < m` be natural numbers with `l * (2 * a_{m+1} - 2 * a_n) ≤ 1`, that is, `l * (y - x) ≤ 1` for
all `x` in the band `I_n` and all `y` in the gap `J_m`, and with `2 * a_{n+1} + 1 ≤ l`. Then
`𝒳_{n,m}(l)` is at least `exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 * ξ_{n+1} * ξ_{m+1}`, where
`ξ_{n+1}` and `ξ_{m+1}` are the lengths of `I_n` and `J_m`. -/
theorem ofReal_le_bandGapIntegral_of_lt {α l : ℝ} {n m : ℕ} (hl : 1 ≤ l) (hnm : n < m)
    (h₁ : l * (2 * bandSum α (m + 1) - 2 * bandSum α n) ≤ 1)
    (h₂ : 2 * bandSum α (n + 1) + 1 ≤ l) :
    ENNReal.ofReal (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 *
      (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α))) ≤ bandGapIntegral α l n m := by
  have hl0 : 0 < l := by linarith
  have hmono : bandSum α (n + 1) ≤ bandSum α m := monotone_bandSum α hnm
  have hn := bandSum_succ α n
  have hm := bandSum_succ α m
  push_cast at hn hm
  have hξn : 0 ≤ ((n : ℝ) + 1) ^ (-α) := by positivity
  have hξm : 0 ≤ ((m : ℝ) + 1) ^ (-α) := by positivity
  -- the pointwise bound for the kernel on `I_n × J_m`
  have key : ∀ x ∈ decayingBand α n, ∀ y ∈ decayingGap α m,
      ENNReal.ofReal (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2) ≤
        ‖momentumKernel 1 l (x, y)‖ₑ ^ 2 := by
    intro x hx y hy
    rw [decayingBand_natCast] at hx
    rw [decayingGap_natCast] at hy
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨hy₁, hy₂⟩ := hy
    have hxy₀ : x ≤ y := by linarith
    have hxy₁ : l * (y - x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) hl0.le).trans h₁
    have hxy₂ : y - x ≤ 1 := by nlinarith
    have hx0 : 0 ≤ x := by linarith [bandSum_nonneg α n]
    have habs : |x - y| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hxy₂
    have hz : |(x + y) / 2| ≤ l := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hsinc : 2 / π ≤ Real.sinc (l * (x - y)) := by
      apply two_div_pi_le_sinc
      rw [abs_mul, abs_of_pos hl0, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [Real.pi_gt_three]
    have hk : 2 * l / π ^ 2 ≤ sineKernel l (x - y) := by
      rw [sineKernel]
      calc 2 * l / π ^ 2
        _ = l / π * (2 / π) := by field_simp
        _ ≤ l / π * Real.sinc (l * (x - y)) := by gcongr
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_sineKernel_sq_mul_le_eNorm_momentumKernel_one_sq hl habs hz)
    calc Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2
      _ = (2 * l / π ^ 2) ^ 2 * (Real.exp (-1 ^ 2 / 2) / 16) := by
        rw [one_pow]
        field_simp
        ring
      _ ≤ sineKernel l (x - y) ^ 2 * (Real.exp (-1 ^ 2 / 2) / 16) := by gcongr
  calc ENNReal.ofReal (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 *
        (((n : ℝ) + 1) ^ (-α) * ((m : ℝ) + 1) ^ (-α)))
    _ = ∫⁻ _ in decayingBand α n, ∫⁻ _ in decayingGap α m,
          ENNReal.ofReal (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2) := by
      rw [setLIntegral_const, setLIntegral_const, volume_decayingBand_natCast,
        volume_decayingGap_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ bandGapIntegral α l n m :=
      setLIntegral_mono' (measurableSet_decayingBand α n) fun x hx ↦
        setLIntegral_mono' (measurableSet_decayingGap α m) fun y hy ↦ key x hx y hy

/-- The partial sums `a_n(α)` increase by at most `j * ξ_{n+1}` in `j` steps. -/
private theorem bandSum_add_le {α : ℝ} (hα : 0 ≤ α) (n j : ℕ) :
    bandSum α (n + j) ≤ bandSum α n + j * ((n : ℝ) + 1) ^ (-α) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ((n : ℝ) + j + 1) ^ (-α) ≤ ((n : ℝ) + 1) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [j.cast_nonneg (α := ℝ)])
        (neg_nonpos.2 hα)
    rw [← add_assoc, bandSum_succ]
    push_cast
    linarith

/-- **Estimate (5.22)**: if `8 * l ≤ n ^ α` and `2 * a_{n+1} + 1 ≤ l`, then the sum of the terms
`𝒳_{n,n+ν}(l)` over the natural numbers `1 ≤ ν ≤ n ^ α / (4 * l)` is at least
`exp (-1 / 2) / (64 * π ^ 4) * l * ξ_{n+1}`. -/
theorem ofReal_le_sum_bandGapIntegral {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hl : 1 ≤ l) (hn : 8 * l ≤ (n : ℝ) ^ α) (h₂ : 2 * bandSum α (n + 1) + 1 ≤ l) :
    ENNReal.ofReal (Real.exp (-1 / 2) / (64 * π ^ 4) * l * ((n : ℝ) + 1) ^ (-α)) ≤
      ∑ ν ∈ Finset.Icc 1 ⌊(n : ℝ) ^ α / (4 * l)⌋₊, bandGapIntegral α l n (n + ν : ℕ) := by
  have hl0 : 0 < l := by linarith
  have hn1 : 1 ≤ n := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    rw [Nat.cast_zero, Real.zero_rpow hα₀.ne'] at hn
    linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnα₀ : 0 < (n : ℝ) ^ α := by positivity
  have hnα : (n : ℝ) ^ α ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1' hα₁
  have hξ : ((n : ℝ) + 1) ^ (-α) ≤ ((n : ℝ) ^ α)⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  -- the number of admissible `ν` is at least `n ^ α / (8 * l)`
  have hV₁ : (⌊(n : ℝ) ^ α / (4 * l)⌋₊ : ℝ) ≤ (n : ℝ) ^ α / (4 * l) :=
    Nat.floor_le (by positivity)
  have hV₂ : (n : ℝ) ^ α / (8 * l) ≤ ⌊(n : ℝ) ^ α / (4 * l)⌋₊ := by
    have h1 : 1 ≤ (n : ℝ) ^ α / (8 * l) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (n : ℝ) ^ α / (4 * l) = 2 * ((n : ℝ) ^ α / (8 * l)) := by
      field_simp
      ring
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ α / (4 * l))]
  calc ENNReal.ofReal (Real.exp (-1 / 2) / (64 * π ^ 4) * l * ((n : ℝ) + 1) ^ (-α))
    _ ≤ ENNReal.ofReal (∑ _ν ∈ Finset.Icc 1 ⌊(n : ℝ) ^ α / (4 * l)⌋₊,
          Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 *
            (((n : ℝ) + 1) ^ (-α) * (((n : ℝ) ^ α)⁻¹ / 2))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      calc Real.exp (-1 / 2) / (64 * π ^ 4) * l * ((n : ℝ) + 1) ^ (-α)
        _ = (n : ℝ) ^ α / (8 * l) * (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 *
              (((n : ℝ) + 1) ^ (-α) * (((n : ℝ) ^ α)⁻¹ / 2))) := by
          field_simp
          ring
        _ ≤ (⌊(n : ℝ) ^ α / (4 * l)⌋₊ : ℝ) * (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 *
              (((n : ℝ) + 1) ^ (-α) * (((n : ℝ) ^ α)⁻¹ / 2))) := by gcongr
    _ = ∑ _ν ∈ Finset.Icc 1 ⌊(n : ℝ) ^ α / (4 * l)⌋₊, ENNReal.ofReal
          (Real.exp (-1 / 2) / (4 * π ^ 4) * l ^ 2 *
            (((n : ℝ) + 1) ^ (-α) * (((n : ℝ) ^ α)⁻¹ / 2))) :=
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
    _ ≤ ∑ ν ∈ Finset.Icc 1 ⌊(n : ℝ) ^ α / (4 * l)⌋₊, bandGapIntegral α l n (n + ν : ℕ) := by
      refine Finset.sum_le_sum fun ν hν ↦ ?_
      obtain ⟨hν₁, hν₂⟩ := Finset.mem_Icc.1 hν
      have hν₁' : (1 : ℝ) ≤ ν := by exact_mod_cast hν₁
      have hν₂' : (ν : ℝ) ≤ (n : ℝ) ^ α / (4 * l) := le_trans (by exact_mod_cast hν₂) hV₁
      rw [le_div_iff₀ (by positivity)] at hν₂'
      have hνn : (ν : ℝ) + 1 ≤ n := by nlinarith
      -- `l * (y - x) ≤ 1` for `x ∈ I_n` and `y ∈ J_{n+ν}`, see (5.17)
      have h₁ : l * (2 * bandSum α (n + ν + 1) - 2 * bandSum α n) ≤ 1 := by
        have hsum := bandSum_add_le hα₀.le n (ν + 1)
        rw [← add_assoc] at hsum
        have e₁ : ((ν + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-α) ≤ 2 * ν * ((n : ℝ) ^ α)⁻¹ := by
          push_cast
          gcongr
          linarith
        calc l * (2 * bandSum α (n + ν + 1) - 2 * bandSum α n)
          _ ≤ l * (4 * ν * ((n : ℝ) ^ α)⁻¹) := by
            gcongr
            linarith
          _ = ν * (4 * l) * ((n : ℝ) ^ α)⁻¹ := by ring
          _ ≤ (n : ℝ) ^ α * ((n : ℝ) ^ α)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ hnα₀.ne'
      -- the length of `J_{n+ν}` is at least `n ^ (-α) / 2`, since `n + ν + 1 ≤ 2 * n`
      have h₃ : ((n : ℝ) ^ α)⁻¹ / 2 ≤ (((n + ν : ℕ) : ℝ) + 1) ^ (-α) :=
        calc ((n : ℝ) ^ α)⁻¹ / 2
          _ = 2 ^ (-1 : ℝ) * (n : ℝ) ^ (-α) := by
            rw [Real.rpow_neg_one, Real.rpow_neg (by positivity)]
            ring
          _ ≤ 2 ^ (-α) * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
          _ = (2 * (n : ℝ)) ^ (-α) := by rw [Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ (((n + ν : ℕ) : ℝ) + 1) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith)
              (by linarith)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (ofReal_le_bandGapIntegral_of_lt (m := n + ν) hl (by omega) h₁ h₂)
      gcongr

/-- The partial sums `a_n(α)` are antitone in `α`. -/
private theorem bandSum_anti_left {α α' : ℝ} (h : α ≤ α') (n : ℕ) :
    bandSum α' n ≤ bandSum α n := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
  exact Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg h)

/-- For `0 ≤ α ≤ 1` the partial sums `a_n(α)` are unbounded and increase in steps of size at most
`1`. Hence every interval `(t - 1, t]` with `0 ≤ t` contains one of them. -/
private theorem exists_bandSum_mem_Ioc {α t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (ht : 0 ≤ t) :
    ∃ M : ℕ, t - 1 < bandSum α M ∧ bandSum α M ≤ t := by
  have hex : ∃ m : ℕ, t < bandSum α m := by
    have hpos : (0 : ℝ) < ⌈Real.exp t⌉₊ := (Real.exp_pos t).trans_le (Nat.le_ceil _)
    refine ⟨⌈Real.exp t⌉₊, ?_⟩
    calc t
      _ = Real.log (Real.exp t) := (Real.log_exp t).symm
      _ ≤ Real.log ⌈Real.exp t⌉₊ := Real.log_le_log (Real.exp_pos t) (Nat.le_ceil _)
      _ < Real.log (⌈Real.exp t⌉₊ + 1) := Real.log_lt_log hpos (by linarith)
      _ ≤ bandSum 1 ⌈Real.exp t⌉₊ := log_add_one_le_bandSum_one _
      _ ≤ bandSum α ⌈Real.exp t⌉₊ := bandSum_anti_left hα₁ _
  classical
  -- the smallest `m` with `t < a_m` is of the form `M + 1`
  have hM := Nat.find_spec hex
  obtain ⟨M, hMeq⟩ : ∃ M, Nat.find hex = M + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    rw [h0, bandSum_zero_right] at hM
    linarith
  have h₁ : bandSum α M ≤ t := not_lt.1 (Nat.find_min hex (by omega))
  refine ⟨M, ?_, h₁⟩
  rw [hMeq, bandSum_succ] at hM
  have h₂ : ((M + 1 : ℕ) : ℝ) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 hα₀)
  linarith

/-- For `1 / 2 ≤ α` the partial sums satisfy `a_m(α) ≤ a_m(1 / 2) ≤ 2 * √m`. -/
private theorem bandSum_le_two_mul_sqrt {α : ℝ} (hα : 1 / 2 ≤ α) (m : ℕ) :
    bandSum α m ≤ 2 * √m := by
  have h := (rpow_div_sub_bandSum_mem_Icc (α := 1 / 2) (by norm_num) (by norm_num) m).1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  linarith [bandSum_anti_left hα m]

/-- The lengths `ξ_{n+1}` of the bands `I_n` with `A ≤ n < M` add up to `a_M - a_A`. -/
private theorem bandSum_sub_bandSum_le (α : ℝ) (A M : ℕ) :
    bandSum α M - bandSum α A ≤ ∑ n ∈ Finset.Ico A M, ((n : ℝ) + 1) ^ (-α) := by
  rcases le_total A M with h | h
  · induction M, h using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM, bandSum_succ]
      push_cast
      linarith
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    linarith [monotone_bandSum α h]

/-- For `1 / 2 < α` the number `(8 * l) ^ (1 / α)` is small compared to `l ^ 2` for large `l`,
since `1 / α < 2`. -/
private theorem exists_forall_rpow_add_one_le {α : ℝ} (hα : 1 / 2 < α) :
    ∃ l₀ : ℝ, 23 ≤ l₀ ∧ ∀ l : ℝ, l₀ ≤ l → (8 * l) ^ (1 / α) + 1 ≤ l ^ 2 / 256 := by
  have hα0 : 0 < α := by linarith
  have hp : 1 / α < 2 := by
    rw [div_lt_iff₀ hα0]
    linarith
  refine ⟨max 23 (Real.exp ((1 / α * Real.log 8 + Real.log 512) / (2 - 1 / α))),
    le_max_left _ _, fun l hl ↦ ?_⟩
  have hl23 : 23 ≤ l := (le_max_left _ _).trans hl
  have hl0 : 0 < l := by linarith
  have hlog : (1 / α * Real.log 8 + Real.log 512) / (2 - 1 / α) ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le hl0]
    exact (le_max_right _ _).trans hl
  rw [div_le_iff₀ (by linarith)] at hlog
  have h₁ : (8 * l) ^ (1 / α) ≤ l ^ 2 / 512 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_mul (by norm_num) hl0.ne', Real.log_div (by positivity) (by norm_num),
      Real.log_pow]
    push_cast
    linarith
  have h₂ : (1 : ℝ) ≤ l ^ 2 / 512 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- **Lemma 5.1.1** for `1 / 2 < α ≤ 1`, see (5.16)-(5.23): for large `l` the sum of the terms
`𝒳_{n,n+ν}(l)` over the natural numbers `n` and `ν` with `8 * l ≤ n ^ α`,
`1 ≤ ν ≤ n ^ α / (4 * l)` and `2 * a_{n+1} + 1 ≤ l` is at least
`exp (-1 / 2) / (256 * π ^ 4) * l ^ 2`. -/
theorem exists_forall_le_tsum_bandGapIntegral_of_half_lt {α : ℝ} (hα : 1 / 2 < α)
    (hα₁ : α ≤ 1) :
    ∃ l₀ : ℝ, ∀ l : ℝ, l₀ ≤ l →
      ENNReal.ofReal (Real.exp (-1 / 2) / (256 * π ^ 4) * l ^ 2) ≤
        ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨l₀, hl₀, h⟩ := exists_forall_rpow_add_one_le hα
  refine ⟨l₀, fun l hl ↦ ?_⟩
  have hl23 : 23 ≤ l := hl₀.trans hl
  have hl0 : 0 < l := by linarith
  -- the bands `I_n` with `n < M` lie in `[0, l - 1]`
  obtain ⟨M, hM₁, hM₂⟩ := exists_bandSum_mem_Ioc hα0.le hα₁ (t := (l - 1) / 2) (by linarith)
  -- the bands `I_n` with `A ≤ n` satisfy `8 * l ≤ n ^ α`, and `a_A ≤ l / 8`
  have hA₁ : (8 * l) ^ (1 / α) ≤ ⌈(8 * l) ^ (1 / α)⌉₊ := Nat.le_ceil _
  have hA₂ : (⌈(8 * l) ^ (1 / α)⌉₊ : ℝ) < (8 * l) ^ (1 / α) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hA₃ : bandSum α ⌈(8 * l) ^ (1 / α)⌉₊ ≤ l / 8 := by
    refine (bandSum_le_two_mul_sqrt hα.le _).trans ?_
    have h₁ : √(⌈(8 * l) ^ (1 / α)⌉₊ : ℝ) ≤ √((l / 16) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [h l hl])
    rw [Real.sqrt_sq (by positivity)] at h₁
    linarith
  have hsum := bandSum_sub_bandSum_le α ⌈(8 * l) ^ (1 / α)⌉₊ M
  calc ENNReal.ofReal (Real.exp (-1 / 2) / (256 * π ^ 4) * l ^ 2)
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.Ico ⌈(8 * l) ^ (1 / α)⌉₊ M,
          Real.exp (-1 / 2) / (64 * π ^ 4) * l * ((n : ℝ) + 1) ^ (-α)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      calc Real.exp (-1 / 2) / (256 * π ^ 4) * l ^ 2
        _ = Real.exp (-1 / 2) / (64 * π ^ 4) * l * (l / 4) := by ring
        _ ≤ Real.exp (-1 / 2) / (64 * π ^ 4) * l *
            ∑ n ∈ Finset.Ico ⌈(8 * l) ^ (1 / α)⌉₊ M, ((n : ℝ) + 1) ^ (-α) := by
          gcongr
          linarith
    _ = ∑ n ∈ Finset.Ico ⌈(8 * l) ^ (1 / α)⌉₊ M, ENNReal.ofReal
          (Real.exp (-1 / 2) / (64 * π ^ 4) * l * ((n : ℝ) + 1) ^ (-α)) :=
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.Ico ⌈(8 * l) ^ (1 / α)⌉₊ M,
          ∑ ν ∈ Finset.Icc 1 ⌊(n : ℝ) ^ α / (4 * l)⌋₊, bandGapIntegral α l n (n + ν : ℕ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.1 hn
      have hn₁' : (8 * l) ^ (1 / α) ≤ n := hA₁.trans (by exact_mod_cast hn₁)
      have hn₃ : 8 * l ≤ (n : ℝ) ^ α :=
        calc 8 * l
          _ = ((8 * l) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hn₁' hα0.le
      have hn₄ : bandSum α (n + 1) ≤ bandSum α M := monotone_bandSum α hn₂
      exact ofReal_le_sum_bandGapIntegral hα0 hα₁ (by linarith) hn₃ (by linarith)
    _ ≤ ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := sum_sum_le_tsum _ _ _

/-! ### Lemma 5.1.1 -/

/-- **Lemma 5.1.1** of the thesis: for `0 ≤ α ≤ 1` there are constants `l₀` and `C > 0` such
that for all `l ≥ l₀` the sum of all `𝒳_{n,m}(l)`, which is the squared Hilbert-Schmidt norm of
`1_{Γ_α} T_l 1_{Γ_αᶜ}` by equation (5.4), is at least `C * l ^ (1 / (1 - α)) * log l` if
`α < 1 / 2`, and at least `C * l ^ 2` if `1 / 2 ≤ α`. -/
theorem exists_forall_le_tsum_bandGapIntegral {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ l₀ C : ℝ, 0 < C ∧ ∀ l : ℝ, l₀ ≤ l →
      ENNReal.ofReal (C * (if α < 1 / 2 then l ^ (1 / (1 - α)) * Real.log l else l ^ 2)) ≤
        ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := by
  rcases lt_trichotomy α (1 / 2) with hα | rfl | hα
  · -- for `α < 1 / 2` the factor `(1 - 2 * α) / (1 - α)` of `log l` is positive
    have hβ : 0 < 2 - 1 / (1 - α) := by
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    refine ⟨128, Real.exp (-2) / (2 ^ 13 * π ^ 2) * (2 - 1 / (1 - α)),
      mul_pos (by positivity) hβ, fun l hl ↦ ?_⟩
    rw [ite_eq_left hα]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_tsum_bandGapIntegral_of_le_half hα₀ hα.le hl)
    have h₁ : 0 ≤ α * Real.log 64 := mul_nonneg hα₀ (Real.log_nonneg (by norm_num))
    calc Real.exp (-2) / (2 ^ 13 * π ^ 2) * (2 - 1 / (1 - α)) *
          (l ^ (1 / (1 - α)) * Real.log l)
      _ = Real.exp (-2) / (2 ^ 13 * π ^ 2) * l ^ (1 / (1 - α)) *
            ((2 - 1 / (1 - α)) * Real.log l) := by ring
      _ ≤ Real.exp (-2) / (2 ^ 13 * π ^ 2) * l ^ (1 / (1 - α)) *
            ((2 - 1 / (1 - α)) * Real.log l + α * Real.log 64) := by
        have hl0 : 0 < l := by linarith
        gcongr
        linarith
  · -- for `α = 1 / 2` we have `l ^ (1 / (1 - α)) = l ^ 2`, and the logarithm is not needed
    have hlog : 0 < Real.log 64 := Real.log_pos (by norm_num)
    refine ⟨128, Real.exp (-2) / (2 ^ 13 * π ^ 2) * (1 / 2 * Real.log 64), by positivity,
      fun l hl ↦ ?_⟩
    rw [ite_eq_right (lt_irrefl _)]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      (le_tsum_bandGapIntegral_of_le_half hα₀ le_rfl hl)
    rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
    ring
  · obtain ⟨l₀, h⟩ := exists_forall_le_tsum_bandGapIntegral_of_half_lt hα hα₁
    refine ⟨l₀, Real.exp (-1 / 2) / (256 * π ^ 4), by positivity, fun l hl ↦ ?_⟩
    rw [ite_eq_right (not_lt.2 hα.le)]
    exact h l hl

end EnhancedAreaLaws
