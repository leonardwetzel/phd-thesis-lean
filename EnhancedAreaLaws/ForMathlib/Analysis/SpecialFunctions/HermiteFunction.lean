/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.Fourier.PlancherelL1L2

/-!
# Hermite functions

The `n`-th Hermite function is `φ_n (y) = (2^n n!)^(-1/2) π^(-1/4) e^(-y²/2) H_n (y)`, where
`H_n (y) = (-1)^n e^(y²) dⁿ/dyⁿ e^(-y²)` is the `n`-th physicists' Hermite polynomial; see
(2.16)–(2.17) in the proof of Proposition 2.1.1 of the thesis. Since `H_n (y) = 2^(n/2) He_n (√2 y)`
in terms of the probabilists' Hermite polynomial `He_n = Polynomial.hermite n`, we define
`φ_n (y) = (n!)^(-1/2) π^(-1/4) e^(-y²/2) He_n (√2 y)` and prove the formula of the thesis as
`Real.hermiteFunction_eq`.

We show that the Hermite functions are Schwartz functions, that they are eigenfunctions of the
harmonic oscillator, `-φ_n'' + y² φ_n = (2n + 1) φ_n`, and that they form an orthonormal basis of
`L²(ℝ)`.

## Main definitions

* `Real.hermiteFunction n`: the `n`-th Hermite function `φ_n`.
* `Real.hermiteBasis`: the Hilbert basis `(φ_n)` of `L²(ℝ)`, with complex scalars.
* `Real.hermiteSchwartz n`: the `n`-th Hermite function as a Schwartz function `𝓢(ℝ, ℂ)`.

## Main statements

* `Polynomial.derivative_hermite`: `He_n' = n He_(n-1)`.
* `Polynomial.derivative_derivative_hermite`: Hermite's differential equation.
* `Polynomial.integral_aeval_hermite_mul_aeval_hermite_mul_exp`: the orthogonality relations
  `∫ He_m (x) He_n (x) e^(-x²/2) dx = δ_mn n! √(2π)`.
* `Real.hermiteFunction_eq`: the formula (2.16)–(2.17) of the thesis for `φ_n`.
* `Real.iteratedDeriv_two_hermiteFunction`: the eigenvalue equation `-φ_n'' + y² φ_n = (2n+1) φ_n`.
* `Real.hasDerivAt_hermiteFunction`, `Real.mul_hermiteFunction`: the ladder relations
  `φ_n' = √(n/2) φ_(n-1) - √((n+1)/2) φ_(n+1)` and `y φ_n = √(n/2) φ_(n-1) + √((n+1)/2) φ_(n+1)`.
* `Real.integral_hermiteFunction_mul_hermiteFunction`: `∫ φ_m φ_n = δ_mn`.
* `Real.ae_eq_zero_of_forall_integral_hermiteFunction_mul_eq_zero`: a square integrable function
  which is orthogonal to all Hermite functions vanishes almost everywhere.
* `Real.coeFn_hermiteBasis`: the `n`-th element of `Real.hermiteBasis` is `φ_n`, and
  `Real.inner_hermiteBasis`: the coefficients of `f ∈ L²(ℝ)` are `∫ φ_n f`.
* `Real.toLp_hermiteSchwartz`: the `L²` class of `Real.hermiteSchwartz n` is `Real.hermiteBasis n`.

## Implementation notes

The orthogonality relations follow from the recursion `He_(n+1) e^(-x²/2) = -(He_n e^(-x²/2))'`
and an integration by parts. For the completeness, let `f ∈ L²(ℝ)` be orthogonal to all `φ_n`.
By the three-term recurrence `x He_n = He_(n+1) + n He_(n-1)`, all the moments
`∫ y^k e^(-y²/2) f (y) dy` vanish. The Fourier transform of `g = e^(-y²/2) f ∈ L¹ ∩ L²` is then
given by a power series in the frequency whose coefficients are these moments, so it vanishes
identically, and Plancherel's theorem gives `g = 0`.

The derivatives of `e^(-y²/2) q (√2 y)` for an integer polynomial `q` are of the same form, and such
functions are bounded since `|u|^i e^(-u²/4) ≤ 1 + 4^i i!`; this gives the Schwartz estimates.
-/

@[expose] public section

open MeasureTheory Polynomial FourierTransform
open Complex (I)
open scoped Nat SchwartzMap

namespace Polynomial

/-! ### Hermite polynomials -/

/-- The derivative of the probabilists' Hermite polynomial `He_(n+1)` is `(n + 1) He_n`. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = ((n + 1 : ℕ) : ℤ[X]) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_natCast, zero_mul, zero_add, hermite_succ n]
    push_cast
    ring

/-- The derivative of the probabilists' Hermite polynomial `He_n` is `n He_(n-1)`. -/
theorem derivative_hermite (n : ℕ) : derivative (hermite n) = (n : ℤ[X]) * hermite (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact derivative_hermite_succ n

/-- The three-term recurrence `x He_n = He_(n+1) + n He_(n-1)`. -/
theorem X_mul_hermite (n : ℕ) :
    X * hermite n = hermite (n + 1) + (n : ℤ[X]) * hermite (n - 1) := by
  rw [hermite_succ, derivative_hermite]
  ring

/-- Hermite's differential equation `He_n'' - x He_n' + n He_n = 0`. -/
theorem derivative_derivative_hermite (n : ℕ) :
    derivative (derivative (hermite n)) = X * derivative (hermite n) - (n : ℤ[X]) * hermite n := by
  have h := derivative_hermite_succ n
  rw [hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul] at h
  push_cast at h
  linear_combination -h

/-- A polynomial times a Gaussian is integrable on the real line. -/
theorem integrable_aeval_mul_exp_neg_mul_sq {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (p : R[X]) {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ ↦ aeval x p * Real.exp (-b * x ^ 2) := by
  simp_rw [aeval_eq_sum_range, Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  simp_rw [Algebra.smul_def, mul_assoc]
  refine Integrable.const_mul ?_ _
  have hi : (-1 : ℝ) < i := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hi

/-- The Gaussian integral `∫ e^(-x²/2) dx = √(2π)`. -/
private theorem integral_exp_neg_sq_div_two :
    ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) = √(2 * Real.pi) := by
  have e : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) = fun x ↦ Real.exp (-(1 / 2) * x ^ 2) := by
    ext x
    congr 1
    ring
  rw [e, integral_gaussian]
  congr 1
  ring

private theorem integrable_aeval_mul_aeval_mul_exp (p q : ℤ[X]) :
    Integrable fun x : ℝ ↦ aeval x p * (aeval x q * Real.exp (-(x ^ 2 / 2))) := by
  refine (integrable_aeval_mul_exp_neg_mul_sq (p * q) (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (ae_of_all _ fun x ↦ ?_)
  simp only [map_mul]
  ring_nf

private theorem hasDerivAt_aeval_mul_exp (p : ℤ[X]) (x : ℝ) :
    HasDerivAt (fun x ↦ aeval x p * Real.exp (-(x ^ 2 / 2)))
      (aeval x (derivative p - X * p) * Real.exp (-(x ^ 2 / 2))) x := by
  have h : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * -x) x := by
    convert ((hasDerivAt_pow 2 x).div_const 2).neg.exp using 1
    norm_num
  convert (Polynomial.hasDerivAt_aeval p x).mul h using 1
  simp only [map_sub, map_mul, aeval_X]
  ring

/-- Integration by parts: `∫ He_m He_(n+1) e^(-x²/2) = m ∫ He_(m-1) He_n e^(-x²/2)`. -/
private theorem integral_aeval_hermite_mul_aeval_hermite_succ (m n : ℕ) :
    ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)) =
      m * ∫ x : ℝ, aeval x (hermite (m - 1)) * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2)) := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x ↦ aeval x (hermite m)) (u' := fun x ↦ aeval x (derivative (hermite m)))
    (v := fun x ↦ aeval x (hermite n) * Real.exp (-(x ^ 2 / 2)))
    (v' := fun x ↦ aeval x (derivative (hermite n) - X * hermite n) * Real.exp (-(x ^ 2 / 2)))
    (fun x _ ↦ Polynomial.hasDerivAt_aeval _ x) (fun x _ ↦ hasDerivAt_aeval_mul_exp _ x)
    (integrable_aeval_mul_aeval_mul_exp _ _) (integrable_aeval_mul_aeval_mul_exp _ _)
    (integrable_aeval_mul_aeval_mul_exp _ _)
  have e : derivative (hermite n) - X * hermite n = -hermite (n + 1) := by
    rw [hermite_succ]
    ring
  rw [e] at key
  simp only [derivative_hermite, map_neg, map_mul, map_natCast, neg_mul, mul_neg,
    integral_neg, neg_inj] at key
  calc ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))
      = ∫ x : ℝ, aeval x (hermite m) * (aeval x (hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) := by
        simp_rw [mul_assoc]
    _ = ∫ x : ℝ, m * aeval x (hermite (m - 1)) * (aeval x (hermite n) *
          Real.exp (-(x ^ 2 / 2))) := key
    _ = m * ∫ x : ℝ, aeval x (hermite (m - 1)) * aeval x (hermite n) *
          Real.exp (-(x ^ 2 / 2)) := by
        rw [← integral_const_mul]
        simp_rw [mul_assoc]

/-- The orthogonality relations of the probabilists' Hermite polynomials:
`∫ He_m (x) He_n (x) e^(-x²/2) dx = δ_mn n! √(2π)`. -/
theorem integral_aeval_hermite_mul_aeval_hermite_mul_exp (m n : ℕ) :
    ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2)) =
      if m = n then (n ! : ℝ) * √(2 * Real.pi) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using integral_exp_neg_sq_div_two
    | succ k =>
      simp_rw [mul_comm (aeval _ (hermite (k + 1))) (aeval _ (hermite 0))]
      rw [integral_aeval_hermite_mul_aeval_hermite_succ]
      simp
  | succ n ih =>
    rw [integral_aeval_hermite_mul_aeval_hermite_succ]
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, ih k]
      by_cases hk : k = n
      · subst hk
        simp only [eq_self, ite_true, Nat.factorial_succ]
        push_cast
        ring
      · simp [hk]

end Polynomial

namespace Real

/-! ### Definition and the formula of the thesis -/

/-- The `n`-th Hermite function `φ_n (y) = (2^n n!)^(-1/2) π^(-1/4) e^(-y²/2) H_n (y)` of (2.16),
where `H_n` is the `n`-th physicists' Hermite polynomial (see `Real.hermiteFunction_eq`). It is
defined as `(n!)^(-1/2) π^(-1/4) e^(-y²/2) He_n (√2 y)` in terms of the probabilists' Hermite
polynomial `He_n = Polynomial.hermite n`. -/
noncomputable def hermiteFunction (n : ℕ) (y : ℝ) : ℝ :=
  (n ! : ℝ) ^ (-(1 / 2 : ℝ)) * π ^ (-(1 / 4 : ℝ)) * exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n)

/-- The normalization constant `(n!)^(-1/2) π^(-1/4)` of the `n`-th Hermite function. -/
private noncomputable def hermiteConst (n : ℕ) : ℝ :=
  (n ! : ℝ) ^ (-(1 / 2 : ℝ)) * π ^ (-(1 / 4 : ℝ))

private theorem hermiteConst_pos (n : ℕ) : 0 < hermiteConst n := by
  unfold hermiteConst
  positivity

private theorem hermiteConst_sq (n : ℕ) : hermiteConst n ^ 2 * (n ! * √π) = 1 := by
  have h1 : ((n ! : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n ! : ℝ)⁻¹ := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, inv_pow, sq_sqrt (by positivity)]
  have h2 : (π ^ (-(1 / 4 : ℝ))) ^ 2 = (√π)⁻¹ := by
    rw [rpow_neg pi_pos.le, inv_pow, sq, ← rpow_add pi_pos, sqrt_eq_rpow]
    norm_num
  have h3 : (0 : ℝ) < n ! := by positivity
  have h4 : 0 < √π := sqrt_pos.2 pi_pos
  rw [hermiteConst, mul_pow, h1, h2]
  field_simp

private theorem hermiteFunction_eq_mul (n : ℕ) (y : ℝ) :
    hermiteFunction n y = hermiteConst n * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n)) := by
  rw [hermiteFunction, hermiteConst]
  ring

private theorem hermiteFunction_eq_fun (n : ℕ) :
    hermiteFunction n = fun y ↦ hermiteConst n * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n)) :=
  funext (hermiteFunction_eq_mul n)

/-- The `0`-th Hermite function is the normalized Gaussian `π^(-1/4) e^(-y²/2)`. -/
theorem hermiteFunction_zero (y : ℝ) :
    hermiteFunction 0 y = π ^ (-(1 / 4 : ℝ)) * exp (-y ^ 2 / 2) := by
  simp [hermiteFunction]

/-- The `n`-th derivative of `e^(-x²)` in terms of the probabilists' Hermite polynomial. -/
private theorem iterate_deriv_exp_neg_sq (n : ℕ) (y : ℝ) :
    deriv^[n] (fun x ↦ exp (-x ^ 2)) y =
      √2 ^ n * ((-1) ^ n * aeval (√2 * y) (hermite n) * exp (-y ^ 2)) := by
  have hG : ContDiff ℝ n (fun u : ℝ ↦ exp (-(u ^ 2 / 2))) := by fun_prop
  have hs : ∀ x : ℝ, -((√2 * x) ^ 2 / 2) = -x ^ 2 := fun x ↦ by
    rw [mul_pow, sq_sqrt zero_le_two]
    ring
  have e : (fun x : ℝ ↦ exp (-x ^ 2)) = fun x ↦ (fun u ↦ exp (-(u ^ 2 / 2))) (√2 * x) := by
    ext x
    simp only [hs]
  rw [← iteratedDeriv_eq_iterate, e, iteratedDeriv_comp_const_mul hG]
  dsimp only
  rw [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, hs]

/-- The formula (2.16)–(2.17) of the thesis: `φ_n (y) = (2^n n!)^(-1/2) π^(-1/4) e^(-y²/2) H_n (y)`
with the physicists' Hermite polynomial `H_n (y) = (-1)^n e^(y²) dⁿ/dyⁿ e^(-y²)`. -/
theorem hermiteFunction_eq (n : ℕ) (y : ℝ) :
    hermiteFunction n y = (2 ^ n * n ! : ℝ) ^ (-(1 / 2 : ℝ)) * π ^ (-(1 / 4 : ℝ)) *
      exp (-y ^ 2 / 2) * ((-1) ^ n * exp (y ^ 2) * deriv^[n] (fun x ↦ exp (-x ^ 2)) y) := by
  have h1 : (2 ^ n * n ! : ℝ) ^ (-(1 / 2 : ℝ)) * √2 ^ n = (n ! : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h2 : ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) * √2 ^ n = 1 := by
      have h : ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) = √2 ^ n := by
        rw [← rpow_natCast_mul zero_le_two, mul_comm, rpow_mul_natCast zero_le_two,
          ← sqrt_eq_rpow]
      rw [rpow_neg (by positivity), h]
      exact inv_mul_cancel₀ (by positivity)
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) (by positivity : (0 : ℝ) ≤ n !),
      mul_right_comm, h2, one_mul]
  have h3 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have h4 : exp (y ^ 2) * exp (-y ^ 2) = 1 := by
    rw [← exp_add]
    simp
  have h5 : (-1) ^ n * exp (y ^ 2) *
      (√2 ^ n * ((-1) ^ n * aeval (√2 * y) (hermite n) * exp (-y ^ 2))) =
        √2 ^ n * aeval (√2 * y) (hermite n) := by
    linear_combination (√2 ^ n * aeval (√2 * y) (hermite n) * exp (y ^ 2) * exp (-y ^ 2)) * h3 +
      (√2 ^ n * aeval (√2 * y) (hermite n)) * h4
  rw [iterate_deriv_exp_neg_sq, h5, hermiteFunction, ← h1]
  ring

/-! ### Smoothness, derivatives and the eigenvalue equation -/

/-- The Hermite functions are smooth (even analytic). -/
theorem contDiff_hermiteFunction {k : WithTop ℕ∞} (n : ℕ) : ContDiff ℝ k (hermiteFunction n) := by
  rw [hermiteFunction_eq_fun]
  exact contDiff_const.mul ((by fun_prop : ContDiff ℝ k fun y : ℝ ↦ exp (-y ^ 2 / 2)).mul
    ((contDiff_aeval _ _).comp (contDiff_const.mul contDiff_id)))

/-- The Hermite functions are continuous. -/
theorem continuous_hermiteFunction (n : ℕ) : Continuous (hermiteFunction n) :=
  (contDiff_hermiteFunction (k := 0) n).continuous

/-- The derivative of `e^(-y²/2) p (√2 y)`. -/
private theorem hasDerivAt_exp_mul_aeval (p : ℤ[X]) (y : ℝ) :
    HasDerivAt (fun y ↦ exp (-y ^ 2 / 2) * aeval (√2 * y) p)
      (exp (-y ^ 2 / 2) * (√2 * aeval (√2 * y) (derivative p) - y * aeval (√2 * y) p)) y := by
  have h0 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-y) y := by
    convert (hasDerivAt_pow 2 y).const_mul (-1 / 2 : ℝ) using 1
    · ext x
      ring
    · rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      push_cast
      ring
  have h1 : HasDerivAt (fun y : ℝ ↦ exp (-y ^ 2 / 2)) (exp (-y ^ 2 / 2) * -y) y := h0.exp
  have h2 : HasDerivAt (fun y : ℝ ↦ aeval (√2 * y) p) (aeval (√2 * y) (derivative p) * √2) y := by
    have := (Polynomial.hasDerivAt_aeval p (√2 * y)).comp y ((hasDerivAt_id' y).const_mul √2)
    simpa [Function.comp_def] using this
  convert h1.mul h2 using 1
  ring

/-- The eigenvalue equation of the harmonic oscillator: `-φ_n'' + y² φ_n = (2n + 1) φ_n`. -/
theorem iteratedDeriv_two_hermiteFunction (n : ℕ) (y : ℝ) :
    -iteratedDeriv 2 (hermiteFunction n) y + y ^ 2 * hermiteFunction n y =
      (2 * n + 1) * hermiteFunction n y := by
  have hd1 : deriv (hermiteFunction n) = fun y ↦ hermiteConst n *
      (√2 * (exp (-y ^ 2 / 2) * aeval (√2 * y) (derivative (hermite n))) -
        y * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n))) := by
    funext y
    rw [hermiteFunction_eq_fun, ((hasDerivAt_exp_mul_aeval _ y).const_mul _).deriv]
    ring
  have hd2 : HasDerivAt (fun y ↦ hermiteConst n *
      (√2 * (exp (-y ^ 2 / 2) * aeval (√2 * y) (derivative (hermite n))) -
        y * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n))))
      (hermiteConst n * (√2 * (exp (-y ^ 2 / 2) *
        (√2 * aeval (√2 * y) (derivative (derivative (hermite n))) -
          y * aeval (√2 * y) (derivative (hermite n)))) -
        (1 * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n)) + y * (exp (-y ^ 2 / 2) *
          (√2 * aeval (√2 * y) (derivative (hermite n)) - y * aeval (√2 * y) (hermite n)))))) y :=
    (((hasDerivAt_exp_mul_aeval _ y).const_mul √2).sub
      ((hasDerivAt_id' y).mul (hasDerivAt_exp_mul_aeval _ y))).const_mul _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv, hermiteFunction_eq_mul,
    derivative_derivative_hermite]
  simp only [map_sub, map_mul, aeval_X, map_natCast]
  have hs : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  linear_combination (hermiteConst n * exp (-y ^ 2 / 2) *
    (n * aeval (√2 * y) (hermite n) - √2 * y * aeval (√2 * y) (derivative (hermite n)))) * hs

private theorem hermiteConst_succ (n : ℕ) :
    hermiteConst (n + 1) * √((n : ℝ) + 1) = hermiteConst n := by
  have h : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √((n : ℝ) + 1) = 1 := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  rw [hermiteConst, hermiteConst, Nat.factorial_succ, Nat.cast_mul,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ n !)]
  push_cast
  linear_combination (n ! : ℝ) ^ (-(1 / 2 : ℝ)) * π ^ (-(1 / 4 : ℝ)) * h

/-- `√n c_(n-1) = n c_n` for the normalization constants (both sides vanish for `n = 0`). -/
private theorem sqrt_mul_hermiteConst_pred (n : ℕ) :
    √(n : ℝ) * hermiteConst (n - 1) = n * hermiteConst n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, ← hermiteConst_succ k]
    push_cast
    have h : √((k : ℝ) + 1) * √((k : ℝ) + 1) = k + 1 := mul_self_sqrt (by positivity)
    linear_combination hermiteConst (k + 1) * h

/-- The recurrence relation `y φ_n (y) = √(n/2) φ_(n-1) (y) + √((n+1)/2) φ_(n+1) (y)`. For `n = 0`
the first term vanishes. -/
theorem mul_hermiteFunction (n : ℕ) (y : ℝ) :
    y * hermiteFunction n y =
      √(n / 2) * hermiteFunction (n - 1) y + √((n + 1) / 2) * hermiteFunction (n + 1) y := by
  have hX := congrArg (aeval (√2 * y)) (X_mul_hermite n)
  simp only [map_mul, aeval_X, map_add, map_natCast] at hX
  have hc0 := sqrt_mul_hermiteConst_pred n
  have hc1 := hermiteConst_succ n
  have hinv : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
  rw [sqrt_div' _ zero_le_two, sqrt_div' _ zero_le_two]
  simp only [hermiteFunction_eq_mul]
  linear_combination (-((√2)⁻¹ * exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite (n - 1)))) * hc0 +
    (-((√2)⁻¹ * exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite (n + 1)))) * hc1 +
    ((√2)⁻¹ * hermiteConst n * exp (-y ^ 2 / 2)) * hX +
    (-(hermiteConst n * exp (-y ^ 2 / 2) * y * aeval (√2 * y) (hermite n))) * hinv

/-- The derivative of the Hermite functions: `φ_n' = √(n/2) φ_(n-1) - √((n+1)/2) φ_(n+1)`. For
`n = 0` the first term vanishes. -/
theorem hasDerivAt_hermiteFunction (n : ℕ) (y : ℝ) :
    HasDerivAt (hermiteFunction n)
      (√(n / 2) * hermiteFunction (n - 1) y - √((n + 1) / 2) * hermiteFunction (n + 1) y) y := by
  have h := (hasDerivAt_exp_mul_aeval (hermite n) y).const_mul (hermiteConst n)
  rw [← hermiteFunction_eq_fun] at h
  convert h using 1
  have hm := mul_hermiteFunction n y
  have hc0 := sqrt_mul_hermiteConst_pred n
  have hinv : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
  have hs : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  rw [derivative_hermite, map_mul, map_natCast]
  rw [sqrt_div' _ zero_le_two, sqrt_div' _ zero_le_two] at hm ⊢
  simp only [hermiteFunction_eq_mul] at hm ⊢
  linear_combination hm +
    (2 * (√2)⁻¹ * exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite (n - 1))) * hc0 +
    (n * hermiteConst n * exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite (n - 1)) * √2) * hinv -
    (n * hermiteConst n * exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite (n - 1)) * (√2)⁻¹) * hs

/-- The derivative of the Hermite functions: `φ_n' = √(n/2) φ_(n-1) - √((n+1)/2) φ_(n+1)`. -/
theorem deriv_hermiteFunction (n : ℕ) (y : ℝ) :
    deriv (hermiteFunction n) y =
      √(n / 2) * hermiteFunction (n - 1) y - √((n + 1) / 2) * hermiteFunction (n + 1) y :=
  (hasDerivAt_hermiteFunction n y).deriv

/-! ### Integrability and orthonormality -/

private theorem continuous_exp_mul_aeval (p : ℤ[X]) :
    Continuous fun y : ℝ ↦ exp (-y ^ 2 / 2) * aeval (√2 * y) p := by
  fun_prop

private theorem memLp_exp_neg_sq_div {a : ℝ} (ha : 0 < a) :
    MemLp (fun y : ℝ ↦ exp (-y ^ 2 / a)) 2 := by
  refine (memLp_two_iff_integrable_sq
    (by fun_prop : Continuous fun y : ℝ ↦ exp (-y ^ 2 / a)).aestronglyMeasurable).2 ?_
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < 2 / a)).congr (ae_of_all _ fun y ↦ ?_)
  change exp (-(2 / a) * y ^ 2) = exp (-y ^ 2 / a) ^ 2
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem integrable_exp_mul_aeval_sq (p : ℤ[X]) :
    Integrable fun y : ℝ ↦ (exp (-y ^ 2 / 2) * aeval (√2 * y) p) ^ 2 := by
  have h := (integrable_aeval_mul_exp_neg_mul_sq (p ^ 2)
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_mul_left' (R := √2) (by positivity)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  have e : exp (-(1 / 2) * (√2 * y) ^ 2) = exp (-y ^ 2 / 2) ^ 2 := by
    rw [← exp_natCast_mul, mul_pow, sq_sqrt zero_le_two]
    congr 1
    push_cast
    ring
  simp only [map_pow]
  rw [e]
  ring

private theorem memLp_exp_mul_aeval (p : ℤ[X]) :
    MemLp (fun y : ℝ ↦ exp (-y ^ 2 / 2) * aeval (√2 * y) p) 2 :=
  (memLp_two_iff_integrable_sq (continuous_exp_mul_aeval p).aestronglyMeasurable).2
    (integrable_exp_mul_aeval_sq p)

/-- The Hermite functions are square integrable. -/
theorem memLp_hermiteFunction (n : ℕ) : MemLp (hermiteFunction n) 2 := by
  rw [hermiteFunction_eq_fun]
  exact (memLp_exp_mul_aeval _).const_mul _

/-- The Hermite functions, with complex values, are square integrable. -/
theorem memLp_ofReal_hermiteFunction (n : ℕ) : MemLp (fun y ↦ (hermiteFunction n y : ℂ)) 2 :=
  (memLp_hermiteFunction n).ofReal

/-- The Hermite functions are integrable. -/
theorem integrable_hermiteFunction (n : ℕ) : Integrable (hermiteFunction n) := by
  have h := (integrable_aeval_mul_exp_neg_mul_sq (hermite n)
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_mul_left' (R := √2) (by positivity)
  rw [hermiteFunction_eq_fun]
  refine (h.const_mul (hermiteConst n)).congr (ae_of_all _ fun y ↦ ?_)
  have e : exp (-(1 / 4) * (√2 * y) ^ 2) = exp (-y ^ 2 / 2) := by
    rw [mul_pow, sq_sqrt zero_le_two]
    congr 1
    ring
  simp only [e]
  ring

/-- Products of two Hermite functions are integrable. -/
theorem integrable_hermiteFunction_mul_hermiteFunction (m n : ℕ) :
    Integrable fun y ↦ hermiteFunction m y * hermiteFunction n y :=
  (memLp_hermiteFunction m).integrable_mul (memLp_hermiteFunction n)

/-- The orthonormality relations `∫ φ_m φ_n = δ_mn` of the Hermite functions. -/
theorem integral_hermiteFunction_mul_hermiteFunction (m n : ℕ) :
    ∫ y, hermiteFunction m y * hermiteFunction n y = if m = n then 1 else 0 := by
  have h : ∀ y, hermiteFunction m y * hermiteFunction n y = hermiteConst m * hermiteConst n *
      (fun u ↦ aeval u (hermite m) * aeval u (hermite n) * exp (-(u ^ 2 / 2))) (√2 * y) := by
    intro y
    have e : exp (-((√2 * y) ^ 2 / 2)) = exp (-y ^ 2 / 2) * exp (-y ^ 2 / 2) := by
      rw [← exp_add, mul_pow, sq_sqrt zero_le_two]
      congr 1
      ring
    simp only [hermiteFunction_eq_mul, e]
    ring
  calc ∫ y, hermiteFunction m y * hermiteFunction n y
      = ∫ y, hermiteConst m * hermiteConst n *
          (fun u ↦ aeval u (hermite m) * aeval u (hermite n) * exp (-(u ^ 2 / 2))) (√2 * y) :=
        integral_congr_ae (ae_of_all _ h)
    _ = hermiteConst m * hermiteConst n *
          ∫ y, (fun u ↦ aeval u (hermite m) * aeval u (hermite n) * exp (-(u ^ 2 / 2)))
            (√2 * y) :=
        integral_const_mul _ _
    _ = hermiteConst m * hermiteConst n * (|(√2)⁻¹| •
          ∫ u, aeval u (hermite m) * aeval u (hermite n) * exp (-(u ^ 2 / 2))) := by
        congr 1
        exact Measure.integral_comp_mul_left
          (fun u ↦ aeval u (hermite m) * aeval u (hermite n) * exp (-(u ^ 2 / 2))) √2
    _ = if m = n then 1 else 0 := by
        rw [integral_aeval_hermite_mul_aeval_hermite_mul_exp, smul_eq_mul,
          abs_of_pos (inv_pos.2 (sqrt_pos.2 two_pos))]
        split_ifs with hmn
        · subst hmn
          have h1 := hermiteConst_sq m
          have h2 : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
          rw [sqrt_mul zero_le_two]
          linear_combination h1 + hermiteConst m ^ 2 * (m ! : ℝ) * √π * h2
        · simp

/-- The Hermite functions, as elements of `L²(ℝ)` with complex scalars, form an orthonormal
family. -/
theorem orthonormal_hermiteFunction :
    Orthonormal ℂ fun n ↦ (memLp_ofReal_hermiteFunction n).toLp _ := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def, integral_congr_ae
    (g := fun y ↦ ((hermiteFunction m y * hermiteFunction n y : ℝ) : ℂ)),
    integral_complex_ofReal, integral_hermiteFunction_mul_hermiteFunction]
  · split_ifs <;> simp
  · filter_upwards [(memLp_ofReal_hermiteFunction m).coeFn_toLp,
      (memLp_ofReal_hermiteFunction n).coeFn_toLp] with y hm hn
    rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring

/-! ### Completeness -/

private theorem integrable_exp_mul_aeval_mul {f : ℝ → ℂ} (hf : MemLp f 2) (p : ℤ[X]) :
    Integrable fun y ↦ ((exp (-y ^ 2 / 2) * aeval (√2 * y) p : ℝ) : ℂ) * f y :=
  (memLp_exp_mul_aeval p).ofReal.integrable_mul hf

/-- If `f` is orthogonal to `e^(-y²/2) He_n (√2 y)` for all `n`, then it is orthogonal to
`e^(-y²/2) (√2 y)^k He_n (√2 y)` for all `k` and `n`. -/
private theorem integral_exp_mul_aeval_X_pow_mul_hermite_mul {f : ℝ → ℂ} (hf : MemLp f 2)
    (h : ∀ n, ∫ y, ((exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n) : ℝ) : ℂ) * f y = 0)
    (k n : ℕ) :
    ∫ y, ((exp (-y ^ 2 / 2) * aeval (√2 * y) (X ^ k * hermite n) : ℝ) : ℂ) * f y = 0 := by
  induction k generalizing n with
  | zero => simpa using h n
  | succ k ih =>
    have e : X ^ (k + 1) * hermite n =
        X ^ k * hermite (n + 1) + (n : ℤ[X]) * (X ^ k * hermite (n - 1)) := by
      rw [pow_succ, mul_assoc, X_mul_hermite]
      ring
    have hpt : ∀ y : ℝ,
        ((exp (-y ^ 2 / 2) * aeval (√2 * y) (X ^ (k + 1) * hermite n) : ℝ) : ℂ) * f y =
          ((exp (-y ^ 2 / 2) * aeval (√2 * y) (X ^ k * hermite (n + 1)) : ℝ) : ℂ) * f y +
          (n : ℂ) *
            (((exp (-y ^ 2 / 2) * aeval (√2 * y) (X ^ k * hermite (n - 1)) : ℝ) : ℂ) * f y) := by
      intro y
      rw [e, map_add, map_mul (aeval (√2 * y)) (n : ℤ[X]), map_natCast]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_add (integrable_exp_mul_aeval_mul hf _)
      ((integrable_exp_mul_aeval_mul hf _).const_mul _), integral_const_mul, ih, ih, mul_zero,
      add_zero]

/-- If all the moments `∫ (√2 y)^k e^(-y²/2) f (y) dy` vanish, then the Fourier transform of
`e^(-y²/2) f` vanishes. -/
private theorem fourier_exp_mul_eq_zero {f : ℝ → ℂ} (hf : MemLp f 2)
    (hmom : ∀ k : ℕ, ∫ y, ((exp (-y ^ 2 / 2) * (√2 * y) ^ k : ℝ) : ℂ) * f y = 0) (ξ : ℝ) :
    𝓕 (fun y : ℝ ↦ ((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y) ξ = 0 := by
  rw [fourier_real_eq_integral_exp_smul]
  have hG_meas : AEStronglyMeasurable fun y : ℝ ↦ ((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y :=
    (by fun_prop : Continuous fun y : ℝ ↦ ((exp (-y ^ 2 / 2) : ℝ) : ℂ)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  -- the terms of the exponential series of the integrand
  set F : ℕ → ℝ → ℂ := fun k y ↦
    (((-2 * π * y * ξ : ℝ) : ℂ) * I) ^ k / k ! * (((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y) with hF
  set bound : ℕ → ℝ → ℝ := fun k y ↦
    |-2 * π * y * ξ| ^ k / k ! * ‖((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y‖ with hbound
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) := fun k ↦
    (by fun_prop : Continuous fun y : ℝ ↦ (((-2 * π * y * ξ : ℝ) : ℂ) * I) ^ k /
      k !).aestronglyMeasurable.mul hG_meas
  have h_bound : ∀ k, ∀ᵐ y ∂volume, ‖F k y‖ ≤ bound k y := fun k ↦ ae_of_all _ fun y ↦ by
    rw [hF, hbound, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have htsum : ∀ y, ∑' k, bound k y =
      exp |-2 * π * y * ξ| * ‖((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y‖ := fun y ↦ by
    have := (NormedSpace.expSeries_div_hasSum_exp |-2 * π * y * ξ|).mul_right
      ‖((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y‖
    rw [← exp_eq_exp_ℝ] at this
    exact this.tsum_eq
  have h_int : Integrable fun y ↦ ∑' k, bound k y := by
    simp_rw [htsum]
    refine Integrable.mono' (g := fun y ↦ exp ((2 * π * ξ) ^ 2) * (exp (-y ^ 2 / 4) * ‖f y‖))
      (((memLp_exp_neg_sq_div (by norm_num : (0 : ℝ) < 4)).integrable_mul hf.norm).const_mul _)
      ((by fun_prop : Continuous fun y ↦ exp |-2 * π * y * ξ|).aestronglyMeasurable.mul
        hG_meas.norm) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (exp_pos _), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have key : |-2 * π * y * ξ| + -y ^ 2 / 2 ≤ (2 * π * ξ) ^ 2 + -y ^ 2 / 4 := by
      rw [show -2 * π * y * ξ = -(2 * π * ξ * y) by ring, abs_neg, abs_mul]
      nlinarith [sq_nonneg (|2 * π * ξ| - |y| / 2), sq_abs (2 * π * ξ), sq_abs y]
    have := exp_le_exp.2 key
    rw [exp_add, exp_add] at this
    calc exp |-2 * π * y * ξ| * (exp (-y ^ 2 / 2) * ‖f y‖)
        = exp |-2 * π * y * ξ| * exp (-y ^ 2 / 2) * ‖f y‖ := by ring
      _ ≤ exp ((2 * π * ξ) ^ 2) * exp (-y ^ 2 / 4) * ‖f y‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = exp ((2 * π * ξ) ^ 2) * (exp (-y ^ 2 / 4) * ‖f y‖) := by ring
  have h_lim : ∀ y : ℝ, HasSum (fun k ↦ F k y)
      (Complex.exp (((-2 * π * y * ξ : ℝ) : ℂ) * I) * (((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y)) := by
    intro y
    have := (NormedSpace.expSeries_div_hasSum_exp (((-2 * π * y * ξ : ℝ) : ℂ) * I)).mul_right
      (((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y)
    rw [← Complex.exp_eq_exp_ℂ] at this
    exact this
  have hsum := hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    (ae_of_all _ fun y ↦ (summable_pow_div_factorial _).mul_right _) h_int (ae_of_all _ h_lim)
  have hzero : ∀ k : ℕ, ∫ y, F k y = 0 := fun k ↦ by
    have e : ∀ y, F k y = ((((-(√2 * π * ξ)) : ℝ) : ℂ) * I) ^ k / k ! *
        (((exp (-y ^ 2 / 2) * (√2 * y) ^ k : ℝ) : ℂ) * f y) := by
      intro y
      have hs : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, mul_self_sqrt zero_le_two]
        norm_num
      have h1 : (((-2 * π * y * ξ : ℝ) : ℂ) * I) =
          (((-(√2 * π * ξ)) : ℝ) : ℂ) * I * ((√2 * y : ℝ) : ℂ) := by
        push_cast
        linear_combination ((π : ℂ) * ξ * y * I) * hs
      rw [hF]
      dsimp only
      rw [h1, mul_pow]
      push_cast
      ring
    simp_rw [e]
    rw [integral_const_mul, hmom k, mul_zero]
  have hF0 : (fun k ↦ ∫ y, F k y) = fun _ ↦ 0 := funext hzero
  rw [hF0] at hsum
  exact hsum.unique hasSum_zero

/-- A square integrable function which is orthogonal to all Hermite functions vanishes almost
everywhere. -/
theorem ae_eq_zero_of_forall_integral_hermiteFunction_mul_eq_zero {f : ℝ → ℂ} (hf : MemLp f 2)
    (h : ∀ n, ∫ y, (hermiteFunction n y : ℂ) * f y = 0) : f =ᵐ[volume] 0 := by
  have h' : ∀ n, ∫ y, ((exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n) : ℝ) : ℂ) * f y = 0 := by
    intro n
    have hc : (hermiteConst n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hermiteConst_pos n).ne'
    have e : ∀ y, (hermiteFunction n y : ℂ) * f y = (hermiteConst n : ℂ) *
        (((exp (-y ^ 2 / 2) * aeval (√2 * y) (hermite n) : ℝ) : ℂ) * f y) := by
      intro y
      rw [hermiteFunction_eq_mul, Complex.ofReal_mul]
      ring
    have := h n
    simp_rw [e, integral_const_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  have hmom : ∀ k : ℕ, ∫ y, ((exp (-y ^ 2 / 2) * (√2 * y) ^ k : ℝ) : ℂ) * f y = 0 := by
    intro k
    simpa using integral_exp_mul_aeval_X_pow_mul_hermite_mul hf h' k 0
  set g : ℝ → ℂ := fun y ↦ ((exp (-y ^ 2 / 2) : ℝ) : ℂ) * f y with hg
  have hg_meas : AEStronglyMeasurable g :=
    (by fun_prop : Continuous fun y : ℝ ↦ ((exp (-y ^ 2 / 2) : ℝ) : ℂ)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hg2 : MemLp g 2 := hf.mono hg_meas (ae_of_all _ fun y ↦ by
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (by nlinarith [sq_nonneg y])))
  have hg1 : Integrable g := (memLp_exp_neg_sq_div two_pos).ofReal.integrable_mul hf
  have hF0 : 𝓕 g = 0 := funext fun ξ ↦ fourier_exp_mul_eq_zero hf hmom ξ
  have h0 : eLpNorm g 2 volume = 0 := by
    rw [← hg2.eLpNorm_fourier hg1, hF0, eLpNorm_zero]
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h0] with y hy
  have hne : ((exp (-y ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exp_pos _).ne'
  exact (mul_eq_zero.1 hy).resolve_left hne

/-- The span of the Hermite functions is dense in `L²(ℝ)`: its orthogonal complement is
trivial. -/
theorem orthogonal_span_hermiteFunction_eq_bot :
    (Submodule.span ℂ (Set.range fun n ↦ (memLp_ofReal_hermiteFunction n).toLp _))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_forall_integral_hermiteFunction_mul_eq_zero (Lp.memLp f) fun n ↦ ?_
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self n)) hf
  rw [L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [(memLp_ofReal_hermiteFunction n).coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- The Hermite functions form a Hilbert basis of `L²(ℝ)` (with complex scalars). -/
noncomputable def hermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteFunction
    orthogonal_span_hermiteFunction_eq_bot

/-- The `n`-th element of the Hilbert basis `Real.hermiteBasis` is the `n`-th Hermite function. -/
theorem hermiteBasis_apply (n : ℕ) :
    hermiteBasis n = (memLp_ofReal_hermiteFunction n).toLp _ := by
  simp [hermiteBasis]

/-- The `n`-th element of the Hilbert basis `Real.hermiteBasis` is almost everywhere equal to the
`n`-th Hermite function. -/
theorem coeFn_hermiteBasis (n : ℕ) :
    hermiteBasis n =ᵐ[volume] fun y ↦ (hermiteFunction n y : ℂ) := by
  rw [hermiteBasis_apply]
  exact (memLp_ofReal_hermiteFunction n).coeFn_toLp

/-- The coefficients of `f ∈ L²(ℝ)` with respect to the Hilbert basis `Real.hermiteBasis` are the
integrals `∫ φ_n f`. -/
theorem inner_hermiteBasis (n : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (hermiteBasis n) f = ∫ y, (hermiteFunction n y : ℂ) * f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hermiteBasis n] with y hy
  rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-! ### The Hermite functions as Schwartz functions -/

private theorem abs_pow_mul_exp_neg_sq_div_four_le (i : ℕ) (u : ℝ) :
    |u| ^ i * exp (-u ^ 2 / 4) ≤ 1 + 4 ^ i * i ! := by
  have hE : 0 < exp (-u ^ 2 / 4) := exp_pos _
  have h1 : exp (-u ^ 2 / 4) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
  have h2 : |u| ^ i ≤ 1 + (u ^ 2) ^ i := by
    rcases le_total |u| 1 with h | h
    · linarith [pow_le_one₀ (n := i) (abs_nonneg u) h, pow_nonneg (sq_nonneg u) i]
    · have : |u| ^ i ≤ |u| ^ (2 * i) := pow_le_pow_right₀ h (by omega)
      rw [pow_mul, sq_abs] at this
      linarith
  have h3 : (u ^ 2) ^ i * exp (-u ^ 2 / 4) ≤ 4 ^ i * i ! := by
    have h4 := pow_div_factorial_le_exp (u ^ 2 / 4) (by positivity) i
    have h5 : exp (u ^ 2 / 4) * exp (-u ^ 2 / 4) = 1 := by
      rw [← exp_add, ← exp_zero]
      congr 1
      ring
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h4
    calc (u ^ 2) ^ i * exp (-u ^ 2 / 4)
        ≤ exp (u ^ 2 / 4) * (4 ^ i * i !) * exp (-u ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right h4 hE.le
      _ = 4 ^ i * i ! := by linear_combination (4 ^ i * i ! : ℝ) * h5
  calc |u| ^ i * exp (-u ^ 2 / 4) ≤ (1 + (u ^ 2) ^ i) * exp (-u ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h2 hE.le
    _ = exp (-u ^ 2 / 4) + (u ^ 2) ^ i * exp (-u ^ 2 / 4) := by ring
    _ ≤ 1 + 4 ^ i * i ! := add_le_add h1 h3

/-- The functions `e^(-y²/2) q (√2 y)` are bounded. -/
private theorem exists_abs_exp_mul_aeval_le (q : ℤ[X]) :
    ∃ C, ∀ y : ℝ, |exp (-y ^ 2 / 2) * aeval (√2 * y) q| ≤ C := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)| * (1 + 4 ^ i * i !),
    fun y ↦ ?_⟩
  have hE : exp (-y ^ 2 / 2) = exp (-(√2 * y) ^ 2 / 4) := by
    rw [mul_pow, sq_sqrt zero_le_two]
    congr 1
    ring
  calc |exp (-y ^ 2 / 2) * aeval (√2 * y) q|
      = exp (-(√2 * y) ^ 2 / 4) * |aeval (√2 * y) q| := by
        rw [abs_mul, abs_of_pos (exp_pos _), hE]
    _ ≤ exp (-(√2 * y) ^ 2 / 4) *
          ∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)| * |√2 * y| ^ i := by
        gcongr
        rw [aeval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [zsmul_eq_mul, abs_mul, abs_pow]
    _ = ∑ i ∈ Finset.range (q.natDegree + 1),
          |(q.coeff i : ℝ)| * (|√2 * y| ^ i * exp (-(√2 * y) ^ 2 / 4)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)| * (1 + 4 ^ i * i !) := by
        gcongr with i hi
        exact abs_pow_mul_exp_neg_sq_div_four_le i _

/-- The functions `|y|^k e^(-y²/2) q (√2 y)` are bounded. -/
private theorem exists_pow_mul_abs_exp_mul_aeval_le (q : ℤ[X]) (k : ℕ) :
    ∃ C, ∀ y : ℝ, |y| ^ k * |exp (-y ^ 2 / 2) * aeval (√2 * y) q| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_exp_mul_aeval_le (X ^ k * q)
  refine ⟨(√2)⁻¹ ^ k * C, fun y ↦ ?_⟩
  have h2 : (√2)⁻¹ ^ k * |√2| ^ k = 1 := by
    rw [abs_of_pos (sqrt_pos.2 two_pos), ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have e : |y| ^ k * |exp (-y ^ 2 / 2) * aeval (√2 * y) q| =
      (√2)⁻¹ ^ k * |exp (-y ^ 2 / 2) * aeval (√2 * y) (X ^ k * q)| := by
    simp only [map_mul, map_pow, aeval_X, mul_pow, abs_mul, abs_pow]
    linear_combination (-(|y| ^ k * (|exp (-y ^ 2 / 2)| * |aeval (√2 * y) q|))) * h2
  rw [e]
  exact mul_le_mul_of_nonneg_left (hC y) (by positivity)

/-- The operator `q ↦ 2 q' - X q`, which describes the derivative of `e^(-y²/2) q (√2 y)`. -/
private noncomputable def hermiteStep (q : ℤ[X]) : ℤ[X] := 2 * derivative q - X * q

private theorem deriv_exp_mul_aeval (p : ℤ[X]) :
    deriv (fun y ↦ exp (-y ^ 2 / 2) * aeval (√2 * y) p) =
      fun y ↦ (√2)⁻¹ * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermiteStep p)) := by
  funext y
  rw [(hasDerivAt_exp_mul_aeval p y).deriv, hermiteStep]
  simp only [map_sub, map_mul, aeval_X, map_ofNat]
  have hinv : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
  have hs : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  linear_combination (exp (-y ^ 2 / 2) * y * aeval (√2 * y) p -
      exp (-y ^ 2 / 2) * aeval (√2 * y) (derivative p) * √2) * hinv +
    (exp (-y ^ 2 / 2) * aeval (√2 * y) (derivative p) * (√2)⁻¹) * hs

private theorem iteratedDeriv_exp_mul_aeval (m : ℕ) (p : ℤ[X]) :
    iteratedDeriv m (fun y ↦ exp (-y ^ 2 / 2) * aeval (√2 * y) p) =
      fun y ↦ (√2)⁻¹ ^ m * (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermiteStep^[m] p)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field', deriv_exp_mul_aeval]
    funext y
    rw [Function.iterate_succ_apply']
    ring

/-- The `n`-th Hermite function, as a Schwartz function with complex values. -/
noncomputable def hermiteSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) where
  toFun y := hermiteFunction n y
  smooth' := Complex.ofRealCLM.contDiff.comp (contDiff_hermiteFunction n)
  decay' k m := by
    obtain ⟨C, hC⟩ := exists_pow_mul_abs_exp_mul_aeval_le (hermiteStep^[m] (hermite n)) k
    refine ⟨hermiteConst n * (√2)⁻¹ ^ m * C, fun y ↦ ?_⟩
    have hφ : (fun y ↦ (hermiteFunction n y : ℂ)) = Complex.ofRealLI ∘ hermiteFunction n := rfl
    have hd : iteratedDeriv m (hermiteFunction n) y = hermiteConst n * ((√2)⁻¹ ^ m *
        (exp (-y ^ 2 / 2) * aeval (√2 * y) (hermiteStep^[m] (hermite n)))) := by
      rw [hermiteFunction_eq_fun, iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul_aeval]
    rw [hφ, LinearIsometry.norm_iteratedFDeriv_comp_left _
      (contDiff_hermiteFunction (k := ⊤) n).contDiffAt le_top,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (hermiteConst_pos n),
      abs_of_pos (pow_pos (inv_pos.2 (sqrt_pos.2 two_pos)) m)]
    calc |y| ^ k * (hermiteConst n * ((√2)⁻¹ ^ m *
          |exp (-y ^ 2 / 2) * aeval (√2 * y) (hermiteStep^[m] (hermite n))|))
        = hermiteConst n * (√2)⁻¹ ^ m * (|y| ^ k *
          |exp (-y ^ 2 / 2) * aeval (√2 * y) (hermiteStep^[m] (hermite n))|) := by ring
      _ ≤ hermiteConst n * (√2)⁻¹ ^ m * C :=
        mul_le_mul_of_nonneg_left (hC y) (by positivity [hermiteConst_pos n])

/-- The Schwartz function `Real.hermiteSchwartz n` is the `n`-th Hermite function. -/
@[simp]
theorem hermiteSchwartz_apply (n : ℕ) (y : ℝ) : hermiteSchwartz n y = hermiteFunction n y :=
  rfl

/-- The `L²` class of the Schwartz function `Real.hermiteSchwartz n` is the `n`-th element of the
Hilbert basis `Real.hermiteBasis`. -/
theorem toLp_hermiteSchwartz (n : ℕ) : (hermiteSchwartz n).toLp 2 = hermiteBasis n := by
  rw [hermiteBasis_apply]
  rfl

end Real
