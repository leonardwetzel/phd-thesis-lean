/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.LeftConvolution

/-!
# A Schatten class estimate of Sobolev for pseudo-differential operators (thesis, Lemma 4.3.3)

The proof of Lemma 4.3.3 of the thesis uses an estimate of A. V. Sobolev for the Schatten
quasi-norms of the operators `χ_Λ Op_α(a) P_{Ω,α} (1 - χ_Λ)`, where
`(Op_α(a) u) (x) = (α / 2π) ∫ ∫ exp (i α (x - y) ξ) a (x, ξ) u (y) dy dξ` is the pseudo-differential
operator with the symbol `a`, `P_{Ω,α} = Op_α(χ_Ω)`, and `Λ` and `Ω` are half-lines
([Sob14, Theorem 4.6] in dimension `d = 1`).

This file contains this estimate as a proposition, in the special case of symbols of product form
`a (x, ξ) = φ x * χ ξ`, which is the case used in the thesis. It is *not* proved here, and it is
not assumed as an axiom: a result which depends on it takes it as a hypothesis.

For a product symbol, `Op_α(a) P_{Ω,α}` is the integral operator with the kernel
`(x, y) ↦ φ x * h (x - y)`, where `h q = (α / 2π) ∫ ξ in Ω, χ ξ * exp (i α q ξ)`.

## Main definitions

* `EnhancedAreaLaws.multiplierKernel α Ω χ`: the function `h` above.
* `EnhancedAreaLaws.symbolNorm n ℓ φ`: the norm `max_{k ≤ n} sup_x ℓ ^ k |φ^(k) (x)|`; for a
  product symbol, the norm `N^{(n,m)}(a; ℓ, ρ)` of [Sob14, (3.1)] is
  `symbolNorm n ℓ φ * symbolNorm m ρ χ`.
* `EnhancedAreaLaws.SobolevSchattenBound`: the statement of the estimate.

## Implementation notes

In [Sob14, Theorem 4.6] the numbers of derivatives are `n = ⌊1 / q⌋ + 1` in the first and
`m = ⌊2 / q⌋ + 1` in the second variable (for `d = 1`). The thesis works with `⌈1 / q⌉ + 1` and
`⌈2 / q⌉ + 1`, and so does the statement below; since the symbol norms increase with the number
of derivatives, this statement follows from the one of [Sob14].

## References

* [Sob14] A. V. Sobolev, *On the Schatten-von Neumann properties of some pseudo-differential
  operators*, J. Funct. Anal. 266 (2014), 5886-5911, Theorem 4.6.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace EnhancedAreaLaws

/-- The convolution kernel `h q = (α / 2π) ∫ ξ in Ω, χ ξ * exp (i α q ξ)` of the operator
`Op_α(χ) P_{Ω,α}`, the Fourier multiplier with the symbol `χ * 1_Ω` in the scaling of
[Sob14]. -/
noncomputable def multiplierKernel (α : ℝ) (Ω : Set ℝ) (χ : ℝ → ℂ) (q : ℝ) : ℂ :=
  ((α / (2 * π) : ℝ) : ℂ) * ∫ ξ in Ω, χ ξ * Complex.exp (Complex.I * (α * q * ξ))

/-- The symbol norm `max_{k ≤ n} sup_x ℓ ^ k |φ^(k) (x)|` of a function of one variable, with
the scaling parameter `ℓ`, see [Sob14, (3.1)]. -/
noncomputable def symbolNorm (n : ℕ) (ℓ : ℝ) (φ : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ k ∈ Finset.range (n + 1), ⨆ x : ℝ, ENNReal.ofReal (ℓ ^ k) * ‖iteratedDeriv k φ x‖ₑ

/-- **[Sob14, Theorem 4.6]** (statement) in dimension `d = 1`, for symbols of product form
`a (x, ξ) = φ x * χ ξ`: for every `q ∈ (0, 1]` there is a constant `C` such that
`‖χ_Λ Op_α(a) P_{Ω,α} (1 - χ_Λ)‖_q ≤ C (log (α ℓ ρ)) ^ (1 / q) N(a; ℓ, ρ)` whenever `Λ` and `Ω`
are half-lines `(-∞, 0)` or `(0, ∞)`, the supports of `φ` and `χ` are contained in balls of
radii `ℓ` and `ρ`, and `α ℓ ρ ≥ 2`. -/
def SobolevSchattenBound : Prop :=
  ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ C : ℝ≥0, ∀ (α ℓ ρ u μ : ℝ) (φ χ : ℝ → ℂ), 0 < ℓ → 0 < ρ →
    2 ≤ α * ℓ * ρ → ContDiff ℝ (⌈1 / q⌉₊ + 1 : ℕ) φ → ContDiff ℝ (⌈2 / q⌉₊ + 1 : ℕ) χ →
    tsupport φ ⊆ Metric.ball u ℓ → tsupport χ ⊆ Metric.ball μ ρ →
    ∀ (Λ Ω : Set ℝ) (hΛ : MeasurableSet Λ), (Λ = Iio 0 ∨ Λ = Ioi 0) → (Ω = Iio 0 ∨ Ω = Ioi 0) →
    ∀ (hφ : MemLp φ 2 volume) (hh : MemLp (multiplierKernel α Ω χ) 2 volume),
      (Lp.indicatorCLM ℂ 2 volume hΛ ∘L leftConvolutionOperator hφ hh ∘L
          Lp.indicatorCLM ℂ 2 volume hΛ.compl).eSchattenNorm (ENNReal.ofReal q) ≤
        C * ENNReal.ofReal (Real.log (α * ℓ * ρ)) ^ (1 / q) * symbolNorm (⌈1 / q⌉₊ + 1) ℓ φ *
          symbolNorm (⌈2 / q⌉₊ + 1) ρ χ

end EnhancedAreaLaws
