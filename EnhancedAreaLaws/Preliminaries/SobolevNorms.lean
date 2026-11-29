/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Fractional Sobolev norms and lattice quasi-norms (thesis, Section 2.2.4)

This file defines the function (quasi-)norms which enter the Schatten class estimates of
Lemma 2.2.3 and Lemma 2.2.4 of the thesis.

## Main definitions

* `EnhancedAreaLaws.slobodeckijSeminorm σ I u`: the Sobolev-Slobodeckij seminorm `[u]_{H^σ(I)}` of
  equation (2.51).
* `EnhancedAreaLaws.sobolevNormNat m I u`: the Sobolev norm `‖u‖_{H^m(I)}` of equation (2.50).
* `EnhancedAreaLaws.sobolevNorm s I u`: the Sobolev norm `‖u‖_{H^s(I)}` of arbitrary order
  `s ≥ 0`; for non-integer `s` it is the fractional Sobolev norm of equation (2.52).
* `EnhancedAreaLaws.latticeNorm δ h`: the lattice (Birman-Solomyak) quasi-norm `‖h‖_{2,δ}` of
  equation (2.60).

## Implementation notes

All quantities take values in `ℝ≥0∞`; a function belongs to the corresponding space if the value
is finite.

The Sobolev norms are defined through the classical iterated derivatives `iteratedDeriv j u` of a
function `u : ℝ → ℂ`. They therefore agree with the Sobolev norms of the thesis, which are defined
through weak derivatives on the interval `I`, only for functions which are `m` times continuously
differentiable in a neighbourhood of `I` (`m = ⌊s⌋`). This covers the smooth integral kernels to
which the norms are applied in Chapter 4.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

namespace EnhancedAreaLaws

/-- The Sobolev-Slobodeckij seminorm `[u]_{H^σ(I)}` of equation (2.51):
`[u]² = ∫_I ∫_I |u x - u y|² / |x - y|^(1 + 2σ) dx dy`. -/
noncomputable def slobodeckijSeminorm (σ : ℝ) (I : Set ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ x in I, ∫⁻ y in I, ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ (1 + 2 * σ)) ^ (1 / 2 : ℝ)

/-- The Sobolev norm `‖u‖_{H^m(I)}` of equation (2.50), `‖u‖² = ∑ j ≤ m, ‖u^(j)‖²_{L²(I)}`, for
functions which are `m` times continuously differentiable near `I`. -/
noncomputable def sobolevNormNat (m : ℕ) (I : Set ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (m + 1), ∫⁻ x in I, ‖iteratedDeriv j u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- The Sobolev norm `‖u‖_{H^s(I)}` of order `s ≥ 0`, for functions which are `⌊s⌋` times
continuously differentiable near `I`. For integer `s` this is the norm (2.50), and for non-integer
`s` it is the fractional Sobolev norm of equation (2.52),
`‖u‖²_{H^s} = ‖u‖²_{H^m} + [u^(m)]²_{H^(s - m)}` with `m = ⌊s⌋`. -/
noncomputable def sobolevNorm (s : ℝ) (I : Set ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  if (⌊s⌋₊ : ℝ) = s then sobolevNormNat ⌊s⌋₊ I u
  else (sobolevNormNat ⌊s⌋₊ I u ^ 2 +
    slobodeckijSeminorm (s - ⌊s⌋₊) I (iteratedDeriv ⌊s⌋₊ u) ^ 2) ^ (1 / 2 : ℝ)

@[simp]
theorem sobolevNorm_natCast (m : ℕ) (I : Set ℝ) (u : ℝ → ℂ) :
    sobolevNorm m I u = sobolevNormNat m I u := by
  simp [sobolevNorm]

/-- The lattice quasi-norm (Birman-Solomyak quasi-norm) `‖h‖_{2,δ}` of equation (2.60):
`‖h‖_{2,δ} = (∑ n : ℤ, (∫ x in [n - 1/2, n + 1/2], |h x|²) ^ (δ / 2)) ^ (1 / δ)`. -/
noncomputable def latticeNorm (δ : ℝ) (h : ℝ → ℂ) : ℝ≥0∞ :=
  (∑' n : ℤ, (∫⁻ x in Icc (n - 1 / 2 : ℝ) (n + 1 / 2), ‖h x‖ₑ ^ 2) ^ (δ / 2)) ^ (1 / δ)

@[simp]
theorem slobodeckijSeminorm_zero (σ : ℝ) (I : Set ℝ) : slobodeckijSeminorm σ I 0 = 0 := by
  simp [slobodeckijSeminorm]

/-- The Sobolev-Slobodeckij seminorm is monotone in the domain. -/
theorem slobodeckijSeminorm_mono (σ : ℝ) {I J : Set ℝ} (h : I ⊆ J) (u : ℝ → ℂ) :
    slobodeckijSeminorm σ I u ≤ slobodeckijSeminorm σ J u := by
  unfold slobodeckijSeminorm
  gcongr

/-- The Sobolev norm `‖u‖_{H^m(I)}` is monotone in the order `m`. -/
theorem sobolevNormNat_mono {m n : ℕ} (h : m ≤ n) (I : Set ℝ) (u : ℝ → ℂ) :
    sobolevNormNat m I u ≤ sobolevNormNat n I u := by
  unfold sobolevNormNat
  gcongr

/-- The norm of `H^0(I)` is the norm of `L²(I)`. -/
theorem sobolevNormNat_zero (I : Set ℝ) (u : ℝ → ℂ) :
    sobolevNormNat 0 I u = (∫⁻ x in I, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  simp [sobolevNormNat]

@[simp]
theorem latticeNorm_zero {δ : ℝ} (hδ : 0 < δ) : latticeNorm δ 0 = 0 := by
  simp [latticeNorm, ENNReal.zero_rpow_of_pos, hδ, half_pos hδ]

/-- The lattice quasi-norm is monotone with respect to the pointwise order of moduli. -/
theorem latticeNorm_mono {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    latticeNorm δ f ≤ latticeNorm δ g := by
  unfold latticeNorm
  gcongr with n x
  exact eNorm_le_iff_norm_le.mpr (h x)

end EnhancedAreaLaws
