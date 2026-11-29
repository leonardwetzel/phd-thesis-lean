/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.Polynomials
public import EnhancedAreaLaws.FirstMainResult.Reduction

/-!
# Statements of Theorem 4.2.1 and Theorem 4.3.1

The proof of the first main result rests on two theorems about the operator `T_l` on `L²(ℝ)`:
Theorem 4.2.1, the asymptotics of `tr p(1_Γ T_l 1_Γ)` for the polynomials `p = s_J` and `p = a_J`,
and Theorem 4.3.1, a bound on the Schatten quasi-norms of `1_Γ T_l 1_{Γᶜ}`. This file contains the
statements of these two theorems as propositions. Theorem 4.2.1 is proved in
`EnhancedAreaLaws.FirstMainResult.PolynomialAsymptotics` and Theorem 4.3.1 in
`EnhancedAreaLaws.FirstMainResult.SchattenBound`, in both cases from the results which the thesis
cites from the literature.

Both statements are formulated for the dilated set `βΓ`, `β > 0`, in place of `Γ`. The thesis
proves the theorems for `β = 1` and notes in Section 4.5 that the proofs carry over to `βΓ`; the
general case `β = κ / √B` is needed for Theorem 3.1.1. The coefficient of the leading term is
`I(p) / β`, see equations (4.182)–(4.186).

## Main definitions

* `EnhancedAreaLaws.PolynomialAsymptotics β`: the statement of Theorem 4.2.1 for `βΓ`.
* `EnhancedAreaLaws.SchattenBound β`: the statement of Theorem 4.3.1 for `βΓ`.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Polynomial
open scoped ENNReal NNReal

namespace EnhancedAreaLaws

/-- **Theorem 4.2.1** (statement), for the set `βΓ`: for `p = s_J` and `p = a_J`, `J ≥ 1`,
`tr p(1_{βΓ} T_l 1_{βΓ}) = (I(p) / β) l log l + o(l log l)` as `l → ∞`. Here `B = 1`. -/
def PolynomialAsymptotics (β : ℝ) : Prop :=
  ∀ J : ℕ, J ≠ 0 →
    ((fun l : ℝ ↦ (bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
        l).eigenvalueSum (fun t ↦ (symmPoly J).eval t) -
      (asymptoticCoeff fun t ↦ (((symmPoly J).eval t : ℝ) : ℂ)).re * (l * Real.log l / β))
        =o[atTop] fun l : ℝ ↦ l * Real.log l) ∧
    ((fun l : ℝ ↦ (bandOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
        l).eigenvalueSum (fun t ↦ (asymmPoly J).eval t) -
      (asymptoticCoeff fun t ↦ (((asymmPoly J).eval t : ℝ) : ℂ)).re * (l * Real.log l / β))
        =o[atTop] fun l : ℝ ↦ l * Real.log l)

/-- **Theorem 4.3.1** (statement), for the set `βΓ`: for every `q ∈ (0, 1)` there is a constant
`C` such that `‖1_{(βΓ)ᶜ} T_l 1_{βΓ}‖_q ^ q ≤ C l log l` for all `l ≥ 2`. Here `B = 1`. The
operator `1_{(βΓ)ᶜ} T_l 1_{βΓ}` is the adjoint of the operator `1_{βΓ} T_l 1_{(βΓ)ᶜ}` of the
thesis and has the same Schatten norms. -/
def SchattenBound (β : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∃ C : ℝ≥0, ∀ l : ℝ, 2 ≤ l →
    (bandBoundaryOperator one_pos (measurableSet_dilate β measurableSet_bandSet)
      l).eSchattenNorm (ENNReal.ofReal q) ^ q ≤ C * ENNReal.ofReal (l * Real.log l)

end EnhancedAreaLaws
