/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.MainResults.TestFunctions

/-!
# The polynomial test functions `s_J` and `a_J` (thesis, equations (4.9) and (4.150))

The first main result is proved first for the polynomials `s_J(λ) = (λ (1 - λ)) ^ J` and
`a_J(λ) = λ s_J(λ)`, `J ≥ 1`. These polynomials span the space of all polynomials which vanish at
`0` and at `1`, see equation (4.150) of the thesis.

## Main definitions

* `EnhancedAreaLaws.symmPoly J`, `EnhancedAreaLaws.asymmPoly J`: the polynomials `s_J` and `a_J`.

## Main statements

* `EnhancedAreaLaws.mem_span_symmPoly_asymmPoly`: equation (4.150), every polynomial vanishing at
  `0` and `1` is a linear combination of the polynomials `s_J`, `a_J` with `J ≥ 1`.
* `EnhancedAreaLaws.induction_on_symmPoly_asymmPoly`: the corresponding induction principle.
-/

@[expose] public section

open Polynomial

namespace EnhancedAreaLaws

/-- The polynomial `s_J(λ) = (λ (1 - λ)) ^ J` of equation (4.9) of the thesis. -/
noncomputable def symmPoly (J : ℕ) : ℝ[X] := (X * (1 - X)) ^ J

/-- The polynomial `a_J(λ) = λ s_J(λ)` of equation (4.9) of the thesis. -/
noncomputable def asymmPoly (J : ℕ) : ℝ[X] := X * symmPoly J

@[simp]
theorem eval_symmPoly (J : ℕ) (t : ℝ) : (symmPoly J).eval t = (t * (1 - t)) ^ J := by
  simp [symmPoly]

@[simp]
theorem eval_asymmPoly (J : ℕ) (t : ℝ) : (asymmPoly J).eval t = t * (t * (1 - t)) ^ J := by
  simp [asymmPoly]

theorem symmPoly_one_mul_symmPoly (J : ℕ) : symmPoly 1 * symmPoly J = symmPoly (J + 1) := by
  rw [symmPoly, symmPoly, symmPoly, pow_one, pow_succ']

theorem symmPoly_one_mul_asymmPoly (J : ℕ) : symmPoly 1 * asymmPoly J = asymmPoly (J + 1) := by
  rw [asymmPoly, asymmPoly, ← symmPoly_one_mul_symmPoly J]
  ring

private theorem one_sub_X_eq : (1 - X : ℝ[X]) = -(X - C 1) := by
  simp

theorem degree_symmPoly (J : ℕ) : (symmPoly J).degree = (2 * J : ℕ) := by
  rw [symmPoly, degree_pow, degree_mul, degree_X, one_sub_X_eq, degree_neg, degree_X_sub_C]
  norm_num
  ring

theorem leadingCoeff_symmPoly (J : ℕ) : (symmPoly J).leadingCoeff = (-1) ^ J := by
  rw [symmPoly, leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_X, one_sub_X_eq,
    leadingCoeff_neg, leadingCoeff_X_sub_C, one_mul]

theorem degree_asymmPoly (J : ℕ) : (asymmPoly J).degree = (2 * J + 1 : ℕ) := by
  rw [asymmPoly, degree_mul, degree_X, degree_symmPoly]
  norm_num
  ring

theorem leadingCoeff_asymmPoly (J : ℕ) : (asymmPoly J).leadingCoeff = (-1) ^ J := by
  rw [asymmPoly, leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_symmPoly]

/-- The sequence `s_0, a_0, s_1, a_1, …`, which contains exactly one polynomial of each degree. -/
noncomputable def symmAsymmSequence : Polynomial.Sequence ℝ where
  elems' n := if Even n then symmPoly (n / 2) else asymmPoly (n / 2)
  degree_eq' n := by
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [degree_symmPoly]
      congr 1
      omega
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp h
      rw [degree_asymmPoly]
      congr 1
      omega

theorem symmAsymmSequence_apply (n : ℕ) :
    symmAsymmSequence n = if Even n then symmPoly (n / 2) else asymmPoly (n / 2) :=
  rfl

theorem isUnit_leadingCoeff_symmAsymmSequence (n : ℕ) :
    IsUnit (symmAsymmSequence n).leadingCoeff := by
  rw [symmAsymmSequence_apply]
  split_ifs <;> simp [leadingCoeff_symmPoly, leadingCoeff_asymmPoly]

/-- The polynomials `s_0, a_0, s_1, a_1, …` span the space of all polynomials. -/
theorem span_range_symmAsymmSequence :
    Submodule.span ℝ (Set.range symmAsymmSequence) = ⊤ :=
  symmAsymmSequence.span isUnit_leadingCoeff_symmAsymmSequence

theorem symmPoly_one_mul_symmAsymmSequence (n : ℕ) :
    symmPoly 1 * symmAsymmSequence n =
      if Even n then symmPoly (n / 2 + 1) else asymmPoly (n / 2 + 1) := by
  rw [symmAsymmSequence_apply]
  split_ifs
  · exact symmPoly_one_mul_symmPoly _
  · exact symmPoly_one_mul_asymmPoly _

/-- A polynomial which vanishes at `0` and at `1` is divisible by `s_1 = X (1 - X)`. -/
theorem exists_eq_symmPoly_one_mul {p : ℝ[X]} (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) :
    ∃ q : ℝ[X], p = symmPoly 1 * q := by
  have h0 : (X : ℝ[X]) ∣ p := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  have h1 : (X - C 1 : ℝ[X]) ∣ p := dvd_iff_isRoot.mpr hp₁
  have hcop : IsCoprime (X : ℝ[X]) (X - C 1) := by
    refine ⟨1, -1, ?_⟩
    simp
  have h2 : symmPoly 1 = -(X * (X - C 1)) := by
    rw [symmPoly, pow_one, one_sub_X_eq, mul_neg]
  rw [h2]
  exact (neg_dvd.mpr (hcop.mul_dvd h0 h1))

/-- **Equation (4.150)**: every polynomial which vanishes at `0` and at `1` is a linear combination
of the polynomials `s_J` and `a_J`, `J ≥ 1`. -/
theorem mem_span_symmPoly_asymmPoly {p : ℝ[X]} (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) :
    p ∈ Submodule.span ℝ
      (Set.range (fun J : ℕ ↦ symmPoly (J + 1)) ∪ Set.range fun J : ℕ ↦ asymmPoly (J + 1)) := by
  obtain ⟨q, rfl⟩ := exists_eq_symmPoly_one_mul hp₀ hp₁
  -- `q` is a linear combination of the polynomials `s_J`, `a_J`, `J ≥ 0`
  have hq : q ∈ Submodule.span ℝ (Set.range symmAsymmSequence) := by
    rw [span_range_symmAsymmSequence]
    exact Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem (f := LinearMap.mulLeft ℝ (symmPoly 1)) hq
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [LinearMap.mulLeft_apply, symmAsymmSequence_apply]
  split_ifs
  · exact Or.inl ⟨n / 2, (symmPoly_one_mul_symmPoly _).symm⟩
  · exact Or.inr ⟨n / 2, (symmPoly_one_mul_asymmPoly _).symm⟩

/-- An induction principle for polynomials vanishing at `0` and `1`: a property which holds for
the polynomials `s_J` and `a_J`, `J ≥ 1`, and is preserved under linear combinations holds for all
polynomials vanishing at `0` and `1`. -/
theorem induction_on_symmPoly_asymmPoly {P : ℝ[X] → Prop} (zero : P 0)
    (add : ∀ p q, P p → P q → P (p + q)) (smul : ∀ (c : ℝ) (p), P p → P (c • p))
    (symm : ∀ J, J ≠ 0 → P (symmPoly J)) (asymm : ∀ J, J ≠ 0 → P (asymmPoly J)) {p : ℝ[X]}
    (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 0) : P p := by
  refine Submodule.span_induction (p := fun p _ ↦ P p) ?_ zero (fun p q _ _ ↦ add p q)
    (fun c p _ ↦ smul c p) (mem_span_symmPoly_asymmPoly hp₀ hp₁)
  rintro _ (⟨J, rfl⟩ | ⟨J, rfl⟩)
  · exact symm _ J.succ_ne_zero
  · exact asymm _ J.succ_ne_zero

end EnhancedAreaLaws
