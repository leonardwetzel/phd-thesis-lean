/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.SecondMainResult.BandGapIntegral

/-!
# The index sets in the proof of the upper bound (thesis, equations (5.31) to (5.33))

The proof of Lemma 5.2.1 of the thesis splits the pairs `(n, m)` of natural numbers, which label
the integrals `𝒳_{n,m}(l)` over a band `I_n` and a gap `J_m`, into three sets: the diagonal part
`𝒟`, the part `𝒩` near the diagonal and the part `𝒜` far away from the diagonal.

## Main definitions

* `EnhancedAreaLaws.diagPairs`: the pairs `(n, m)` with `m = n` or `m = n - 1`, see (5.31).
* `EnhancedAreaLaws.nearPairs α`: the pairs with `m ≤ n + n ^ α` and `n ≤ m + m ^ α + 1` which
  are not diagonal, see (5.32).
* `EnhancedAreaLaws.farPairs α`: the pairs with `m > n + n ^ α` or `n > m + m ^ α + 1`, see (5.33).
* `EnhancedAreaLaws.areaLawGrowth α l`: the order of growth `l ^ (1 / (1 - α)) * log l` for
  `α < 1 / 2` and `l ^ 2` for `1 / 2 ≤ α` of Theorem 3.2.2.

## Main statements

* `EnhancedAreaLaws.diagPairs_union_nearPairs_union_farPairs`: the three sets cover `ℕ × ℕ`.
* `EnhancedAreaLaws.tsum_bandGapIntegral_eq_add`: the sum of `𝒳_{n,m}(l)` over all pairs of
  natural numbers is the sum of the contributions of the three sets.

## Implementation notes

The pair `(0, -1)` of the set `𝒟` of the thesis does not consist of natural numbers and is
treated separately.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EnhancedAreaLaws

/-- The diagonal pairs `(n, m)`, `m = n` or `m = n - 1`, of equation (5.31): the band `I_n` and
the gap `J_m` touch. -/
def diagPairs : Set (ℕ × ℕ) := {p | p.2 = p.1 ∨ p.2 + 1 = p.1}

/-- The pairs `(n, m)` far away from the diagonal, equation (5.33): `m > n + n ^ α` or
`n > m + m ^ α + 1`. -/
def farPairs (α : ℝ) : Set (ℕ × ℕ) :=
  {p | (p.1 : ℝ) + (p.1 : ℝ) ^ α < p.2 ∨ (p.2 : ℝ) + (p.2 : ℝ) ^ α + 1 < p.1}

/-- The pairs `(n, m)` near the diagonal, equation (5.32): `m ≤ n + n ^ α` and
`n ≤ m + m ^ α + 1`, but not `m = n` or `m = n - 1`. -/
def nearPairs (α : ℝ) : Set (ℕ × ℕ) :=
  {p | (p.2 : ℝ) ≤ p.1 + (p.1 : ℝ) ^ α ∧ (p.1 : ℝ) ≤ p.2 + (p.2 : ℝ) ^ α + 1} \ diagPairs

/-- The order of growth in Theorem 3.2.2: `l ^ (1 / (1 - α)) * log l` for `α < 1 / 2` and `l ^ 2`
for `1 / 2 ≤ α`. -/
noncomputable def areaLawGrowth (α l : ℝ) : ℝ :=
  if α < 1 / 2 then l ^ (1 / (1 - α)) * Real.log l else l ^ 2

theorem mem_diagPairs {p : ℕ × ℕ} : p ∈ diagPairs ↔ p.2 = p.1 ∨ p.2 + 1 = p.1 :=
  Iff.rfl

theorem mem_farPairs {α : ℝ} {p : ℕ × ℕ} :
    p ∈ farPairs α ↔ (p.1 : ℝ) + (p.1 : ℝ) ^ α < p.2 ∨ (p.2 : ℝ) + (p.2 : ℝ) ^ α + 1 < p.1 :=
  Iff.rfl

theorem mem_nearPairs {α : ℝ} {p : ℕ × ℕ} :
    p ∈ nearPairs α ↔ ((p.2 : ℝ) ≤ p.1 + (p.1 : ℝ) ^ α ∧ (p.1 : ℝ) ≤ p.2 + (p.2 : ℝ) ^ α + 1) ∧
      ¬(p.2 = p.1 ∨ p.2 + 1 = p.1) :=
  Iff.rfl

/-- Diagonal pairs are not far away from the diagonal. -/
theorem disjoint_diagPairs_farPairs (α : ℝ) : Disjoint diagPairs (farPairs α) := by
  rw [Set.disjoint_left]
  rintro ⟨n, m⟩ hd hf
  simp only [mem_diagPairs, mem_farPairs] at hd hf
  obtain rfl | rfl := hd
  · have h1 : (0 : ℝ) ≤ (m : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg m) α
    obtain h | h := hf <;> linarith
  · have h1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) α
    have h2 : (0 : ℝ) ≤ (m : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg m) α
    obtain h | h := hf
    · push_cast at h h1
      linarith
    · push_cast at h
      linarith

theorem disjoint_nearPairs_farPairs (α : ℝ) : Disjoint (nearPairs α) (farPairs α) := by
  rw [Set.disjoint_left]
  rintro p hn hf
  simp only [mem_nearPairs, mem_farPairs] at hn hf
  obtain h | h := hf
  · exact absurd hn.1.1 (not_le.2 h)
  · exact absurd hn.1.2 (not_le.2 h)

theorem disjoint_diagPairs_nearPairs (α : ℝ) : Disjoint diagPairs (nearPairs α) :=
  Set.disjoint_right.2 fun _ h ↦ h.2

/-- Every pair of natural numbers is diagonal, near the diagonal or far away from the
diagonal. -/
theorem diagPairs_union_nearPairs_union_farPairs (α : ℝ) :
    diagPairs ∪ nearPairs α ∪ farPairs α = univ := by
  ext p
  simp only [mem_union, mem_diagPairs, mem_nearPairs, mem_farPairs, mem_univ, iff_true]
  by_cases hd : p.2 = p.1 ∨ p.2 + 1 = p.1
  · exact Or.inl (Or.inl hd)
  by_cases h1 : (p.1 : ℝ) + (p.1 : ℝ) ^ α < p.2
  · exact Or.inr (Or.inl h1)
  by_cases h2 : (p.2 : ℝ) + (p.2 : ℝ) ^ α + 1 < p.1
  · exact Or.inr (Or.inr h2)
  · exact Or.inl (Or.inr ⟨⟨not_lt.1 h1, not_lt.1 h2⟩, hd⟩)

/-- A sum over all pairs of natural numbers is the sum of the contributions of the diagonal
pairs, of the pairs near the diagonal and of the pairs far away from the diagonal. -/
theorem tsum_eq_tsum_indicator_add (α : ℝ) (f : ℕ × ℕ → ℝ≥0∞) :
    ∑' p, f p = ∑' p, diagPairs.indicator f p + ∑' p, (nearPairs α).indicator f p +
      ∑' p, (farPairs α).indicator f p := by
  rw [← tsum_add, ← tsum_add]
  refine tsum_congr fun p ↦ ?_
  have h := diagPairs_union_nearPairs_union_farPairs α
  have hp : p ∈ diagPairs ∪ nearPairs α ∪ farPairs α := h ▸ mem_univ p
  by_cases hd : p ∈ diagPairs
  · rw [indicator_of_mem hd,
      indicator_of_notMem (Set.disjoint_left.1 (disjoint_diagPairs_nearPairs α) hd),
      indicator_of_notMem (Set.disjoint_left.1 (disjoint_diagPairs_farPairs α) hd), add_zero,
      add_zero]
  by_cases hn : p ∈ nearPairs α
  · rw [indicator_of_notMem hd, indicator_of_mem hn,
      indicator_of_notMem (Set.disjoint_left.1 (disjoint_nearPairs_farPairs α) hn), zero_add,
      add_zero]
  · have hf : p ∈ farPairs α := by
      rcases hp with (h | h) | h
      · exact absurd h hd
      · exact absurd h hn
      · exact h
    rw [indicator_of_notMem hd, indicator_of_notMem hn, indicator_of_mem hf, zero_add, zero_add]

/-- The sum of `𝒳_{n,m}(l)` over all pairs of natural numbers, split according to the three index
sets. -/
theorem tsum_bandGapIntegral_eq_add (α l : ℝ) :
    ∑' p : ℕ × ℕ, bandGapIntegral α l p.1 p.2 =
      ∑' p : ℕ × ℕ, diagPairs.indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p +
        ∑' p : ℕ × ℕ, (nearPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p +
          ∑' p : ℕ × ℕ, (farPairs α).indicator (fun p ↦ bandGapIntegral α l p.1 p.2) p :=
  tsum_eq_tsum_indicator_add α _

end EnhancedAreaLaws
