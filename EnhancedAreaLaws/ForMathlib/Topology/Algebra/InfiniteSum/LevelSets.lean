/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Sums over families with the same distribution

Two families `a : α → ℝ≥0` and `μ : β → ℝ≥0` are *equidistributed* if for every threshold `t > 0`
the level sets `{x | t < a x}` and `{y | t < μ y}` have the same (finite) cardinality. Such
families are rearrangements of each other on their supports, so `∑' x, f (a x) = ∑' y, f (μ y)`
for every `f : ℝ≥0 → ℝ≥0∞` with `f 0 = 0`.

The point of this formulation is that no bijection between the supports needs to be constructed.
It is used to identify the approximation numbers of a compact operator, which form an antitone
sequence, with the unordered family of singular values obtained from an eigenbasis.

## Main statements

* `ENNReal.tsum_comp_eq_tsum_encard_mul`: summation along the fibers of a map.
* `ENNReal.tsum_comp_eq_of_encard_setOf_lt_eq`: equidistributed families have the same sums.
-/

public section

open scoped NNReal ENNReal

namespace ENNReal

variable {α β γ : Type*}

/-- A sum of the form `∑' x, f (a x)` can be computed by counting the fibers of `a`. -/
theorem tsum_comp_eq_tsum_encard_mul (a : α → γ) (f : γ → ℝ≥0∞) :
    ∑' x, f (a x) = ∑' v, (a ⁻¹' {v}).encard * f v := by
  rw [← tsum_fiberwise (fun x ↦ f (a x)) a]
  refine tsum_congr fun v ↦ ?_
  have h : ∀ x : a ⁻¹' {v}, f (a x) = f v := fun x ↦ congrArg f x.property
  rw [tsum_congr h, tsum_set_const]

/-- If only finitely many values of `a` exceed `v / 2`, then there is a threshold `t < v` such that
every value of `a` exceeding `t` is at least `v`. -/
private theorem exists_lt_forall_lt_imp_le {a : α → ℝ≥0} {v : ℝ≥0} (hv : 0 < v)
    (hfin : {x | v / 2 < a x}.Finite) : ∃ t, v / 2 ≤ t ∧ t < v ∧ ∀ x, t < a x → v ≤ a x := by
  classical
  let B : Finset ℝ≥0 := insert (v / 2) ((hfin.toFinset.image a).filter (· < v))
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B.max' hB, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, fun x hx ↦ ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact NNReal.half_lt_self hv.ne'
    · exact (Finset.mem_filter.mp hy).2
  · by_contra! hxv
    have hx' : v / 2 < a x := (Finset.le_max' _ _ (Finset.mem_insert_self _ _)).trans_lt hx
    have hmem : a x ∈ B :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem a (hfin.mem_toFinset.mpr hx'), hxv⟩)
    exact (Finset.le_max' _ _ hmem).not_gt hx

/-- Two families of nonnegative reals with the same finite number of values above every positive
threshold have the same fiber cardinalities over every positive value. -/
theorem encard_preimage_singleton_eq_of_encard_setOf_lt_eq {a : α → ℝ≥0} {μ : β → ℝ≥0}
    (hfin : ∀ t, 0 < t → {x | t < a x}.Finite)
    (h : ∀ t, 0 < t → {x | t < a x}.encard = {y | t < μ y}.encard) {v : ℝ≥0} (hv : v ≠ 0) :
    (a ⁻¹' {v}).encard = (μ ⁻¹' {v}).encard := by
  have hv' : 0 < v := pos_iff_ne_zero.mpr hv
  have hfin' : ∀ t, 0 < t → {y | t < μ y}.Finite := fun t ht ↦ by
    rw [← Set.encard_lt_top_iff, ← h t ht, Set.encard_lt_top_iff]
    exact hfin t ht
  obtain ⟨t₁, ht₁, ht₁v, h₁⟩ := exists_lt_forall_lt_imp_le hv' (hfin _ (half_pos hv'))
  obtain ⟨t₂, ht₂, ht₂v, h₂⟩ := exists_lt_forall_lt_imp_le hv' (hfin' _ (half_pos hv'))
  have ht : 0 < max t₁ t₂ := (half_pos hv').trans_le (ht₁.trans (le_max_left _ _))
  have htv : max t₁ t₂ < v := max_lt ht₁v ht₂v
  have ha : {x | v ≤ a x} = {x | max t₁ t₂ < a x} :=
    Set.ext fun x ↦ ⟨fun hx ↦ htv.trans_le hx, fun hx ↦ h₁ x ((le_max_left _ _).trans_lt hx)⟩
  have hμ : {y | v ≤ μ y} = {y | max t₁ t₂ < μ y} :=
    Set.ext fun y ↦ ⟨fun hy ↦ htv.trans_le hy, fun hy ↦ h₂ y ((le_max_right _ _).trans_lt hy)⟩
  have hle : {x | v ≤ a x}.encard = {y | v ≤ μ y}.encard := by rw [ha, hμ, h _ ht]
  have ha' : {x | v ≤ a x} = a ⁻¹' {v} ∪ {x | v < a x} := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  have hμ' : {y | v ≤ μ y} = μ ⁻¹' {v} ∪ {y | v < μ y} := by
    ext y
    simp [le_iff_eq_or_lt, eq_comm]
  have hda : Disjoint (a ⁻¹' {v}) {x | v < a x} :=
    Set.disjoint_left.mpr fun x (hx : a x = v) (hx' : v < a x) ↦ hx'.ne' hx
  have hdμ : Disjoint (μ ⁻¹' {v}) {y | v < μ y} :=
    Set.disjoint_left.mpr fun y (hy : μ y = v) (hy' : v < μ y) ↦ hy'.ne' hy
  rw [ha', hμ', Set.encard_union_eq hda, Set.encard_union_eq hdμ, h v hv'] at hle
  have hne : {y | v < μ y}.encard ≠ ⊤ := (Set.encard_lt_top_iff.mpr (hfin' v hv')).ne
  exact le_antisymm ((ENat.add_le_add_iff_right hne).mp hle.le)
    ((ENat.add_le_add_iff_right hne).mp hle.ge)

/-- Two families of nonnegative reals with the same finite number of values above every positive
threshold have the same sums `∑' x, f (a x)`, for every `f` vanishing at zero. -/
theorem tsum_comp_eq_of_encard_setOf_lt_eq {a : α → ℝ≥0} {μ : β → ℝ≥0}
    (hfin : ∀ t, 0 < t → {x | t < a x}.Finite)
    (h : ∀ t, 0 < t → {x | t < a x}.encard = {y | t < μ y}.encard)
    {f : ℝ≥0 → ℝ≥0∞} (hf : f 0 = 0) : ∑' x, f (a x) = ∑' y, f (μ y) := by
  rw [tsum_comp_eq_tsum_encard_mul, tsum_comp_eq_tsum_encard_mul]
  refine tsum_congr fun v ↦ ?_
  obtain rfl | hv := eq_or_ne v 0
  · simp [hf]
  · rw [encard_preimage_singleton_eq_of_encard_setOf_lt_eq hfin h hv]

end ENNReal
