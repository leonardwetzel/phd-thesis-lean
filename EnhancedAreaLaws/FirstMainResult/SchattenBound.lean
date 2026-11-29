/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums
public import EnhancedAreaLaws.FirstMainResult.Compactness
public import EnhancedAreaLaws.FirstMainResult.KernelReplacement
public import EnhancedAreaLaws.FirstMainResult.KeyTheorems
public import EnhancedAreaLaws.FirstMainResult.LatticeBoundApplication
public import EnhancedAreaLaws.FirstMainResult.ProjectionDefect
public import EnhancedAreaLaws.FirstMainResult.SobolevApplication
public import EnhancedAreaLaws.FirstMainResult.TraceClass
public import EnhancedAreaLaws.FirstMainResult.TraceDefect
public import EnhancedAreaLaws.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorCLMBlock
public import EnhancedAreaLaws.Literature.Sobolev

/-!
# Proof of Theorem 4.3.1 (thesis, Section 4.3)

Theorem 4.3.1 of the thesis states that for `0 < q < 1` there is a constant `C` such that
`‖1_Γ T_l 1_{Γᶜ}‖_q ^ q ≤ C l log l` for all `l ≥ 2`. This file proves the theorem for the dilated
sets `βΓ`, in the form `EnhancedAreaLaws.SchattenBound β`, from the results which the thesis
cites:

* Lemma 2.2.3, the singular value estimate of Birman and Solomyak
  (`EnhancedAreaLaws.BirmanSolomyakSingularValueBound`), which enters through Lemma 4.3.2
  (`FirstMainResult/KernelReplacement.lean`): Step (i), the replacement of `T_l` by `T_l'`;
* the estimate (2.63) of Birman and Solomyak behind Lemma 2.2.4
  (`EnhancedAreaLaws.BirmanSolomyakLatticeBound`), which gives `‖T_l' - T_l''‖_q ^ q ≤ C l`
  (`FirstMainResult/LatticeBoundApplication.lean`): Step (ii);
* [Sob14, Theorem 4.6] (`EnhancedAreaLaws.SobolevSchattenBound`), which enters through
  Lemma 4.3.3 (`FirstMainResult/SobolevApplication.lean`): Step (iii), the estimate for `T_l''`.

## Main statements

* `EnhancedAreaLaws.exists_forall_tsum_iSup_iteratedDeriv_smoothedIndicator_rpow_le`: the sums
  (A.3) and (A.4) of Lemma A.1.1 for the blocks of `βΓ`.
* `SobolevSchattenBound.exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le`:
  the estimate (4.147).
* `EnhancedAreaLaws.exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le`: the
  estimate (4.93) for `βΓ` and all `l ≥ 2` with `l β ≥ 1`.
* `EnhancedAreaLaws.schattenBound_of_one_le`: Theorem 4.3.1 for `β ≥ 1`, in particular for the
  set `Γ` of the thesis.
* `EnhancedAreaLaws.schattenBound`: Theorem 4.3.1 for every `β > 0`; for `β < 1` the proof uses
  in addition the area-law bound of Leschke, Sobolev and Spitzer.

## Implementation notes

* The thesis proves the theorem for `Γ` and remarks in Section 4.5 that the proofs carry over to
  the sets `βΓ`. For `β < 1` and `2 ≤ l < 1 / β` the scaled blocks in the proof of Lemma 4.3.2
  are shorter than `1`, so that Lemma 2.2.3, as it is stated, does not apply. For this bounded
  range of scales the estimate is derived here from `‖1_{(βΓ)ᶜ} T_l 1_{βΓ}‖_q ≤ ‖T_l‖_q` and the
  bound `‖T_l‖_q ^ q ≤ C l²`, which is a consequence of Lemma 1 of the erratum
  (`‖T_l - T_l²‖_r ^ r ≤ C l`), see `FirstMainResult/TraceClass.lean`. This is a choice of the
  formalization and not a gap in the
  thesis: by scaling, the bound (2.59) of Lemma 2.2.3 holds for intervals shorter than `1` with
  the factor `1` in place of `|I| ^ γ`, and with this remark the printed proof applies to all
  `l ≥ 2`.
* The `q`-triangle inequality for two arbitrary operators is used with the constant `2`,
  `‖S + T‖_q ^ q ≤ 2 (‖S‖_q ^ q + ‖T‖_q ^ q)`; the constants do not matter here.
* The estimate (4.147) needs (A.4) for the derivatives of `f_l` in addition to (A.3), which is
  the only estimate quoted there.
* `EnhancedAreaLaws.SchattenBound β` is a statement about `1_{(βΓ)ᶜ} T_l 1_{βΓ}`, the adjoint of
  the operator `1_{βΓ} T_l 1_{(βΓ)ᶜ}` of the thesis.
-/

public section

open MeasureTheory Set Filter Asymptotics Module End
open scoped ENNReal NNReal Real

namespace EnhancedAreaLaws

variable {β : ℝ}

/-! ### Sums over a lattice of general spacing -/

/-- A sum over the lattice points `⌊c n⌋`, `n ∈ ℤ`, is at most `⌈1 / c⌉` times the sum over all
integers: every integer is of the form `⌊c n⌋` for at most `⌈1 / c⌉` integers `n`. -/
theorem tsum_comp_floor_mul_le {c : ℝ} (hc : 0 < c) (H : ℤ → ℝ≥0∞) :
    ∑' n : ℤ, H ⌊c * n⌋ ≤ (⌈1 / c⌉₊ : ℝ≥0∞) * ∑' m : ℤ, H m := by
  have hfib : ∀ m : ℤ, ∑' n : ℤ, (if ⌊c * n⌋ = m then (1 : ℝ≥0∞) else 0) ≤ ⌈1 / c⌉₊ := by
    intro m
    -- the fibre is contained in a set of `⌈1 / c⌉₊` consecutive integers
    set n₀ : ℤ := ⌈(m : ℝ) / c⌉ with hn₀
    have hsub : {n : ℤ | ⌊c * n⌋ = m} ⊆ (Finset.Ico n₀ (n₀ + ⌈1 / c⌉₊) : Finset ℤ) := by
      intro n hn
      have hn' : ⌊c * n⌋ = m := hn
      have h1 : (m : ℝ) ≤ c * n := by rw [← hn']; exact Int.floor_le _
      have h2 : c * n < m + 1 := by rw [← hn']; exact Int.lt_floor_add_one _
      rw [Finset.coe_Ico, mem_Ico]
      constructor
      · rw [hn₀, Int.ceil_le, div_le_iff₀ hc]
        linarith
      · have h3 : (n : ℝ) < n₀ + ⌈1 / c⌉₊ := by
          have h4 : (n : ℝ) < m / c + 1 / c := by
            rw [← add_div, lt_div_iff₀ hc]
            linarith
          have h5 : (m : ℝ) / c ≤ n₀ := Int.le_ceil _
          have h6 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
          linarith
        exact_mod_cast h3
    calc ∑' n : ℤ, (if ⌊c * n⌋ = m then (1 : ℝ≥0∞) else 0)
        = ∑' n : ℤ, ({n : ℤ | ⌊c * n⌋ = m}).indicator (fun _ ↦ (1 : ℝ≥0∞)) n := by
          refine tsum_congr fun n ↦ ?_
          simp [indicator_apply]
      _ = ({n : ℤ | ⌊c * n⌋ = m}).encard := by
          rw [← tsum_subtype, ENNReal.tsum_set_one]
      _ ≤ ((Finset.Ico n₀ (n₀ + ⌈1 / c⌉₊) : Finset ℤ) : Set ℤ).encard := by
          exact_mod_cast Set.encard_le_encard hsub
      _ = ⌈1 / c⌉₊ := by
          rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]
          simp
  calc ∑' n : ℤ, H ⌊c * n⌋
      = ∑' n : ℤ, ∑' m : ℤ, (if ⌊c * n⌋ = m then (1 : ℝ≥0∞) else 0) * H m := by
        refine tsum_congr fun n ↦ ?_
        rw [tsum_eq_single ⌊c * n⌋ fun m hm ↦ by simp [hm.symm]]
        simp
    _ = ∑' m : ℤ, (∑' n : ℤ, (if ⌊c * n⌋ = m then (1 : ℝ≥0∞) else 0)) * H m := by
        rw [tsum_comm]
        exact tsum_congr fun m ↦ ENNReal.tsum_mul_right
    _ ≤ ∑' m : ℤ, (⌈1 / c⌉₊ : ℝ≥0∞) * H m := by
        gcongr with m
        exact hfib m
    _ = (⌈1 / c⌉₊ : ℝ≥0∞) * ∑' m : ℤ, H m := ENNReal.tsum_mul_left

/-! ### Step (iii): the sum over the blocks -/

/-- The estimates (A.3) and (A.4) in one statement: for points `w n` at a bounded distance from
the integers `n`, the sum of `|f_l^(k) (w n)| ^ q` is at most `C l`. -/
theorem exists_forall_tsum_abs_iteratedDeriv_smoothedIndicator_rpow_le_mul (k : ℕ) {q : ℝ}
    (hq : 0 < q) (r : ℝ) :
    ∃ C, ∀ (l : ℝ) (w : ℤ → ℝ), 1 ≤ l → (∀ n, |w n - n| ≤ r) →
      Summable (fun n ↦ |iteratedDeriv k (smoothedIndicator l) (w n)| ^ q) ∧
        ∑' n, |iteratedDeriv k (smoothedIndicator l) (w n)| ^ q ≤ C * l := by
  obtain rfl | hk := eq_or_ne k 0
  · obtain ⟨C, hC⟩ := exists_forall_tsum_smoothedIndicator_rpow_le_mul hq r
    refine ⟨C, fun l w hl hw ↦ ?_⟩
    have h0 : ∀ x, |iteratedDeriv 0 (smoothedIndicator l) x| = smoothedIndicator l x := fun x ↦ by
      rw [iteratedDeriv_zero, abs_of_nonneg (smoothedIndicator_nonneg (by linarith) x)]
    simp only [h0]
    exact hC l w hl hw
  · obtain ⟨C, hC⟩ := exists_forall_tsum_abs_iteratedDeriv_smoothedIndicator_rpow_le hk hq r
    refine ⟨|C|, fun l w hl hw ↦ ⟨(hC l w hw).1, (hC l w hw).2.trans ?_⟩⟩
    calc C ≤ |C| := le_abs_self C
      _ ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl

/-- The estimates (A.3) and (A.4) for the blocks of `βΓ`: the sum over `n` of the `q`-th powers of
the suprema of `|f_l^(k)|` over the intervals `[2nβ - β/2, 2nβ + 3β/2]` is at most `C l`. This
is the sum in (4.147). -/
theorem exists_forall_tsum_iSup_iteratedDeriv_smoothedIndicator_rpow_le {β q : ℝ} (hβ : 0 < β)
    (hq : 0 < q) (k : ℕ) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ∑' n : ℤ, (⨆ w ∈ Icc (2 * n * β - β / 2) (2 * n * β + 3 * β / 2),
        ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ) ^ q ≤ ENNReal.ofReal (C * l) := by
  set R : ℝ := 1 + 2 * β with hR
  obtain ⟨C, hC⟩ := exists_forall_tsum_abs_iteratedDeriv_smoothedIndicator_rpow_le_mul k hq R
  refine ⟨⌈1 / (2 * β)⌉₊ * C, fun l hl ↦ ?_⟩
  have hcont : Continuous (iteratedDeriv k (smoothedIndicator l)) :=
    (contDiff_smoothedIndicator l).continuous_iteratedDeriv' k
  -- the suprema over the windows around the integers are attained
  have hmax : ∀ m : ℤ, ∃ v ∈ Icc ((m : ℝ) - R) (m + R), ∀ w ∈ Icc ((m : ℝ) - R) (m + R),
      |iteratedDeriv k (smoothedIndicator l) w| ≤ |iteratedDeriv k (smoothedIndicator l) v| := by
    intro m
    obtain ⟨v, hv, hvmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : (m : ℝ) - R ≤ m + R)) hcont.abs.continuousOn
    exact ⟨v, hv, fun w hw ↦ hvmax hw⟩
  choose v hv hvmax using hmax
  have hvn : ∀ m, |v m - m| ≤ R := fun m ↦ by
    rw [abs_le]
    constructor <;> linarith [(hv m).1, (hv m).2]
  obtain ⟨hsum, hle⟩ := hC l v hl hvn
  set H : ℤ → ℝ≥0∞ :=
    fun m ↦ ENNReal.ofReal (|iteratedDeriv k (smoothedIndicator l) (v m)| ^ q) with hH
  have hterm : ∀ n : ℤ, (⨆ w ∈ Icc (2 * n * β - β / 2) (2 * n * β + 3 * β / 2),
      ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ) ^ q ≤ H ⌊2 * β * n⌋ := by
    intro n
    have h1 : ((⌊2 * β * n⌋ : ℤ) : ℝ) ≤ 2 * β * n := Int.floor_le _
    have h2 : 2 * β * n < ⌊2 * β * n⌋ + 1 := Int.lt_floor_add_one _
    change _ ≤ ENNReal.ofReal (|iteratedDeriv k (smoothedIndicator l) (v ⌊2 * β * n⌋)| ^ q)
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    refine ENNReal.rpow_le_rpow (iSup₂_le fun w hw ↦ ?_) hq.le
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (hvmax _ w ⟨?_, ?_⟩)
    · linarith [hw.1]
    · linarith [hw.2]
  calc ∑' n : ℤ, (⨆ w ∈ Icc (2 * n * β - β / 2) (2 * n * β + 3 * β / 2),
        ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ) ^ q
      ≤ ∑' n : ℤ, H ⌊2 * β * n⌋ := tsum_le_tsum hterm
    _ ≤ (⌈1 / (2 * β)⌉₊ : ℝ≥0∞) * ∑' m : ℤ, H m := tsum_comp_floor_mul_le (by positivity) H
    _ = (⌈1 / (2 * β)⌉₊ : ℝ≥0∞) *
          ENNReal.ofReal (∑' m : ℤ, |iteratedDeriv k (smoothedIndicator l) (v m)| ^ q) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum]
    _ ≤ (⌈1 / (2 * β)⌉₊ : ℝ≥0∞) * ENNReal.ofReal (C * l) := by
        gcongr
    _ = ENNReal.ofReal (⌈1 / (2 * β)⌉₊ * C * l) := by
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Step (iii)** of the proof of Theorem 4.3.1 for the set `βΓ`, estimate (4.147), given the
theorem of Sobolev: the sum over the blocks `I_n` of `‖1_{I_n} T_l'' 1_{I_nᶜ}‖_q ^ q` is at most
`C l log l`. -/
theorem SobolevSchattenBound.exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le
    (h : SobolevSchattenBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
          leftSineOperator l ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨C₀, hC₀⟩ :=
    h.exists_forall_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le hβ hq hq1
  choose C hC using fun k : ℕ ↦
    exists_forall_tsum_iSup_iteratedDeriv_smoothedIndicator_rpow_le hβ hq k
  set N : ℕ := ⌈1 / q⌉₊ + 2 with hN
  refine ⟨|C₀| * ∑ k ∈ Finset.range N, |C k|, fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  set G : ℕ → ℤ → ℝ≥0∞ := fun k n ↦ ⨆ w ∈ Icc (2 * n * β - β / 2) (2 * n * β + 3 * β / 2),
    ‖iteratedDeriv k (smoothedIndicator l) w‖ₑ with hG
  -- Lemma 4.3.3 for the block `I_n`
  have hblock : ∀ n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
      leftSineOperator l ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl).eSchattenNorm
        (ENNReal.ofReal q) ^ q ≤
      ENNReal.ofReal (|C₀| * Real.log l) * ∑ k ∈ Finset.range N, G k n ^ q := by
    intro n
    have hI : bandInterval β n = Icc (2 * n * β) (2 * n * β + β) := by
      rw [bandInterval]
      congr 1
      ring
    rw [Lp.indicatorCLM_congr_set ℂ (measurableSet_bandInterval β n) measurableSet_Icc
        (.of_eq hI),
      Lp.indicatorCLM_congr_set ℂ (measurableSet_bandInterval β n).compl
        (measurableSet_Icc : MeasurableSet (Icc (2 * n * β) (2 * n * β + β))).compl
        (.of_eq (by rw [hI]))]
    refine (hC₀ l (2 * n * β) hl).trans ?_
    gcongr
    · exact le_abs_self _
    · rw [← ENNReal.le_rpow_inv_iff hq]
      refine iSup₂_le fun k hk ↦ ?_
      rw [ENNReal.le_rpow_inv_iff hq]
      exact Finset.single_le_sum (f := fun k ↦ G k n ^ q) (fun _ _ ↦ zero_le) hk
  calc ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
        leftSineOperator l ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q
      ≤ ∑' n : ℤ, ENNReal.ofReal (|C₀| * Real.log l) * ∑ k ∈ Finset.range N, G k n ^ q :=
        tsum_le_tsum hblock
    _ = ENNReal.ofReal (|C₀| * Real.log l) * ∑ k ∈ Finset.range N, ∑' n : ℤ, G k n ^ q := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun k _ ↦ CompleteLattice.summable]
    _ ≤ ENNReal.ofReal (|C₀| * Real.log l) *
          ∑ k ∈ Finset.range N, ENNReal.ofReal (|C k| * l) := by
        gcongr with k hk
        refine (hC k l hl1).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact le_abs_self _
    _ = ENNReal.ofReal (|C₀| * (∑ k ∈ Finset.range N, |C k|) * (l * Real.log l)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity,
          ← ENNReal.ofReal_mul (by positivity), ← Finset.sum_mul]
        congr 1
        ring

/-! ### Proof of Theorem 4.3.1 -/

/-- The estimates (4.146): `‖1_{βΓ} X 1_{(βΓ)ᶜ}‖_q ^ q ≤ ∑ n, ‖1_{I_n} X 1_{I_nᶜ}‖_q ^ q`. -/
theorem eSchattenNorm_rpow_indicatorCLM_comp_comp_indicatorCLM_compl_le (hβ : 0 < β) {q : ℝ}
    (hq : 0 < q) (hq2 : q ≤ 2)
    (X : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L X ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl).eSchattenNorm
        (ENNReal.ofReal q) ^ q ≤
      ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L X ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl).eSchattenNorm
        (ENNReal.ofReal q) ^ q := by
  refine (eSchattenNorm_rpow_indicatorCLM_dilate_bandSet_comp_le hβ hq hq2 _).trans
    (tsum_le_tsum fun n ↦ ?_)
  have hsub : (dilate β bandSet)ᶜ ⊆ (bandInterval β n)ᶜ :=
    compl_subset_compl.2 (bandInterval_subset_dilate_bandSet hβ n)
  have h1 : Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl =
        (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [Lp.indicatorCLM_comp_indicatorCLM]
    exact Lp.indicatorCLM_congr_set ℂ _ _ (.of_eq (inter_eq_right.2 hsub))
  have h2 : Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L X ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L X ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl := by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h1]
  rw [h2]
  exact ENNReal.rpow_le_rpow (Lp.eSchattenNorm_comp_indicatorCLM_le _ _ _) hq.le

/-- The estimate (4.93) for the operator `1_{βΓ} T_l 1_{(βΓ)ᶜ}` of the thesis and all `l ≥ 2`
with `l β ≥ 1`, given the three results from the literature: Steps (i)-(iii) of the proof of
Theorem 4.3.1. -/
theorem exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le
    (hBS : BirmanSolomyakSingularValueBound) (hBSL : BirmanSolomyakLatticeBound)
    (hSob : SobolevSchattenBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 2 ≤ l → 1 ≤ l * β →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L
          momentumBoxOperator one_pos l ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (C * (l * Real.log l)) := by
  obtain ⟨Ca, hCa0, hCa⟩ := hBS.exists_forall_eSchattenNorm_sub_leftGaussOperator_le hβ hq hq1
  obtain ⟨Cb, hCb⟩ := hBSL.exists_forall_eSchattenNorm_leftGaussOperator_sub_le hq
    (by linarith : q < 2)
  obtain ⟨Cc, hCc⟩ :=
    hSob.exists_forall_tsum_eSchattenNorm_indicatorCLM_comp_leftSineOperator_le hβ hq hq1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * (2 * Ca) + 4 * (|Cb| / Real.log 2) + 4 * |Cc|, by positivity, fun l hl hlβ ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hlogl : Real.log 2 ≤ Real.log l := Real.log_le_log zero_lt_two hl
  have hlog0 : 0 < Real.log l := lt_of_lt_of_le hlog2 hlogl
  have hX : 0 ≤ l * Real.log l := by positivity
  have hp₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hp₁ : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  set P : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) with hP
  set Q : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl with hQ
  -- the decomposition `T_l = (T_l - T_l') + (T_l' - T_l'') + T_l''`
  have hdec : P ∘L momentumBoxOperator one_pos l ∘L Q =
      P ∘L (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L Q +
        (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q +
          P ∘L leftSineOperator l ∘L Q) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  -- real estimates
  have e1 : l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2) ≤ 2 * (l * Real.log l) := by
    have h3 : l ^ (1 - q / 4) ≤ l :=
      calc l ^ (1 - q / 4) ≤ l ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
        _ = l := Real.rpow_one l
    have h4 : 1 ≤ Real.log (1 + l) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (by linarith : (3 : ℝ) ≤ 1 + l)
    have h5 : Real.log (1 + l) ≤ 2 * Real.log l := by
      have h : 1 + l ≤ l ^ 2 := by nlinarith
      calc Real.log (1 + l) ≤ Real.log (l ^ 2) := Real.log_le_log (by linarith) h
        _ = 2 * Real.log l := by
          rw [Real.log_pow]
          norm_num
    have h6 : Real.log (1 + l) ^ (q / 2) ≤ Real.log (1 + l) :=
      calc Real.log (1 + l) ^ (q / 2) ≤ Real.log (1 + l) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h4 (by linarith)
        _ = Real.log (1 + l) := Real.rpow_one _
    calc l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2) ≤ l * (2 * Real.log l) :=
          mul_le_mul h3 (h6.trans h5) (Real.rpow_nonneg (by linarith) _) hl0.le
      _ = 2 * (l * Real.log l) := by ring
  have e2 : l ≤ l * Real.log l / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogl hl0.le
  -- Lemma 4.3.2
  have ha : (P ∘L (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L Q).eSchattenNorm
      (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (2 * Ca * (l * Real.log l)) := by
    refine (hCa l hl1 hlβ).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Ca * (l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2)) ≤ Ca * (2 * (l * Real.log l)) :=
          mul_le_mul_of_nonneg_left e1 hCa0
      _ = 2 * Ca * (l * Real.log l) := by ring
  -- Step (ii)
  have hb : (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q).eSchattenNorm
      (ENNReal.ofReal q) ^ q ≤ ENNReal.ofReal (|Cb| / Real.log 2 * (l * Real.log l)) := by
    refine (ENNReal.rpow_le_rpow
      (Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le _ _ _ _) hq.le).trans
      ((hCb l hl1).trans (ENNReal.ofReal_le_ofReal ?_))
    calc Cb * l ≤ |Cb| * l := mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le
      _ ≤ |Cb| * (l * Real.log l / Real.log 2) := mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      _ = |Cb| / Real.log 2 * (l * Real.log l) := by ring
  -- Step (iii)
  have hc : (P ∘L leftSineOperator l ∘L Q).eSchattenNorm (ENNReal.ofReal q) ^ q ≤
      ENNReal.ofReal (|Cc| * (l * Real.log l)) := by
    refine (eSchattenNorm_rpow_indicatorCLM_comp_comp_indicatorCLM_compl_le hβ hq
      (by linarith) _).trans ((hCc l hl).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
  have h1 := ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul
    (P ∘L (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L Q)
    (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q + P ∘L leftSineOperator l ∘L Q)
    hp₀ hp₁
  have h2 := ContinuousLinearMap.eSchattenNorm_rpow_add_le_two_mul
    (P ∘L (leftGaussOperator l - leftSineOperator l) ∘L Q) (P ∘L leftSineOperator l ∘L Q)
    hp₀ hp₁
  rw [ENNReal.toReal_ofReal hq.le] at h1 h2
  rw [hdec]
  refine h1.trans ?_
  refine (mul_le_mul' le_rfl (add_le_add ha (h2.trans
    (mul_le_mul' le_rfl (add_le_add hb hc))))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- **Theorem 4.3.1** for the sets `βΓ` with `β ≥ 1`, in particular for the set `Γ` of the thesis
(`β = 1`), given the estimates of Birman and Solomyak (Lemma 2.2.3 and the estimate (2.63) behind
Lemma 2.2.4) and the theorem of Sobolev: for `0 < q < 1` there is a constant `C` with
`‖1_{(βΓ)ᶜ} T_l 1_{βΓ}‖_q ^ q ≤ C l log l` for all `l ≥ 2`. -/
theorem schattenBound_of_one_le (hBS : BirmanSolomyakSingularValueBound)
    (hBSL : BirmanSolomyakLatticeBound) (hSob : SobolevSchattenBound) {β : ℝ} (hβ : 1 ≤ β) :
    SchattenBound β := by
  intro q hq hq1
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le
    hBS hBSL hSob (by linarith : 0 < β) hq hq1.le
  refine ⟨C.toNNReal, fun l hl ↦ ?_⟩
  rw [bandBoundaryOperator_eq_momentumCut, ← adjoint_momentumCut,
    ContinuousLinearMap.eSchattenNorm_adjoint]
  have h := hC l hl (by nlinarith)
  rw [ENNReal.ofReal_mul hC0] at h
  exact h

/-- **Theorem 4.3.1** for the set `βΓ`, for every `β > 0`, given the estimates of Birman and
Solomyak, the theorem of Sobolev and the area-law bound of Leschke, Sobolev and Spitzer: for
`0 < q < 1` there is a constant `C` with `‖1_{(βΓ)ᶜ} T_l 1_{βΓ}‖_q ^ q ≤ C l log l` for all
`l ≥ 2`. The area-law bound is only used for `β < 1 / 2` and the bounded range of scales
`2 ≤ l < 1 / β`, for which the blocks `l I_n` are shorter than `1` and Lemma 2.2.3, as it is
stated, does not apply. -/
theorem schattenBound (hBS : BirmanSolomyakSingularValueBound)
    (hBSL : BirmanSolomyakLatticeBound) (hSob : SobolevSchattenBound)
    (hLSS : LowestLandauLevelAreaLawBound) {β : ℝ} (hβ : 0 < β) : SchattenBound β := by
  intro q hq hq1
  obtain ⟨C, hC0, hC⟩ := exists_forall_eSchattenNorm_indicatorCLM_comp_momentumBoxOperator_le
    hBS hBSL hSob hβ hq hq1.le
  obtain ⟨C', hC'⟩ := hLSS.exists_forall_eSchattenNorm_momentumBoxOperator_rpow_le hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(C + |C'| / (β * Real.log 2)).toNNReal, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hlogl : Real.log 2 ≤ Real.log l := Real.log_le_log zero_lt_two hl
  have hlog0 : 0 < Real.log l := lt_of_lt_of_le hlog2 hlogl
  have hX : 0 ≤ l * Real.log l := by positivity
  have hcoe : ((C + |C'| / (β * Real.log 2)).toNNReal : ℝ≥0∞) *
      ENNReal.ofReal (l * Real.log l) =
        ENNReal.ofReal ((C + |C'| / (β * Real.log 2)) * (l * Real.log l)) := by
    rw [ENNReal.ofReal_mul (p := C + |C'| / (β * Real.log 2)) (by positivity)]
    rfl
  rw [bandBoundaryOperator_eq_momentumCut, ← adjoint_momentumCut,
    ContinuousLinearMap.eSchattenNorm_adjoint, hcoe]
  have hC'' : 0 ≤ |C'| / (β * Real.log 2) := by positivity
  obtain hlβ | hlβ := le_or_gt 1 (l * β)
  · refine (hC l hl hlβ).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hC'' hX]
  · have h1 : (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate β measurableSet_bandSet) ∘L
        momentumBoxOperator one_pos l ∘L
        Lp.indicatorCLM ℂ 2 volume
          (measurableSet_dilate β measurableSet_bandSet).compl).eSchattenNorm
            (ENNReal.ofReal q) ^ q ≤
        (momentumBoxOperator one_pos l).eSchattenNorm (ENNReal.ofReal q) ^ q :=
      ENNReal.rpow_le_rpow
        (Lp.eSchattenNorm_indicatorCLM_comp_comp_indicatorCLM_le _ _ _ _) hq.le
    refine h1.trans ((hC' l (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 : l ^ 2 ≤ l / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    have h3 : l ≤ l * Real.log l / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogl hl0.le
    calc C' * l ^ 2 ≤ |C'| * l ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg l)
      _ ≤ |C'| * (l / β) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ |C'| * (l * Real.log l / Real.log 2 / β) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hβ.le) (abs_nonneg _)
      _ = |C'| / (β * Real.log 2) * (l * Real.log l) := by
          field_simp
      _ ≤ (C + |C'| / (β * Real.log 2)) * (l * Real.log l) := by
          nlinarith [mul_nonneg hC0 hX]

end EnhancedAreaLaws
