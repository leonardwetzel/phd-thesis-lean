/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Defs

/-!
# Schatten norms: dependence on the exponent, decay of singular values and semicontinuity

This file contains three groups of elementary facts on Schatten norms.

## Main statements

* `ContinuousLinearMap.eSchattenNorm_le_eSchattenNorm`: the Schatten norm `‖T‖_p` is antitone in
  the exponent `p`.
* `ContinuousLinearMap.eSchattenNorm_rpow_le_eSchattenNorm_rpow`: for a contraction `T`, the
  quantity `‖T‖_p ^ p` is antitone in `p`.
* `ContinuousLinearMap.eSchattenNorm_le_of_approxNumber_le_rpow`: if the approximation numbers of
  `T` satisfy `a_n(T) ≤ c * (n + 1) ^ (-s)`, then
  `‖T‖_p ≤ c * (∑ n, (n + 1) ^ (-(s * p))) ^ (1 / p)`. The series is finite if `1 < s * p`, see
  `ENNReal.tsum_natCast_add_one_rpow_neg_lt_top`.
* `ContinuousLinearMap.eSchattenNorm_le_liminf`: Schatten norms are lower semicontinuous with
  respect to convergence in operator norm.
-/

public section

open scoped NNReal ENNReal
open Filter Topology MeasureTheory

/-- The series `∑ n, (n + 1) ^ (-t)` converges for `1 < t`. -/
theorem ENNReal.tsum_natCast_add_one_rpow_neg_lt_top {t : ℝ} (ht : 1 < t) :
    ∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ (-t) < ∞ := by
  have h : Summable fun n : ℕ ↦ ((n : ℝ≥0) + 1) ^ (-t) := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ≥0) ^ (-t) := NNReal.summable_rpow.mpr (by linarith)
    simpa using (NNReal.summable_nat_add_iff 1).mpr h1
  have h' : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ^ (-t) = ((((n : ℝ≥0) + 1) ^ (-t) : ℝ≥0) : ℝ≥0∞) :=
    fun n ↦ by
      rw [ENNReal.coe_rpow_of_ne_zero (by positivity)]
      simp
  simp_rw [h']
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr h).lt_top

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {T : E →L[𝕜] F}

/-- The approximation numbers are bounded by every Schatten norm. -/
theorem approxNumber_le_eSchattenNorm (T : E →L[𝕜] F) (n : ℕ) {p : ℝ≥0∞} (hp₀ : p ≠ 0) :
    (T.approxNumber n : ℝ≥0∞) ≤ T.eSchattenNorm p :=
  (ENNReal.coe_le_coe.mpr (T.approxNumber_le_nnNorm n)).trans
    ((eNorm_eq_nnNorm T).ge.trans (T.eNorm_le_eSchattenNorm hp₀))

/-- The Schatten norm `‖T‖_p` is antitone in the exponent `p`. -/
theorem eSchattenNorm_le_eSchattenNorm (T : E →L[𝕜] F) {p q : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hpq : p ≤ q) : T.eSchattenNorm q ≤ T.eSchattenNorm p := by
  have hq₀ : q ≠ 0 := fun h ↦ hp₀ (nonpos_iff_eq_zero.mp (h ▸ hpq))
  obtain rfl | hq := eq_or_ne q ∞
  · simpa using T.eNorm_le_eSchattenNorm hp₀
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  obtain hN | hN := eq_or_ne (T.eSchattenNorm p) ∞
  · simp [hN]
  rw [← ENNReal.rpow_le_rpow_iff hq', eSchattenNorm_rpow hq₀ hq]
  have h : ∀ n, (T.approxNumber n : ℝ≥0∞) ^ q.toReal ≤
      T.eSchattenNorm p ^ (q.toReal - p.toReal) * (T.approxNumber n : ℝ≥0∞) ^ p.toReal :=
    fun n ↦ by
      obtain h0 | h0 := eq_or_ne (T.approxNumber n : ℝ≥0∞) 0
      · simp [h0, ENNReal.zero_rpow_of_pos hq']
      calc (T.approxNumber n : ℝ≥0∞) ^ q.toReal
          = (T.approxNumber n : ℝ≥0∞) ^ (q.toReal - p.toReal) *
            (T.approxNumber n : ℝ≥0∞) ^ p.toReal := by
            rw [← ENNReal.rpow_add _ _ h0 ENNReal.coe_ne_top, sub_add_cancel]
        _ ≤ _ := by
            gcongr
            exact T.approxNumber_le_eSchattenNorm n hp₀
  calc ∑' n, (T.approxNumber n : ℝ≥0∞) ^ q.toReal
      ≤ ∑' n, T.eSchattenNorm p ^ (q.toReal - p.toReal) *
        (T.approxNumber n : ℝ≥0∞) ^ p.toReal := tsum_le_tsum h
    _ = T.eSchattenNorm p ^ (q.toReal - p.toReal) * T.eSchattenNorm p ^ p.toReal := by
        rw [ENNReal.tsum_mul_left, eSchattenNorm_rpow hp₀ hp]
    _ = T.eSchattenNorm p ^ q.toReal := by
        obtain h0 | h0 := eq_or_ne (T.eSchattenNorm p) 0
        · simp [h0, ENNReal.zero_rpow_of_pos hq', ENNReal.zero_rpow_of_pos hp']
        · rw [← ENNReal.rpow_add _ _ h0 hN, sub_add_cancel]

/-- For a contraction `T`, the quantity `‖T‖_p ^ p` is antitone in `p`. -/
theorem eSchattenNorm_rpow_le_eSchattenNorm_rpow (hT : ‖T‖ ≤ 1) {p q : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hpq : p ≤ q) (hq : q ≠ ∞) :
    T.eSchattenNorm q ^ q.toReal ≤ T.eSchattenNorm p ^ p.toReal := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hq₀ : q ≠ 0 := fun h ↦ hp₀ (nonpos_iff_eq_zero.mp (h ▸ hpq))
  have hT' : ‖T‖₊ ≤ 1 := hT
  rw [eSchattenNorm_rpow hq₀ hq, eSchattenNorm_rpow hp₀ hp]
  refine tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow_of_exponent_ge ?_
    (ENNReal.toReal_mono hq hpq)
  exact_mod_cast (T.approxNumber_le_nnNorm n).trans hT'

/-- If the approximation numbers of `T` decay like `c * (n + 1) ^ (-s)`, then the Schatten
`p`-norm of `T` is at most `c * (∑ n, (n + 1) ^ (-(s * p))) ^ (1 / p)`. The series converges if
`1 < s * p`, see `ENNReal.tsum_natCast_add_one_rpow_neg_lt_top`. -/
theorem eSchattenNorm_le_of_approxNumber_le_rpow {c : ℝ≥0∞} {s p : ℝ} (hp : 0 < p)
    (h : ∀ n, (T.approxNumber n : ℝ≥0∞) ≤ c * ((n : ℝ≥0∞) + 1) ^ (-s)) :
    T.eSchattenNorm (ENNReal.ofReal p) ≤
      c * (∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ (-(s * p))) ^ (1 / p) := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eSchattenNorm_eq hp₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  calc (∑' n, (T.approxNumber n : ℝ≥0∞) ^ p) ^ (1 / p)
      ≤ (∑' n : ℕ, c ^ p * ((n : ℝ≥0∞) + 1) ^ (-(s * p))) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦ ?_) (by positivity)
        rw [← neg_mul, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact ENNReal.rpow_le_rpow (h n) hp.le
    _ = c * (∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ (-(s * p))) ^ (1 / p) := by
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Lower semicontinuity of the Schatten norms with respect to convergence in operator norm. -/
theorem eSchattenNorm_le_liminf {ι : Type*} {u : Filter ι} [u.NeBot] [IsCountablyGenerated u]
    {S : ι → E →L[𝕜] F} (h : Tendsto S u (𝓝 T)) (p : ℝ≥0∞) :
    T.eSchattenNorm p ≤ liminf (fun i ↦ (S i).eSchattenNorm p) u := by
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  obtain rfl | hp := eq_or_ne p ∞
  · simp only [eSchattenNorm_exponent_top]
    exact (((continuous_eNorm.tendsto T).comp h).liminf_eq).ge
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hn : ∀ n, Tendsto (fun i ↦ ((S i).approxNumber n : ℝ≥0∞) ^ p.toReal) u
      (𝓝 ((T.approxNumber n : ℝ≥0∞) ^ p.toReal)) := fun n ↦
    (ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_coe.tendsto _).comp
        (((lipschitzWith_approxNumber n).continuous.tendsto T).comp h))
  have hpow : T.eSchattenNorm p ^ p.toReal ≤
      liminf (fun i ↦ (S i).eSchattenNorm p ^ p.toReal) u := by
    simp_rw [eSchattenNorm_rpow hp₀ hp, ← lintegral_count]
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun i ↦ measurable_of_countable _)
    exact lintegral_congr fun n ↦ (hn n).liminf_eq.symm
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hy' : y ^ p.toReal < liminf (fun i ↦ (S i).eSchattenNorm p ^ p.toReal) u :=
    (ENNReal.rpow_lt_rpow hy hpos).trans_le hpow
  have hev : ∀ᶠ i in u, y ≤ (S i).eSchattenNorm p := by
    filter_upwards [eventually_lt_of_lt_liminf hy'] with i hi
    exact ((ENNReal.rpow_lt_rpow_iff hpos).mp hi).le
  exact le_liminf_of_le (f := u) (u := fun i ↦ (S i).eSchattenNorm p) (h := hev)

end ContinuousLinearMap
