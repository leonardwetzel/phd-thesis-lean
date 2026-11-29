/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.Exponent
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.QuasiTriangle

/-!
# Schatten norms of sums of operators with mutually orthogonal ranges

Let `B i : E → F` be operators between Hilbert spaces with mutually orthogonal ranges, that is,
`(B i)† ∘ B j = 0` for `i ≠ j`. Then for every exponent `0 < q ≤ 2`,
`‖∑ i, B i‖_q ^ q ≤ ∑ i, ‖B i‖_q ^ q`. For `q ≤ 1` this is a special case of the `q`-triangle
inequality; for operators with orthogonal ranges it holds up to `q = 2`. The exponent is written
as `q = 2 * p` with `0 < p ≤ 1`.

## Main statements

* `ContinuousLinearMap.eSchattenNorm_rpow_sum_le_of_orthogonal`: the inequality for finite sums.
* `ContinuousLinearMap.eSchattenNorm_rpow_le_tsum_of_orthogonal`: the inequality for countable
  families whose sum converges strongly to an operator `T`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The identity `‖T† T‖_p ^ p = ‖T‖_{2p} ^ (2p)`. -/
theorem eSchattenNorm_adjoint_comp_self_rpow (T : E →L[𝕜] F) (p : ℝ≥0∞) :
    (T† ∘L T).eSchattenNorm p ^ p.toReal = T.eSchattenNorm (2 * p) ^ (2 * p).toReal := by
  rw [eSchattenNorm_adjoint_comp_self, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- For finitely many operators with mutually orthogonal ranges and `0 < p ≤ 1`,
`‖∑ i ∈ s, B i‖_{2p} ^ (2p) ≤ ∑ i ∈ s, ‖B i‖_{2p} ^ (2p)`. -/
theorem eSchattenNorm_rpow_sum_le_of_orthogonal {B : ι → E →L[𝕜] F} (s : Finset ι)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i)† ∘L B j = 0) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    (∑ i ∈ s, B i).eSchattenNorm (2 * p) ^ (2 * p).toReal ≤
      ∑ i ∈ s, (B i).eSchattenNorm (2 * p) ^ (2 * p).toReal := by
  classical
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hpos : 0 < (2 * p).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    exact mul_pos two_pos (ENNReal.toReal_pos hp₀ hp')
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, eSchattenNorm_zero_map,
      ENNReal.zero_rpow_of_pos hpos]
  | insert j s hj ih =>
    have hB' : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → (B i)† ∘L B k = 0 := fun i hi k hk hik ↦
      hB i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk) hik
    have h1 : (B j)† ∘L ∑ i ∈ s, B i = 0 := by
      rw [comp_finsetSum]
      exact Finset.sum_eq_zero fun i hi ↦ hB j (Finset.mem_insert_self j s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ hj (h ▸ hi))
    have h2 : (∑ i ∈ s, B i)† ∘L B j = 0 := by
      have h := congrArg adjoint h1
      rwa [adjoint_comp, adjoint_adjoint, map_zero] at h
    have h3 : (B j + ∑ i ∈ s, B i)† ∘L (B j + ∑ i ∈ s, B i) =
        (B j)† ∘L B j + (∑ i ∈ s, B i)† ∘L ∑ i ∈ s, B i := by
      rw [map_add, add_comp, comp_add, comp_add, h1, h2, add_zero, zero_add]
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← eSchattenNorm_adjoint_comp_self_rpow, h3]
    refine (eSchattenNorm_rpow_adjoint_comp_self_add_le _ _ hp₀ hp).trans ?_
    rw [eSchattenNorm_adjoint_comp_self_rpow, eSchattenNorm_adjoint_comp_self_rpow]
    gcongr
    exact ih hB'

/-- For a countable family of operators `B i` with mutually orthogonal ranges whose sum converges
strongly to `T`, and for `0 < p ≤ 1`, `‖T‖_{2p} ^ (2p) ≤ ∑ i, ‖B i‖_{2p} ^ (2p)`. -/
theorem eSchattenNorm_rpow_le_tsum_of_orthogonal [Countable ι] {B : ι → E →L[𝕜] F}
    {T : E →L[𝕜] F} (hB : Pairwise fun i j ↦ (B i)† ∘L B j = 0)
    (hT : ∀ x, HasSum (fun i ↦ B i x) (T x)) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≤ 1) :
    T.eSchattenNorm (2 * p) ^ (2 * p).toReal ≤
      ∑' i, (B i).eSchattenNorm (2 * p) ^ (2 * p).toReal := by
  classical
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hq₀ : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp₀
  set r : ℝ := (2 * p).toReal with hr_def
  have hr : 0 < r := by
    rw [hr_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    exact mul_pos two_pos (ENNReal.toReal_pos hp₀ hp')
  set f : ι → ℝ≥0∞ := fun i ↦ (B i).eSchattenNorm (2 * p) ^ r with hf_def
  obtain hS | hS := eq_or_ne (∑' i, f i) ∞
  · rw [hS]
    exact le_top
  -- the Schatten norm of every finite partial sum is controlled
  have hfin : ∀ t : Finset ι, (∑ i ∈ t, B i).eSchattenNorm (2 * p) ^ r ≤ ∑ i ∈ t, f i :=
    fun t ↦ eSchattenNorm_rpow_sum_le_of_orthogonal t (fun i _ j _ hij ↦ hB hij) hp₀ hp
  -- the family is summable in operator norm
  have hsum : Summable B := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε ^ r :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top
    obtain ⟨s, hs⟩ := ((tendsto_order.mp (ENNReal.tendsto_tsum_compl_atTop_zero hS)).2 _
      hε').exists
    refine ⟨s, fun t ht ↦ ?_⟩
    have h1 : ∑ i ∈ t, f i ≤ ∑' b : {x // x ∉ s}, f b := by
      rw [← Finset.tsum_subtype' t f]
      exact tsum_mono_subtype f (s := (t : Set ι)) (t := {x | x ∉ s})
        fun i hi ↦ Finset.disjoint_left.mp ht hi
    have h2 : (∑ i ∈ t, B i).eSchattenNorm (2 * p) ^ r < ENNReal.ofReal ε ^ r :=
      ((hfin t).trans h1).trans_lt hs
    have h3 : ‖∑ i ∈ t, B i‖ₑ < ENNReal.ofReal ε :=
      ((∑ i ∈ t, B i).eNorm_le_eSchattenNorm hq₀).trans_lt ((ENNReal.rpow_lt_rpow_iff hr).mp h2)
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at h3
  -- its sum is `T`
  have hT' : HasSum B T := by
    have h := hsum.hasSum
    have hY : ∑' i, B i = T := by
      ext x
      exact ((ContinuousLinearMap.apply 𝕜 F x).hasSum h).unique (hT x)
    rwa [hY] at h
  -- lower semicontinuity of the Schatten norm
  have hlim := eSchattenNorm_le_liminf (T := T) (S := fun t : Finset ι ↦ ∑ i ∈ t, B i) hT' (2 * p)
  have hbound : ∀ t : Finset ι,
      (∑ i ∈ t, B i).eSchattenNorm (2 * p) ≤ (∑' i, f i) ^ r⁻¹ := fun t ↦
    (ENNReal.le_rpow_inv_iff hr).mpr ((hfin t).trans (sum_le_tsum t))
  have hle : T.eSchattenNorm (2 * p) ≤ (∑' i, f i) ^ r⁻¹ :=
    hlim.trans ((liminf_le_liminf (.of_forall hbound)).trans_eq (liminf_const _))
  exact (ENNReal.le_rpow_inv_iff hr).mp hle

end ContinuousLinearMap
