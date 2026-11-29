/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.SineKernel
public import EnhancedAreaLaws.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The one-dimensional estimates in the proof of Lemma 4.2.7 (thesis, (4.56)-(4.63), (4.68)-(4.70))

The proof of Lemma 4.2.7 of the thesis bounds the remainder terms (4.55) and (4.66) by products of
one-dimensional integrals. This file formalizes these one-dimensional estimates as printed: the
function `h_l` of equation (4.60), the evaluation of the integrals in (4.59) by a partial fraction
decomposition together with the logarithmic-geometric mean inequality (4.61), the integral (4.63)
and the double integral (4.70), and their versions for the sine kernel after the change of
variables `x ↦ l x` of (4.58) and (4.67).

## Main definitions

* `EnhancedAreaLaws.boundaryWeight L t`: the function
  `h_L (t) = max (1 / (1 + L - t)) (1 / (1 + t))` of equation (4.60).

## Main statements

* `EnhancedAreaLaws.log_sub_log_div_sub_le_one_div_sqrt`: the logarithmic-geometric mean inequality
  (4.61).
* `EnhancedAreaLaws.integral_compl_Icc_one_div_one_add_abs_mul`,
  `EnhancedAreaLaws.integral_compl_Icc_one_div_one_add_abs_mul_le`: equation (4.59).
* `EnhancedAreaLaws.integral_boundaryWeight`: equation (4.63).
* `EnhancedAreaLaws.integral_integral_sqrt_boundaryWeight_div_le`: equation (4.70).
* `EnhancedAreaLaws.integral_compl_Icc_abs_sineKernel_mul_le`: equations (4.58), (4.59) for the
  sine kernel with parameter `l` on the interval `[0, β]`.
* `EnhancedAreaLaws.exists_forall_one_add_abs_mul_exp_le`: the estimate behind (4.56), (4.57).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace EnhancedAreaLaws

/-! ### The function `h_l` -/

/-- The function `h_l` of equation (4.60). -/
noncomputable def boundaryWeight (L t : ℝ) : ℝ := max (1 / (1 + L - t)) (1 / (1 + t))

theorem one_div_one_add_le_boundaryWeight (L t : ℝ) : 1 / (1 + t) ≤ boundaryWeight L t :=
  le_max_right _ _

theorem one_div_one_add_sub_le_boundaryWeight (L t : ℝ) : 1 / (1 + L - t) ≤ boundaryWeight L t :=
  le_max_left _ _

/-- On the left half of the interval `[0, L]` the function `h_L` is `t ↦ 1 / (1 + t)`. -/
theorem boundaryWeight_of_le_half {L t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ L / 2) :
    boundaryWeight L t = 1 / (1 + t) :=
  max_eq_right (one_div_le_one_div_of_le (by linarith) (by linarith))

/-- On the right half of the interval `[0, L]` the function `h_L` is `t ↦ 1 / (1 + L - t)`. -/
theorem boundaryWeight_of_half_le {L t : ℝ} (ht : L / 2 ≤ t) (htL : t ≤ L) :
    boundaryWeight L t = 1 / (1 + L - t) :=
  max_eq_left (one_div_le_one_div_of_le (by linarith) (by linarith))

/-- The function `h_L` is symmetric with respect to the midpoint of the interval `[0, L]`. -/
theorem boundaryWeight_sub_left (L t : ℝ) : boundaryWeight L (L - t) = boundaryWeight L t := by
  have h₁ : 1 + L - (L - t) = 1 + t := by ring
  have h₂ : 1 + (L - t) = 1 + L - t := by ring
  rw [boundaryWeight, boundaryWeight, h₁, h₂, max_comm]

/-- The second expression in (4.60). -/
theorem boundaryWeight_eq {L t : ℝ} (ht : t ∈ Icc 0 L) :
    boundaryWeight L t = 1 / (1 + L / 2 - |L / 2 - t|) := by
  obtain h | h := le_total t (L / 2)
  · rw [boundaryWeight_of_le_half ht.1 h, abs_of_nonneg (sub_nonneg.2 h)]
    congr 1
    ring
  · rw [boundaryWeight_of_half_le h ht.2, abs_of_nonpos (sub_nonpos.2 h)]
    congr 1
    ring

theorem boundaryWeight_pos {L t : ℝ} (ht : t ∈ Icc 0 L) : 0 < boundaryWeight L t :=
  lt_of_lt_of_le (one_div_pos.2 (by linarith [ht.1])) (one_div_one_add_le_boundaryWeight L t)

theorem boundaryWeight_le_one {L t : ℝ} (ht : t ∈ Icc 0 L) : boundaryWeight L t ≤ 1 :=
  max_le ((div_le_one (by linarith [ht.2])).2 (by linarith [ht.2]))
    ((div_le_one (by linarith [ht.1])).2 (by linarith [ht.1]))

theorem continuousOn_boundaryWeight (L : ℝ) : ContinuousOn (boundaryWeight L) (Icc 0 L) :=
  ContinuousOn.sup (continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [ht.2])
    (continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [ht.1])

@[fun_prop]
theorem measurable_boundaryWeight (L : ℝ) : Measurable (boundaryWeight L) := by
  unfold boundaryWeight
  fun_prop

/-! ### The logarithmic-geometric mean inequality -/

/-- For `t ≥ 1` we have `2 log t ≤ t - 1 / t`: both sides agree at `t = 1`, and the derivative of
their difference is `(1 - 1 / t) ^ 2`. -/
private theorem two_mul_log_le_sub_inv {t : ℝ} (ht : 1 ≤ t) : 2 * Real.log t ≤ t - t⁻¹ := by
  have hderiv : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ s - s⁻¹ - 2 * Real.log s) ((1 - s⁻¹) ^ 2) s := by
    intro s hs
    refine (((hasDerivAt_id' s).sub (hasDerivAt_inv hs)).sub
      ((Real.hasDerivAt_log hs).const_mul 2)).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun s : ℝ ↦ s - s⁻¹ - 2 * Real.log s) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      fun s hs ↦ ?_
    · exact (hderiv s (by linarith [mem_Ici.1 hs])).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hs
      exact (hderiv s (by linarith [mem_Ioi.1 hs])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hderiv s (by linarith [mem_Ioi.1 hs])).deriv]
      positivity
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [inv_one, sub_self, Real.log_one, mul_zero] at h
  linarith

/-- **Equation (4.61)**, the logarithmic-geometric mean inequality. -/
theorem log_sub_log_div_sub_le_one_div_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Real.log a - Real.log b) / (a - b) ≤ 1 / √(a * b) := by
  wlog h : b < a generalizing a b
  · have h' := this hb ha hab.symm (lt_of_le_of_ne (not_lt.1 h) hab)
    rwa [mul_comm, ← neg_sub (Real.log a), ← neg_sub a, neg_div_neg_eq] at h'
  have hp : 0 < √a := Real.sqrt_pos.2 ha
  have hq : 0 < √b := Real.sqrt_pos.2 hb
  have key := two_mul_log_le_sub_inv ((one_le_div hq).2 (Real.sqrt_le_sqrt h.le))
  rw [Real.log_div hp.ne' hq.ne', Real.log_sqrt ha.le, Real.log_sqrt hb.le] at key
  have h₁ : √a / √b - (√a / √b)⁻¹ = 1 / √(a * b) * (a - b) := by
    rw [Real.sqrt_mul ha.le]
    field_simp
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [div_le_iff₀ (sub_pos.2 h)]
  linarith

/-! ### Partial fractions -/

/-- A primitive of `u ↦ 1 / ((a + u) * (b + u))` for `a ≠ b`, from the partial fraction
decomposition. -/
private theorem hasDerivAt_log_sub_log_div {a b u : ℝ} (hab : a ≠ b) (hau : 0 < a + u)
    (hbu : 0 < b + u) :
    HasDerivAt (fun u : ℝ ↦ (Real.log (b + u) - Real.log (a + u)) / (a - b))
      (1 / ((a + u) * (b + u))) u := by
  have ha : HasDerivAt (fun u : ℝ ↦ Real.log (a + u)) (1 / (a + u)) u :=
    ((hasDerivAt_id' u).const_add a).log hau.ne'
  have hb : HasDerivAt (fun u : ℝ ↦ Real.log (b + u)) (1 / (b + u)) u :=
    ((hasDerivAt_id' u).const_add b).log hbu.ne'
  refine ((hb.sub ha).div_const (a - b)).congr_deriv ?_
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  field_simp
  ring

private theorem tendsto_log_sub_log_atTop (a b : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.log (b + u) - Real.log (a + u)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun u : ℝ ↦ 1 + (b - a) / (a + u)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ a tendsto_id))
  have h₂ := (Real.continuousAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).tendsto.comp h₁
  rw [add_zero, Real.log_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (-a), eventually_gt_atTop (-b)] with u hua hub
  have ha : a + u ≠ 0 := by linarith
  have hb : b + u ≠ 0 := by linarith
  rw [Function.comp_apply, ← Real.log_div hb ha]
  congr 1
  field_simp
  ring

/-- A primitive of `u ↦ 1 / ((a + u) * (a + u))`. -/
private theorem hasDerivAt_neg_inv_add {a u : ℝ} (hau : 0 < a + u) :
    HasDerivAt (fun u : ℝ ↦ -(a + u)⁻¹) (1 / ((a + u) * (a + u))) u := by
  refine (((hasDerivAt_id' u).const_add a).inv hau.ne').neg.congr_deriv ?_
  have := hau.ne'
  field_simp

private theorem tendsto_neg_inv_add_atTop (a : ℝ) :
    Tendsto (fun u : ℝ ↦ -(a + u)⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop a tendsto_id)).neg

theorem integrableOn_Ioi_one_div_add_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ 1 / ((a + u) * (b + u))) (Ioi 0) := by
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((a + u) * (b + u)) := fun u hu ↦ by
    have hu' : 0 < u := hu
    positivity
  obtain rfl | hab := eq_or_ne a b
  · exact integrableOn_Ioi_deriv_of_nonneg'
      (fun u hu ↦ hasDerivAt_neg_inv_add (add_pos_of_pos_of_nonneg ha hu)) hpos
      (tendsto_neg_inv_add_atTop a)
  · exact integrableOn_Ioi_deriv_of_nonneg'
      (fun u hu ↦ hasDerivAt_log_sub_log_div hab (add_pos_of_pos_of_nonneg ha hu)
        (add_pos_of_pos_of_nonneg hb hu)) hpos
      ((tendsto_log_sub_log_atTop a b).div_const (a - b))

/-- The integral `∫_0^∞ du / (a + u)² = 1 / a`. -/
theorem integral_Ioi_one_div_add_mul_add_self {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), 1 / ((a + u) * (a + u)) = 1 / a := by
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((a + u) * (a + u)) := fun u hu ↦ by
    have hu' : 0 < u := hu
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun u hu ↦ hasDerivAt_neg_inv_add (add_pos_of_pos_of_nonneg ha hu)) hpos
    (tendsto_neg_inv_add_atTop a)]
  simp

/-- Partial fractions: `∫_0^∞ du / ((a + u)(b + u)) = (log a - log b)/(a - b)`. -/
theorem integral_Ioi_one_div_add_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∫ u in Ioi (0 : ℝ), 1 / ((a + u) * (b + u)) = (Real.log a - Real.log b) / (a - b) := by
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((a + u) * (b + u)) := fun u hu ↦ by
    have hu' : 0 < u := hu
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun u hu ↦ hasDerivAt_log_sub_log_div hab (add_pos_of_pos_of_nonneg ha hu)
      (add_pos_of_pos_of_nonneg hb hu)) hpos
    ((tendsto_log_sub_log_atTop a b).div_const (a - b))]
  rw [add_zero, add_zero, zero_div, zero_sub, ← neg_div, neg_sub]

theorem integral_Ioi_one_div_add_mul_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), 1 / ((a + u) * (b + u)) ≤ 1 / √(a * b) := by
  obtain rfl | hab := eq_or_ne a b
  · rw [integral_Ioi_one_div_add_mul_add_self ha, Real.sqrt_mul_self ha.le]
  · rw [integral_Ioi_one_div_add_mul_add ha hb hab]
    exact log_sub_log_div_sub_le_one_div_sqrt ha hb hab

/-! ### The integral over the complement of the interval, equation (4.59) -/

private theorem compl_Icc_eq_union (a b : ℝ) : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
  ext z
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]

/-- For `z ≤ 0` and `x, y ≥ 0` the absolute values in (4.59) are resolved. -/
private theorem one_div_one_add_abs_mul_of_nonpos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ≤ 0) :
    1 / ((1 + |x - z|) * (1 + |z - y|)) = 1 / ((1 + x + -z) * (1 + y + -z)) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  congr 2 <;> ring

/-- For `z = u + L ≥ L` and `x, y ≤ L` the absolute values in (4.59) are resolved. -/
private theorem one_div_one_add_abs_mul_of_nonneg {L x y u : ℝ} (hx : x ≤ L) (hy : y ≤ L)
    (hu : 0 ≤ u) :
    1 / ((1 + |x - (u + L)|) * (1 + |u + L - y|)) =
      1 / ((1 + L - x + u) * (1 + L - y + u)) := by
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  congr 2 <;> ring

private theorem integrableOn_Iio_one_div_one_add_abs_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun z : ℝ ↦ 1 / ((1 + |x - z|) * (1 + |z - y|))) (Iio 0) := by
  have h : IntegrableOn (fun u : ℝ ↦ 1 / ((1 + x + u) * (1 + y + u))) (Ioi (-0)) := by
    rw [neg_zero]
    exact integrableOn_Ioi_one_div_add_mul_add (by linarith) (by linarith)
  exact h.comp_neg_Iio.congr_fun
    (fun z hz ↦ (one_div_one_add_abs_mul_of_nonpos hx hy (mem_Iio.1 hz).le).symm) measurableSet_Iio

/-- The integral over `(-∞, 0)` in (4.59), after the substitution `z = -u`. -/
private theorem integral_Iio_one_div_one_add_abs_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ z in Iio (0 : ℝ), 1 / ((1 + |x - z|) * (1 + |z - y|)) =
      ∫ u in Ioi (0 : ℝ), 1 / ((1 + x + u) * (1 + y + u)) :=
  calc ∫ z in Iio (0 : ℝ), 1 / ((1 + |x - z|) * (1 + |z - y|))
    _ = ∫ z in Iic (-0 : ℝ), 1 / ((1 + |x - z|) * (1 + |z - y|)) := by
      rw [neg_zero, integral_Iic_eq_integral_Iio]
    _ = ∫ u in Ioi (0 : ℝ), 1 / ((1 + |x - -u|) * (1 + |-u - y|)) :=
      (integral_comp_neg_Ioi 0 fun z : ℝ ↦ 1 / ((1 + |x - z|) * (1 + |z - y|))).symm
    _ = ∫ u in Ioi (0 : ℝ), 1 / ((1 + x + u) * (1 + y + u)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have h := one_div_one_add_abs_mul_of_nonpos hx hy (neg_nonpos.2 (mem_Ioi.1 hu).le)
      rwa [neg_neg] at h

private theorem integrableOn_Ioi_one_div_one_add_abs_mul {L x y : ℝ} (hx : x ≤ L) (hy : y ≤ L) :
    IntegrableOn (fun z : ℝ ↦ 1 / ((1 + |x - z|) * (1 + |z - y|))) (Ioi L) := by
  rw [← (measurePreserving_add_right volume L).integrableOn_comp_preimage
    (measurableEmbedding_addRight L), preimage_add_const_Ioi, sub_self]
  exact (integrableOn_Ioi_one_div_add_mul_add (a := 1 + L - x) (b := 1 + L - y) (by linarith)
    (by linarith)).congr_fun
    (fun u hu ↦ (one_div_one_add_abs_mul_of_nonneg hx hy (mem_Ioi.1 hu).le).symm) measurableSet_Ioi

/-- The integral over `(L, ∞)` in (4.59), after the substitution `z = u + L`. -/
private theorem integral_Ioi_one_div_one_add_abs_mul {L x y : ℝ} (hx : x ≤ L) (hy : y ≤ L) :
    ∫ z in Ioi L, 1 / ((1 + |x - z|) * (1 + |z - y|)) =
      ∫ u in Ioi (0 : ℝ), 1 / ((1 + L - x + u) * (1 + L - y + u)) := by
  have h := (measurePreserving_add_right volume L).setIntegral_preimage_emb
    (measurableEmbedding_addRight L) (fun z : ℝ ↦ 1 / ((1 + |x - z|) * (1 + |z - y|))) (Ioi L)
  rw [preimage_add_const_Ioi, sub_self] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
    one_div_one_add_abs_mul_of_nonneg hx hy (mem_Ioi.1 hu).le

theorem integrableOn_compl_Icc_one_div_one_add_abs_mul {L x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) :
    IntegrableOn (fun z : ℝ ↦ 1 / ((1 + |x - z|) * (1 + |z - y|))) (Icc 0 L)ᶜ := by
  rw [compl_Icc_eq_union]
  exact (integrableOn_Iio_one_div_one_add_abs_mul hx.1 hy.1).union
    (integrableOn_Ioi_one_div_one_add_abs_mul hx.2 hy.2)

/-- The integral in (4.59) is the sum of the integrals over `(L, ∞)` and `(-∞, 0)`, in which the
absolute values are resolved. -/
theorem integral_compl_Icc_one_div_one_add_abs_mul_eq_add {L x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) :
    ∫ z in (Icc 0 L)ᶜ, 1 / ((1 + |x - z|) * (1 + |z - y|)) =
      (∫ u in Ioi (0 : ℝ), 1 / ((1 + L - x + u) * (1 + L - y + u))) +
        ∫ u in Ioi (0 : ℝ), 1 / ((1 + x + u) * (1 + y + u)) := by
  have hL : (0 : ℝ) ≤ L := hx.1.trans hx.2
  rw [compl_Icc_eq_union, setIntegral_union
    ((Iic_disjoint_Ioi hL).mono_left Iio_subset_Iic_self) measurableSet_Ioi
    (integrableOn_Iio_one_div_one_add_abs_mul hx.1 hy.1)
    (integrableOn_Ioi_one_div_one_add_abs_mul hx.2 hy.2),
    integral_Iio_one_div_one_add_abs_mul hx.1 hy.1,
    integral_Ioi_one_div_one_add_abs_mul hx.2 hy.2, add_comm]

/-- **Equation (4.59)**, the evaluation of the integral (for `x ≠ y`) by a partial fraction
decomposition. -/
theorem integral_compl_Icc_one_div_one_add_abs_mul {L x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) (hxy : x ≠ y) :
    ∫ z in (Icc 0 L)ᶜ, 1 / ((1 + |x - z|) * (1 + |z - y|)) =
      (Real.log (1 + L - y) - Real.log (1 + L - x)) / (x - y) +
        (Real.log (1 + x) - Real.log (1 + y)) / (x - y) := by
  have h₁ : 1 + L - x ≠ 1 + L - y := fun h ↦ hxy (by linarith)
  have h₂ : 1 + x ≠ 1 + y := fun h ↦ hxy (by linarith)
  have e₁ : 1 + L - x - (1 + L - y) = -(x - y) := by ring
  have e₂ : 1 + x - (1 + y) = x - y := by ring
  rw [integral_compl_Icc_one_div_one_add_abs_mul_eq_add hx hy,
    integral_Ioi_one_div_add_mul_add (by linarith [hx.2]) (by linarith [hy.2]) h₁,
    integral_Ioi_one_div_add_mul_add (by linarith [hx.1]) (by linarith [hy.1]) h₂,
    e₁, e₂, div_neg, ← neg_div, neg_sub]

/-- **Equation (4.59)**, first inequality: an application of the logarithmic-geometric mean
inequality (4.61). -/
theorem log_sub_log_div_sub_add_le_one_div_sqrt_add {L x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) (hxy : x ≠ y) :
    (Real.log (1 + L - y) - Real.log (1 + L - x)) / (x - y) +
        (Real.log (1 + x) - Real.log (1 + y)) / (x - y) ≤
      1 / √((1 + L - y) * (1 + L - x)) + 1 / √((1 + y) * (1 + x)) := by
  have h₁ := log_sub_log_div_sub_le_one_div_sqrt (a := 1 + L - y) (b := 1 + L - x)
    (by linarith [hy.2]) (by linarith [hx.2]) fun h ↦ hxy (by linarith)
  have h₂ := log_sub_log_div_sub_le_one_div_sqrt (a := 1 + x) (b := 1 + y)
    (by linarith [hx.1]) (by linarith [hy.1]) fun h ↦ hxy (by linarith)
  have e₁ : 1 + L - y - (1 + L - x) = x - y := by ring
  have e₂ : 1 + x - (1 + y) = x - y := by ring
  rw [e₁] at h₁
  rw [e₂, mul_comm (1 + x) (1 + y)] at h₂
  exact add_le_add h₁ h₂

private theorem one_div_sqrt_mul_le_sqrt_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 1 / a ≤ c) (hd : 1 / b ≤ d) : 1 / √(a * b) ≤ √(c * d) := by
  have hc₀ : 0 ≤ c := (one_div_pos.2 ha).le.trans hc
  have h : 1 / √(a * b) = √(1 / a * (1 / b)) := by
    rw [one_div, ← Real.sqrt_inv, mul_inv, one_div, one_div]
  rw [h]
  exact Real.sqrt_le_sqrt (mul_le_mul hc hd (one_div_pos.2 hb).le hc₀)

/-- **Equation (4.59)**, second inequality. -/
theorem one_div_sqrt_add_one_div_sqrt_le_two_mul_sqrt {L x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) :
    1 / √((1 + L - y) * (1 + L - x)) + 1 / √((1 + y) * (1 + x)) ≤
      2 * √(boundaryWeight L y * boundaryWeight L x) := by
  have h₁ := one_div_sqrt_mul_le_sqrt_mul (a := 1 + L - y) (b := 1 + L - x) (by linarith [hy.2])
    (by linarith [hx.2]) (one_div_one_add_sub_le_boundaryWeight L y)
    (one_div_one_add_sub_le_boundaryWeight L x)
  have h₂ := one_div_sqrt_mul_le_sqrt_mul (a := 1 + y) (b := 1 + x) (by linarith [hy.1])
    (by linarith [hx.1]) (one_div_one_add_le_boundaryWeight L y)
    (one_div_one_add_le_boundaryWeight L x)
  linarith

/-- **Equation (4.59)**: for `x, y ∈ [0, L]` the integral over the complement of `[0, L]` is
bounded by `2 √(h_L (x) h_L (y))`. For `x ≠ y` this is the evaluation of the integral followed by
the two inequalities in (4.59); for `x = y` the integral is `1 / (1 + L - x) + 1 / (1 + x)`. -/
theorem integral_compl_Icc_one_div_one_add_abs_mul_le {L x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) :
    ∫ z in (Icc 0 L)ᶜ, 1 / ((1 + |x - z|) * (1 + |z - y|)) ≤
      2 * √(boundaryWeight L x * boundaryWeight L y) := by
  obtain rfl | hxy := eq_or_ne x y
  · rw [integral_compl_Icc_one_div_one_add_abs_mul_eq_add hx hx,
      integral_Ioi_one_div_add_mul_add_self (by linarith [hx.2]),
      integral_Ioi_one_div_add_mul_add_self (by linarith [hx.1]),
      Real.sqrt_mul_self (boundaryWeight_pos hx).le]
    linarith [one_div_one_add_le_boundaryWeight L x, one_div_one_add_sub_le_boundaryWeight L x]
  · rw [integral_compl_Icc_one_div_one_add_abs_mul hx hy hxy, mul_comm (boundaryWeight L x)]
    exact (log_sub_log_div_sub_add_le_one_div_sqrt_add hx hy hxy).trans
      (one_div_sqrt_add_one_div_sqrt_le_two_mul_sqrt hx hy)

/-! ### The integral of `h_l`, equation (4.63) -/

private theorem integral_one_div_one_add {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..c, 1 / (1 + t) = Real.log (1 + c) := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := c) (fun t : ℝ ↦ 1 / t) 1
  rw [add_zero, integral_one_div_of_pos one_pos (by linarith), div_one] at h
  exact h

/-- **Equation (4.63)**, first equality: by the symmetry of `h_L`, its integral is twice the
integral over the left half of the interval, on which `h_L (t) = 1 / (1 + t)`. -/
theorem integral_boundaryWeight_eq_two_mul {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, boundaryWeight L t = 2 * ∫ t in (0 : ℝ)..L / 2, 1 / (1 + t) := by
  have hint : ∀ {a b : ℝ}, a ∈ Icc 0 L → b ∈ Icc 0 L →
      IntervalIntegrable (boundaryWeight L) volume a b := fun ha hb ↦
    ((continuousOn_boundaryWeight L).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h₁ : ∫ t in (0 : ℝ)..L / 2, boundaryWeight L t = ∫ t in (0 : ℝ)..L / 2, 1 / (1 + t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht
    exact boundaryWeight_of_le_half ht.1 ht.2
  have h₂ : ∫ t in L / 2..L, boundaryWeight L t = ∫ t in (0 : ℝ)..L / 2, boundaryWeight L t := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := L / 2) (boundaryWeight L) L
    have e : L - L / 2 = L / 2 := by ring
    simp only [boundaryWeight_sub_left, sub_zero, e] at h
    exact h.symm
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint ⟨le_rfl, hL⟩ hmid)
    (hint hmid ⟨hL, le_rfl⟩), h₂, h₁, two_mul]

/-- **Equation (4.63)**. -/
theorem integral_boundaryWeight {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, boundaryWeight L t = 2 * Real.log (1 + L / 2) := by
  rw [integral_boundaryWeight_eq_two_mul hL, integral_one_div_one_add (by positivity)]

/-! ### The double integral, equation (4.70) -/

/-- **Equation (4.70)**, inner integral. -/
theorem integral_one_div_one_add_abs_sub {L y : ℝ} (hy : y ∈ Icc 0 L) :
    ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) = Real.log (1 + y) + Real.log (1 + L - y) := by
  have hcont : Continuous fun x : ℝ ↦ 1 / (1 + |x - y|) :=
    continuous_const.div (by fun_prop) fun x ↦ by positivity
  have h₁ : ∫ x in (0 : ℝ)..y, 1 / (1 + |x - y|) = Real.log (1 + y) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
      (fun s : ℝ ↦ 1 / (1 + s)) y
    rw [sub_self, sub_zero, integral_one_div_one_add hy.1] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hy.1] at hx
    rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
  have h₂ : ∫ x in y..L, 1 / (1 + |x - y|) = Real.log (1 + L - y) := by
    have h := intervalIntegral.integral_comp_sub_right (a := y) (b := L)
      (fun s : ℝ ↦ 1 / (1 + s)) y
    rw [sub_self, integral_one_div_one_add (by linarith [hy.2]), ← add_sub_assoc] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hy.2] at hx
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 y)
    (hcont.intervalIntegrable y L), h₁, h₂]

theorem integral_one_div_one_add_abs_sub_le {L y : ℝ} (hy : y ∈ Icc 0 L) :
    ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) ≤ 2 * Real.log (1 + L) := by
  rw [integral_one_div_one_add_abs_sub hy, two_mul]
  exact add_le_add (Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2]))
    (Real.log_le_log (by linarith [hy.2]) (by linarith [hy.1]))

/-- The first step of (4.70) for a continuous nonnegative function `g` in place of `h_l`: by
`a b ≤ (a² + b²) / 2`, the symmetry of the kernel and Fubini's theorem. -/
private theorem integral_integral_sqrt_mul_sqrt_div_le {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : Continuous g) (hg₀ : ∀ t, 0 ≤ g t) :
    ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, √(g x) * √(g y) / (1 + |x - y|) ≤
      ∫ y in (0 : ℝ)..L, g y * ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) := by
  have hpos : ∀ p : ℝ × ℝ, 1 + |p.1 - p.2| ≠ 0 := fun p ↦ by positivity
  have hΦ : Continuous (Function.uncurry fun x y : ℝ ↦ √(g x) * √(g y) / (1 + |x - y|)) :=
    Continuous.div (by fun_prop) (by fun_prop) hpos
  have h₁ : Continuous (Function.uncurry fun x y : ℝ ↦ g x / (1 + |x - y|)) :=
    Continuous.div (by fun_prop) (by fun_prop) hpos
  have h₂ : Continuous (Function.uncurry fun x y : ℝ ↦ g y / (1 + |x - y|)) :=
    Continuous.div (by fun_prop) (by fun_prop) hpos
  have hint : ∀ {F : ℝ → ℝ → ℝ}, Continuous (Function.uncurry F) → ∀ x : ℝ,
      IntervalIntegrable (F x) volume 0 L := fun hF x ↦
    (hF.uncurry_left x).intervalIntegrable 0 L
  have hint' : ∀ {F : ℝ → ℝ → ℝ}, Continuous (Function.uncurry F) →
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..L, F x y) volume 0 L := fun hF ↦
    Continuous.intervalIntegrable
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 L) 0 L
  have hle : ∀ x y : ℝ, √(g x) * √(g y) / (1 + |x - y|) ≤
      1 / 2 * (g x / (1 + |x - y|)) + 1 / 2 * (g y / (1 + |x - y|)) := by
    intro x y
    have h := two_mul_le_add_sq √(g x) √(g y)
    rw [Real.sq_sqrt (hg₀ x), Real.sq_sqrt (hg₀ y)] at h
    calc √(g x) * √(g y) / (1 + |x - y|)
      _ ≤ (g x + g y) / 2 / (1 + |x - y|) := by
        gcongr
        linarith
      _ = 1 / 2 * (g x / (1 + |x - y|)) + 1 / 2 * (g y / (1 + |x - y|)) := by ring
  have hswap : ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g y / (1 + |x - y|) =
      ∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, g y / (1 + |x - y|) :=
    intervalIntegral_intervalIntegral_swap
      ((h₂.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hR₁ : ∀ x : ℝ, ∫ y in (0 : ℝ)..L, g x / (1 + |x - y|) =
      g x * ∫ y in (0 : ℝ)..L, 1 / (1 + |y - x|) := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [abs_sub_comm, mul_one_div]
  have hR₂ : ∀ y : ℝ, ∫ x in (0 : ℝ)..L, g y / (1 + |x - y|) =
      g y * ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) := by
    intro y
    rw [← intervalIntegral.integral_const_mul]
    simp only [mul_one_div]
  calc ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, √(g x) * √(g y) / (1 + |x - y|)
    _ ≤ ∫ x in (0 : ℝ)..L, (1 / 2 * (∫ y in (0 : ℝ)..L, g x / (1 + |x - y|)) +
          1 / 2 * ∫ y in (0 : ℝ)..L, g y / (1 + |x - y|)) := by
      refine intervalIntegral.integral_mono_on hL (hint' hΦ)
        (((hint' h₁).const_mul _).add ((hint' h₂).const_mul _)) fun x _ ↦ ?_
      calc ∫ y in (0 : ℝ)..L, √(g x) * √(g y) / (1 + |x - y|)
        _ ≤ ∫ y in (0 : ℝ)..L, (1 / 2 * (g x / (1 + |x - y|)) +
              1 / 2 * (g y / (1 + |x - y|))) :=
          intervalIntegral.integral_mono_on hL (hint hΦ x)
            (((hint h₁ x).const_mul _).add ((hint h₂ x).const_mul _)) fun y _ ↦ hle x y
        _ = 1 / 2 * (∫ y in (0 : ℝ)..L, g x / (1 + |x - y|)) +
              1 / 2 * ∫ y in (0 : ℝ)..L, g y / (1 + |x - y|) := by
          rw [intervalIntegral.integral_add ((hint h₁ x).const_mul _) ((hint h₂ x).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = 1 / 2 * (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g x / (1 + |x - y|)) +
          1 / 2 * ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g y / (1 + |x - y|) := by
      rw [intervalIntegral.integral_add ((hint' h₁).const_mul _) ((hint' h₂).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = ∫ y in (0 : ℝ)..L, g y * ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) := by
      rw [hswap]
      simp_rw [hR₁, hR₂]
      ring

/-- **Equation (4.70)**, first inequality: by `a b ≤ (a² + b²) / 2`, the symmetry of the kernel
and Fubini's theorem. -/
theorem integral_integral_sqrt_boundaryWeight_div_le_integral_mul {L : ℝ} (hL : 0 ≤ L) :
    ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
      √(boundaryWeight L x) * √(boundaryWeight L y) / (1 + |x - y|) ≤
      ∫ y in (0 : ℝ)..L, boundaryWeight L y * ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) := by
  -- a continuous function on `ℝ` which agrees with `h_L` on `[0, L]`
  set g : ℝ → ℝ := fun t ↦ boundaryWeight L (max 0 (min t L)) with hg_def
  have hmem : ∀ t : ℝ, max 0 (min t L) ∈ Icc 0 L := fun t ↦
    ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩
  have hg : Continuous g := (continuousOn_boundaryWeight L).comp_continuous (by fun_prop) hmem
  have hg₀ : ∀ t : ℝ, 0 ≤ g t := fun t ↦ (boundaryWeight_pos (hmem t)).le
  have hgh : ∀ t ∈ uIcc 0 L, boundaryWeight L t = g t := by
    intro t ht
    rw [uIcc_of_le hL] at ht
    simp only [hg_def, min_eq_left ht.2, max_eq_right ht.1]
  refine le_of_eq_of_le ?_ ((integral_integral_sqrt_mul_sqrt_div_le hL hg hg₀).trans_eq ?_)
  · exact intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ by
      simp only [hgh x hx, hgh y hy]
  · exact intervalIntegral.integral_congr fun y hy ↦ by simp only [hgh y hy]

/-- **Equation (4.70)**. -/
theorem integral_integral_sqrt_boundaryWeight_div_le {L : ℝ} (hL : 0 ≤ L) :
    ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
      √(boundaryWeight L x) * √(boundaryWeight L y) / (1 + |x - y|) ≤
      4 * Real.log (1 + L) * Real.log (1 + L / 2) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ Real.log (1 + y) + Real.log (1 + L - y)) (Icc 0 L) :=
    (ContinuousOn.log (by fun_prop) fun y hy ↦ by linarith [hy.1]).add
      (ContinuousOn.log (by fun_prop) fun y hy ↦ by linarith [hy.2])
  calc ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
        √(boundaryWeight L x) * √(boundaryWeight L y) / (1 + |x - y|)
    _ ≤ ∫ y in (0 : ℝ)..L, boundaryWeight L y * ∫ x in (0 : ℝ)..L, 1 / (1 + |x - y|) :=
      integral_integral_sqrt_boundaryWeight_div_le_integral_mul hL
    _ = ∫ y in (0 : ℝ)..L, (Real.log (1 + y) + Real.log (1 + L - y)) * boundaryWeight L y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hL] at hy
      rw [integral_one_div_one_add_abs_sub hy, mul_comm]
    _ ≤ ∫ y in (0 : ℝ)..L, 2 * Real.log (1 + L) * boundaryWeight L y := by
      refine intervalIntegral.integral_mono_on hL
        ((hlog.mul (continuousOn_boundaryWeight L)).intervalIntegrable_of_Icc hL)
        (((continuousOn_boundaryWeight L).intervalIntegrable_of_Icc hL).const_mul _)
        fun y hy ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (boundaryWeight_pos hy).le
      rw [← integral_one_div_one_add_abs_sub hy]
      exact integral_one_div_one_add_abs_sub_le hy
    _ = 4 * Real.log (1 + L) * Real.log (1 + L / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_boundaryWeight hL]
      ring

/-! ### Versions for the sine kernel

The following statements are the estimates above for the sine kernel with parameter `l` on the
interval `[0, β]`, that is, after the change of variables `x ↦ l x` of equations (4.58) and
(4.67), one variable at a time. -/

/-- **Equation (4.68)** / Lemma A.2.1 for the sine kernel. -/
theorem abs_sineKernel_le_three_mul_div {l : ℝ} (hl : 0 ≤ l) (q : ℝ) :
    |sineKernel l q| ≤ 3 * l / π / (1 + l * |q|) := by
  have h := Real.abs_iteratedDeriv_sinc_le_three_div_one_add_abs 0 (l * q)
  rw [iteratedDeriv_zero, abs_mul, abs_of_nonneg hl] at h
  rw [sineKernel, abs_mul, abs_of_nonneg (div_nonneg hl Real.pi_pos.le)]
  calc l / π * |Real.sinc (l * q)|
    _ ≤ l / π * (3 / (1 + l * |q|)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hl Real.pi_pos.le)
    _ = 3 * l / π / (1 + l * |q|) := by ring

theorem integrableOn_compl_Icc_abs_sineKernel_mul (l β x y : ℝ) :
    IntegrableOn (fun z : ℝ ↦ |sineKernel l (x - z)| * |sineKernel l (z - y)|) (Icc 0 β)ᶜ := by
  have h := (integrable_sineKernel_mul_sineKernel l x y).norm
  simp only [norm_mul, Real.norm_eq_abs] at h
  exact h.integrableOn

/-- The change of variables `w = l z` in an integral over the complement of `[0, β]`. -/
private theorem setIntegral_compl_Icc_comp_mul_left {l : ℝ} (hl : 0 < l) (β : ℝ) (G : ℝ → ℝ) :
    ∫ z in (Icc 0 β)ᶜ, G (l * z) = l⁻¹ * ∫ w in (Icc 0 (β * l))ᶜ, G w := by
  have hpre : (fun z : ℝ ↦ l * z) ⁻¹' (Icc 0 (β * l))ᶜ = (Icc 0 β)ᶜ := by
    rw [preimage_compl, preimage_const_mul_Icc₀ _ _ hl, zero_div, mul_div_cancel_right₀ _ hl.ne']
  have h := Measure.integral_comp_mul_left ((Icc 0 (β * l))ᶜ.indicator G) l
  rw [integral_indicator measurableSet_Icc.compl, abs_of_pos (inv_pos.2 hl), smul_eq_mul] at h
  rw [← h, ← integral_indicator measurableSet_Icc.compl, ← hpre]
  congr 1

/-- **Equations (4.58), (4.59)** for the sine kernel: for `x, y ∈ [0, β]`,
`∫_{ℝ∖[0,β]} |k_l(x - z)| |k_l(z - y)| dz ≤ (18 l / π²) √(h_{βl}(l x) h_{βl}(l y))`. -/
theorem integral_compl_Icc_abs_sineKernel_mul_le {l β x y : ℝ} (hl : 0 < l) (hx : x ∈ Icc 0 β)
    (hy : y ∈ Icc 0 β) :
    ∫ z in (Icc 0 β)ᶜ, |sineKernel l (x - z)| * |sineKernel l (z - y)| ≤
      18 * l / π ^ 2 * √(boundaryWeight (β * l) (l * x) * boundaryWeight (β * l) (l * y)) := by
  have hx' : l * x ∈ Icc 0 (β * l) :=
    ⟨mul_nonneg hl.le hx.1, by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx.2 hl.le⟩
  have hy' : l * y ∈ Icc 0 (β * l) :=
    ⟨mul_nonneg hl.le hy.1, by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy.2 hl.le⟩
  have hsinc : ∀ t : ℝ, |Real.sinc t| ≤ 3 / (1 + |t|) := fun t ↦ by
    simpa using Real.abs_iteratedDeriv_sinc_le_three_div_one_add_abs 0 t
  calc ∫ z in (Icc 0 β)ᶜ, |sineKernel l (x - z)| * |sineKernel l (z - y)|
    _ = ∫ z in (Icc 0 β)ᶜ,
          (l / π) ^ 2 * (|Real.sinc (l * x - l * z)| * |Real.sinc (l * z - l * y)|) := by
      refine setIntegral_congr_fun measurableSet_Icc.compl fun z _ ↦ ?_
      simp only [sineKernel, abs_mul, mul_sub, abs_of_pos (div_pos hl Real.pi_pos)]
      ring
    _ = l⁻¹ * ∫ w in (Icc 0 (β * l))ᶜ,
          (l / π) ^ 2 * (|Real.sinc (l * x - w)| * |Real.sinc (w - l * y)|) :=
      setIntegral_compl_Icc_comp_mul_left hl β fun w ↦
        (l / π) ^ 2 * (|Real.sinc (l * x - w)| * |Real.sinc (w - l * y)|)
    _ ≤ l⁻¹ * ∫ w in (Icc 0 (β * l))ᶜ,
          (l / π) ^ 2 * 9 * (1 / ((1 + |l * x - w|) * (1 + |w - l * y|))) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hl).le
      refine integral_mono_of_nonneg (.of_forall fun w ↦ ?_)
        ((integrableOn_compl_Icc_one_div_one_add_abs_mul hx' hy').const_mul _)
        (.of_forall fun w ↦ ?_)
      · exact mul_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · calc (l / π) ^ 2 * (|Real.sinc (l * x - w)| * |Real.sinc (w - l * y)|)
          _ ≤ (l / π) ^ 2 * (3 / (1 + |l * x - w|) * (3 / (1 + |w - l * y|))) := by
            gcongr
            exacts [hsinc _, hsinc _]
          _ = (l / π) ^ 2 * 9 * (1 / ((1 + |l * x - w|) * (1 + |w - l * y|))) := by
            have hA : (1 + |l * x - w|) ≠ 0 := by positivity
            have hB : (1 + |w - l * y|) ≠ 0 := by positivity
            field_simp
            ring
    _ = l⁻¹ * ((l / π) ^ 2 * 9 *
          ∫ w in (Icc 0 (β * l))ᶜ, 1 / ((1 + |l * x - w|) * (1 + |w - l * y|))) := by
      rw [integral_const_mul]
    _ ≤ l⁻¹ * ((l / π) ^ 2 * 9 *
          (2 * √(boundaryWeight (β * l) (l * x) * boundaryWeight (β * l) (l * y)))) := by
      gcongr
      exact integral_compl_Icc_one_div_one_add_abs_mul_le hx' hy'
    _ = 18 * l / π ^ 2 * √(boundaryWeight (β * l) (l * x) * boundaryWeight (β * l) (l * y)) := by
      field_simp
      ring

/-- **Equation (4.63)** after the change of variables. -/
theorem integral_boundaryWeight_mul {l β : ℝ} (hl : 0 < l) (hβ : 0 ≤ β) :
    ∫ x in (0 : ℝ)..β, boundaryWeight (β * l) (l * x) = 2 / l * Real.log (1 + β * l / 2) := by
  rw [intervalIntegral.integral_comp_mul_left (boundaryWeight (β * l)) hl.ne', mul_zero,
    mul_comm l β, integral_boundaryWeight (mul_nonneg hβ hl.le), smul_eq_mul]
  ring

/-- **Equation (4.70)** after the change of variables. -/
theorem integral_integral_sqrt_boundaryWeight_mul_div_le {l β : ℝ} (hl : 0 < l) (hβ : 0 ≤ β) :
    ∫ x in (0 : ℝ)..β, ∫ y in (0 : ℝ)..β,
      √(boundaryWeight (β * l) (l * x)) * √(boundaryWeight (β * l) (l * y)) /
        (1 + l * |x - y|) ≤
      4 / l ^ 2 * Real.log (1 + β * l) * Real.log (1 + β * l / 2) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → ℝ, ∀ s t, Φ s t =
      √(boundaryWeight (β * l) s) * √(boundaryWeight (β * l) t) / (1 + |s - t|) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have h₁ : ∀ x : ℝ, ∫ y in (0 : ℝ)..β,
      √(boundaryWeight (β * l) (l * x)) * √(boundaryWeight (β * l) (l * y)) /
        (1 + l * |x - y|) = l⁻¹ * ∫ t in (0 : ℝ)..β * l, Φ (l * x) t := by
    intro x
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := β) (Φ (l * x)) hl.ne'
    rw [mul_zero, mul_comm l β, smul_eq_mul] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [hΦ, ← mul_sub, abs_mul, abs_of_pos hl]
  have h₂ : ∫ x in (0 : ℝ)..β, ∫ t in (0 : ℝ)..β * l, Φ (l * x) t =
      l⁻¹ * ∫ s in (0 : ℝ)..β * l, ∫ t in (0 : ℝ)..β * l, Φ s t := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := β)
      (fun s ↦ ∫ t in (0 : ℝ)..β * l, Φ s t) hl.ne'
    rw [mul_zero, mul_comm l β, smul_eq_mul] at h
    exact h
  have h₃ : ∫ s in (0 : ℝ)..β * l, ∫ t in (0 : ℝ)..β * l, Φ s t ≤
      4 * Real.log (1 + β * l) * Real.log (1 + β * l / 2) := by
    simp only [hΦ]
    exact integral_integral_sqrt_boundaryWeight_div_le (mul_nonneg hβ hl.le)
  simp_rw [h₁]
  rw [intervalIntegral.integral_const_mul, h₂]
  calc l⁻¹ * (l⁻¹ * ∫ s in (0 : ℝ)..β * l, ∫ t in (0 : ℝ)..β * l, Φ s t)
    _ ≤ l⁻¹ * (l⁻¹ * (4 * Real.log (1 + β * l) * Real.log (1 + β * l / 2))) := by gcongr
    _ = 4 / l ^ 2 * Real.log (1 + β * l) * Real.log (1 + β * l / 2) := by
      field_simp

/-! ### The Gaussians absorb the linear weight -/

/-- **Equations (4.56), (4.57)**: the Gaussians absorb the linear weight. -/
theorem exists_forall_one_add_abs_mul_exp_le (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) β, ∀ z : ℝ,
      (1 + |z|) * Real.exp (-(x - z) ^ 2 / 4) ≤ C := by
  refine ⟨Real.exp (β ^ 2 / 4 + 2), (Real.exp_pos _).le, fun x hx z ↦ ?_⟩
  calc (1 + |z|) * Real.exp (-(x - z) ^ 2 / 4)
    _ ≤ Real.exp |z| * Real.exp (-(x - z) ^ 2 / 4) := by
      gcongr
      linarith [Real.add_one_le_exp |z|]
    _ = Real.exp (|z| + -(x - z) ^ 2 / 4) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (β ^ 2 / 4 + 2) := by
      refine Real.exp_le_exp.2 ?_
      have h₁ : x ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      have h₂ : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      nlinarith [sq_nonneg (2 * x - z), sq_nonneg (|z| - 4)]

end EnhancedAreaLaws
