/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.FirstMainResult.MomentumCut
public import EnhancedAreaLaws.SecondMainResult.BandGapIntegral

/-!
# The decomposition into bands and gaps (thesis, equation (5.4))

The set `Γ_α` of equation (3.13) of the thesis is the union of the bands `I_n = I_n(α)`, `n : ℤ`,
and the gaps `J_n = J_n(α)` of equation (5.1) are the closed intervals between consecutive bands.
The bands and the gaps are arranged on the real line in the order
`..., J_{-2}, I_{-1} = [-2, -1], J_{-1} = [-1, 0], I_0 = [0, 1], J_0 = [1, 2], I_1, J_1, ...`,
where consecutive intervals have an endpoint in common, and for `α ≤ 1` they cover the real line.

This file proves that the bands are pairwise disjoint, that the gaps are pairwise disjoint, that
a band and a gap have at most one point in common, and that for `α ≤ 1` every real number lies in
a band or in a gap. It deduces equation (5.4) of the thesis: the squared Hilbert-Schmidt norm of
`1_{Γ_α} T_l 1_{Γ_αᶜ}`, which is the integral of the squared modulus of the kernel `t_l` of `T_l`
over `Γ_α ×ˢ Γ_αᶜ`, is the sum over all `n, m : ℤ` of the integrals `𝒳_{n,m}(l)` of equation
(5.5) over `I_n ×ˢ J_m`.

## Main statements

* `EnhancedAreaLaws.pairwise_disjoint_decayingBand`,
  `EnhancedAreaLaws.pairwise_disjoint_decayingGap`: the bands are pairwise disjoint, and so are
  the gaps.
* `EnhancedAreaLaws.subsingleton_decayingBand_inter_decayingGap`: a band and a gap have at most
  one point in common.
* `EnhancedAreaLaws.compl_decayingBandSet_subset_iUnion_decayingGap`,
  `EnhancedAreaLaws.compl_decayingBandSet_ae_eq`: for `α ≤ 1`, the complement of `Γ_α` is
  contained in the union of the gaps, and the two sets agree up to a null set.
* `EnhancedAreaLaws.setLIntegral_decayingBandSet_setLIntegral_compl`: for `α ≤ 1`, the integral
  of a measurable function over `Γ_α ×ˢ Γ_αᶜ` is the sum of its integrals over `I_n ×ˢ J_m`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_momentumCut_decayingBandSet_compl`: **equation (5.4)**,
  `‖1_{Γ_α} T_l 1_{Γ_αᶜ}‖₂ ^ 2 = ∑ (n, m) ∈ ℤ × ℤ, 𝒳_{n,m}(l)`.
* `EnhancedAreaLaws.eSchattenNorm_two_sq_bandBoundaryOperator_decayingBandSet`: the same identity
  for the adjoint operator `1_{Γ_αᶜ} T_l 1_{Γ_α}`, which occurs in the corrected form of
  equation (5.2).

## Implementation notes

* In the proofs, the bands and gaps are written as `I_n = [e_n, e_n + w_n]` and
  `J_n = [e_n + w_n, e_{n+1}]`, where `e_n` is the left endpoint of the band `I_n` and `w_n > 0`
  is its length. These numbers satisfy `e_{n+1} = e_n + 2 w_n`, so that `e : ℤ → ℝ` is strictly
  increasing, `I_n ⊆ [e_n, e_{n+1})` and `J_n ⊆ (e_n, e_{n+1}]`.
* The gaps are closed intervals. Hence the union of the gaps is larger than the complement of
  `Γ_α`: it also contains the endpoints of the bands. This countable set does not contribute to
  the integrals.
* The thesis considers decay exponents `α ∈ [0, 1]`. The lower bound `0 ≤ α` is not needed in
  this file: the bands and the gaps are pairwise disjoint for every real `α`, and they cover the
  real line as soon as the partial sums `a_n(α)` are unbounded. This is the case for all `α ≤ 1`,
  since then `a_n(α) ≥ a_n(1) ≥ log (n + 1)`.
* The sum over `ℤ × ℤ` in equation (5.4) is an unconditional sum in `ℝ≥0∞`. No integrability or
  summability has to be checked, and the identity includes the case that both sides are infinite.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EnhancedAreaLaws

/-! ### The endpoints of the bands and gaps -/

/-- The left endpoint `e_n` of the band `I_n(α)`: `e_n = 2 a_n` for `n ≥ 0` and
`e_n = -2 a_{-n}` for `n < 0`. -/
private noncomputable def bandLeft (α : ℝ) : ℤ → ℝ
  | Int.ofNat n => 2 * bandSum α n
  | Int.negSucc n => -2 * bandSum α (n + 1)

/-- The common length `w_n` of the band `I_n(α)` and of the gap `J_n(α)`: `w_n = (n + 1) ^ (-α)`
for `n ≥ 0` and `w_n = (-n) ^ (-α)` for `n < 0`. -/
private noncomputable def bandWidth (α : ℝ) : ℤ → ℝ
  | Int.ofNat n => ((n + 1 : ℕ) : ℝ) ^ (-α)
  | Int.negSucc n => ((n + 1 : ℕ) : ℝ) ^ (-α)

private theorem bandWidth_pos (α : ℝ) (n : ℤ) : 0 < bandWidth α n := by
  cases n <;> exact Real.rpow_pos_of_pos (by positivity) _

private theorem bandLeft_natCast (α : ℝ) (n : ℕ) : bandLeft α n = 2 * bandSum α n :=
  rfl

private theorem bandLeft_neg_natCast (α : ℝ) (n : ℕ) :
    bandLeft α (-(n : ℤ)) = -2 * bandSum α n := by
  cases n with
  | zero =>
    change 2 * bandSum α 0 = -2 * bandSum α 0
    simp
  | succ n => rfl

/-- The recursion `e_{n+1} = e_n + 2 w_n` for the left endpoints of the bands. -/
private theorem bandLeft_add_one (α : ℝ) (n : ℤ) :
    bandLeft α (n + 1) = bandLeft α n + 2 * bandWidth α n := by
  cases n with
  | ofNat n =>
    change 2 * bandSum α (n + 1) = 2 * bandSum α n + 2 * ((n + 1 : ℕ) : ℝ) ^ (-α)
    rw [bandSum_succ]
    ring
  | negSucc n =>
    cases n with
    | zero =>
      change 2 * bandSum α 0 = -2 * bandSum α (0 + 1) + 2 * ((0 + 1 : ℕ) : ℝ) ^ (-α)
      rw [bandSum_succ, bandSum_zero_right]
      ring
    | succ n =>
      change -2 * bandSum α (n + 1) =
        -2 * bandSum α (n + 1 + 1) + 2 * ((n + 1 + 1 : ℕ) : ℝ) ^ (-α)
      rw [bandSum_succ α (n + 1)]
      ring

/-- The band `I_n` is the interval `[e_n, e_n + w_n]`. -/
private theorem decayingBand_eq_Icc (α : ℝ) (n : ℤ) :
    decayingBand α n = Icc (bandLeft α n) (bandLeft α n + bandWidth α n) := by
  cases n <;> rfl

/-- The gap `J_n` is the interval `[e_n + w_n, e_{n+1}]`. -/
private theorem decayingGap_eq_Icc (α : ℝ) (n : ℤ) :
    decayingGap α n = Icc (bandLeft α n + bandWidth α n) (bandLeft α (n + 1)) := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    rw [bandLeft_add_one]
    change Icc (-2 * bandSum α (n + 1) + ((n + 1 : ℕ) : ℝ) ^ (-α)) (-2 * bandSum α n) =
      Icc (-2 * bandSum α (n + 1) + ((n + 1 : ℕ) : ℝ) ^ (-α))
        (-2 * bandSum α (n + 1) + 2 * ((n + 1 : ℕ) : ℝ) ^ (-α))
    rw [bandSum_succ]
    congr 1
    ring

/-- The left endpoints of the bands are strictly increasing. -/
private theorem strictMono_bandLeft (α : ℝ) : StrictMono (bandLeft α) :=
  strictMono_int_of_lt_succ fun n ↦ by
    rw [bandLeft_add_one]
    linarith [bandWidth_pos α n]

/-- The right endpoints of the bands, which are the left endpoints of the gaps, are increasing. -/
private theorem monotone_bandLeft_add_bandWidth (α : ℝ) :
    Monotone fun n ↦ bandLeft α n + bandWidth α n :=
  monotone_int_of_le_succ fun n ↦ by
    rw [bandLeft_add_one]
    linarith [bandWidth_pos α n, bandWidth_pos α (n + 1)]

private theorem decayingBand_subset_Ico (α : ℝ) (n : ℤ) :
    decayingBand α n ⊆ Ico (bandLeft α n) (bandLeft α (n + 1)) := by
  rw [decayingBand_eq_Icc, bandLeft_add_one]
  exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, bandWidth_pos α n]⟩

private theorem decayingGap_subset_Ioc (α : ℝ) (n : ℤ) :
    decayingGap α n ⊆ Ioc (bandLeft α n) (bandLeft α (n + 1)) := by
  rw [decayingGap_eq_Icc]
  exact fun x hx ↦ ⟨by linarith [hx.1, bandWidth_pos α n], hx.2⟩

/-! ### Disjointness -/

/-- The bands `I_n(α)`, `n : ℤ`, are pairwise disjoint. -/
theorem pairwise_disjoint_decayingBand (α : ℝ) :
    Pairwise (Function.onFun Disjoint (decayingBand α)) :=
  (strictMono_bandLeft α).monotone.pairwise_disjoint_on_Ico_succ.mono fun m n h ↦
    h.mono (decayingBand_subset_Ico α m) (decayingBand_subset_Ico α n)

/-- The gaps `J_n(α)`, `n : ℤ`, are pairwise disjoint. -/
theorem pairwise_disjoint_decayingGap (α : ℝ) :
    Pairwise (Function.onFun Disjoint (decayingGap α)) :=
  (strictMono_bandLeft α).monotone.pairwise_disjoint_on_Ioc_succ.mono fun m n h ↦
    h.mono (decayingGap_subset_Ioc α m) (decayingGap_subset_Ioc α n)

/-- A band `I_n(α)` and a gap `J_m(α)` have at most one point in common. -/
theorem subsingleton_decayingBand_inter_decayingGap (α : ℝ) (n m : ℤ) :
    (decayingBand α n ∩ decayingGap α m).Subsingleton := by
  rw [decayingBand_eq_Icc, decayingGap_eq_Icc]
  rcases lt_or_ge m n with h | h
  · -- the gap lies to the left of the band, a common point is the left endpoint of the band
    have h' : bandLeft α (m + 1) ≤ bandLeft α n :=
      (strictMono_bandLeft α).monotone (Int.add_one_le_iff.2 h)
    exact subsingleton_singleton.anti fun x hx ↦ le_antisymm (hx.2.2.trans h') hx.1.1
  · -- the gap lies to the right of the band, a common point is the right endpoint of the band
    have h' : bandLeft α n + bandWidth α n ≤ bandLeft α m + bandWidth α m :=
      monotone_bandLeft_add_bandWidth α h
    exact subsingleton_singleton.anti fun x hx ↦ le_antisymm hx.1.2 (h'.trans hx.2.1)

/-! ### The bands and gaps cover the real line -/

/-- For `α ≤ 1`, the partial sums `a_n(α)` are at least the harmonic numbers `a_n(1)`. -/
private theorem bandSum_one_le_bandSum {α : ℝ} (hα : α ≤ 1) (n : ℕ) :
    bandSum 1 n ≤ bandSum α n :=
  Finset.sum_le_sum fun _ hk ↦
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1) (neg_le_neg hα)

/-- For `α ≤ 1`, the partial sums `a_n(α)` are unbounded. -/
private theorem exists_abs_le_bandSum {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    ∃ n : ℕ, |x| ≤ bandSum α n := by
  refine ⟨⌈Real.exp |x|⌉₊, ?_⟩
  calc |x| = Real.log (Real.exp |x|) := (Real.log_exp _).symm
    _ ≤ Real.log (⌈Real.exp |x|⌉₊ + 1) :=
      Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (lt_add_one _).le)
    _ ≤ bandSum 1 ⌈Real.exp |x|⌉₊ := log_add_one_le_bandSum_one _
    _ ≤ bandSum α ⌈Real.exp |x|⌉₊ := bandSum_one_le_bandSum hα _

/-- For `α ≤ 1`, every real number lies in one of the intervals `[e_n, e_{n+1})`. -/
private theorem exists_mem_Ico_bandLeft {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    ∃ n : ℤ, x ∈ Ico (bandLeft α n) (bandLeft α (n + 1)) := by
  obtain ⟨N, hN⟩ := exists_abs_le_bandSum hα x
  have h₁ : bandLeft α (-(N : ℤ)) ≤ x := by
    rw [bandLeft_neg_natCast]
    linarith [neg_abs_le x, abs_nonneg x]
  have h₂ : x ≤ bandLeft α N := by
    rw [bandLeft_natCast]
    linarith [le_abs_self x, abs_nonneg x]
  -- let `n` be the largest integer with `e_n ≤ x`
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z ↦ bandLeft α z ≤ x)
    ⟨N, fun z hz ↦ (strictMono_bandLeft α).le_iff_le.1 (hz.trans h₂)⟩ ⟨-N, h₁⟩
  exact ⟨n, hn, lt_of_not_ge fun h ↦ (lt_add_one n).not_ge (hmax (n + 1) h)⟩

/-- For `α ≤ 1`, every real number outside of `Γ_α` lies in one of the gaps `J_n(α)`. -/
theorem compl_decayingBandSet_subset_iUnion_decayingGap {α : ℝ} (hα : α ≤ 1) :
    (decayingBandSet α)ᶜ ⊆ ⋃ n : ℤ, decayingGap α n := by
  intro x hx
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_bandLeft hα x
  refine mem_iUnion.2 ⟨n, ?_⟩
  rw [decayingGap_eq_Icc]
  refine ⟨le_of_not_ge fun h ↦ hx (mem_iUnion.2 ⟨n, ?_⟩), hn₂.le⟩
  rw [decayingBand_eq_Icc]
  exact ⟨hn₁, h⟩

/-- For `α ≤ 1`, the complement of `Γ_α` is the union of the gaps `J_n(α)`, up to a null set.
The union of the gaps also contains the endpoints of the bands. -/
theorem compl_decayingBandSet_ae_eq {α : ℝ} (hα : α ≤ 1) :
    (decayingBandSet α)ᶜ =ᵐ[volume] ⋃ n : ℤ, decayingGap α n := by
  rw [ae_eq_set, sdiff_eq_empty.2 (compl_decayingBandSet_subset_iUnion_decayingGap hα),
    measure_empty, sdiff_compl]
  -- the points which lie in a gap and in a band form a countable union of sets with at most
  -- one element
  refine ⟨rfl, measure_mono_null (t := ⋃ m : ℤ, ⋃ n : ℤ, decayingBand α n ∩ decayingGap α m) ?_
    (measure_iUnion_null fun m ↦ measure_iUnion_null fun n ↦
      (subsingleton_decayingBand_inter_decayingGap α n m).measure_zero volume)⟩
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx₁
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx₂
  exact mem_iUnion₂.2 ⟨m, n, hn, hm⟩

/-! ### The decomposition of double integrals -/

/-- For `α ≤ 1`, the integral of a measurable function over `Γ_α ×ˢ Γ_αᶜ` is the sum over all
`n, m : ℤ` of its integrals over `I_n ×ˢ J_m`, the product of a band and a gap. -/
theorem setLIntegral_decayingBandSet_setLIntegral_compl {α : ℝ} (hα : α ≤ 1)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in decayingBandSet α, ∫⁻ y in (decayingBandSet α)ᶜ, f (x, y) =
      ∑' p : ℤ × ℤ, ∫⁻ x in decayingBand α p.1, ∫⁻ y in decayingGap α p.2, f (x, y) :=
  calc ∫⁻ x in decayingBandSet α, ∫⁻ y in (decayingBandSet α)ᶜ, f (x, y)
    _ = ∫⁻ x in ⋃ n : ℤ, decayingBand α n, ∫⁻ y in ⋃ m : ℤ, decayingGap α m, f (x, y) :=
      -- the complement of `Γ_α` is the union of the gaps, up to a null set
      lintegral_congr fun _ ↦ setLIntegral_congr (compl_decayingBandSet_ae_eq hα)
    _ = ∑' n : ℤ, ∫⁻ x in decayingBand α n, ∑' m : ℤ, ∫⁻ y in decayingGap α m, f (x, y) := by
      -- the bands are pairwise disjoint, and so are the gaps
      simp only [lintegral_iUnion (measurableSet_decayingBand α) (pairwise_disjoint_decayingBand α),
        lintegral_iUnion (measurableSet_decayingGap α) (pairwise_disjoint_decayingGap α)]
    _ = ∑' n : ℤ, ∑' m : ℤ, ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α m, f (x, y) :=
      tsum_congr fun _ ↦ lintegral_tsum fun _ ↦ hf.lintegral_prod_right'.aemeasurable
    _ = ∑' p : ℤ × ℤ, ∫⁻ x in decayingBand α p.1, ∫⁻ y in decayingGap α p.2, f (x, y) :=
      (tsum_prod (f := fun n m ↦
        ∫⁻ x in decayingBand α n, ∫⁻ y in decayingGap α m, f (x, y))).symm

/-! ### Equation (5.4) -/

/-- **Equation (5.4)**: for `α ≤ 1` and `0 ≤ l`, the squared Hilbert-Schmidt norm of
`1_{Γ_α} T_l 1_{Γ_αᶜ}` is the sum over all `n, m : ℤ` of the integrals `𝒳_{n,m}(l)` of the
squared modulus of the kernel of `T_l` over `I_n ×ˢ J_m`, see equation (5.5). -/
theorem eSchattenNorm_two_sq_momentumCut_decayingBandSet_compl {α : ℝ} (hα : α ≤ 1) {l : ℝ}
    (hl : 0 ≤ l) :
    (momentumCut l (measurableSet_decayingBandSet α)
      (measurableSet_decayingBandSet α).compl).eSchattenNorm 2 ^ 2 =
        ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := by
  rw [eSchattenNorm_two_sq_momentumCut hl]
  exact setLIntegral_decayingBandSet_setLIntegral_compl hα
    (f := fun p ↦ ‖momentumKernel 1 l p‖ₑ ^ 2) (by fun_prop)

/-- **Equation (5.4)** for the operator `1_{Γ_αᶜ} T_l 1_{Γ_α}`, the adjoint of
`1_{Γ_α} T_l 1_{Γ_αᶜ}`: for `α ≤ 1` and `0 ≤ l`, its squared Hilbert-Schmidt norm is the sum over
all `n, m : ℤ` of the integrals `𝒳_{n,m}(l)` of equation (5.5). -/
theorem eSchattenNorm_two_sq_bandBoundaryOperator_decayingBandSet {α : ℝ} (hα : α ≤ 1) {l : ℝ}
    (hl : 0 ≤ l) :
    (bandBoundaryOperator one_pos (measurableSet_decayingBandSet α) l).eSchattenNorm 2 ^ 2 =
      ∑' p : ℤ × ℤ, bandGapIntegral α l p.1 p.2 := by
  rw [bandBoundaryOperator_eq_momentumCut, ← adjoint_momentumCut,
    ContinuousLinearMap.eSchattenNorm_adjoint]
  exact eSchattenNorm_two_sq_momentumCut_decayingBandSet_compl hα hl

end EnhancedAreaLaws
