/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.KernelDifference
public import EnhancedAreaLaws.FirstMainResult.BlockReduction
public import EnhancedAreaLaws.FirstMainResult.KernelDifferenceBounds
public import EnhancedAreaLaws.FirstMainResult.LeftConvolution
public import EnhancedAreaLaws.FirstMainResult.RestrictedIntegralOperator
public import EnhancedAreaLaws.FirstMainResult.SineKernelScaling
public import EnhancedAreaLaws.Literature.BirmanSolomyak
public import EnhancedAreaLaws.Preliminaries.SobolevEmbedding

/-!
# Replacing `T_l` by `T_l'` (thesis, Lemma 4.3.2)

The first step in the proof of Theorem 4.3.1 replaces the operator `T_l` with the kernel
`s_l (x - y) f_l ((x + y) / 2)` by the operator `T_l'` with the kernel `s_l (x - y) f_l (x)` of
equation (4.94). Lemma 4.3.2 of the thesis states that
`‖1_Γ (T_l - T_l') 1_{Γᶜ}‖_q ^ q = o(l)` as `l → ∞`, for `0 < q ≤ 1`. This file proves the lemma
for the dilated sets `βΓ`, `β > 0`, given Lemma 2.2.3, the singular value estimate of Birman and
Solomyak (`EnhancedAreaLaws.BirmanSolomyakSingularValueBound`).

The proof follows the thesis:

* the `q`-triangle inequality (4.97) over the blocks `I_n = [2nβ, (2n + 1)β]` of `βΓ`;
* the scaling by `l`, which turns `1_{I_n} (T_l - T_l') 1_{(βΓ)ᶜ}` into the operator `G_{l,n}`
  with the kernel `1_{l I_n} (x) π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)`, equations (4.98)-(4.100);
* Lemma 2.2.3 with `γ = 1 / q - 1 / 4`, which gives (4.102),
  `‖G_{l,n}‖_q ≤ C (l β) ^ γ N_γ (g_{l,n})`;
* the bound of the kernel norm `N_γ` by integrals of the derivatives of `g_l` of integer order
  (Remark 2.2.2 (ii), `Preliminaries/SobolevEmbedding.lean`), and the estimates (4.104)-(4.121)
  for the sum of these integrals over the blocks (`FirstMainResult/KernelDifferenceBounds.lean`).

## Main definitions

* `EnhancedAreaLaws.scaledDifferenceKernel β l`: the kernel
  `(x, y) ↦ π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)`.

## Main statements

* `EnhancedAreaLaws.eSchattenNorm_indicatorCLM_comp_sub_leftGaussOperator_comp_indicatorCLM`:
  the unitary equivalence of (4.98) and (4.99), as an equality of Schatten norms.
* `EnhancedAreaLaws.eSchattenNorm_rpow_indicatorCLM_dilate_bandSet_comp_le`: the `q`-triangle
  inequality over the blocks of `βΓ`.
* `BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_sub_leftGaussOperator_le`:
  Lemma 4.3.2 with the explicit bound `C l ^ (1 - q / 4) (log (1 + l)) ^ (q / 2)`, for all
  `l ≥ 1` with `l β ≥ 1`.
* `EnhancedAreaLaws.BirmanSolomyakSingularValueBound.isLittleO_eSchattenNorm_sub_leftGaussOperator`:
  Lemma 4.3.2 as it is stated in the thesis, equation (4.96).

## Implementation notes

* The function `g_l` of (4.100) is `EnhancedAreaLaws.kernelDifference`. The kernel of the scaled
  operator is `π⁻¹ g_l`; the thesis omits the factor `π⁻¹`.
* Lemma 2.2.3 requires intervals of length at least `1`, and the scaled blocks `l I_n` have the
  length `l β`. For the set `Γ` of the thesis (`β = 1`) this is the condition `l ≥ 1` of the
  thesis. For `β < 1` the explicit bound is only available for `l ≥ 1 / β`.
* The proof of Theorem 4.3.1 uses the explicit bound for all `l ≥ 2`, not only the asymptotic
  statement (4.96).
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal Real

namespace EnhancedAreaLaws

/-- The iterated derivative commutes with the coercion `ℝ → ℂ`. -/
theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) (x : ℝ) :
    iteratedDeriv n (fun x ↦ ((g x : ℝ) : ℂ)) x = ((iteratedDeriv n g x : ℝ) : ℂ) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left (f := g) (x := x) (n := n) hg.contDiffAt
    (i := n) le_rfl
  have h' : (fun x ↦ ((g x : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [h', h]
  rfl

/-! ### The kernel of `T_l - T_l'` and its scaling -/

variable {β l : ℝ}

/-- The operator `T_l - T_l'` is the integral operator with the kernel
`(x, y) ↦ s_l (x - y) (f_l ((x + y) / 2) - f_l (x))`. -/
theorem momentumBoxOperator_sub_leftGaussOperator_eq_integralOperator (hl : 0 ≤ l) :
    momentumBoxOperator one_pos l - leftGaussOperator l =
      integralOperator (((memLp_momentumKernel one_pos hl).sub (memLp_mul_comp_sub
        (memLp_smoothedIndicator l).ofReal (memLp_gaussSineKernel l).ofReal)).toLp _) := by
  rw [momentumBoxOperator_eq_integralOperator one_pos hl, leftGaussOperator,
    leftConvolutionOperator, ← integralOperator_sub, ← MemLp.toLp_sub]

/-- The kernel of `T_l - T_l'` in the scaled variables is the function `π⁻¹ g_l` of (4.100). -/
theorem inv_mul_momentumKernel_sub_comp_inv_mul (hl : 0 < l) (x y : ℝ) :
    ((l⁻¹ : ℝ) : ℂ) * (momentumKernel 1 l (0 + l⁻¹ * x, 0 + l⁻¹ * y) -
        ((smoothedIndicator l (0 + l⁻¹ * x) : ℝ) : ℂ) *
          ((gaussSineKernel l (0 + l⁻¹ * x - (0 + l⁻¹ * y)) : ℝ) : ℂ)) =
      ((π⁻¹ * kernelDifference l x y : ℝ) : ℂ) := by
  have hl0 : l ≠ 0 := hl.ne'
  have h1 : l * (0 + l⁻¹ * x - (0 + l⁻¹ * y)) = x - y := by
    field_simp
    ring
  have h2 : -(0 + l⁻¹ * x - (0 + l⁻¹ * y)) ^ 2 / 4 = -(x - y) ^ 2 / (4 * l ^ 2) := by
    field_simp
    ring
  have h3 : (0 + l⁻¹ * x + (0 + l⁻¹ * y)) / 2 = (x + y) / (2 * l) := by
    field_simp
    ring
  have h4 : 0 + l⁻¹ * x = x / l := by
    field_simp
    ring
  have key : l⁻¹ * (sineKernel l (0 + l⁻¹ * x - (0 + l⁻¹ * y)) *
      Real.exp (-(0 + l⁻¹ * x - (0 + l⁻¹ * y)) ^ 2 / 4) *
        smoothedIndicator l ((0 + l⁻¹ * x + (0 + l⁻¹ * y)) / 2) -
      smoothedIndicator l (0 + l⁻¹ * x) * gaussSineKernel l (0 + l⁻¹ * x - (0 + l⁻¹ * y))) =
      π⁻¹ * kernelDifference l x y := by
    rw [gaussSineKernel, sineKernel, h1, h2, h3, h4, kernelDifference]
    field_simp
  rw [momentumKernel_one_apply]
  exact_mod_cast key

/-- The kernel `g_{l,n}` of (4.99), including the factor `π⁻¹` and without the cut-off in the
first variable: `(x, y) ↦ π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)`. -/
noncomputable def scaledDifferenceKernel (β l : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((π⁻¹ * ((dilate (l * β) bandSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.2 *
    kernelDifference l p.1 p.2) : ℝ) : ℂ)

theorem inv_mul_mem_bandInterval_iff (hl : 0 < l) (n : ℤ) (x : ℝ) :
    0 + l⁻¹ * x ∈ bandInterval β n ↔ x ∈ bandInterval (l * β) n := by
  rw [mem_bandInterval, mem_bandInterval, zero_add, inv_mul_eq_div, le_div_iff₀ hl,
    div_le_iff₀ hl]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem inv_mul_mem_compl_dilate_bandSet_iff (β l y : ℝ) :
    0 + l⁻¹ * y ∈ (dilate β bandSet)ᶜ ↔ y ∈ (dilate (l * β) bandSet)ᶜ := by
  have h : β⁻¹ * (0 + l⁻¹ * y) = (l * β)⁻¹ * y := by
    rw [mul_inv]
    ring
  change ¬(β⁻¹ * (0 + l⁻¹ * y) ∈ bandSet) ↔ ¬((l * β)⁻¹ * y ∈ bandSet)
  rw [h]

/-- The kernel of `1_{I_n} (T_l - T_l') 1_{(βΓ)ᶜ}` in the scaled variables, see (4.98) and
(4.99). -/
theorem inv_mul_indicator_momentumKernel_sub_comp_inv_mul (hl : 0 < l) (n : ℤ) (p : ℝ × ℝ) :
    ((l⁻¹ : ℝ) : ℂ) * (bandInterval β n ×ˢ (dilate β bandSet)ᶜ).indicator
        (momentumKernel 1 l - fun p : ℝ × ℝ ↦ ((smoothedIndicator l p.1 : ℝ) : ℂ) *
          ((gaussSineKernel l (p.1 - p.2) : ℝ) : ℂ)) (0 + l⁻¹ * p.1, 0 + l⁻¹ * p.2) =
      (bandInterval (l * β) n ×ˢ univ).indicator (scaledDifferenceKernel β l) p := by
  by_cases h₁ : p.1 ∈ bandInterval (l * β) n
  · by_cases h₂ : p.2 ∈ (dilate (l * β) bandSet)ᶜ
    · rw [indicator_of_mem (mk_mem_prod ((inv_mul_mem_bandInterval_iff hl n p.1).2 h₁)
          ((inv_mul_mem_compl_dilate_bandSet_iff β l p.2).2 h₂)),
        indicator_of_mem (mk_mem_prod h₁ (mem_univ _)), scaledDifferenceKernel,
        indicator_of_mem h₂, one_mul]
      exact inv_mul_momentumKernel_sub_comp_inv_mul hl p.1 p.2
    · have hnot : (0 + l⁻¹ * p.1, 0 + l⁻¹ * p.2) ∉ bandInterval β n ×ˢ (dilate β bandSet)ᶜ :=
        fun h ↦ h₂ ((inv_mul_mem_compl_dilate_bandSet_iff β l p.2).1 h.2)
      rw [indicator_of_notMem hnot, indicator_of_mem (mk_mem_prod h₁ (mem_univ _)),
        scaledDifferenceKernel, indicator_of_notMem h₂]
      simp
  · have hnot : (0 + l⁻¹ * p.1, 0 + l⁻¹ * p.2) ∉ bandInterval β n ×ˢ (dilate β bandSet)ᶜ :=
      fun h ↦ h₁ ((inv_mul_mem_bandInterval_iff hl n p.1).1 h.1)
    have hnot' : p ∉ bandInterval (l * β) n ×ˢ (univ : Set ℝ) := fun h ↦ h₁ h.1
    rw [indicator_of_notMem hnot, indicator_of_notMem hnot', mul_zero]

/-- The kernel `(x, y) ↦ π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)` is square-integrable. -/
theorem memLp_scaledDifferenceKernel (β : ℝ) (hl : 0 < l) :
    MemLp (scaledDifferenceKernel β l) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hK := (memLp_momentumKernel one_pos hl.le).sub (memLp_mul_comp_sub
    (memLp_smoothedIndicator l).ofReal (memLp_gaussSineKernel l).ofReal)
  have h := (memLp_const_mul_comp_affine 0 (inv_pos.2 hl) hK).indicator
    ((MeasurableSet.univ (α := ℝ)).prod
      (measurableSet_dilate_bandSet (l * β)).compl).nullMeasurableSet
  convert h using 1
  ext p
  by_cases h₂ : p.2 ∈ (dilate (l * β) bandSet)ᶜ
  · rw [indicator_of_mem (mk_mem_prod (mem_univ _) h₂), scaledDifferenceKernel,
      indicator_of_mem h₂, one_mul]
    exact (inv_mul_momentumKernel_sub_comp_inv_mul hl p.1 p.2).symm
  · have hnot : p ∉ (univ : Set ℝ) ×ˢ (dilate (l * β) bandSet)ᶜ := fun h ↦ h₂ h.2
    rw [indicator_of_notMem hnot, scaledDifferenceKernel, indicator_of_notMem h₂]
    simp

/-- The step from (4.98) to (4.99): the operator `1_{I_n} (T_l - T_l') 1_{(βΓ)ᶜ}` is unitarily
equivalent, by scaling, to the operator `G_{l,n}` with the kernel
`(x, y) ↦ 1_{l I_n} (x) π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)`. In particular the two operators have the
same Schatten norms. -/
theorem eSchattenNorm_indicatorCLM_comp_sub_leftGaussOperator_comp_indicatorCLM (β : ℝ)
    (hl : 0 < l) (n : ℤ) (p : ℝ≥0∞) :
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
        (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl).eSchattenNorm p =
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval (l * β) n) ∘L
        integralOperator ((memLp_scaledDifferenceKernel β hl).toLp _)).eSchattenNorm p := by
  have hK := (memLp_momentumKernel one_pos hl.le).sub (memLp_mul_comp_sub
    (memLp_smoothedIndicator l).ofReal (memLp_gaussSineKernel l).ofReal)
  have hK₁ := hK.indicator ((measurableSet_bandInterval β n).prod
    (measurableSet_dilate_bandSet β).compl).nullMeasurableSet
  have h1 : Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
      (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
      Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl =
        integralOperator (hK₁.toLp _) := by
    rw [momentumBoxOperator_sub_leftGaussOperator_eq_integralOperator hl.le,
      indicatorCLM_comp_integralOperator_comp_indicatorCLM, Lp.indicatorCLM_toLp]
  have h2 : Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval (l * β) n) ∘L
      integralOperator ((memLp_scaledDifferenceKernel β hl).toLp _) =
        integralOperator (((memLp_scaledDifferenceKernel β hl).indicator
          ((measurableSet_bandInterval (l * β) n).prod
            MeasurableSet.univ).nullMeasurableSet).toLp _) := by
    rw [indicatorCLM_comp_integralOperator, Lp.indicatorCLM_toLp]
  have h3 : (affineUnitary 0 (inv_pos.2 hl) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) ∘L
      integralOperator (hK₁.toLp _) ∘L
      ((affineUnitary 0 (inv_pos.2 hl)).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _) =
        integralOperator (((memLp_scaledDifferenceKernel β hl).indicator
          ((measurableSet_bandInterval (l * β) n).prod
            MeasurableSet.univ).nullMeasurableSet).toLp _) := by
    rw [affineUnitary_comp_integralOperator_toLp_comp_symm 0 (inv_pos.2 hl) hK₁
      (memLp_const_mul_comp_affine 0 (inv_pos.2 hl) hK₁)]
    exact integralOperator_toLp_congr _ _
      (.of_forall (inv_mul_indicator_momentumKernel_sub_comp_inv_mul hl n))
  rw [h1, h2, ← h3, ContinuousLinearMap.eSchattenNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.eSchattenNorm_comp_linearIsometryEquiv]

/-- The kernel `(x, y) ↦ π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)` is smooth in the first variable. -/
theorem contDiff_scaledDifferenceKernel_left (β l y : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x ↦ scaledDifferenceKernel β l (x, y) := by
  have h : ContDiff ℝ n fun x ↦ π⁻¹ *
      ((dilate (l * β) bandSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y * kernelDifference l x y) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_kernelDifference_left l y))
  exact Complex.ofRealCLM.contDiff.comp h

/-- The derivatives of the kernel `(x, y) ↦ π⁻¹ g_l (x, y) 1_{(lβΓ)ᶜ} (y)` with respect to the
first variable are bounded by those of `g_l`. -/
theorem enorm_iteratedDeriv_scaledDifferenceKernel_sq_le (β l : ℝ) (j : ℕ) (x y : ℝ) :
    ‖iteratedDeriv j (fun x ↦ scaledDifferenceKernel β l (x, y)) x‖ₑ ^ 2 ≤
      (dilate (l * β) bandSet)ᶜ.indicator (fun y ↦ ENNReal.ofReal
        (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) y := by
  have h1 : iteratedDeriv j (fun x ↦ scaledDifferenceKernel β l (x, y)) x =
      ((π⁻¹ * ((dilate (l * β) bandSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
        iteratedDeriv j (fun x ↦ kernelDifference l x y) x) : ℝ) : ℂ) := by
    have h := iteratedDeriv_ofReal_comp (n := j)
      (g := fun x ↦ π⁻¹ * ((dilate (l * β) bandSet)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
        kernelDifference l x y))
      (contDiff_const.mul (contDiff_const.mul (contDiff_kernelDifference_left l y))) x
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at h
    exact h
  rw [h1, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  by_cases hy : y ∈ (dilate (l * β) bandSet)ᶜ
  · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    have hπ : (π⁻¹) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
    exact mul_le_of_le_one_left (sq_nonneg _) hπ
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    simp

/-! ### Lemma 4.3.2 -/

/-- The `q`-triangle inequality over the blocks `I_n` of `βΓ`, see (4.97) and (4.146). -/
theorem eSchattenNorm_rpow_indicatorCLM_dilate_bandSet_comp_le (hβ : 0 < β) {q : ℝ} (hq : 0 < q)
    (hq2 : q ≤ 2) (X : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L X).eSchattenNorm
        (ENNReal.ofReal q) ^ q ≤
      ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L X).eSchattenNorm
        (ENNReal.ofReal q) ^ q := by
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (q / 2) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have h := Lp.eSchattenNorm_rpow_indicatorCLM_iUnion_comp_le (𝕜 := ℂ)
    (μ := (volume : Measure ℝ)) (fun n ↦ measurableSet_bandInterval β n)
    (pairwise_disjoint_bandInterval hβ) X (p := ENNReal.ofReal (q / 2))
    (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.ofReal_le_one.2 (by linarith))
  rw [h2, ENNReal.toReal_ofReal hq.le] at h
  rwa [Lp.indicatorCLM_congr_set ℂ (measurableSet_dilate_bandSet β)
    (.iUnion fun n ↦ measurableSet_bandInterval β n) (.of_eq (dilate_bandSet hβ))]

/-- **Lemma 4.3.2** for the set `βΓ`, given Lemma 2.2.3 (the estimate of Birman and Solomyak):
for `0 < q ≤ 1` there is a constant `C` such that
`‖1_{βΓ} (T_l - T_l') 1_{(βΓ)ᶜ}‖_q ^ q ≤ C l ^ (1 - q / 4) (log (1 + l)) ^ (q / 2)` for all `l ≥ 1`
with `l β ≥ 1`. This is the estimate (4.103) with `γ = 1 / q - 1 / 4` and `σ = γ q = 1 - q / 4`,
combined with the bounds (4.104)-(4.121) for the kernel norms. The condition `l β ≥ 1` says that
the scaled blocks `l I_n` have length at least `1`, as is required in Lemma 2.2.3. -/
theorem BirmanSolomyakSingularValueBound.exists_forall_eSchattenNorm_sub_leftGaussOperator_le
    (h : BirmanSolomyakSingularValueBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 1 ≤ l → 1 ≤ l * β →
      (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L
          (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
        ENNReal.ofReal (C * (l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2))) := by
  set γ : ℝ := 1 / q - 1 / 4 with hγ_def
  have hq_inv : 1 ≤ 1 / q := by
    rw [le_div_iff₀ hq]
    linarith
  have hγ : 1 / 2 < γ := by
    rw [hγ_def]
    linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hσ : γ * q = 1 - q / 4 := by
    rw [hγ_def]
    field_simp
  have hγq : 1 < (1 / 2 + γ) * q := by
    have : (1 / 2 + γ) * q = q / 2 + γ * q := by ring
    rw [this, hσ]
    linarith
  obtain ⟨C₁, hC₁⟩ := h.exists_forall_eSchattenNorm_indicatorCLM_comp_le hγ hq hγq
  obtain ⟨C₂, hC₂⟩ := exists_forall_kernelSobolevNorm_le hγ0
  obtain ⟨C₃, hC₃⟩ := exists_forall_tsum_rpow_lintegral_iteratedDeriv_kernelDifference_le hβ hq
    hq1 (⌊γ⌋₊ + 1)
  refine ⟨(C₁ * β ^ γ * C₂) ^ q * |C₃|, by positivity, fun l hl hlβ ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  -- the integrals in (4.104)
  set A : ℤ → ℝ≥0∞ := fun n ↦ ∫⁻ y in (dilate (l * β) bandSet)ᶜ,
    ∑ j ∈ Finset.range (⌊γ⌋₊ + 1 + 1), ∫⁻ x in bandInterval (l * β) n,
      ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2) with hA
  -- the estimates (4.102) and (4.104) for a single block
  have hblock : ∀ n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
      ((momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl)).eSchattenNorm
          (ENNReal.ofReal q) ^ q ≤
      ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * C₂) ^ q * A n ^ (q / 2) := by
    intro n
    rw [eSchattenNorm_indicatorCLM_comp_sub_leftGaussOperator_comp_indicatorCLM β hl0 n]
    have h1 := hC₁ (2 * n * (l * β)) ((2 * n + 1) * (l * β)) (by linarith) _
      (memLp_scaledDifferenceKernel β hl0) (fun y ↦ contDiff_scaledDifferenceKernel_left β l y)
    have h2 := hC₂ (2 * n * (l * β)) ((2 * n + 1) * (l * β)) (scaledDifferenceKernel β l)
      (fun y ↦ contDiff_scaledDifferenceKernel_left β l y)
    have h3 : (∫⁻ y, ∑ j ∈ Finset.range (⌊γ⌋₊ + 2),
        ∫⁻ x in Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β)),
          ‖iteratedDeriv j (fun x ↦ scaledDifferenceKernel β l (x, y)) x‖ₑ ^ 2) ≤ A n := by
      have hAn : A n = ∫⁻ y, (dilate (l * β) bandSet)ᶜ.indicator (fun y ↦
          ∑ j ∈ Finset.range (⌊γ⌋₊ + 1 + 1), ∫⁻ x in bandInterval (l * β) n,
            ENNReal.ofReal (iteratedDeriv j (fun x ↦ kernelDifference l x y) x ^ 2)) y :=
        (lintegral_indicator (measurableSet_dilate_bandSet (l * β)).compl _).symm
      rw [hAn]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ (dilate (l * β) bandSet)ᶜ
      · rw [indicator_of_mem hy]
        refine Finset.sum_le_sum fun j _ ↦ lintegral_mono fun x ↦ ?_
        exact (enorm_iteratedDeriv_scaledDifferenceKernel_sq_le β l j x y).trans
          (by rw [indicator_of_mem hy])
      · rw [indicator_of_notMem hy]
        refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
        refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
        exact le_antisymm ((enorm_iteratedDeriv_scaledDifferenceKernel_sq_le β l j x y).trans
          (by rw [indicator_of_notMem hy])) zero_le
    have h4 : (2 * n + 1) * (l * β) - 2 * n * (l * β) = l * β := by ring
    rw [h4] at h1
    calc (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval (l * β) n) ∘L
          integralOperator ((memLp_scaledDifferenceKernel β hl0).toLp _)).eSchattenNorm
            (ENNReal.ofReal q) ^ q
        ≤ ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * kernelSobolevNorm γ
            (Icc (2 * n * (l * β)) ((2 * n + 1) * (l * β))) (scaledDifferenceKernel β l)) ^ q :=
          ENNReal.rpow_le_rpow h1 hq.le
      _ ≤ ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * (C₂ * A n ^ (1 / 2 : ℝ))) ^ q := by
          gcongr
          exact h2.trans (by gcongr)
      _ = ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * C₂) ^ q * A n ^ (q / 2) := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]
          congr 2
          ring
  have e0 : ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * C₂) ^ q =
      ENNReal.ofReal ((C₁ * β ^ γ * C₂) ^ q * l ^ (1 - q / 4)) := by
    have e1 : (C₁ * β ^ γ * C₂ : ℝ) ^ q * l ^ (1 - q / 4) = (C₁ * (l * β) ^ γ * C₂) ^ q := by
      rw [Real.mul_rpow hl0.le hβ.le, ← hσ, Real.rpow_mul hl0.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring
    rw [e1, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      ENNReal.ofReal_mul (p := (C₁ : ℝ) * (l * β) ^ γ) (by positivity),
      ENNReal.ofReal_mul (p := (C₁ : ℝ)) (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ0]
  calc (Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L
        (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q
      ≤ ∑' n : ℤ, (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
          ((momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
            Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl)).eSchattenNorm
              (ENNReal.ofReal q) ^ q :=
        eSchattenNorm_rpow_indicatorCLM_dilate_bandSet_comp_le hβ hq (by linarith) _
    _ ≤ ∑' n : ℤ, ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * C₂) ^ q * A n ^ (q / 2) :=
        tsum_le_tsum hblock
    _ = ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * C₂) ^ q * ∑' n : ℤ, A n ^ (q / 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ((C₁ : ℝ≥0∞) * ENNReal.ofReal (l * β) ^ γ * C₂) ^ q *
          ENNReal.ofReal (C₃ * Real.log (1 + l) ^ (q / 2)) := by
        gcongr
        exact hC₃ l hl
    _ ≤ ENNReal.ofReal ((C₁ * β ^ γ * C₂) ^ q * |C₃| *
          (l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2))) := by
        rw [e0, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog : 0 ≤ Real.log (1 + l) ^ (q / 2) :=
          Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
        calc (C₁ * β ^ γ * C₂ : ℝ) ^ q * l ^ (1 - q / 4) * (C₃ * Real.log (1 + l) ^ (q / 2))
            ≤ (C₁ * β ^ γ * C₂ : ℝ) ^ q * l ^ (1 - q / 4) *
                (|C₃| * Real.log (1 + l) ^ (q / 2)) := by
              gcongr
              exact le_abs_self _
          _ = _ := by ring

/-- **Lemma 4.3.2** for the set `βΓ` in the form of the thesis, given Lemma 2.2.3: for
`0 < q ≤ 1`, `‖1_{βΓ} (T_l - T_l') 1_{(βΓ)ᶜ}‖_q ^ q = o(l)` as `l → ∞`, equation (4.96). -/
theorem BirmanSolomyakSingularValueBound.isLittleO_eSchattenNorm_sub_leftGaussOperator
    (h : BirmanSolomyakSingularValueBound) {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    (fun l : ℝ ↦ ((Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β) ∘L
        (momentumBoxOperator one_pos l - leftGaussOperator l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_dilate_bandSet β).compl).eSchattenNorm
          (ENNReal.ofReal q) ^ q).toReal) =o[atTop] fun l : ℝ ↦ l := by
  obtain ⟨C, hC0, hC⟩ := h.exists_forall_eSchattenNorm_sub_leftGaussOperator_le hβ hq hq1
  -- the bound of the lemma is `o(l)`
  have h1 : (fun l : ℝ ↦ l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2)) =o[atTop]
      fun l : ℝ ↦ l := by
    have h2 : (fun l : ℝ ↦ Real.log l ^ (q / 2)) =o[atTop] fun l : ℝ ↦ l ^ (q / 4) :=
      isLittleO_log_rpow_rpow_atTop _ (by positivity)
    have h3 : (fun l : ℝ ↦ Real.log (1 + l) ^ (q / 2)) =O[atTop]
        fun l : ℝ ↦ Real.log l ^ (q / 2) := by
      refine IsBigO.of_bound (2 ^ (q / 2)) ?_
      filter_upwards [eventually_ge_atTop 2] with l hl
      have hlog0 : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
      have hlog1 : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
      have h5 : Real.log (1 + l) ≤ 2 * Real.log l := by
        have h : 1 + l ≤ l ^ 2 := by nlinarith
        calc Real.log (1 + l) ≤ Real.log (l ^ 2) := Real.log_le_log (by linarith) h
          _ = 2 * Real.log l := by
            rw [Real.log_pow]
            norm_num
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog1 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), ← Real.mul_rpow zero_le_two hlog0]
      exact Real.rpow_le_rpow hlog1 h5 (by positivity)
    have h4 := (isBigO_refl (fun l : ℝ ↦ l ^ (1 - q / 4)) atTop).mul_isLittleO
      (h3.trans_isLittleO h2)
    refine h4.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    rw [← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound C ?_) h1
  filter_upwards [eventually_ge_atTop (max 1 (1 / β))] with l hl
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hlβ : 1 ≤ l * β := by
    have h := (le_max_right _ _).trans hl
    rwa [div_le_iff₀ hβ] at h
  have hnn : 0 ≤ l ^ (1 - q / 4) * Real.log (1 + l) ^ (q / 2) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hnn]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 hnn) (hC l hl1 hlβ)

end EnhancedAreaLaws
