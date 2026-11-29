/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.Auxiliary.SmoothedIndicatorSums
public import EnhancedAreaLaws.FirstMainResult.BlockChainBounds
public import EnhancedAreaLaws.FirstMainResult.BlockChainTraces

/-!
# Lemma 4.2.7 along the printed route (thesis, equations (4.52)-(4.70), erratum (E16)-(E19))

Let `B_l = ∑ n, 1_{I_n} T_l 1_{I_n}` be the block-diagonal part of `1_{βΓ} T_l 1_{βΓ}`, where
`I_n = [2nβ, (2n + 1)β]`, let `M_n = 1_{I_nᶜ} T_l 1_{I_n}`, and let `H = ∑ n, M_n† M_n` and
`F = ∑ n, 1_{I_n} (T_l - T_l²) 1_{I_n}` be the operators of equation (E16) of the erratum. This
file proves Lemma 4.2.7 of the thesis in the corrected form of the erratum, for the set `βΓ`,
following the printed proof:

* by (E17), (E18), `s_J (B_l) = (H + F) ^ J` and
  `‖(H + F) ^ J - H ^ J‖₁ ≤ (2 ^ J - 1) ‖T_l - T_l²‖₁`;
* by (4.52) the trace of `H ^ J` is the sum over the blocks of integrals over `ℝ ^ J × ℝ ^ J`; after
  the translation of the `n`-th block to `[0, β]`, the sum over `n` only acts on the product of the
  `2J` factors `f_l`, and Lemma A.1.1 (i) evaluates it as `l / β + R` with
  `|R| ≤ C (1 + ∑ j, |Q_j|)`, (4.53);
* the term `l / β` gives `(l / β) tr X_l ^ J`, (4.54), and the term `R` is of order `(log l) ^ J`
  by (4.55)-(4.63) (`FirstMainResult/BlockChainBounds.lean`), which is (E19);
* the traces of `a_J (B_l) = B_l s_J (B_l)` are treated in the same way with the computation
  (4.64)-(4.70).

## Main statements

* `EnhancedAreaLaws.exists_forall_norm_trace_boundaryBlockSum_pow_sub_le`: equation (E19),
  `tr H ^ J = (l / β) tr X_l ^ J + O((log l) ^ J)`.
* `EnhancedAreaLaws.exists_forall_norm_trace_blockOperator_mul_boundaryBlockSum_pow_sub_le`: the
  corresponding statement for `B_l H ^ J`, `(4.64)-(4.70)`.
* `EnhancedAreaLaws.eSchattenNorm_one_blockOperator_symm_sub_boundaryBlockSum_pow_le`: (E18).
* `EnhancedAreaLaws.exists_forall_norm_trace_symm_blockOperator_sub_le`,
  `EnhancedAreaLaws.exists_forall_norm_trace_asymm_blockOperator_sub_le`: Lemma 4.2.7, equations
  (4.49′) and (4.50′) of the erratum (for `βΓ`: (4.182) and (4.183)).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct ComplexConjugate


namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

/-! ### An abstract summation lemma -/

/-- Let `P n` be functions with values in `[0, 1]` whose sum over `n` is a constant `L` up to an
error bounded by `C * W`. If `Ψ * W` is integrable, then the integrals of `Ψ * P n` sum to
`L * ∫ Ψ` up to an error which is bounded by `C * ∫ |Ψ| * W`. This is how the sum over the blocks
is evaluated in (4.52)-(4.55) and (4.64)-(4.66). -/
theorem exists_hasSum_integral_mul_of_abs_tsum_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ψ W : α → ℝ} {P : ℤ → α → ℝ} {L C : ℝ}
    (hΨ : Measurable Ψ) (hP : ∀ n, Measurable (P n)) (hP0 : ∀ n p, 0 ≤ P n p)
    (hP1 : ∀ n p, P n p ≤ 1) (hsum : ∀ p, Summable fun n ↦ P n p) (hW1 : ∀ p, 1 ≤ W p)
    (hS : ∀ p, |∑' n, P n p - L| ≤ C * W p) (hint : Integrable (fun p ↦ Ψ p * W p) μ) :
    ∃ R : ℝ, HasSum (fun n ↦ ∫ p, Ψ p * P n p ∂μ) (L * ∫ p, Ψ p ∂μ + R) ∧
      |R| ≤ C * ∫ p, |Ψ p| * W p ∂μ := by
  set S : α → ℝ := fun p ↦ ∑' n, P n p with hS_def
  have hSm : Measurable S :=
    measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset ℤ))
      (fun s ↦ Finset.measurable_sum s fun n _ ↦ hP n)
      (tendsto_pi_nhds.2 fun p ↦ (hsum p).hasSum)
  have hΨi : Integrable Ψ μ := by
    refine hint.mono hΨ.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hW1 p] : 0 < W p)]
    exact le_mul_of_one_le_right (abs_nonneg _) (hW1 p)
  have hΨWi : Integrable (fun p ↦ |Ψ p| * W p) μ := by
    refine hint.abs.congr (.of_forall fun p ↦ ?_)
    simp only
    rw [abs_mul, abs_of_pos (by linarith [hW1 p] : 0 < W p)]
  have hPi : ∀ n, Integrable (fun p ↦ Ψ p * P n p) μ := fun n ↦ by
    refine hΨi.mono (hΨ.mul (hP n)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 n p)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hP1 n p)
  have hSle : ∀ p, S p ≤ L + C * W p := fun p ↦ by
    have := (le_abs_self _).trans (hS p)
    linarith
  -- the integrals of the norms are summable
  have hbound : Integrable (fun p ↦ |Ψ p| * (L + C * W p)) μ := by
    have h1 : Integrable (fun p ↦ L * |Ψ p| + C * (|Ψ p| * W p)) μ :=
      (hΨi.abs.const_mul L).add (hΨWi.const_mul C)
    exact h1.congr (.of_forall fun p ↦ by ring)
  have hsumint : Summable fun n ↦ ∫ p, ‖Ψ p * P n p‖ ∂μ := by
    refine summable_of_sum_le (c := ∫ p, |Ψ p| * (L + C * W p) ∂μ)
      (fun n ↦ integral_nonneg fun p ↦ norm_nonneg _) fun s ↦ ?_
    rw [← integral_finsetSum s fun n _ ↦ (hPi n).norm]
    refine integral_mono (integrable_finsetSum s fun n _ ↦ (hPi n).norm) hbound fun p ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 _ p)]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hSle p)) (abs_nonneg _)
    exact (hsum p).sum_le_tsum s fun n _ ↦ hP0 n p
  have hHas := hasSum_integral_of_summable_integral_norm hPi hsumint
  have htsum : ∀ p, ∑' n, Ψ p * P n p = L * Ψ p + Ψ p * (S p - L) := fun p ↦ by
    rw [tsum_mul_left]
    ring
  have hRi : Integrable (fun p ↦ Ψ p * (S p - L)) μ := by
    refine Integrable.mono' (hΨWi.const_mul |C|)
      (hΨ.mul (hSm.sub measurable_const)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Ψ p| * |S p - L| ≤ |Ψ p| * (C * W p) := mul_le_mul_of_nonneg_left (hS p) (abs_nonneg _)
      _ ≤ |C| * (|Ψ p| * W p) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self C)
          (mul_nonneg (abs_nonneg _) (by linarith [hW1 p]))
  refine ⟨∫ p, Ψ p * (S p - L) ∂μ, ?_, ?_⟩
  · simp_rw [htsum] at hHas
    rwa [integral_add (hΨi.const_mul L) hRi, integral_const_mul] at hHas
  · calc |∫ p, Ψ p * (S p - L) ∂μ| ≤ ∫ p, |Ψ p * (S p - L)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ p, C * (|Ψ p| * W p) ∂μ := by
        refine integral_mono hRi.abs (hΨWi.const_mul C) fun p ↦ ?_
        simp only
        rw [abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hS p) (abs_nonneg _)
      _ = C * ∫ p, |Ψ p| * W p ∂μ := integral_const_mul C _

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

/-! ### The operator `H` of the erratum and its powers -/

/-- The operator `H = ∑ n, M_n† M_n` of equation (E16) of the erratum, where
`M_n = 1_{I_nᶜ} T_l 1_{I_n}` and `I_n = [2nβ, (2n + 1)β]`. -/
noncomputable def boundaryBlockSum (β l : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ∑' n : ℤ, (boundaryBlock β l n)† ∘L boundaryBlock β l n

theorem norm_boundaryBlock_le (β l : ℝ) (n : ℤ) : ‖boundaryBlock β l n‖ ≤ 1 :=
  norm_momentumCut_le l _ _

theorem norm_adjoint_boundaryBlock_comp_le (β l : ℝ) (n : ℤ) :
    ‖(boundaryBlock β l n)† ∘L boundaryBlock β l n‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_adjoint_comp_self]
  have h := norm_boundaryBlock_le β l n
  nlinarith [norm_nonneg (boundaryBlock β l n)]

theorem boundaryBlock_comp_adjoint_of_ne (hβ : 0 < β) (l : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    boundaryBlock β l m ∘L (boundaryBlock β l n)† = 0 := by
  rw [boundaryBlock, boundaryBlock, adjoint_momentumCut]
  exact momentumCut_comp_momentumCut_of_disjoint l _ _ _
    (pairwise_disjoint_bandInterval hβ hmn) _

theorem bandBlock_comp_adjoint_of_ne (hβ : 0 < β) (l : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    bandBlock β l m ∘L (boundaryBlock β l n)† = 0 := by
  rw [bandBlock, boundaryBlock, adjoint_momentumCut]
  exact momentumCut_comp_momentumCut_of_disjoint l _ _ _
    (pairwise_disjoint_bandInterval hβ hmn) _

private theorem comp_comp_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A C : E →L[ℂ] E} {B : E →L[ℂ] E} (h : A ∘L B = 0) : A * (B ∘L C) = 0 := by
  ext1 u
  have hu := congrArg (fun X ↦ X (C u)) h
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hu
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hu, zero_apply]

/-- Different blocks `M_m† M_m` and `M_n† M_n` annihilate each other. -/
theorem adjoint_boundaryBlock_comp_mul_of_ne (hβ : 0 < β) (l : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    ((boundaryBlock β l m)† ∘L boundaryBlock β l m) *
      ((boundaryBlock β l n)† ∘L boundaryBlock β l n) = 0 := by
  have h := boundaryBlock_comp_adjoint_of_ne hβ l hmn
  ext1 u
  have hu := congrArg (fun X ↦ X (boundaryBlock β l n u)) h
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hu
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hu, map_zero,
    zero_apply]

theorem bandBlock_mul_adjoint_boundaryBlock_comp_pow_of_ne (hβ : 0 < β) (l : ℝ) {m n : ℤ}
    (hmn : m ≠ n) (hJ : J ≠ 0) :
    bandBlock β l m * ((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hJ
  rw [pow_succ', ← mul_assoc, comp_comp_eq_zero (bandBlock_comp_adjoint_of_ne hβ l hmn),
    zero_mul]

theorem eSchattenNorm_one_adjoint_boundaryBlock_comp_pow_le (β l : ℝ) (n : ℤ) (hJ : J ≠ 0) :
    (((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J).eSchattenNorm 1 ≤
      (boundaryBlock β l n).eSchattenNorm 2 ^ 2 := by
  refine (ContinuousLinearMap.eSchattenNorm_one_pow_le _ hJ).trans ?_
  rw [ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]
  refine mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (norm_adjoint_boundaryBlock_comp_le β l n)

theorem eSchattenNorm_one_bandBlock_mul_adjoint_boundaryBlock_comp_pow_le (β l : ℝ) (n : ℤ)
    (hJ : J ≠ 0) :
    (bandBlock β l n * ((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J).eSchattenNorm 1 ≤
      (boundaryBlock β l n).eSchattenNorm 2 ^ 2 := by
  refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
    ((mul_le_of_le_one_left' ?_).trans
      (eSchattenNorm_one_adjoint_boundaryBlock_comp_pow_le β l n hJ))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (norm_bandBlock_le β l n)

theorem tsum_eSchattenNorm_two_sq_boundaryBlock_ne_top (hβ : 0 < β) (hl : 2 ≤ l) :
    ∑' n, (boundaryBlock β l n).eSchattenNorm 2 ^ 2 ≠ ∞ := by
  obtain ⟨C, -, hC⟩ := exists_forall_tsum_eSchattenNorm_two_sq_boundaryBlock_le hβ
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC l hl)

theorem summable_norm_adjoint_boundaryBlock_comp (hβ : 0 < β) (hl : 2 ≤ l) :
    Summable fun n ↦ ‖(boundaryBlock β l n)† ∘L boundaryBlock β l n‖ := by
  refine ContinuousLinearMap.summable_norm_of_tsum_eSchattenNorm_one_ne_top ?_
  simp_rw [ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]
  exact tsum_eSchattenNorm_two_sq_boundaryBlock_ne_top hβ hl

/-- The powers of `H` are the sums of the powers of the blocks `M_n† M_n`. -/
theorem boundaryBlockSum_pow (hβ : 0 < β) (hl : 2 ≤ l) (hJ : J ≠ 0) :
    boundaryBlockSum β l ^ J = ∑' n, ((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J :=
  tsum_pow_of_pairwise_mul_eq_zero (summable_norm_adjoint_boundaryBlock_comp hβ hl)
    (fun _ _ hmn ↦ adjoint_boundaryBlock_comp_mul_of_ne hβ l hmn) hJ

/-- `B_l H ^ J` is the sum of the blocks `B_n (M_n† M_n) ^ J`. -/
theorem blockOperator_mul_boundaryBlockSum_pow (hβ : 0 < β) (hl : 2 ≤ l) (hJ : J ≠ 0) :
    blockOperator β l * boundaryBlockSum β l ^ J =
      ∑' n, bandBlock β l n * ((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J := by
  rw [boundaryBlockSum_pow hβ hl hJ]
  exact (hasSum_mul_of_pairwise_mul_eq_zero (summable_norm_bandBlock hβ l)
    (summable_norm_pow_of_summable_norm (summable_norm_adjoint_boundaryBlock_comp hβ hl) hJ)
    fun _ _ hmn ↦ bandBlock_mul_adjoint_boundaryBlock_comp_pow_of_ne hβ l hmn hJ).tsum_eq.symm

theorem hasSum_trace_adjoint_boundaryBlock_comp_pow (hβ : 0 < β) (hl : 2 ≤ l) (hJ : J ≠ 0) :
    HasSum (fun n ↦ (((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J).trace)
      (boundaryBlockSum β l ^ J).trace := by
  rw [boundaryBlockSum_pow hβ hl hJ]
  exact ContinuousLinearMap.hasSum_trace_tsum (ne_top_of_le_ne_top
    (tsum_eSchattenNorm_two_sq_boundaryBlock_ne_top hβ hl)
    (tsum_le_tsum fun n ↦ eSchattenNorm_one_adjoint_boundaryBlock_comp_pow_le β l n hJ))

theorem hasSum_trace_bandBlock_mul_adjoint_boundaryBlock_comp_pow (hβ : 0 < β) (hl : 2 ≤ l)
    (hJ : J ≠ 0) :
    HasSum (fun n ↦ (bandBlock β l n * ((boundaryBlock β l n)† ∘L boundaryBlock β l n) ^ J).trace)
      (blockOperator β l * boundaryBlockSum β l ^ J).trace := by
  rw [blockOperator_mul_boundaryBlockSum_pow hβ hl hJ]
  exact ContinuousLinearMap.hasSum_trace_tsum (ne_top_of_le_ne_top
    (tsum_eSchattenNorm_two_sq_boundaryBlock_ne_top hβ hl)
    (tsum_le_tsum fun n ↦
      eSchattenNorm_one_bandBlock_mul_adjoint_boundaryBlock_comp_pow_le β l n hJ))

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

/-! ### The sum over the blocks: equations (4.53) and (4.54) -/

/-- The `2J` points `Q_j` of equation (4.53) at which the function `f_l` is evaluated in the
integrand (4.52): `(x_j + z_j) / 2` and `(z_j + x_{j+1}) / 2`. -/
noncomputable def chainPoints (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) : Fin J ⊕ Fin J → ℝ :=
  Sum.elim (fun j ↦ (p.1 j + p.2 j) / 2) fun j ↦ (p.2 j + p.1 (finRotate J j)) / 2

/-- The weight `1 + ∑ j, |Q_j|` of the remainder term (4.55). -/
noncomputable def chainWeight (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) : ℝ :=
  1 + ∑ j, (|p.1 j + p.2 j| / 2 + |p.2 j + p.1 (finRotate J j)| / 2)

theorem one_le_chainWeight (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) : 1 ≤ chainWeight J p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)

theorem one_add_sum_abs_chainPoints (J : ℕ) (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    1 + ∑ i, |chainPoints J p i| = chainWeight J p := by
  rw [chainWeight, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [chainPoints, Sum.elim_inl, Sum.elim_inr, abs_div, abs_two]

private theorem two_mul_intCast_mul (β : ℝ) (n : ℤ) : 2 * (n : ℝ) * β = 2 * β * n := by ring

/-- **Equation (4.52)** after the translation by `2nβ`: the integrand of the `n`-th block is the
integrand of (4.54) times the product of the `2J` factors `f_l (Q_j + 2nβ)`. -/
theorem blockChainIntegrand_blockWeight (β l : ℝ) (n : ℤ) (J : ℕ)
    (p : (Fin J → ℝ) × (Fin J → ℝ)) :
    blockChainIntegrand β l (blockWeight β l n) J p = blockChainIntegrand β l 1 J p *
      ∏ i, smoothedIndicator l (chainPoints J p i + 2 * β * n) := by
  rw [blockChainIntegrand_eq_mul, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp only [blockWeight, chainPoints, Sum.elim_inl, Sum.elim_inr, two_mul_intCast_mul]

/-- **Equation (4.53)**, Lemma A.1.1 (i) for the `2J` points `Q_j`. -/
theorem exists_forall_abs_tsum_prod_chainPoints_sub_le (hβ : 0 < β) (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → ∀ p : (Fin J → ℝ) × (Fin J → ℝ),
      Summable (fun n : ℤ ↦ ∏ i, smoothedIndicator l (chainPoints J p i + 2 * β * n)) ∧
        |∑' n : ℤ, ∏ i, smoothedIndicator l (chainPoints J p i + 2 * β * n) - l / β| ≤
          C * chainWeight J p := by
  have : Nonempty (Fin J ⊕ Fin J) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hJ⟩⟩
  obtain ⟨C, hC⟩ := exists_forall_abs_tsum_prod_smoothedIndicator_sub_le
    (by positivity : 0 < 2 * β) (Fin J ⊕ Fin J)
  refine ⟨|C|, abs_nonneg C, fun l hl p ↦ ?_⟩
  obtain ⟨hs, h⟩ := hC l (chainPoints J p) hl
  have hlβ : 2 * l / (2 * β) = l / β := by
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [hlβ, one_add_sum_abs_chainPoints] at h
  exact ⟨hs, h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (zero_le_one.trans (one_le_chainWeight J p)))⟩

theorem measurable_prod_smoothedIndicator_chainPoints (β l : ℝ) (J : ℕ) (n : ℤ) :
    Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) ↦
      ∏ i, smoothedIndicator l (chainPoints J p i + 2 * β * n) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have h := (continuous_smoothedIndicator l).measurable
  rcases i with j | j
  · simp only [chainPoints, Sum.elim_inl]
    fun_prop
  · simp only [chainPoints, Sum.elim_inr]
    fun_prop

theorem measurable_chainWeight (J : ℕ) : Measurable (chainWeight J) := by
  unfold chainWeight
  fun_prop

/-- An integrable function `F` whose `ℝ≥0∞`-valued integral of `|F|` is bounded. -/
private theorem integrable_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF : Measurable F) {c : ℝ}
    (h : ∫⁻ p, ENNReal.ofReal |F p| ∂μ ≤ ENNReal.ofReal c) : Integrable F μ := by
  refine ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_norm F).2 ?_⟩
  simp_rw [Real.norm_eq_abs]
  exact h.trans_lt ENNReal.ofReal_lt_top

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

private theorem integral_mul_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ p, ENNReal.ofReal (F p) ∂μ ≤ ENNReal.ofReal c) : ∫ p, F p ∂μ ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hF.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

/-- The last step of the evaluation of the sum over the blocks: if the traces of the blocks are the
integrals of `Ψ * P n`, if `∑ n, P n = L` up to an error `C₁ * W`, and if the integral of
`|Ψ| * W` is at most `c`, then the trace of the sum differs from `L` times the integral of `Ψ` by
at most `C₁ * c`. -/
private theorem norm_sub_le_of_hasSum_trace {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Ψ W : α → ℝ} {P : ℤ → α → ℝ} {L C₁ c : ℝ} {t : ℤ → ℂ} {T X : ℂ}
    (hΨ : Measurable Ψ) (hW : Measurable W) (hP : ∀ n, Measurable (P n))
    (hP0 : ∀ n p, 0 ≤ P n p) (hP1 : ∀ n p, P n p ≤ 1) (hsum : ∀ p, Summable fun n ↦ P n p)
    (hW1 : ∀ p, 1 ≤ W p) (hS : ∀ p, |∑' n, P n p - L| ≤ C₁ * W p) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c)
    (hlin : ∫⁻ p, ENNReal.ofReal (|Ψ p| * W p) ∂μ ≤ ENNReal.ofReal c)
    (ht : ∀ n, t n = ((∫ p, Ψ p * P n p ∂μ : ℝ) : ℂ)) (hT : HasSum t T)
    (hX : X = ((∫ p, Ψ p ∂μ : ℝ) : ℂ)) :
    ‖T - (L : ℂ) * X‖ ≤ C₁ * c := by
  have hW0 : ∀ p, 0 < W p := fun p ↦ zero_lt_one.trans_le (hW1 p)
  have hint : Integrable (fun p ↦ Ψ p * W p) μ := by
    refine ⟨(hΨ.mul hW).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun p ↦ ?_))
      (hlin.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hW0 p)]
  obtain ⟨R, hR, hRle⟩ := exists_hasSum_integral_mul_of_abs_tsum_sub_le hΨ hP hP0 hP1 hsum hW1 hS
    hint
  have h1 : HasSum t (((L * ∫ p, Ψ p ∂μ + R : ℝ)) : ℂ) := by
    rw [funext ht]
    exact Complex.hasSum_ofReal.mpr hR
  rw [hT.unique h1, hX]
  have h2 : ((L * ∫ p, Ψ p ∂μ + R : ℝ) : ℂ) - (L : ℂ) * ((∫ p, Ψ p ∂μ : ℝ) : ℂ) = (R : ℂ) := by
    push_cast
    ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs]
  refine hRle.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
  exact integral_mul_le_of_lintegral_le ((hΨ.abs).mul hW)
    (fun p ↦ mul_nonneg (abs_nonneg _) (hW0 p).le) hc hlin

/-- **Equation (E19) of the erratum**, that is, the computation (4.52)-(4.63) of the thesis, for the
set `βΓ`: `tr H ^ J = (l / β) tr X_l ^ J + O((log l) ^ J)`, where `H = ∑ n, M_n† M_n` with
`M_n = 1_{I_nᶜ} T_l 1_{I_n}` and `X_l = 1_{[0,β]} S_l 1_{ℝ \ [0,β]} S_l 1_{[0,β]}`. -/
theorem exists_forall_norm_trace_boundaryBlockSum_pow_sub_le (hβ : 0 < β) (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ‖(boundaryBlockSum β l ^ J).trace - ((l / β : ℝ) : ℂ) * ((gaussSineX l 0 β) ^ J).trace‖ ≤
        C * Real.log l ^ J := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_abs_tsum_prod_chainPoints_sub_le hβ hJ
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_lintegral_abs_blockChainIntegrand_mul_le hβ J
  refine ⟨C₁ * C₂, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l ^ J := pow_nonneg (Real.log_nonneg (by linarith)) J
  rw [mul_assoc]
  refine norm_sub_le_of_hasSum_trace (μ := volume)
    (measurable_blockChainIntegrand β l measurable_one J)
    (measurable_chainWeight J) (fun n ↦ measurable_prod_smoothedIndicator_chainPoints β l J n)
    (fun n p ↦ Finset.prod_nonneg fun i _ ↦ smoothedIndicator_nonneg hl0 _)
    (fun n p ↦ Finset.prod_le_one₀ (fun i _ ↦ smoothedIndicator_nonneg hl0 _)
      fun i _ ↦ smoothedIndicator_le_one l _)
    (fun p ↦ (hC₁ l hl0 p).1) (one_le_chainWeight J) (fun p ↦ (hC₁ l hl0 p).2) hC₁0
    (mul_nonneg hC₂0 hlog) (hC₂ l hl) (fun n ↦ ?_)
    (hasSum_trace_adjoint_boundaryBlock_comp_pow hβ hl hJ) ?_
  · rw [trace_adjoint_boundaryBlock_comp_pow hl0 n hJ]
    simp_rw [blockChainIntegrand_blockWeight]
    exact integral_ofReal
  · rw [trace_gaussSineX_pow_eq_integral β l hJ]
    exact integral_ofReal

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

/-! ### The sum over the blocks: equations (4.64) and (4.65) -/

/-- The `2J + 1` points at which the function `f_l` is evaluated in the integrand (4.64):
`(x_{J+1} + x_1) / 2`, `(x_j + z_j) / 2` and `(z_j + x_{j+1}) / 2`. -/
noncomputable def chainPointsSucc (J : ℕ) (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    Option (Fin J ⊕ Fin J) → ℝ := fun i ↦
  Option.elim i ((p.1 (Fin.last J) + p.1 0) / 2)
    (Sum.elim (fun j ↦ (p.1 j.castSucc + p.2 j) / 2) fun j ↦ (p.2 j + p.1 j.succ) / 2)

/-- The weight `1 + ∑ j, |Q_j|` of the remainder term (4.66). -/
noncomputable def chainWeightSucc (J : ℕ) (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) : ℝ :=
  1 + (|p.1 (Fin.last J) + p.1 0| / 2 +
    ∑ j : Fin J, (|p.1 j.castSucc + p.2 j| / 2 + |p.2 j + p.1 j.succ| / 2))

theorem one_le_chainWeightSucc (J : ℕ) (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    1 ≤ chainWeightSucc J p :=
  le_add_of_nonneg_right (add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity))

theorem one_add_sum_abs_chainPointsSucc (J : ℕ) (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    1 + ∑ i, |chainPointsSucc J p i| = chainWeightSucc J p := by
  rw [chainWeightSucc, Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [chainPointsSucc, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
    abs_div, abs_two]

/-- **Equation (4.64)** after the translation by `2nβ`. -/
theorem blockChainIntegrandSucc_blockWeight (β l : ℝ) (n : ℤ) (J : ℕ)
    (p : (Fin (J + 1) → ℝ) × (Fin J → ℝ)) :
    blockChainIntegrandSucc β l (blockWeight β l n) J p = blockChainIntegrandSucc β l 1 J p *
      ∏ i, smoothedIndicator l (chainPointsSucc J p i + 2 * β * n) := by
  rw [blockChainIntegrandSucc_eq_mul, Fintype.prod_option, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  simp only [blockWeight, chainPointsSucc, Option.elim_none, Option.elim_some, Sum.elim_inl,
    Sum.elim_inr, two_mul_intCast_mul]

/-- Lemma A.1.1 (i) for the `2J + 1` points of (4.64). -/
theorem exists_forall_abs_tsum_prod_chainPointsSucc_sub_le (hβ : 0 < β) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → ∀ p : (Fin (J + 1) → ℝ) × (Fin J → ℝ),
      Summable (fun n : ℤ ↦ ∏ i, smoothedIndicator l (chainPointsSucc J p i + 2 * β * n)) ∧
        |∑' n : ℤ, ∏ i, smoothedIndicator l (chainPointsSucc J p i + 2 * β * n) - l / β| ≤
          C * chainWeightSucc J p := by
  obtain ⟨C, hC⟩ := exists_forall_abs_tsum_prod_smoothedIndicator_sub_le
    (by positivity : 0 < 2 * β) (Option (Fin J ⊕ Fin J))
  refine ⟨|C|, abs_nonneg C, fun l hl p ↦ ?_⟩
  obtain ⟨hs, h⟩ := hC l (chainPointsSucc J p) hl
  have hlβ : 2 * l / (2 * β) = l / β := by
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [hlβ, one_add_sum_abs_chainPointsSucc] at h
  exact ⟨hs, h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (zero_le_one.trans (one_le_chainWeightSucc J p)))⟩

theorem measurable_prod_smoothedIndicator_chainPointsSucc (β l : ℝ) (J : ℕ) (n : ℤ) :
    Measurable fun p : (Fin (J + 1) → ℝ) × (Fin J → ℝ) ↦
      ∏ i, smoothedIndicator l (chainPointsSucc J p i + 2 * β * n) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have h := (continuous_smoothedIndicator l).measurable
  rcases i with _ | j | j
  · simp only [chainPointsSucc, Option.elim_none]
    fun_prop
  · simp only [chainPointsSucc, Option.elim_some, Sum.elim_inl]
    fun_prop
  · simp only [chainPointsSucc, Option.elim_some, Sum.elim_inr]
    fun_prop

theorem measurable_chainWeightSucc (J : ℕ) : Measurable (chainWeightSucc J) := by
  unfold chainWeightSucc
  fun_prop

/-- The computation (4.64)-(4.70) of the thesis for the set `βΓ`:
`tr (B_l H ^ J) = (l / β) tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J) + O((log l) ^ (J + 1))`, where
`B_l = ∑ n, 1_{I_n} T_l 1_{I_n}` and `H = ∑ n, M_n† M_n`. -/
theorem exists_forall_norm_trace_blockOperator_mul_boundaryBlockSum_pow_sub_le (hβ : 0 < β)
    (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ‖(blockOperator β l * boundaryBlockSum β l ^ J).trace -
          ((l / β : ℝ) : ℂ) * (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ ≤
        C * Real.log l ^ (J + 1) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_abs_tsum_prod_chainPointsSucc_sub_le hβ J
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_lintegral_abs_blockChainIntegrandSucc_mul_le hβ hJ
  refine ⟨C₁ * C₂, fun l hl ↦ ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hlog : 0 ≤ Real.log l ^ (J + 1) := pow_nonneg (Real.log_nonneg (by linarith)) _
  rw [mul_assoc]
  refine norm_sub_le_of_hasSum_trace (μ := volume)
    (measurable_blockChainIntegrandSucc β l measurable_one J) (measurable_chainWeightSucc J)
    (fun n ↦ measurable_prod_smoothedIndicator_chainPointsSucc β l J n)
    (fun n p ↦ Finset.prod_nonneg fun i _ ↦ smoothedIndicator_nonneg hl0 _)
    (fun n p ↦ Finset.prod_le_one₀ (fun i _ ↦ smoothedIndicator_nonneg hl0 _)
      fun i _ ↦ smoothedIndicator_le_one l _)
    (fun p ↦ (hC₁ l hl0 p).1) (one_le_chainWeightSucc J) (fun p ↦ (hC₁ l hl0 p).2) hC₁0
    (mul_nonneg hC₂0 hlog) (hC₂ l hl) (fun n ↦ ?_)
    (hasSum_trace_bandBlock_mul_adjoint_boundaryBlock_comp_pow hβ hl hJ) ?_
  · rw [ContinuousLinearMap.mul_def, trace_bandBlock_comp_adjoint_boundaryBlock_comp_pow hl0 n hJ]
    simp_rw [blockChainIntegrandSucc_blockWeight]
    exact integral_ofReal
  · rw [trace_gaussSineBlock_mul_gaussSineX_pow_eq_integral β l hJ]
    exact integral_ofReal

end EnhancedAreaLaws

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_pow_le_one {X : E →L[𝕜] E} (hX : ‖X‖ ≤ 1) (J : ℕ) : ‖X ^ J‖ ≤ 1 := by
  induction J with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ J ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_mul ih hX (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))

/-- **The estimate (E18) of the erratum**: if `‖X‖ ≤ 1` and `‖Y‖ ≤ 1`, then
`‖(X + Y) ^ J - X ^ J‖₁ ≤ (2 ^ J - 1) ‖Y‖₁`. In the erratum, `(X + Y) ^ J - X ^ J` is expanded
into the `2 ^ J - 1` products of `J` factors `X` or `Y` with at least one factor `Y`, each of
which has trace norm at most `‖Y‖₁`; here the same count is obtained by induction on `J`. -/
theorem eSchattenNorm_one_add_pow_sub_pow_le {X Y : E →L[𝕜] E} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (J : ℕ) :
    ((X + Y) ^ J - X ^ J).eSchattenNorm 1 ≤ ((2 ^ J - 1 : ℕ) : ℝ≥0∞) * Y.eSchattenNorm 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have e : (X + Y) ^ (J + 1) - X ^ (J + 1) =
        ((X + Y) ^ J - X ^ J) * (X + Y) + X ^ J * Y := by
      simp only [pow_succ, sub_mul, mul_add]
      abel
    have hXY : ‖X + Y‖ₑ ≤ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (by linarith))
    have hXJ : ‖X ^ J‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (norm_pow_le_one hX J)
    have h2 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    have hcast : ((2 ^ (J + 1) - 1 : ℕ) : ℝ≥0∞) = ((2 ^ J - 1 : ℕ) : ℝ≥0∞) * 2 + 1 := by
      have : 2 ^ (J + 1) - 1 = (2 ^ J - 1) * 2 + 1 := by
        rw [pow_succ]
        omega
      rw [this]
      push_cast
      ring
    rw [e]
    calc (((X + Y) ^ J - X ^ J) * (X + Y) + X ^ J * Y).eSchattenNorm 1
      _ ≤ (((X + Y) ^ J - X ^ J) * (X + Y)).eSchattenNorm 1 + (X ^ J * Y).eSchattenNorm 1 :=
        eSchattenNorm_one_add_le _ _
      _ ≤ ((X + Y) ^ J - X ^ J).eSchattenNorm 1 * ‖X + Y‖ₑ + ‖X ^ J‖ₑ * Y.eSchattenNorm 1 :=
        add_le_add (eSchattenNorm_comp_le_right _ _ 1) (eSchattenNorm_comp_le_left _ _ 1)
      _ ≤ ((2 ^ J - 1 : ℕ) : ℝ≥0∞) * Y.eSchattenNorm 1 * 2 + 1 * Y.eSchattenNorm 1 := by
        gcongr
      _ = ((2 ^ (J + 1) - 1 : ℕ) : ℝ≥0∞) * Y.eSchattenNorm 1 := by
        rw [hcast]
        ring

end ContinuousLinearMap

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

/-! ### The operators `H` and `F` of the erratum -/

/-- The block `M_n† M_n = 1_{I_n} T_l 1_{I_nᶜ} T_l 1_{I_n}`. -/
theorem adjoint_boundaryBlock_comp_eq (β l : ℝ) (n : ℤ) :
    (boundaryBlock β l n)† ∘L boundaryBlock β l n =
      Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) ∘L
        (momentumBoxOperator one_pos l ∘L
          Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n).compl ∘L
            momentumBoxOperator one_pos l) ∘L
        Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) := by
  have h := (Lp.isIdempotentElem_indicatorCLM (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ
    (measurableSet_bandInterval β n).compl).eq
  rw [boundaryBlock, adjoint_momentumCut]
  ext1 u
  have hu := congrArg (fun X ↦ X (momentumBoxOperator one_pos l
    (Lp.indicatorCLM ℂ 2 volume (measurableSet_bandInterval β n) u))) h
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hu
  simp only [momentumCut, ContinuousLinearMap.comp_apply, hu]

theorem norm_momentumBoxOperator_comp_indicatorCLM_comp_le (l : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    ‖momentumBoxOperator one_pos l ∘L Lp.indicatorCLM ℂ 2 volume hS ∘L
      momentumBoxOperator one_pos l‖ ≤ 1 := by
  have h1 := norm_momentumBoxOperator_le one_pos l
  have h2 := Lp.norm_indicatorCLM_le (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)) ℂ hS
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The operator `H` is a contraction, see (E18) of the erratum. -/
theorem norm_boundaryBlockSum_le (hβ : 0 < β) (l : ℝ) : ‖boundaryBlockSum β l‖ ≤ 1 := by
  rw [boundaryBlockSum]
  simp_rw [adjoint_boundaryBlock_comp_eq]
  exact Lp.norm_tsum_indicatorCLM_comp_comp_indicatorCLM_le
    (fun n ↦ measurableSet_bandInterval β n) (pairwise_disjoint_bandInterval hβ) zero_le_one
    fun n ↦ norm_momentumBoxOperator_comp_indicatorCLM_comp_le l _

theorem norm_momentumDefect_le (l : ℝ) : ‖momentumDefect l‖ ≤ 1 := by
  have h := (isPositive_momentumBoxOperator one_pos l).norm_mul_one_sub_le
    (norm_momentumBoxOperator_le one_pos l)
  rwa [mul_sub, mul_one] at h

/-- The operator `F = ∑ n, 1_{I_n} (T_l - T_l²) 1_{I_n}` is a contraction, see (E18) of the
erratum. -/
theorem norm_tsum_defectBlock_le (hβ : 0 < β) (l : ℝ) : ‖∑' n, defectBlock β l n‖ ≤ 1 :=
  Lp.norm_tsum_indicatorCLM_comp_comp_indicatorCLM_le
    (fun n ↦ measurableSet_bandInterval β n) (pairwise_disjoint_bandInterval hβ) zero_le_one
    fun _ ↦ norm_momentumDefect_le l

theorem eSchattenNorm_one_tsum_defectBlock_le (hβ : 0 < β) (l : ℝ) :
    (∑' n, defectBlock β l n).eSchattenNorm 1 ≤ (momentumDefect l).eSchattenNorm 1 :=
  (ContinuousLinearMap.eSchattenNorm_one_tsum_le _).trans
    (tsum_eSchattenNorm_one_defectBlock_le hβ l)

/-- **Equation (E17) of the erratum**: `s_1 (B_l) = H + F`. -/
theorem blockOperator_mul_one_sub_eq_boundaryBlockSum_add (hβ : 0 < β) (l : ℝ) :
    blockOperator β l * (1 - blockOperator β l) =
      boundaryBlockSum β l + ∑' n, defectBlock β l n :=
  blockOperator_mul_one_sub_eq_add hβ l

theorem eSchattenNorm_one_boundaryBlockSum_ne_top (hβ : 0 < β) (hl : 2 ≤ l) :
    (boundaryBlockSum β l).eSchattenNorm 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top (tsum_eSchattenNorm_two_sq_boundaryBlock_ne_top hβ hl) ?_
  refine (ContinuousLinearMap.eSchattenNorm_one_tsum_le _).trans (le_of_eq ?_)
  simp_rw [ContinuousLinearMap.eSchattenNorm_one_adjoint_comp_self]

theorem eSchattenNorm_one_boundaryBlockSum_pow_ne_top (hβ : 0 < β) (hl : 2 ≤ l) (hJ : J ≠ 0) :
    (boundaryBlockSum β l ^ J).eSchattenNorm 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top (eSchattenNorm_one_boundaryBlockSum_ne_top hβ hl)
    ((ContinuousLinearMap.eSchattenNorm_one_pow_le _ hJ).trans
      (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (norm_boundaryBlockSum_le hβ l)

/-- **Equation (E18) of the erratum**: `‖s_J (B_l) - H ^ J‖₁ ≤ (2 ^ J - 1) ‖T_l - T_l²‖₁`. -/
theorem eSchattenNorm_one_blockOperator_symm_sub_boundaryBlockSum_pow_le (hβ : 0 < β) (l : ℝ)
    (J : ℕ) :
    ((blockOperator β l * (1 - blockOperator β l)) ^ J - boundaryBlockSum β l ^ J).eSchattenNorm 1 ≤
      ((2 ^ J - 1 : ℕ) : ℝ≥0∞) * (momentumDefect l).eSchattenNorm 1 := by
  rw [blockOperator_mul_one_sub_eq_boundaryBlockSum_add hβ]
  exact (ContinuousLinearMap.eSchattenNorm_one_add_pow_sub_pow_le (norm_boundaryBlockSum_le hβ l)
    (norm_tsum_defectBlock_le hβ l) J).trans
    (mul_le_mul' le_rfl (eSchattenNorm_one_tsum_defectBlock_le hβ l))

/-! ### Lemma 4.2.7 along the printed route -/

/-- `(log l) ^ K ≤ K ^ K * l` for `l ≥ 1`. -/
theorem log_pow_le_pow_mul {K : ℕ} (hK : K ≠ 0) {l : ℝ} (hl : 1 ≤ l) :
    Real.log l ^ K ≤ (K : ℝ) ^ K * l := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hl0 : 0 ≤ l := by linarith
  have h1 : Real.log l ≤ l ^ (1 / (K : ℝ)) * K := by
    have h := Real.log_le_rpow_div hl0 (one_div_pos.2 hK')
    have e : l ^ (1 / (K : ℝ)) / (1 / (K : ℝ)) = l ^ (1 / (K : ℝ)) * K := by
      field_simp
    exact h.trans_eq e
  have h2 : 0 ≤ Real.log l := Real.log_nonneg hl
  calc Real.log l ^ K ≤ (l ^ (1 / (K : ℝ)) * K) ^ K := pow_le_pow_left₀ h2 h1 K
    _ = (K : ℝ) ^ K * (l ^ (1 / (K : ℝ))) ^ K := by ring
    _ = (K : ℝ) ^ K * l := by
      rw [← Real.rpow_natCast (l ^ (1 / (K : ℝ))), ← Real.rpow_mul hl0,
        one_div_mul_cancel hK'.ne', Real.rpow_one]

end EnhancedAreaLaws

namespace EnhancedAreaLaws

variable {β l : ℝ} {J : ℕ}

private theorem eNorm_le_one_of_norm_le_one' {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

private theorem norm_le_of_eNorm_le {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ‖z‖ₑ ≤ ENNReal.ofReal c) :
    ‖z‖ ≤ c := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h

/-- The bound `(2 ^ J - 1) ‖T_l - T_l²‖₁ ≤ (2 ^ J - 1) C l`. -/
private theorem natCast_mul_eSchattenNorm_one_momentumDefect_le {C : ℝ≥0}
    (hC : ∀ l : ℝ, 1 ≤ l → (momentumDefect l).eSchattenNorm 1 ≤ C * ENNReal.ofReal l)
    (hl : 1 ≤ l) (J : ℕ) :
    ((2 ^ J - 1 : ℕ) : ℝ≥0∞) * (momentumDefect l).eSchattenNorm 1 ≤
      ENNReal.ofReal (((2 ^ J - 1 : ℕ) : ℝ) * C * l) := by
  refine (mul_le_mul' le_rfl (hC l hl)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, mul_assoc]

/-- **Lemma 4.2.7, equation (4.49′) of the erratum**, for the set `βΓ` (see (4.182)), along the
route of the thesis and the erratum: `s_J (B_l) = (H + F) ^ J` differs from `H ^ J` by `O(l)` in
trace norm (E18), and `tr H ^ J = (l / β) tr X_l ^ J + O((log l) ^ J)` by the computation
(4.52)-(4.63), see (E19). -/
theorem exists_forall_norm_trace_symm_blockOperator_sub_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ‖((blockOperator β l * (1 - blockOperator β l)) ^ J).trace -
        ((l / β : ℝ) : ℂ) * ((gaussSineX l 0 β) ^ J).trace‖ ≤ C * l := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_trace_boundaryBlockSum_pow_sub_le hβ hJ
  obtain ⟨C₂, hC₂⟩ := hΔ
  refine ⟨((2 ^ J - 1 : ℕ) : ℝ) * C₂ + |C₁| * (J : ℝ) ^ J, fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  set A := (blockOperator β l * (1 - blockOperator β l)) ^ J
  have hH := eSchattenNorm_one_boundaryBlockSum_pow_ne_top hβ hl hJ
  have hD : (A - boundaryBlockSum β l ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (((2 ^ J - 1 : ℕ) : ℝ) * C₂ * l) :=
    (eSchattenNorm_one_blockOperator_symm_sub_boundaryBlockSum_pow_le hβ l J).trans
      (natCast_mul_eSchattenNorm_one_momentumDefect_le hC₂ hl1 J)
  have hA : A.eSchattenNorm 1 ≠ ∞ := by
    have e : A = boundaryBlockSum β l ^ J + (A - boundaryBlockSum β l ^ J) := by abel
    rw [e]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hH, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD⟩)
      (ContinuousLinearMap.eSchattenNorm_one_add_le _ _)
  have h1 : ‖A.trace - (boundaryBlockSum β l ^ J).trace‖ ≤ ((2 ^ J - 1 : ℕ) : ℝ) * C₂ * l :=
    norm_le_of_eNorm_le (by positivity)
      ((ContinuousLinearMap.eNorm_trace_sub_trace_le hA hH).trans hD)
  have h2 : C₁ * Real.log l ^ J ≤ |C₁| * (J : ℝ) ^ J * l :=
    calc C₁ * Real.log l ^ J ≤ |C₁| * Real.log l ^ J :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.log_nonneg hl1) _)
      _ ≤ |C₁| * ((J : ℝ) ^ J * l) :=
          mul_le_mul_of_nonneg_left (log_pow_le_pow_mul hJ hl1) (abs_nonneg _)
      _ = |C₁| * (J : ℝ) ^ J * l := by ring
  calc ‖A.trace - ((l / β : ℝ) : ℂ) * ((gaussSineX l 0 β) ^ J).trace‖
    _ ≤ ‖A.trace - (boundaryBlockSum β l ^ J).trace‖ +
        ‖(boundaryBlockSum β l ^ J).trace - ((l / β : ℝ) : ℂ) * ((gaussSineX l 0 β) ^ J).trace‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((2 ^ J - 1 : ℕ) : ℝ) * C₂ * l + |C₁| * (J : ℝ) ^ J * l :=
      add_le_add h1 ((hC₁ l hl).trans h2)
    _ = (((2 ^ J - 1 : ℕ) : ℝ) * C₂ + |C₁| * (J : ℝ) ^ J) * l := by ring

/-- **Lemma 4.2.7, equation (4.50′) of the erratum**, for the set `βΓ` (see (4.183)), along the
route of the thesis and the erratum: `a_J (B_l) = B_l s_J (B_l)` differs from `B_l H ^ J` by
`O(l)` in trace norm, and `tr (B_l H ^ J) = (l / β) tr (1_{[0,β]} S_l 1_{[0,β]} X_l ^ J) +
O((log l) ^ (J + 1))` by the computation (4.64)-(4.70). -/
theorem exists_forall_norm_trace_asymm_blockOperator_sub_le (hβ : 0 < β)
    (hΔ : TraceDefectBound) (hJ : J ≠ 0) :
    ∃ C : ℝ, ∀ l : ℝ, 2 ≤ l →
      ‖(blockOperator β l * (blockOperator β l * (1 - blockOperator β l)) ^ J).trace -
        ((l / β : ℝ) : ℂ) * (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ ≤ C * l := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_trace_blockOperator_mul_boundaryBlockSum_pow_sub_le hβ hJ
  obtain ⟨C₂, hC₂⟩ := hΔ
  refine ⟨((2 ^ J - 1 : ℕ) : ℝ) * C₂ + |C₁| * ((J + 1 : ℕ) : ℝ) ^ (J + 1), fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := by linarith
  set A := (blockOperator β l * (1 - blockOperator β l)) ^ J
  set B := blockOperator β l
  have hB1 : ‖B‖ₑ ≤ 1 := eNorm_le_one_of_norm_le_one' (norm_blockOperator_le hβ l)
  have hH := eSchattenNorm_one_boundaryBlockSum_pow_ne_top hβ hl hJ
  have hBH : (B * boundaryBlockSum β l ^ J).eSchattenNorm 1 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hB1) hH)
      (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1)
  have hD : (B * A - B * boundaryBlockSum β l ^ J).eSchattenNorm 1 ≤
      ENNReal.ofReal (((2 ^ J - 1 : ℕ) : ℝ) * C₂ * l) := by
    rw [← mul_sub]
    refine (ContinuousLinearMap.eSchattenNorm_comp_le_left _ _ 1).trans
      ((mul_le_of_le_one_left' hB1).trans ?_)
    exact (eSchattenNorm_one_blockOperator_symm_sub_boundaryBlockSum_pow_le hβ l J).trans
      (natCast_mul_eSchattenNorm_one_momentumDefect_le hC₂ hl1 J)
  have hBA : (B * A).eSchattenNorm 1 ≠ ∞ := by
    have e : B * A = B * boundaryBlockSum β l ^ J + (B * A - B * boundaryBlockSum β l ^ J) := by
      abel
    rw [e]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hBH, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD⟩)
      (ContinuousLinearMap.eSchattenNorm_one_add_le _ _)
  have h1 : ‖(B * A).trace - (B * boundaryBlockSum β l ^ J).trace‖ ≤
      ((2 ^ J - 1 : ℕ) : ℝ) * C₂ * l :=
    norm_le_of_eNorm_le (by positivity)
      ((ContinuousLinearMap.eNorm_trace_sub_trace_le hBA hBH).trans hD)
  have h2 : C₁ * Real.log l ^ (J + 1) ≤ |C₁| * ((J + 1 : ℕ) : ℝ) ^ (J + 1) * l :=
    calc C₁ * Real.log l ^ (J + 1) ≤ |C₁| * Real.log l ^ (J + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.log_nonneg hl1) _)
      _ ≤ |C₁| * (((J + 1 : ℕ) : ℝ) ^ (J + 1) * l) :=
          mul_le_mul_of_nonneg_left (log_pow_le_pow_mul (Nat.succ_ne_zero J) hl1) (abs_nonneg _)
      _ = |C₁| * ((J + 1 : ℕ) : ℝ) ^ (J + 1) * l := by ring
  calc ‖(B * A).trace - ((l / β : ℝ) : ℂ) * (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖
    _ ≤ ‖(B * A).trace - (B * boundaryBlockSum β l ^ J).trace‖ +
        ‖(B * boundaryBlockSum β l ^ J).trace -
          ((l / β : ℝ) : ℂ) * (gaussSineBlock l 0 β * (gaussSineX l 0 β) ^ J).trace‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((2 ^ J - 1 : ℕ) : ℝ) * C₂ * l + |C₁| * ((J + 1 : ℕ) : ℝ) ^ (J + 1) * l :=
      add_le_add h1 ((hC₁ l hl).trans h2)
    _ = (((2 ^ J - 1 : ℕ) : ℝ) * C₂ + |C₁| * ((J + 1 : ℕ) : ℝ) ^ (J + 1)) * l := by ring

end EnhancedAreaLaws
