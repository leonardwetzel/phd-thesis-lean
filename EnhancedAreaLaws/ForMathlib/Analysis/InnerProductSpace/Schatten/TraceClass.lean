/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidt

/-!
# Trace class operators and the trace

The Schatten `1`-norm of an operator `T` between Hilbert spaces is its *trace norm*, and the
operators with finite trace norm form the *trace class*. This file proves the variational
characterization of the trace norm, the triangle inequality, and constructs the trace of a trace
class operator.

## Main definitions

* `ContinuousLinearMap.trace T`: the trace of an operator `T` on a Hilbert space, computed in a
  Hilbert basis. It is independent of the basis if `T` is trace class.

## Main statements

* `ContinuousLinearMap.IsSchmidtBasis.eSchattenNorm_one`: the trace norm of a compact operator `T`
  is `∑ i, ‖T (b i)‖` for every Schmidt basis `b` of `T`.
* `ContinuousLinearMap.tsum_eNorm_inner_apply_le`: for orthonormal families `φ` and `ψ`,
  `∑ k, ‖⟪φ k, T (ψ k)⟫‖ ≤ ‖T‖₁`.
* `ContinuousLinearMap.exists_orthonormal_tsum_eNorm_inner_apply_eq`: the bound is attained.
* `ContinuousLinearMap.eSchattenNorm_one_add_le`: the triangle inequality for the trace norm.
* `ContinuousLinearMap.eSchattenNorm_one_comp_le`: the Hölder inequality
  `‖S ∘ T‖₁ ≤ ‖S‖₂ * ‖T‖₂`.
* `ContinuousLinearMap.hasSum_trace`: for a trace class operator `T` and every Hilbert basis `e`,
  the series `∑ k, ⟪e k, T (e k)⟫` converges to `T.trace`.
* `ContinuousLinearMap.eNorm_trace_le`: `‖T.trace‖ ≤ ‖T‖₁`.
-/

public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct
open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E F G ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace E] in
private theorem eNorm_inner_comm (x y : E) : ‖⟪x, y⟫_𝕜‖ₑ = ‖⟪y, x⟫_𝕜‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

private theorem sq_rpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

omit [CompleteSpace E] [CompleteSpace F] in
/-- The expansion of a matrix element of `T` with respect to a Hilbert basis of the domain. -/
theorem hasSum_inner_mul_inner_apply (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) (x : E) (y : F) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 * ⟪y, T (b i)⟫_𝕜) ⟪y, T x⟫_𝕜 := by
  simpa [inner_smul_right] using (T.hasSum_inner_smul_apply b x).mapL (innerSL 𝕜 y)

omit [CompleteSpace E] [CompleteSpace F] in
/-- The basic estimate behind the theory of the trace norm. -/
theorem tsum_tsum_eNorm_inner_mul_le (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) {φ : κ → F}
    {ψ : κ → E} (hφ : Orthonormal 𝕜 φ) (hψ : Orthonormal 𝕜 ψ) :
    ∑' k, ∑' i, ‖⟪b i, ψ k⟫_𝕜‖ₑ * ‖⟪φ k, T (b i)⟫_𝕜‖ₑ ≤ ∑' i, ‖T (b i)‖ₑ := by
  rw [tsum_comm]
  refine tsum_le_tsum fun i ↦ ?_
  calc ∑' k, ‖⟪b i, ψ k⟫_𝕜‖ₑ * ‖⟪φ k, T (b i)⟫_𝕜‖ₑ
      ≤ (∑' k, ‖⟪b i, ψ k⟫_𝕜‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∑' k, ‖⟪φ k, T (b i)⟫_𝕜‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.tsum_mul_le_sqrt_tsum_sq_mul _ _
    _ ≤ (‖b i‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (‖T (b i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr
        · exact (tsum_congr fun k ↦ by rw [eNorm_inner_comm]).trans_le
            (hψ.tsum_eNorm_inner_sq_le (b i))
        · exact hφ.tsum_eNorm_inner_sq_le _
    _ = ‖T (b i)‖ₑ := by
        have h1 : ‖b i‖ₑ = 1 := by rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one]
        rw [sq_rpow_half, sq_rpow_half, h1, one_mul]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For orthonormal families `φ` and `ψ` and an arbitrary Hilbert basis `b` of the domain, the sum
`∑ k, ‖⟪φ k, T (ψ k)⟫‖` is bounded by `∑ i, ‖T (b i)‖`. -/
theorem tsum_eNorm_inner_apply_le_tsum_eNorm_apply (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    {φ : κ → F} {ψ : κ → E} (hφ : Orthonormal 𝕜 φ) (hψ : Orthonormal 𝕜 ψ) :
    ∑' k, ‖⟪φ k, T (ψ k)⟫_𝕜‖ₑ ≤ ∑' i, ‖T (b i)‖ₑ := by
  refine le_trans (tsum_le_tsum fun k ↦ ?_) (T.tsum_tsum_eNorm_inner_mul_le b hφ hψ)
  rw [← (T.hasSum_inner_mul_inner_apply b (ψ k) (φ k)).tsum_eq]
  exact eNorm_tsum_le_tsum_eNorm.trans (le_of_eq (tsum_congr fun i ↦ eNorm_mul ..))

/-- The trace norm of a compact operator `T` is the sum of the norms `‖T (b i)‖` over a Schmidt
basis `b` of `T`. -/
theorem IsSchmidtBasis.eSchattenNorm_one {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}
    (hb : T.IsSchmidtBasis b) (hT : IsCompactOperator T) :
    T.eSchattenNorm 1 = ∑' i, ‖T (b i)‖ₑ := by
  simpa using hb.eSchattenNorm_rpow hT (p := 1) one_ne_zero ENNReal.one_ne_top

/-- The variational bound for the trace norm: for orthonormal families `φ` and `ψ`, the sum
`∑ k, ‖⟪φ k, T (ψ k)⟫‖` is bounded by the trace norm of `T`. -/
theorem tsum_eNorm_inner_apply_le (T : E →L[𝕜] F) {φ : κ → F} {ψ : κ → E}
    (hφ : Orthonormal 𝕜 φ) (hψ : Orthonormal 𝕜 ψ) :
    ∑' k, ‖⟪φ k, T (ψ k)⟫_𝕜‖ₑ ≤ T.eSchattenNorm 1 := by
  by_cases hT : IsCompactOperator T
  · obtain ⟨w, b, hb⟩ := hT.exists_isSchmidtBasis
    rw [hb.eSchattenNorm_one hT]
    exact T.tsum_eNorm_inner_apply_le_tsum_eNorm_apply b hφ hψ
  · have h : T.eSchattenNorm 1 = ∞ := by
      by_contra h
      exact hT (isCompactOperator_of_eSchattenNorm_ne_top one_ne_zero ENNReal.one_ne_top h)
    simp [h]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The normalized images of those elements of a Schmidt basis which are not annihilated by `T`
form an orthonormal family. -/
theorem IsSchmidtBasis.exists_orthonormal {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}
    (hb : T.IsSchmidtBasis b) :
    ∃ φ : {i | T (b i) ≠ 0} → F,
      Orthonormal 𝕜 φ ∧ ∀ i, ⟪φ i, T (b i)⟫_𝕜 = (‖T (b i)‖ : 𝕜) := by
  refine ⟨fun i ↦ ((‖T (b i)‖ : 𝕜)⁻¹) • T (b i), ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · have h : ‖T (b i)‖ ≠ 0 := norm_ne_zero_iff.mpr i.property
    change ‖((‖T (b i)‖ : 𝕜)⁻¹) • T (b i)‖ = 1
    simp [norm_smul, h]
  · change ⟪((‖T (b i)‖ : 𝕜)⁻¹) • T (b i), ((‖T (b j)‖ : 𝕜)⁻¹) • T (b j)⟫_𝕜 = 0
    rw [inner_smul_left, inner_smul_right, hb fun h ↦ hij (Subtype.ext h)]
    simp
  · have h : (‖T (b i)‖ : 𝕜) ≠ 0 := by
      simpa using norm_ne_zero_iff.mpr i.property
    change ⟪((‖T (b i)‖ : 𝕜)⁻¹) • T (b i), T (b i)⟫_𝕜 = (‖T (b i)‖ : 𝕜)
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, RCLike.conj_ofReal]
    field_simp

/-- The variational bound for the trace norm is attained: for a compact operator `T` with Schmidt
basis `b` there is an orthonormal family `φ` such that `∑ i, ‖⟪φ i, T (b i)⟫‖` is the trace norm of
`T`. Here the sum runs over those `i` for which `T (b i) ≠ 0`. -/
theorem IsSchmidtBasis.exists_orthonormal_tsum_eNorm_inner_apply_eq {T : E →L[𝕜] F}
    {b : HilbertBasis ι 𝕜 E} (hb : T.IsSchmidtBasis b) (hT : IsCompactOperator T) :
    ∃ φ : {i | T (b i) ≠ 0} → F, Orthonormal 𝕜 φ ∧
      ∑' i : {i | T (b i) ≠ 0}, ‖⟪φ i, T (b i)⟫_𝕜‖ₑ = T.eSchattenNorm 1 := by
  obtain ⟨φ, hφ, hφ'⟩ := hb.exists_orthonormal
  refine ⟨φ, hφ, ?_⟩
  calc ∑' i : {i | T (b i) ≠ 0}, ‖⟪φ i, T (b i)⟫_𝕜‖ₑ
      = ∑' i : {i | T (b i) ≠ 0}, ‖T (b i)‖ₑ := by
        refine tsum_congr fun i ↦ ?_
        rw [hφ', eNorm_eq_nnNorm, eNorm_eq_nnNorm]
        simp
    _ = ∑' i, ‖T (b i)‖ₑ :=
        tsum_subtype_eq_of_support_subset (f := fun i ↦ ‖T (b i)‖ₑ) (s := {i | T (b i) ≠ 0})
          fun i hi ↦ by simpa using hi
    _ = T.eSchattenNorm 1 := (hb.eSchattenNorm_one hT).symm

/-- The triangle inequality for the trace norm. -/
theorem eSchattenNorm_one_add_le (S T : E →L[𝕜] F) :
    (S + T).eSchattenNorm 1 ≤ S.eSchattenNorm 1 + T.eSchattenNorm 1 := by
  by_cases hS : S.eSchattenNorm 1 = ∞
  · simp [hS]
  by_cases hT : T.eSchattenNorm 1 = ∞
  · simp [hT]
  have hcS := isCompactOperator_of_eSchattenNorm_ne_top one_ne_zero ENNReal.one_ne_top hS
  have hcT := isCompactOperator_of_eSchattenNorm_ne_top one_ne_zero ENNReal.one_ne_top hT
  have hc : IsCompactOperator (S + T) := hcS.add hcT
  obtain ⟨w, b, hb⟩ := hc.exists_isSchmidtBasis
  obtain ⟨φ, hφ, hφ'⟩ := hb.exists_orthonormal
  have hψ : Orthonormal 𝕜 fun i : {i | (S + T) (b i) ≠ 0} ↦ b i :=
    b.orthonormal.comp _ Subtype.val_injective
  calc (S + T).eSchattenNorm 1 = ∑' i, ‖(S + T) (b i)‖ₑ := hb.eSchattenNorm_one hc
    _ = ∑' i : {i | (S + T) (b i) ≠ 0}, ‖(S + T) (b i)‖ₑ :=
        (tsum_subtype_eq_of_support_subset (f := fun i ↦ ‖(S + T) (b i)‖ₑ)
          (s := {i | (S + T) (b i) ≠ 0}) fun i hi ↦ by simpa using hi).symm
    _ = ∑' i : {i | (S + T) (b i) ≠ 0}, ‖⟪φ i, (S + T) (b i)⟫_𝕜‖ₑ := by
        refine tsum_congr fun i ↦ ?_
        rw [hφ', eNorm_eq_nnNorm, eNorm_eq_nnNorm]
        simp
    _ ≤ ∑' i : {i | (S + T) (b i) ≠ 0},
          (‖⟪φ i, S (b i)⟫_𝕜‖ₑ + ‖⟪φ i, T (b i)⟫_𝕜‖ₑ) := by
        refine tsum_le_tsum fun i ↦ ?_
        rw [add_apply, inner_add_right]
        exact eNorm_add_le _ _
    _ = (∑' i : {i | (S + T) (b i) ≠ 0}, ‖⟪φ i, S (b i)⟫_𝕜‖ₑ) +
          ∑' i : {i | (S + T) (b i) ≠ 0}, ‖⟪φ i, T (b i)⟫_𝕜‖ₑ := tsum_add
    _ ≤ S.eSchattenNorm 1 + T.eSchattenNorm 1 := by
        gcongr <;> exact tsum_eNorm_inner_apply_le _ hφ hψ

/-- **Hölder's inequality** for the trace norm and the Hilbert-Schmidt norm:
`‖S ∘ T‖₁ ≤ ‖S‖₂ * ‖T‖₂`. -/
theorem eSchattenNorm_one_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S ∘L T).eSchattenNorm 1 ≤ S.eSchattenNorm 2 * T.eSchattenNorm 2 := by
  by_cases hc : IsCompactOperator (S ∘L T)
  · obtain ⟨w, b, hb⟩ := hc.exists_isSchmidtBasis
    obtain ⟨φ, hφ, hφ'⟩ := hb.exists_orthonormal_tsum_eNorm_inner_apply_eq hc
    have hψ : Orthonormal 𝕜 fun i : {i | (S ∘L T) (b i) ≠ 0} ↦ b i :=
      b.orthonormal.comp _ Subtype.val_injective
    calc (S ∘L T).eSchattenNorm 1
        = ∑' i : {i | (S ∘L T) (b i) ≠ 0}, ‖⟪φ i, (S ∘L T) (b i)⟫_𝕜‖ₑ := hφ'.symm
      _ ≤ ∑' i : {i | (S ∘L T) (b i) ≠ 0}, ‖(S†) (φ i)‖ₑ * ‖T (b i)‖ₑ := by
          refine tsum_le_tsum fun i ↦ ?_
          have h : ⟪φ i, (S ∘L T) (b i)⟫_𝕜 = ⟪(S†) (φ i), T (b i)⟫_𝕜 :=
            (adjoint_inner_left S (T (b i)) (φ i)).symm
          rw [h]
          exact eNorm_inner_le_eNorm _ _
      _ ≤ (∑' i : {i | (S ∘L T) (b i) ≠ 0}, ‖(S†) (φ i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
            (∑' i : {i | (S ∘L T) (b i) ≠ 0}, ‖T (b i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.tsum_mul_le_sqrt_tsum_sq_mul _ _
      _ ≤ ((S†).eSchattenNorm 2 ^ 2) ^ (1 / 2 : ℝ) * (T.eSchattenNorm 2 ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
          · exact (S†).tsum_eNorm_apply_sq_le hφ
          · exact T.tsum_eNorm_apply_sq_le hψ
      _ = S.eSchattenNorm 2 * T.eSchattenNorm 2 := by
          rw [sq_rpow_half, sq_rpow_half, eSchattenNorm_adjoint]
  · have hS : S.eSchattenNorm 2 = ∞ := by
      by_contra h
      exact hc ((isCompactOperator_of_eSchattenNorm_ne_top (by simp) (by simp) h).comp_clm T)
    have hT : T.eSchattenNorm 2 = ∞ := by
      by_contra h
      exact hc ((isCompactOperator_of_eSchattenNorm_ne_top (by simp) (by simp) h).clm_comp S)
    simp [hS, hT]

/-! ### The trace -/

/-- The trace of a continuous linear operator `T` on a Hilbert space, computed in a Hilbert basis:
`T.trace = ∑ i, ⟪b i, T (b i)⟫`. The value is independent of the Hilbert basis if `T` is trace
class, i.e. `T.eSchattenNorm 1 ≠ ∞`, see `ContinuousLinearMap.hasSum_trace`; otherwise it is a
junk value. -/
noncomputable def trace (T : E →L[𝕜] E) : 𝕜 :=
  ∑' i, ⟪(exists_hilbertBasis 𝕜 E).choose_spec.choose i,
    T ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜

private theorem hasSum_inner_apply_of_isSchmidtBasis {T : E →L[𝕜] E} {b : HilbertBasis ι 𝕜 E}
    (hb : T.IsSchmidtBasis b) (hc : IsCompactOperator T) (hT : T.eSchattenNorm 1 ≠ ∞)
    (e : HilbertBasis κ 𝕜 E) :
    HasSum (fun k ↦ ⟪e k, T (e k)⟫_𝕜) (∑' i, ⟪b i, T (b i)⟫_𝕜) := by
  let f : κ × ι → 𝕜 := fun p ↦ ⟪b p.2, e p.1⟫_𝕜 * ⟪e p.1, T (b p.2)⟫_𝕜
  have hf : Summable f := by
    refine .of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp ?_)
    have h : ∑' p : κ × ι, (‖f p‖₊ : ℝ≥0∞) =
        ∑' k, ∑' i, ‖⟪b i, e k⟫_𝕜‖ₑ * ‖⟪e k, T (b i)⟫_𝕜‖ₑ := by
      rw [tsum_prod']
      simp [f, eNorm_eq_nnNorm]
    rw [h]
    exact ((T.tsum_tsum_eNorm_inner_mul_le b e.orthonormal e.orthonormal).trans_lt
      ((hb.eSchattenNorm_one hc).symm ▸ lt_top_iff_ne_top.mpr hT)).ne
  have h1 : HasSum (fun k ↦ ⟪e k, T (e k)⟫_𝕜) (∑' p, f p) :=
    hf.hasSum.prod_fiberwise fun k ↦ T.hasSum_inner_mul_inner_apply b (e k) (e k)
  have h2 : HasSum (fun i ↦ ⟪b i, T (b i)⟫_𝕜) (∑' p, f p) := by
    have hf' : HasSum (f ∘ Prod.swap) (∑' p, f p) :=
      (Equiv.prodComm ι κ).hasSum_iff.mpr hf.hasSum
    exact hf'.prod_fiberwise fun i ↦ e.hasSum_inner_mul_inner (b i) (T (b i))
  rwa [h2.tsum_eq]

/-- For a trace class operator `T`, the series `∑ k, ⟪e k, T (e k)⟫` converges to the trace of `T`
for every Hilbert basis `e`. In particular the trace does not depend on the Hilbert basis. -/
theorem hasSum_trace {T : E →L[𝕜] E} (hT : T.eSchattenNorm 1 ≠ ∞) (e : HilbertBasis κ 𝕜 E) :
    HasSum (fun k ↦ ⟪e k, T (e k)⟫_𝕜) T.trace := by
  have hc := isCompactOperator_of_eSchattenNorm_ne_top one_ne_zero ENNReal.one_ne_top hT
  obtain ⟨w, b, hb⟩ := hc.exists_isSchmidtBasis
  have h := hasSum_inner_apply_of_isSchmidtBasis hb hc hT e
  have h' := hasSum_inner_apply_of_isSchmidtBasis hb hc hT
    (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rwa [← h'.tsum_eq] at h

theorem trace_eq_tsum {T : E →L[𝕜] E} (hT : T.eSchattenNorm 1 ≠ ∞) (e : HilbertBasis κ 𝕜 E) :
    T.trace = ∑' k, ⟪e k, T (e k)⟫_𝕜 :=
  (hasSum_trace hT e).tsum_eq.symm

theorem summable_inner_apply {T : E →L[𝕜] E} (hT : T.eSchattenNorm 1 ≠ ∞)
    (e : HilbertBasis κ 𝕜 E) : Summable fun k ↦ ⟪e k, T (e k)⟫_𝕜 :=
  (hasSum_trace hT e).summable

/-- The trace is bounded by the trace norm. -/
theorem eNorm_trace_le (T : E →L[𝕜] E) : ‖T.trace‖ₑ ≤ T.eSchattenNorm 1 :=
  eNorm_tsum_le_tsum_eNorm.trans
    (T.tsum_eNorm_inner_apply_le (HilbertBasis.orthonormal _) (HilbertBasis.orthonormal _))

@[simp]
theorem trace_zero : (0 : E →L[𝕜] E).trace = 0 := by
  simp [trace]

theorem trace_smul (c : 𝕜) (T : E →L[𝕜] E) : (c • T).trace = c * T.trace := by
  simp [trace, inner_smul_right, tsum_mul_left]

@[simp]
theorem trace_neg (T : E →L[𝕜] E) : (-T).trace = -T.trace := by
  simp [trace, tsum_neg]

/-- The trace is additive on trace class operators. -/
theorem trace_add {S T : E →L[𝕜] E} (hS : S.eSchattenNorm 1 ≠ ∞) (hT : T.eSchattenNorm 1 ≠ ∞) :
    (S + T).trace = S.trace + T.trace := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis 𝕜 E
  have hST : (S + T).eSchattenNorm 1 ≠ ∞ :=
    ((eSchattenNorm_one_add_le S T).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hS, lt_top_iff_ne_top.mpr hT⟩)).ne
  rw [trace_eq_tsum hST e, trace_eq_tsum hS e, trace_eq_tsum hT e,
    ← (summable_inner_apply hS e).tsum_add (summable_inner_apply hT e)]
  simp [inner_add_right]

/-- The trace of the adjoint is the conjugate of the trace. -/
theorem trace_adjoint (T : E →L[𝕜] E) : (T†).trace = starRingEnd 𝕜 T.trace := by
  simp [trace, RCLike.conj_tsum, adjoint_inner_right]

/-- The trace of `T† ∘L T` is the square of the Hilbert-Schmidt norm of `T`. -/
theorem trace_adjoint_comp_self (T : E →L[𝕜] F) :
    (T† ∘L T).trace = ((T.eSchattenNorm 2 ^ 2).toReal : 𝕜) := by
  rw [T.eSchattenNorm_two_sq (exists_hilbertBasis 𝕜 E).choose_spec.choose,
    ENNReal.tsum_toReal_eq fun i ↦ by simp, RCLike.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [coe_comp, Function.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

end ContinuousLinearMap
