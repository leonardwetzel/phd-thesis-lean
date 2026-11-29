/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.EigenvalueSumComp
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.LinearPMap.FunctionalCalculus
public import EnhancedAreaLaws.Preliminaries.LandauProjection
public import EnhancedAreaLaws.Preliminaries.LandauSpectrum

/-!
# The lowest Landau level and the Fermi projections as spectral projections

This file connects the operators of `LandauLevel.lean` and `LandauProjection.lean`, which were
defined without reference to a Hamiltonian, with the self-adjoint Landau Hamiltonian
`H_{A_L} = magneticHamiltonian (landauGauge B)` of `LandauSpectrum.lean` (Proposition 2.1.1 of the
thesis).

Section 2.1.4 of the thesis computes the eigenfunctions of the lowest Landau level from the
eigenfunctions `φ_0^B (y) g (k)` of the harmonic oscillator in the variables `(y, k)`, see
(2.19)–(2.21), and obtains in Proposition 2.1.2 (i) that `V = ker (H_{A_L} - B)` is the space
(2.23) of the functions `∫ ψ_k g (k) dk`, `g ∈ L²(ℝ)`. We prove `W⁻¹ (φ_0^B ⊗ g) = V g` for the
unitary `W = T F₂` of the proof of Proposition 2.1.1 and the isometry
`V = EnhancedAreaLaws.lllIsometry hB`, and `ker (H_{A_L} - B) = ran V`. Consequently the projection
`P = P_ℝ = V V†` of `LandauProjection.lean` is the spectral projection `1_{{B}}(H_{A_L})`, and every
`P_Γ` is a sub-projection of it, as stated before Definition 2.3.1.

The spectrum of the Landau Hamiltonian is `{B (2n + 1) | n ∈ ℕ₀}`. For every Fermi energy `E_F`
the set `]-∞, E_F[` meets the spectrum in finitely many points, so the Fermi projection
`1_{]-∞, E_F[}(H)` is a spectral projection in the sense of `LinearPMap.spectralProjection`, and it
is the finite sum `P_{≤ν} = ∑_{n ≤ ν} Pₙ` of the projections onto the Landau levels, equation
(1.20). With it we define the ground state entanglement entropy `S_γ(H, E_F, Λ)` of Definition
2.3.1, (2.66), and prove (2.68) and (2.69).

## Main definitions

* `EnhancedAreaLaws.groundStateEntanglementEntropy γ H E_F hΛ`: the entanglement entropy
  `S_γ(H, E_F, Λ) = tr h_γ(1_Λ 1_{]-∞, E_F[}(H) 1_Λ)` of Definition 2.3.1, (2.66).

## Main statements

* `EnhancedAreaLaws.scaledHermiteFunction_zero_eq`,
  `EnhancedAreaLaws.coeFn_landauShearUnitary_symm_scaledHermiteTensor`,
  `EnhancedAreaLaws.landauUnitary_symm_scaledHermiteTensor_zero`,
  `EnhancedAreaLaws.landauUnitary_symm_scaledHermiteTensor_zero_ae_eq`: equations (2.19)–(2.21),
  `W⁻¹ (φ_0^B ⊗ g) = V g = ∫ ψ_k g (k) dk`.
* `EnhancedAreaLaws.eigenspace_magneticHamiltonian_landauGauge_eq_range_lllIsometry`: equation
  (2.23), `ker (H_{A_L} - B) = ran V`.
* `EnhancedAreaLaws.lllProjection_univ_eq_spectralProjection`,
  `EnhancedAreaLaws.starProjection_landauLevel_zero`: `P = 1_{{B}}(H_{A_L})` is the orthogonal
  projection onto the lowest Landau level.
* `EnhancedAreaLaws.lllProjection_le_spectralProjection`,
  `EnhancedAreaLaws.range_lllProjection_le_eigenspace`: `P_Γ ≤ 1_{{B}}(H_{A_L})`.
* `EnhancedAreaLaws.spectralProjection_singleton_magneticHamiltonian_landauGauge`:
  `1_{{B (2n + 1)}}(H_{A_L})` is the orthogonal projection `Pₙ` onto the `n`-th Landau level.
* `EnhancedAreaLaws.isCompact_Iio_inter_realSpectrum_magneticHamiltonian_landauGauge`,
  `EnhancedAreaLaws.spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_sum`,
  `EnhancedAreaLaws.spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_sum_ceil`,
  `EnhancedAreaLaws.spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_lllProjection`:
  the Fermi projections (1.20), and `1_{]-∞, E_F[}(H_{A_L}) = P` for `B < E_F ≤ 3B`.
* `EnhancedAreaLaws.groundStateEntanglementEntropy_landauGauge_eq_sum`,
  `EnhancedAreaLaws.groundStateEntanglementEntropy_landauGauge_eq_lllProjection`: equations
  (2.68) and (2.69) in the Landau gauge.
* `EnhancedAreaLaws.exists_spectralProjection_magneticHamiltonian_eq_conj`,
  `EnhancedAreaLaws.groundStateEntanglementEntropy_magneticHamiltonian_eq_landauGauge`,
  `EnhancedAreaLaws.groundStateEntanglementEntropy_magneticHamiltonian_eq_sum`,
  `EnhancedAreaLaws.groundStateEntanglementEntropy_magneticHamiltonian_eq_singleton`,
  `EnhancedAreaLaws.groundStateEntanglementEntropy_magneticHamiltonian_eq_lllProjection`: for a
  vector potential `A` of class `C¹` with `curl A = B > 0`, the spectral projections of `H_A` are
  gauge transforms of those of `H_{A_L}`, the entanglement entropies do not depend on the gauge, and
  (2.68), (2.69) hold for `H_A`.

## Implementation notes

* The statements about Fermi projections are first proved for an arbitrary self-adjoint operator
  whose real spectrum is `{B (2n + 1) | n ∈ ℕ}`, and then applied to `H_{A_L}` and `H_A`. In (1.20)
  the thesis sets `ν = ⌈(E_F / B - 1) / 2⌉ - 1`; for `E_F > B` this is the natural number with
  `B (2ν + 1) < E_F ≤ B (2ν + 3)`. We state (1.20) both for these intervals and, with the natural
  number `⌈(E_F / B - 1) / 2⌉₊ = ν + 1`, for every `E_F` (for `E_F ≤ B` the sum is empty).
* The spectral projection `1_Ω(H)` of `LinearPMap.spectralProjection` is meaningful if `Ω ∩ σ(H)`
  is compact and relatively open in `σ(H)`. For `Ω = ]-∞, E_F[` relative openness is clear, and
  compactness holds for every `E_F`, since the spectrum is discrete and bounded below; in particular
  the Fermi energy may lie in the spectrum, as for `E_F = 3B` in (2.69).
* Definition 2.3.1 is stated for an arbitrary operator `H` on a space `L²(α, μ)`; the thesis
  applies it to the Landau Hamiltonian `H_B`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open Complex (I)
open scoped ENNReal InnerProductSpace InnerProduct

namespace EnhancedAreaLaws

local notation "L²" => Lp ℂ 2 (volume : Measure (ℝ × ℝ))

variable {B : ℝ}

/-! ### The lowest Landau level in the Landau gauge -/

section LowestLandauLevel

/-- Equation (2.19): the ground state of the harmonic oscillator `-d²/dy² + B² y²` is the Gaussian
`φ_0^B (y) = (B / π) ^ (1/4) exp (-B y² / 2)`. -/
theorem scaledHermiteFunction_zero_eq (hB : 0 ≤ B) (y : ℝ) :
    scaledHermiteFunction B 0 y = (B / π) ^ (1 / 4 : ℝ) * Real.exp (-B * y ^ 2 / 2) := by
  rw [scaledHermiteFunction, hermiteFunction_zero, Real.div_rpow hB pi_pos.le,
    Real.rpow_neg pi_pos.le, mul_pow, Real.sq_sqrt hB]
  ring_nf

/-- Equation (2.20): the inverse shear maps `φ_n^B ⊗ g` to the function
`(x₁, k) ↦ φ_n^B (x₁ - k / B) g (k)`. -/
theorem coeFn_landauShearUnitary_symm_scaledHermiteTensor (hB : 0 < B) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (landauShearUnitary B).symm (scaledHermiteTensor hB n g) =ᵐ[volume]
      fun p ↦ (scaledHermiteFunction B n (p.1 - p.2 / B) : ℂ) * g p.2 := by
  filter_upwards [coeFn_landauShearUnitary_symm B (scaledHermiteTensor hB n g),
    (measurePreserving_landauShear B).symm.quasiMeasurePreserving.ae_eq_comp
      (coeFn_scaledHermiteTensor hB n g)] with p h1 h2
  rw [h1]
  exact h2

/-- The integrand of (2.21): `(2π) ^ (-1/2) exp (i k x₂) φ_0^B (x₁ - k / B) = ψ_k (x)`. -/
private theorem inv_sqrt_mul_cexp_mul_scaledHermiteFunction_zero (hB : 0 < B) (k : ℝ)
    (x : ℝ × ℝ) :
    ((√(2 * π) : ℝ) : ℂ)⁻¹ * (Complex.exp ((x.2 * k : ℝ) * I) *
      (scaledHermiteFunction B 0 (x.1 - k / B) : ℂ)) = landauWave B k x := by
  have e1 : (2 * π) ^ (-(1 / 2 : ℝ)) = (√(2 * π))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have e2 : -B * (x.1 - k / B) ^ 2 / 2 = -(B / 2) * (x.1 - k / B) ^ 2 := by ring
  have e3 : ((x.2 * k : ℝ) : ℂ) * I = I * (k * x.2) := by push_cast; ring
  rw [scaledHermiteFunction_zero_eq hB.le, landauWave, e1, e2, e3]
  push_cast
  ring

/-- Equations (2.20) and (2.21): the unitary `W⁻¹ = F₂⁻¹ T⁻¹` maps the eigenfunction
`φ_0^B ⊗ g` of the harmonic oscillator in the variables `(y, k)` to `V g = ∫ ψ_k g (k) dk`. -/
theorem landauUnitary_symm_scaledHermiteTensor_zero (hB : 0 < B)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (landauUnitary B).symm (scaledHermiteTensor hB 0 g) = lllIsometry hB g := by
  set F : ℝ × ℝ → ℂ := fun p ↦ (scaledHermiteFunction B 0 (p.1 - p.2 / B) : ℂ) * g p.2
    with hF_def
  have hT := coeFn_landauShearUnitary_symm_scaledHermiteTensor hB 0 g
  have hF : MemLp F 2 volume := (Lp.memLp _).ae_eq hT
  have e : (landauShearUnitary B).symm (scaledHermiteTensor hB 0 g) = hF.toLp F :=
    Lp.ext (hT.trans hF.coeFn_toLp.symm)
  have key (x : ℝ × ℝ) (k : ℝ) :
      ((√(2 * π) : ℝ) : ℂ)⁻¹ * (Complex.exp ((x.2 * k : ℝ) * I) * F (x.1, k)) =
        landauWave B k x * g k := by
    rw [← inv_sqrt_mul_cexp_mul_scaledHermiteFunction_zero hB k x, hF_def]
    ring
  -- the slices `k ↦ φ_0^B (x₁ - k / B) g (k)` are integrable
  have hint : ∀ᵐ x : ℝ, Integrable fun k ↦ F (x, k) := by
    refine ae_of_all _ fun x ↦ ?_
    have h2π : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      positivity
    refine ((integrable_landauWave_mul hB (Lp.memLp g) (x, 0)).const_mul
      ((√(2 * π) : ℝ) : ℂ)).congr (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [← key (x, 0) k]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    exact mul_inv_cancel_left₀ h2π _
  rw [landauUnitary_symm_apply, e]
  refine Lp.ext ((Lp.coeFn_partialFourierAngular_symm_toLp_of_ae_integrable hF hint).trans ?_)
  refine Filter.EventuallyEq.trans (ae_of_all _ fun x ↦ ?_) (lllIsometry_ae_eq hB g).symm
  simp only
  rw [Complex.ofReal_inv, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun k ↦ key x k)

/-- Equation (2.21): the function `W⁻¹ (φ_0^B ⊗ g)` is almost everywhere equal to
`x ↦ ∫ ψ_k (x) g (k) dk`. -/
theorem landauUnitary_symm_scaledHermiteTensor_zero_ae_eq (hB : 0 < B)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (landauUnitary B).symm (scaledHermiteTensor hB 0 g) =ᵐ[volume]
      fun x ↦ ∫ k, landauWave B k x * g k := by
  rw [landauUnitary_symm_scaledHermiteTensor_zero hB g]
  exact lllIsometry_ae_eq hB g

/-- Equations (2.20) and (2.21) as an identity of isometries: `W⁻¹ (φ_0^B ⊗ ·) = V`. -/
theorem landauUnitary_symm_comp_scaledHermiteTensor_zero (hB : 0 < B) :
    (landauUnitary B).symm.toLinearIsometry.comp (scaledHermiteTensor hB 0) = lllIsometry hB :=
  LinearIsometry.ext (landauUnitary_symm_scaledHermiteTensor_zero hB)

/-- The lowest Landau level `W⁻¹ V_0` is the range of the isometry `V`, the space (2.23) of the
functions `∫ ψ_k g (k) dk` with `g ∈ L²(ℝ)`. -/
theorem landauLevel_zero_eq_range_lllIsometry (hB : 0 < B) :
    landauLevel hB 0 = LinearMap.range (lllIsometry hB).toLinearMap := by
  rw [landauLevel, scaledHermiteSubspace, ← LinearMap.range_comp]
  congr 1
  ext g : 1
  exact landauUnitary_symm_scaledHermiteTensor_zero hB g

/-- **Proposition 2.1.2 (i)**, equation (2.23): the lowest Landau level in the Landau gauge,
`ker (H_{A_L} - B)`, is the range of the isometry `V`, i.e. the space of the functions
`∫ ψ_k g (k) dk` with `g ∈ L²(ℝ)`. -/
theorem eigenspace_magneticHamiltonian_landauGauge_eq_range_lllIsometry (hB : 0 < B) :
    (magneticHamiltonian (landauGauge B)).eigenspace (B : ℂ) =
      LinearMap.range (lllIsometry hB).toLinearMap := by
  have h := eigenspace_magneticHamiltonian_landauGauge hB 0
  rw [Nat.cast_zero, mul_zero, zero_add, mul_one] at h
  rw [h, landauLevel_zero_eq_range_lllIsometry hB]

/-- The functions `V g = ∫ ψ_k g (k) dk` are eigenfunctions of the Landau Hamiltonian in the Landau
gauge for the eigenvalue `B`. -/
theorem lllIsometry_mem_eigenspace (hB : 0 < B) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    lllIsometry hB g ∈ (magneticHamiltonian (landauGauge B)).eigenspace (B : ℂ) := by
  rw [eigenspace_magneticHamiltonian_landauGauge_eq_range_lllIsometry hB]
  exact LinearMap.mem_range_self _ g

end LowestLandauLevel

/-! ### Operators with the spectrum of the Landau Hamiltonian -/

section LandauTypeSpectrum

/-- `B a < B c ↔ a < c` for `B > 0`. -/
private theorem mul_lt_mul_iff_of_pos (hB : 0 < B) {a c : ℝ} : B * a < B * c ↔ a < c :=
  mul_lt_mul_iff_right₀ hB

/-- For `E_F > B`, the natural number `⌈(E_F / B - 1) / 2⌉₊` is positive, and
`ν = ⌈(E_F / B - 1) / 2⌉₊ - 1` satisfies `B (2ν + 1) < E_F ≤ B (2ν + 3)`, see (1.20). -/
private theorem ceil_pos_and_mul_lt_and_le_mul (hB : 0 < B) {E_F : ℝ} (h : B < E_F) :
    0 < ⌈(E_F / B - 1) / 2⌉₊ ∧
      B * (2 * ((⌈(E_F / B - 1) / 2⌉₊ - 1 : ℕ) : ℝ) + 1) < E_F ∧
        E_F ≤ B * (2 * ((⌈(E_F / B - 1) / 2⌉₊ - 1 : ℕ) : ℝ) + 3) := by
  set x := (E_F / B - 1) / 2 with hx
  have hx0 : 0 < x := by
    have : 1 < E_F / B := (one_lt_div hB).2 h
    rw [hx]
    linarith
  have hN : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have h2 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hE : E_F = B * (2 * x + 1) := by
    rw [hx]
    field_simp
    ring
  refine ⟨hN, ?_, ?_⟩
  · rw [hcast, hE]
    exact (mul_lt_mul_iff_of_pos hB).2 (by linarith)
  · rw [hcast, hE]
    exact mul_le_mul_of_nonneg_left (by linarith) hB.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}

section Sets

variable (hσ : T.realSpectrum = Set.range fun n : ℕ ↦ B * (2 * n + 1))
include hσ

/-- If the real spectrum of `T` is `{B (2n + 1) | n ∈ ℕ}` with `B > 0`, then each point of the
spectrum is isolated: `{B (2n + 1)}` is relatively open in the spectrum. -/
theorem exists_isOpen_inter_eq_singleton_of_realSpectrum_eq (hB : 0 < B) (n : ℕ) :
    ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = {B * (2 * n + 1)} ∩ T.realSpectrum := by
  refine ⟨Set.Ioo (B * (2 * n)) (B * (2 * n + 2)), isOpen_Ioo, Set.ext fun t ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ht⟩
    refine ⟨?_, ht⟩
    rw [hσ] at ht
    obtain ⟨m, rfl⟩ := ht
    have a : 2 * n < 2 * m + 1 := by exact_mod_cast (mul_lt_mul_iff_of_pos hB).1 h1
    have b : 2 * m + 1 < 2 * n + 2 := by exact_mod_cast (mul_lt_mul_iff_of_pos hB).1 h2
    obtain rfl : m = n := by omega
    rfl
  · rintro ⟨rfl, ht⟩
    exact ⟨⟨(mul_lt_mul_iff_of_pos hB).2 (by linarith),
      (mul_lt_mul_iff_of_pos hB).2 (by linarith)⟩, ht⟩

/-- If the real spectrum of `T` is `{B (2n + 1) | n ∈ ℕ}` with `B > 0`, then only finitely many
points of the spectrum lie below any given energy `E_F`. -/
theorem finite_Iio_inter_of_realSpectrum_eq (hB : 0 < B) (E_F : ℝ) :
    (Set.Iio E_F ∩ T.realSpectrum).Finite := by
  rw [hσ]
  refine ((Set.finite_lt_nat ⌈E_F / B⌉₊).image fun j : ℕ ↦ B * (2 * j + 1)).subset ?_
  rintro t ⟨ht, m, rfl⟩
  refine ⟨m, Nat.lt_ceil.2 ?_, rfl⟩
  rw [lt_div_iff₀ hB]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht' : B * (2 * m + 1) < E_F := ht
  nlinarith

/-- If the real spectrum of `T` is `{B (2n + 1) | n ∈ ℕ}` with `B > 0`, then the part of the
spectrum in `]-∞, E_F[` is compact for every `E_F`. Since `]-∞, E_F[` is open, the Fermi
projection `1_{]-∞, E_F[}(T)` is then a spectral projection for a compact and relatively open part
of the spectrum. -/
theorem isCompact_Iio_inter_of_realSpectrum_eq (hB : 0 < B) (E_F : ℝ) :
    IsCompact (Set.Iio E_F ∩ T.realSpectrum) :=
  (finite_Iio_inter_of_realSpectrum_eq hσ hB E_F).isCompact

end Sets

variable [CompleteSpace E]

/-- The spectral projection `1_Ω(T)` only depends on `Ω ∩ σ(T)`. -/
theorem spectralProjection_eq_of_inter_realSpectrum_eq (hT : IsSelfAdjoint T) {Ω Ω' : Set ℝ}
    (h : Ω ∩ T.realSpectrum = Ω' ∩ T.realSpectrum) :
    T.spectralProjection Ω = T.spectralProjection Ω' := by
  refine LinearPMap.cfc₀_congr hT fun t ht ↦ ?_
  have hiff := Set.ext_iff.1 h t
  by_cases htΩ : t ∈ Ω
  · rw [Set.indicator_of_mem htΩ, Set.indicator_of_mem (hiff.1 ⟨htΩ, ht⟩).1]
  · rw [Set.indicator_of_notMem htΩ,
      Set.indicator_of_notMem fun h' ↦ htΩ (hiff.2 ⟨h', ht⟩).1]

variable (hσ : T.realSpectrum = Set.range fun n : ℕ ↦ B * (2 * n + 1))
include hσ

/-- The spectral projection for `]-∞, 2nB[` is the sum of the spectral projections for the points
`B (2j + 1)` with `j < n`. -/
private theorem spectralProjection_Iio_two_mul_eq_sum (hT : IsSelfAdjoint T) (hB : 0 < B)
    (n : ℕ) :
    T.spectralProjection (Set.Iio (B * (2 * n))) =
      ∑ j ∈ Finset.range n, T.spectralProjection {B * (2 * j + 1)} := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Nat.cast_zero, mul_zero, mul_zero]
    refine LinearPMap.spectralProjection_eq_zero hT (Set.eq_empty_iff_forall_notMem.2 ?_)
    rintro t ⟨ht, hσt⟩
    rw [hσ] at hσt
    obtain ⟨m, rfl⟩ := hσt
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ht' : B * (2 * m + 1) < 0 := ht
    nlinarith
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hK₁ : IsCompact (Set.Iio (B * (2 * n)) ∩ T.realSpectrum) :=
      isCompact_Iio_inter_of_realSpectrum_eq hσ hB _
    have hO₁ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Set.Iio (B * (2 * n)) ∩ T.realSpectrum :=
      ⟨_, isOpen_Iio, rfl⟩
    have hK₂ : IsCompact ({B * (2 * n + 1)} ∩ T.realSpectrum) :=
      ((Set.finite_singleton _).inter_of_left _).isCompact
    have hd : Disjoint (Set.Iio (B * (2 * n))) {B * (2 * n + 1)} :=
      Set.disjoint_singleton_right.2 fun h ↦
        lt_irrefl _ (h.trans ((mul_lt_mul_iff_of_pos hB).2 (by linarith)))
    rw [← LinearPMap.spectralProjection_union hT hK₁ hO₁ hK₂
      (exists_isOpen_inter_eq_singleton_of_realSpectrum_eq hσ hB n) hd]
    refine spectralProjection_eq_of_inter_realSpectrum_eq hT (Set.ext fun t ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
    push_cast
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨?_, ht⟩
      rw [hσ] at ht
      obtain ⟨m, rfl⟩ := ht
      have h' : B * (2 * m + 1) < B * (2 * (n + 1)) := h
      have a : 2 * m + 1 < 2 * (n + 1) := by exact_mod_cast (mul_lt_mul_iff_of_pos hB).1 h'
      rcases Nat.lt_or_ge m n with hmn | hmn
      · left
        refine (mul_lt_mul_iff_of_pos hB).2 ?_
        have : 2 * m + 1 < 2 * n := by omega
        exact_mod_cast this
      · right
        obtain rfl : m = n := by omega
        rfl
    · rintro ⟨h | rfl, ht⟩
      · exact ⟨h.trans ((mul_lt_mul_iff_of_pos hB).2 (by linarith)), ht⟩
      · exact ⟨(mul_lt_mul_iff_of_pos hB).2 (by linarith), ht⟩

/-- Equation (1.20) for an operator with the spectrum of the Landau Hamiltonian: if
`B (2n + 1) < E_F ≤ B (2n + 3)`, then the Fermi projection `1_{]-∞, E_F[}(T)` is the sum of the
spectral projections `1_{{B (2j + 1)}}(T)` for `j ≤ n`. -/
theorem spectralProjection_Iio_eq_sum_of_realSpectrum_eq (hT : IsSelfAdjoint T) (hB : 0 < B)
    {n : ℕ} {E_F : ℝ} (h₁ : B * (2 * n + 1) < E_F) (h₂ : E_F ≤ B * (2 * n + 3)) :
    T.spectralProjection (Set.Iio E_F) =
      ∑ j ∈ Finset.range (n + 1), T.spectralProjection {B * (2 * j + 1)} := by
  rw [← spectralProjection_Iio_two_mul_eq_sum hσ hT hB (n + 1)]
  refine spectralProjection_eq_of_inter_realSpectrum_eq hT (Set.ext fun t ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_Iio]
  refine ⟨fun ⟨h, ht⟩ ↦ ⟨?_, ht⟩, fun ⟨h, ht⟩ ↦ ⟨?_, ht⟩⟩
  · rw [hσ] at ht
    obtain ⟨m, rfl⟩ := ht
    have a : 2 * m + 1 < 2 * n + 3 := by
      exact_mod_cast (mul_lt_mul_iff_of_pos hB).1 (h.trans_le h₂)
    refine (mul_lt_mul_iff_of_pos hB).2 ?_
    have : 2 * m + 1 < 2 * (n + 1) := by omega
    exact_mod_cast this
  · rw [hσ] at ht
    obtain ⟨m, rfl⟩ := ht
    have a : 2 * m + 1 < 2 * (n + 1) := by
      exact_mod_cast (mul_lt_mul_iff_of_pos hB).1 h
    refine lt_of_le_of_lt ?_ h₁
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    have : 2 * m + 1 ≤ 2 * n + 1 := by omega
    exact_mod_cast this

/-- Equation (1.20) for an operator with the spectrum of the Landau Hamiltonian, for every Fermi
energy: `1_{]-∞, E_F[}(T)` is the sum of the spectral projections `1_{{B (2j + 1)}}(T)` for
`j < ⌈(E_F / B - 1) / 2⌉₊`, that is, for `j ≤ ν` with the number `ν` of (1.20). For `E_F ≤ B` the
sum is empty. -/
theorem spectralProjection_Iio_eq_sum_ceil_of_realSpectrum_eq (hT : IsSelfAdjoint T) (hB : 0 < B)
    (E_F : ℝ) :
    T.spectralProjection (Set.Iio E_F) =
      ∑ j ∈ Finset.range ⌈(E_F / B - 1) / 2⌉₊, T.spectralProjection {B * (2 * j + 1)} := by
  rcases le_or_gt E_F B with h | h
  · have h0 : ⌈(E_F / B - 1) / 2⌉₊ = 0 := by
      refine Nat.ceil_eq_zero.2 ?_
      have : E_F / B ≤ 1 := (div_le_one hB).2 h
      linarith
    rw [h0, Finset.sum_range_zero]
    refine LinearPMap.spectralProjection_eq_zero hT (Set.eq_empty_iff_forall_notMem.2 ?_)
    rintro t ⟨ht, hσt⟩
    rw [hσ] at hσt
    obtain ⟨m, rfl⟩ := hσt
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ht' : B * (2 * m + 1) < E_F := ht
    nlinarith
  · obtain ⟨hN, h₁, h₂⟩ := ceil_pos_and_mul_lt_and_le_mul hB h
    rw [spectralProjection_Iio_eq_sum_of_realSpectrum_eq hσ hT hB h₁ h₂, Nat.sub_add_cancel hN]

/-- Equation (2.69) on the level of projections: if `B < E_F ≤ 3B`, then the Fermi projection
`1_{]-∞, E_F[}(T)` is the spectral projection for the lowest point `B` of the spectrum. -/
theorem spectralProjection_Iio_eq_singleton_of_realSpectrum_eq (hT : IsSelfAdjoint T)
    (hB : 0 < B) {E_F : ℝ} (h₁ : B < E_F) (h₂ : E_F ≤ 3 * B) :
    T.spectralProjection (Set.Iio E_F) = T.spectralProjection {B} := by
  have h := spectralProjection_Iio_eq_sum_of_realSpectrum_eq hσ hT hB (n := 0)
    (by rw [Nat.cast_zero]; linarith) (by rw [Nat.cast_zero]; linarith)
  simpa using h

/-- If `E_F ≤ B`, then the Fermi projection `1_{]-∞, E_F[}(T)` vanishes. -/
theorem spectralProjection_Iio_eq_zero_of_realSpectrum_eq (hT : IsSelfAdjoint T) (hB : 0 < B)
    {E_F : ℝ} (h : E_F ≤ B) : T.spectralProjection (Set.Iio E_F) = 0 := by
  rw [spectralProjection_Iio_eq_sum_ceil_of_realSpectrum_eq hσ hT hB E_F, Nat.ceil_eq_zero.2,
    Finset.sum_range_zero]
  have : E_F / B ≤ 1 := (div_le_one hB).2 h
  linarith

end LandauTypeSpectrum

/-! ### Spectral projections of the Landau Hamiltonian in the Landau gauge -/

section SpectralProjections

variable {Γ : Set ℝ}

/-- The real spectrum of the Landau Hamiltonian in the Landau gauge is `{B (2n + 1) | n ∈ ℕ}`. -/
theorem realSpectrum_magneticHamiltonian_landauGauge (hB : 0 < B) :
    (magneticHamiltonian (landauGauge B)).realSpectrum =
      Set.range fun n : ℕ ↦ B * (2 * n + 1) := by
  ext t
  rw [LinearPMap.mem_realSpectrum_iff, spectrum_magneticHamiltonian_landauGauge hB]
  simp only [Set.mem_range, Complex.ofReal_inj]

/-- For every Fermi energy `E_F`, the part of the spectrum of the Landau Hamiltonian in the Landau
gauge below `E_F` is compact, so that `1_{]-∞, E_F[}(H_{A_L})` is a spectral projection for a
compact and relatively open part of the spectrum. -/
theorem isCompact_Iio_inter_realSpectrum_magneticHamiltonian_landauGauge (hB : 0 < B)
    (E_F : ℝ) : IsCompact (Set.Iio E_F ∩ (magneticHamiltonian (landauGauge B)).realSpectrum) :=
  isCompact_Iio_inter_of_realSpectrum_eq (realSpectrum_magneticHamiltonian_landauGauge hB) hB E_F

/-- The spectral projection `1_{{B (2n + 1)}}(H_{A_L})` is the orthogonal projection `Pₙ` onto the
`n`-th Landau level, see (1.19) and (2.11). -/
theorem spectralProjection_singleton_magneticHamiltonian_landauGauge (hB : 0 < B) (n : ℕ) :
    (magneticHamiltonian (landauGauge B)).spectralProjection {B * (2 * n + 1)} =
      (landauLevel hB n).starProjection := by
  refine ContinuousLinearMap.IsStarProjection.ext
    (LinearPMap.isStarProjection_spectralProjection _ _) isStarProjection_starProjection ?_
  rw [LinearPMap.range_spectralProjection_singleton
    (isSelfAdjoint_magneticHamiltonian_landauGauge hB)
    (exists_isOpen_inter_eq_singleton_of_realSpectrum_eq
      (realSpectrum_magneticHamiltonian_landauGauge hB) hB n),
    Submodule.range_starProjection, eigenspace_magneticHamiltonian_landauGauge hB n]

/-- The range of `P = P_ℝ = V V†` is the range of `V`. -/
theorem range_lllProjection_univ (hB : 0 < B) :
    (lllProjection hB MeasurableSet.univ).range =
      LinearMap.range (lllIsometry hB).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨lllIsometry hB g, ?_⟩
    have h : ((lllIsometry hB).toContinuousLinearMap†) (lllIsometry hB g) = g :=
      congrArg (fun S ↦ S g) (adjoint_lllIsometry_comp_self hB)
    change lllProjection hB MeasurableSet.univ (lllIsometry hB g) = lllIsometry hB g
    rw [lllProjection, Lp.indicatorCLM_univ, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply, h]
    rfl

/-- **Proposition 2.1.2 (i)**: the projection `P = P_ℝ` onto the lowest Landau level in the Landau
gauge is the spectral projection `1_{{B}}(H_{A_L})`. Its integral kernel is given by (2.24), see
`EnhancedAreaLaws.lllProjection_ae_eq` and `EnhancedAreaLaws.lllKernel_univ`. -/
theorem lllProjection_univ_eq_spectralProjection (hB : 0 < B) :
    lllProjection hB MeasurableSet.univ =
      (magneticHamiltonian (landauGauge B)).spectralProjection {B} := by
  have hO := exists_isOpen_inter_eq_singleton_of_realSpectrum_eq
    (realSpectrum_magneticHamiltonian_landauGauge hB) hB 0
  rw [Nat.cast_zero, mul_zero, zero_add, mul_one] at hO
  refine ContinuousLinearMap.IsStarProjection.ext (isStarProjection_lllProjection hB _)
    (LinearPMap.isStarProjection_spectralProjection _ _) ?_
  rw [LinearPMap.range_spectralProjection_singleton
    (isSelfAdjoint_magneticHamiltonian_landauGauge hB) hO,
    eigenspace_magneticHamiltonian_landauGauge_eq_range_lllIsometry hB, range_lllProjection_univ hB]

/-- **Proposition 2.1.2 (i)**: the orthogonal projection onto the lowest Landau level
`ker (H_{A_L} - B)` is the projection `P = P_ℝ = V V†`. -/
theorem starProjection_landauLevel_zero (hB : 0 < B) :
    (landauLevel hB 0).starProjection = lllProjection hB MeasurableSet.univ := by
  rw [lllProjection_univ_eq_spectralProjection hB]
  have h := spectralProjection_singleton_magneticHamiltonian_landauGauge hB 0
  rw [Nat.cast_zero, mul_zero, zero_add, mul_one] at h
  exact h.symm

/-- The projection `P_Γ` only depends on the set `Γ`. -/
private theorem lllProjection_congr (hB : 0 < B) {Γ' : Set ℝ} (hΓ : MeasurableSet Γ)
    (hΓ' : MeasurableSet Γ') (h : Γ = Γ') : lllProjection hB hΓ = lllProjection hB hΓ' := by
  subst h
  rfl

/-- Every `P_Γ` is a sub-projection of the projection `1_{{B}}(H_{A_L})` onto the lowest Landau
level, `P_Γ ≤ 1_{{B}}(H_{A_L})` in the order of self-adjoint operators, as stated before
Definition 2.3.1. -/
theorem lllProjection_le_spectralProjection (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    lllProjection hB hΓ ≤ (magneticHamiltonian (landauGauge B)).spectralProjection {B} := by
  rw [← lllProjection_univ_eq_spectralProjection hB,
    (isStarProjection_lllProjection hB hΓ).le_iff_mul_eq_right
      (isStarProjection_lllProjection hB MeasurableSet.univ),
    ContinuousLinearMap.mul_def, lllProjection_comp_lllProjection]
  exact lllProjection_congr hB _ _ (Set.univ_inter Γ)

/-- **Proposition 2.1.2 (ii)**: the range `V_Γ` of `P_Γ` is a subspace of the lowest Landau level
`ker (H_{A_L} - B)`. -/
theorem range_lllProjection_le_eigenspace (hB : 0 < B) (hΓ : MeasurableSet Γ) :
    (lllProjection hB hΓ).range ≤ (magneticHamiltonian (landauGauge B)).eigenspace (B : ℂ) := by
  rw [eigenspace_magneticHamiltonian_landauGauge_eq_range_lllIsometry hB]
  rintro _ ⟨f, rfl⟩
  exact ⟨_, rfl⟩

/-- Equation (1.20) in the Landau gauge: if `B (2n + 1) < E_F ≤ B (2n + 3)`, then the Fermi
projection `1_{]-∞, E_F[}(H_{A_L})` is `P_{≤n} = ∑_{j ≤ n} Pⱼ`, where `Pⱼ` is the orthogonal
projection onto the `j`-th Landau level. -/
theorem spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_sum (hB : 0 < B) {n : ℕ}
    {E_F : ℝ} (h₁ : B * (2 * n + 1) < E_F) (h₂ : E_F ≤ B * (2 * n + 3)) :
    (magneticHamiltonian (landauGauge B)).spectralProjection (Set.Iio E_F) =
      ∑ j ∈ Finset.range (n + 1), (landauLevel hB j).starProjection := by
  rw [spectralProjection_Iio_eq_sum_of_realSpectrum_eq
    (realSpectrum_magneticHamiltonian_landauGauge hB)
    (isSelfAdjoint_magneticHamiltonian_landauGauge hB) hB h₁ h₂]
  exact Finset.sum_congr rfl fun j _ ↦
    spectralProjection_singleton_magneticHamiltonian_landauGauge hB j

/-- Equation (1.20) in the Landau gauge, for every Fermi energy `E_F`:
`1_{]-∞, E_F[}(H_{A_L}) = ∑_{j ≤ ν} Pⱼ` with `ν + 1 = ⌈(E_F / B - 1) / 2⌉₊`, where `Pⱼ` is the
orthogonal projection onto the `j`-th Landau level. -/
theorem spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_sum_ceil (hB : 0 < B)
    (E_F : ℝ) :
    (magneticHamiltonian (landauGauge B)).spectralProjection (Set.Iio E_F) =
      ∑ j ∈ Finset.range ⌈(E_F / B - 1) / 2⌉₊, (landauLevel hB j).starProjection := by
  rw [spectralProjection_Iio_eq_sum_ceil_of_realSpectrum_eq
    (realSpectrum_magneticHamiltonian_landauGauge hB)
    (isSelfAdjoint_magneticHamiltonian_landauGauge hB) hB E_F]
  exact Finset.sum_congr rfl fun j _ ↦
    spectralProjection_singleton_magneticHamiltonian_landauGauge hB j

/-- If `B < E_F ≤ 3B`, then the Fermi projection `1_{]-∞, E_F[}(H_{A_L})` is the projection
`P = P_ℝ` onto the lowest Landau level. -/
theorem spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_lllProjection (hB : 0 < B)
    {E_F : ℝ} (h₁ : B < E_F) (h₂ : E_F ≤ 3 * B) :
    (magneticHamiltonian (landauGauge B)).spectralProjection (Set.Iio E_F) =
      lllProjection hB MeasurableSet.univ := by
  rw [lllProjection_univ_eq_spectralProjection hB]
  exact spectralProjection_Iio_eq_singleton_of_realSpectrum_eq
    (realSpectrum_magneticHamiltonian_landauGauge hB)
    (isSelfAdjoint_magneticHamiltonian_landauGauge hB) hB h₁ h₂

/-- If `E_F ≤ B`, then the Fermi projection `1_{]-∞, E_F[}(H_{A_L})` vanishes. -/
theorem spectralProjection_Iio_magneticHamiltonian_landauGauge_of_le (hB : 0 < B) {E_F : ℝ}
    (h : E_F ≤ B) :
    (magneticHamiltonian (landauGauge B)).spectralProjection (Set.Iio E_F) = 0 :=
  spectralProjection_Iio_eq_zero_of_realSpectrum_eq
    (realSpectrum_magneticHamiltonian_landauGauge hB)
    (isSelfAdjoint_magneticHamiltonian_landauGauge hB) hB h

end SpectralProjections

/-! ### Spectral projections for an arbitrary gauge -/

section GeneralGauge

variable {A : ℝ × ℝ → ℝ × ℝ}

/-- The real spectrum of `H_A` is `{B (2n + 1) | n ∈ ℕ}`, for a vector potential `A` of class `C¹`
with `curl A = B > 0`. -/
theorem realSpectrum_magneticHamiltonian (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B)
    (hB : 0 < B) :
    (magneticHamiltonian A).realSpectrum = Set.range fun n : ℕ ↦ B * (2 * n + 1) := by
  ext t
  rw [LinearPMap.mem_realSpectrum_iff, spectrum_magneticHamiltonian hA hcurl hB]
  simp only [Set.mem_range, Complex.ofReal_inj]

/-- For a vector potential `A` of class `C¹` with `curl A = B > 0` and every Fermi energy `E_F`,
the part of the spectrum of `H_A` below `E_F` is compact. -/
theorem isCompact_Iio_inter_realSpectrum_magneticHamiltonian (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) (E_F : ℝ) :
    IsCompact (Set.Iio E_F ∩ (magneticHamiltonian A).realSpectrum) :=
  isCompact_Iio_inter_of_realSpectrum_eq (realSpectrum_magneticHamiltonian hA hcurl hB) hB E_F

/-- For a vector potential `A` of class `C¹` with `curl A = B > 0`, the spectral projections of
`H_A` are unitarily equivalent to those of the Landau Hamiltonian in the Landau gauge by a gauge
transformation: `1_Ω(H_A) = U_φ 1_Ω(H_{A_L}) U_φ*`. -/
theorem exists_spectralProjection_magneticHamiltonian_eq_conj (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧ ∀ Ω : Set ℝ,
      (magneticHamiltonian A).spectralProjection Ω = (gaugeUnitary φ : L² →L[ℂ] L²) ∘L
        (magneticHamiltonian (landauGauge B)).spectralProjection Ω ∘L
          ((gaugeUnitary φ).symm : L² →L[ℂ] L²) := by
  obtain ⟨φ, hφ, h⟩ := exists_magneticHamiltonian_eq_conj_landauGauge hA hcurl
  exact ⟨φ, hφ, fun Ω ↦ by
    rw [h, LinearPMap.spectralProjection_conj (isSelfAdjoint_magneticHamiltonian_landauGauge hB)]⟩

/-- For a vector potential `A` of class `C¹` with `curl A = B > 0`, the projection
`1_{{B}}(H_A)` onto the lowest Landau level is a gauge transform of the projection `P = P_ℝ` of
the Landau gauge: `1_{{B}}(H_A) = U_φ P U_φ*`. -/
theorem exists_spectralProjection_singleton_magneticHamiltonian_eq_conj (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (magneticHamiltonian A).spectralProjection {B} = (gaugeUnitary φ : L² →L[ℂ] L²) ∘L
        lllProjection hB MeasurableSet.univ ∘L ((gaugeUnitary φ).symm : L² →L[ℂ] L²) := by
  obtain ⟨φ, hφ, h⟩ := exists_spectralProjection_magneticHamiltonian_eq_conj hA hcurl hB
  exact ⟨φ, hφ, by rw [h, lllProjection_univ_eq_spectralProjection hB]⟩

/-- Equation (1.20) for a vector potential `A` of class `C¹` with `curl A = B > 0`: if
`B (2n + 1) < E_F ≤ B (2n + 3)`, then `1_{]-∞, E_F[}(H_A)` is the sum of the projections
`1_{{B (2j + 1)}}(H_A)` onto the Landau levels with `j ≤ n`. -/
theorem spectralProjection_Iio_magneticHamiltonian_eq_sum (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) {n : ℕ} {E_F : ℝ} (h₁ : B * (2 * n + 1) < E_F)
    (h₂ : E_F ≤ B * (2 * n + 3)) :
    (magneticHamiltonian A).spectralProjection (Set.Iio E_F) =
      ∑ j ∈ Finset.range (n + 1), (magneticHamiltonian A).spectralProjection {B * (2 * j + 1)} :=
  spectralProjection_Iio_eq_sum_of_realSpectrum_eq (realSpectrum_magneticHamiltonian hA hcurl hB)
    (isSelfAdjoint_magneticHamiltonian hA hcurl hB) hB h₁ h₂

/-- For a vector potential `A` of class `C¹` with `curl A = B > 0` and `B < E_F ≤ 3B`, the Fermi
projection `1_{]-∞, E_F[}(H_A)` is the projection `1_{{B}}(H_A)` onto the lowest Landau level. -/
theorem spectralProjection_Iio_magneticHamiltonian_eq_singleton (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) {E_F : ℝ} (h₁ : B < E_F) (h₂ : E_F ≤ 3 * B) :
    (magneticHamiltonian A).spectralProjection (Set.Iio E_F) =
      (magneticHamiltonian A).spectralProjection {B} :=
  spectralProjection_Iio_eq_singleton_of_realSpectrum_eq
    (realSpectrum_magneticHamiltonian hA hcurl hB) (isSelfAdjoint_magneticHamiltonian hA hcurl hB)
    hB h₁ h₂

end GeneralGauge

/-! ### The ground state entanglement entropy -/

section Entropy

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- **Definition 2.3.1**, equation (2.66): the ground state entanglement entropy
`S_γ(H, E_F, Λ) = tr h_γ(1_Λ 1_{]-∞, E_F[}(H) 1_Λ)` of the quasi-free Fermi gas with
single-particle Hamiltonian `H` and Fermi energy `E_F`, with respect to the spatial region `Λ`.
It is the entanglement entropy `S_γ(P, Λ)` of (2.67) for the Fermi projection
`P = 1_{]-∞, E_F[}(H)`. -/
def groundStateEntanglementEntropy (γ : ℝ) (H : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (E_F : ℝ)
    {Λ : Set α} (hΛ : MeasurableSet Λ) : ℝ≥0∞ :=
  entanglementEntropy γ (H.spectralProjection (Set.Iio E_F)) hΛ

variable {A : ℝ × ℝ → ℝ × ℝ} {Λ : Set (ℝ × ℝ)}

/-- Equation (2.68) in the Landau gauge: if `B (2n + 1) < E_F ≤ B (2n + 3)`, then
`S_γ(H_{A_L}, E_F, Λ) = tr h_γ(1_Λ P_{≤n} 1_Λ)` with `P_{≤n} = ∑_{j ≤ n} Pⱼ`. -/
theorem groundStateEntanglementEntropy_landauGauge_eq_sum (hB : 0 < B) {n : ℕ} {E_F : ℝ}
    (h₁ : B * (2 * n + 1) < E_F) (h₂ : E_F ≤ B * (2 * n + 3)) (γ : ℝ)
    (hΛ : MeasurableSet Λ) :
    groundStateEntanglementEntropy γ (magneticHamiltonian (landauGauge B)) E_F hΛ =
      entanglementEntropy γ (∑ j ∈ Finset.range (n + 1), (landauLevel hB j).starProjection) hΛ := by
  rw [groundStateEntanglementEntropy,
    spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_sum hB h₁ h₂]

/-- Equation (2.69) in the Landau gauge: if `B < E_F ≤ 3B`, then
`S_γ(H_{A_L}, E_F, Λ) = tr h_γ(1_Λ 1_{{B}}(H_{A_L}) 1_Λ) = S_γ(P, Λ)` for the projection
`P = P_ℝ` onto the lowest Landau level. -/
theorem groundStateEntanglementEntropy_landauGauge_eq_lllProjection (hB : 0 < B) {E_F : ℝ}
    (h₁ : B < E_F) (h₂ : E_F ≤ 3 * B) (γ : ℝ) (hΛ : MeasurableSet Λ) :
    groundStateEntanglementEntropy γ (magneticHamiltonian (landauGauge B)) E_F hΛ =
      entanglementEntropy γ (lllProjection hB MeasurableSet.univ) hΛ := by
  rw [groundStateEntanglementEntropy,
    spectralProjection_Iio_magneticHamiltonian_landauGauge_eq_lllProjection hB h₁ h₂]

/-- Multiplication by an indicator function commutes with gauge transformations. -/
private theorem indicatorCLM_gaugeUnitary {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    (hΛ : MeasurableSet Λ) (f : L²) :
    Lp.indicatorCLM ℂ 2 volume hΛ (gaugeUnitary φ f) =
      gaugeUnitary φ (Lp.indicatorCLM ℂ 2 volume hΛ f) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_indicatorCLM ℂ hΛ (gaugeUnitary φ f), coeFn_gaugeUnitary hφ f,
    coeFn_gaugeUnitary hφ (Lp.indicatorCLM ℂ 2 volume hΛ f), Lp.coeFn_indicatorCLM ℂ hΛ f]
    with x h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hx : x ∈ Λ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- The entanglement entropy `S_γ(P, Λ)` is invariant under conjugation of `P` with a unitary
operator which commutes with `1_Λ`. -/
private theorem entanglementEntropy_conj_of_commute {U : L² ≃ₗᵢ[ℂ] L²} (hΛ : MeasurableSet Λ)
    (hU : ∀ f, Lp.indicatorCLM ℂ 2 volume hΛ (U f) = U (Lp.indicatorCLM ℂ 2 volume hΛ f))
    (γ : ℝ) (P : L² →L[ℂ] L²) :
    entanglementEntropy γ ((U : L² →L[ℂ] L²) ∘L P ∘L (U.symm : L² →L[ℂ] L²)) hΛ =
      entanglementEntropy γ P hΛ := by
  have hU' (f : L²) : Lp.indicatorCLM ℂ 2 volume hΛ (U.symm f) =
      U.symm (Lp.indicatorCLM ℂ 2 volume hΛ f) := by
    rw [LinearIsometryEquiv.eq_symm_apply, ← hU, LinearIsometryEquiv.apply_symm_apply]
  have e : Lp.indicatorCLM ℂ 2 volume hΛ ∘L
      ((U : L² →L[ℂ] L²) ∘L P ∘L (U.symm : L² →L[ℂ] L²)) ∘L Lp.indicatorCLM ℂ 2 volume hΛ =
      (U.toContinuousLinearEquiv : L² →L[ℂ] L²) ∘L
        (Lp.indicatorCLM ℂ 2 volume hΛ ∘L P ∘L Lp.indicatorCLM ℂ 2 volume hΛ) ∘L
          (U.toContinuousLinearEquiv.symm : L² →L[ℂ] L²) := by
    ext f : 1
    change Lp.indicatorCLM ℂ 2 volume hΛ (U (P (U.symm (Lp.indicatorCLM ℂ 2 volume hΛ f)))) =
      U (Lp.indicatorCLM ℂ 2 volume hΛ (P (Lp.indicatorCLM ℂ 2 volume hΛ (U.symm f))))
    rw [hU, hU']
  rw [entanglementEntropy, entanglementEntropy, e, operatorEntropy, operatorEntropy,
    ContinuousLinearMap.eigenvalueSum_conj]

/-- Gauge invariance of the entanglement entropies: for a vector potential `A` of class `C¹` with
`curl A = B > 0` and every set `Ω`, the entanglement entropies of the spectral projections
`1_Ω(H_A)` and `1_Ω(H_{A_L})` coincide. -/
theorem entanglementEntropy_spectralProjection_magneticHamiltonian (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) (γ : ℝ) (Ω : Set ℝ) (hΛ : MeasurableSet Λ) :
    entanglementEntropy γ ((magneticHamiltonian A).spectralProjection Ω) hΛ =
      entanglementEntropy γ ((magneticHamiltonian (landauGauge B)).spectralProjection Ω) hΛ := by
  obtain ⟨φ, hφ, h⟩ := exists_spectralProjection_magneticHamiltonian_eq_conj hA hcurl hB
  rw [h Ω]
  exact entanglementEntropy_conj_of_commute hΛ
    (indicatorCLM_gaugeUnitary hφ.continuous.measurable hΛ) γ _

/-- Gauge invariance of the ground state entanglement entropy: for a vector potential `A` of class
`C¹` with `curl A = B > 0`, `S_γ(H_A, E_F, Λ) = S_γ(H_{A_L}, E_F, Λ)` for every Fermi energy. -/
theorem groundStateEntanglementEntropy_magneticHamiltonian_eq_landauGauge (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) (γ E_F : ℝ) (hΛ : MeasurableSet Λ) :
    groundStateEntanglementEntropy γ (magneticHamiltonian A) E_F hΛ =
      groundStateEntanglementEntropy γ (magneticHamiltonian (landauGauge B)) E_F hΛ :=
  entanglementEntropy_spectralProjection_magneticHamiltonian hA hcurl hB γ _ hΛ

/-- Equation (2.68) for a vector potential `A` of class `C¹` with `curl A = B > 0`: if
`B (2n + 1) < E_F ≤ B (2n + 3)`, then `S_γ(H_A, E_F, Λ) = tr h_γ(1_Λ P_{≤n} 1_Λ)` with
`P_{≤n} = ∑_{j ≤ n} 1_{{B (2j + 1)}}(H_A)`. -/
theorem groundStateEntanglementEntropy_magneticHamiltonian_eq_sum (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) {n : ℕ} {E_F : ℝ} (h₁ : B * (2 * n + 1) < E_F)
    (h₂ : E_F ≤ B * (2 * n + 3)) (γ : ℝ) (hΛ : MeasurableSet Λ) :
    groundStateEntanglementEntropy γ (magneticHamiltonian A) E_F hΛ =
      entanglementEntropy γ (∑ j ∈ Finset.range (n + 1),
        (magneticHamiltonian A).spectralProjection {B * (2 * j + 1)}) hΛ := by
  rw [groundStateEntanglementEntropy,
    spectralProjection_Iio_magneticHamiltonian_eq_sum hA hcurl hB h₁ h₂]

/-- Equation (2.69) for a vector potential `A` of class `C¹` with `curl A = B > 0`: if
`B < E_F ≤ 3B`, then `S_γ(H_A, E_F, Λ) = tr h_γ(1_Λ 1_{{B}}(H_A) 1_Λ)`. -/
theorem groundStateEntanglementEntropy_magneticHamiltonian_eq_singleton (hA : ContDiff ℝ 1 A)
    (hcurl : ∀ x, curl A x = B) (hB : 0 < B) {E_F : ℝ} (h₁ : B < E_F) (h₂ : E_F ≤ 3 * B)
    (γ : ℝ) (hΛ : MeasurableSet Λ) :
    groundStateEntanglementEntropy γ (magneticHamiltonian A) E_F hΛ =
      entanglementEntropy γ ((magneticHamiltonian A).spectralProjection {B}) hΛ := by
  rw [groundStateEntanglementEntropy,
    spectralProjection_Iio_magneticHamiltonian_eq_singleton hA hcurl hB h₁ h₂]

/-- Equation (2.69) for a vector potential `A` of class `C¹` with `curl A = B > 0`, in terms of
the projection `P = P_ℝ` of the Landau gauge: if `B < E_F ≤ 3B`, then
`S_γ(H_A, E_F, Λ) = S_γ(P, Λ)`. -/
theorem groundStateEntanglementEntropy_magneticHamiltonian_eq_lllProjection
    (hA : ContDiff ℝ 1 A) (hcurl : ∀ x, curl A x = B) (hB : 0 < B) {E_F : ℝ} (h₁ : B < E_F)
    (h₂ : E_F ≤ 3 * B) (γ : ℝ) (hΛ : MeasurableSet Λ) :
    groundStateEntanglementEntropy γ (magneticHamiltonian A) E_F hΛ =
      entanglementEntropy γ (lllProjection hB MeasurableSet.univ) hΛ := by
  rw [groundStateEntanglementEntropy_magneticHamiltonian_eq_landauGauge hA hcurl hB,
    groundStateEntanglementEntropy_landauGauge_eq_lllProjection hB h₁ h₂]

end Entropy

end EnhancedAreaLaws
