/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib
public import EnhancedAreaLaws.ForMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum

/-!
# Functional calculus of self-adjoint operators and spectral projections

For a self-adjoint (in general unbounded) operator `T` on a complex Hilbert space we define the
operator `f(T)` for functions `f : ℝ → ℂ` which are continuous on the spectrum of `T` and vanish at
infinity along it, and the spectral projections `1_Ω(T)` for sets `Ω` such that `Ω ∩ σ(T)` is a
compact and relatively open part of the spectrum. The full spectral theorem is not needed for the
Landau Hamiltonian: the projection onto the lowest Landau level and the Fermi projection for a Fermi
energy in a spectral gap are spectral projections of this kind.

The construction uses the continuous functional calculus `cfc` of the bounded normal operator
`R = (T - i)⁻¹`. A nonzero number `w` lies in the spectrum of `R` if and only if `i + w⁻¹` lies in
the spectrum of `T`; in other words, `t ↦ (t - i)⁻¹` maps the spectrum of `T` onto the spectrum of
`R` without the point `0`, which lies in the spectrum of `R` if `T` is unbounded. A function `f` on
the spectrum of `T` which vanishes at infinity therefore corresponds to the function
`g w = f (i + w⁻¹)`, `g 0 = 0`, which is continuous on the spectrum of `R`, and `f(T) = g(R)`.

## Main definitions

* `LinearPMap.realSpectrum T`: the real numbers in the spectrum of `T`.
* `LinearPMap.cfc₀ T f`: the operator `f(T)`.
* `LinearPMap.cfc₀Hom hT`: the functional calculus as a non-unital star algebra homomorphism on
  `C₀(ℝ, ℂ)`.
* `LinearPMap.spectralProjection T Ω`: the spectral projection `1_Ω(T) = cfc₀ T (Ω.indicator 1)`.

## Main statements

* `LinearPMap.range_resolvent`, `LinearPMap.ker_resolvent`: the resolvent is injective and its
  range is the domain of `T`.
* `LinearPMap.mem_spectrum_resolvent_iff`: for `w ≠ 0`, `w` lies in the spectrum of `(T - z)⁻¹` iff
  `z + w⁻¹` lies in the spectrum of `T`.
* `IsSelfAdjoint.adjoint_resolvent`, `IsSelfAdjoint.isStarNormal_resolvent`: the adjoint of
  `(T - z)⁻¹` is `(T - conj z)⁻¹`, and the resolvent is normal.
* `IsSelfAdjoint.spectrum_eq_image_realSpectrum`: the spectrum of a self-adjoint operator is real.
* `LinearPMap.cfc₀_add`, `LinearPMap.cfc₀_mul`, `LinearPMap.cfc₀_smul`, `LinearPMap.adjoint_cfc₀`,
  `LinearPMap.cfc₀_congr`, `LinearPMap.norm_cfc₀_le`, `LinearPMap.isSelfAdjoint_cfc₀`,
  `LinearPMap.isPositive_cfc₀`: algebraic, order and norm properties of the functional calculus.
* `LinearPMap.cfc₀_resolvent`: `f(T) = (T - z)⁻¹` for `f t = (t - z)⁻¹` and `z` in the resolvent
  set.
* `LinearPMap.cfc₀_apply_of_mem_eigenspace`: `f(T) x = f μ • x` if `T x = μ • x`.
* `LinearPMap.cfc₀_conj`: the functional calculus is invariant under unitary equivalence.
* `LinearPMap.apply_cfc₀_apply`, `LinearPMap.apply_cfc₀_apply_eq`: `f(T)` commutes with `T`, and
  `T f(T) = g(T)` with `g t = t f(t)` if `g` vanishes at infinity.
* `LinearPMap.isStarProjection_spectralProjection`, `LinearPMap.spectralProjection_eq_cfc₀`,
  `LinearPMap.spectralProjection_apply_mem_domain`, `LinearPMap.apply_spectralProjection_apply`,
  `LinearPMap.spectralProjection_le_of_subset`,
  `LinearPMap.spectralProjection_union`, `LinearPMap.spectralProjection_mul`,
  `LinearPMap.spectralProjection_conj`: properties of spectral projections.
* `LinearPMap.range_spectralProjection_singleton`, `LinearPMap.hasEigenvalue_of_mem_realSpectrum`:
  the spectral projection for an isolated point `μ` of the spectrum is the orthogonal projection
  onto the eigenspace of `μ`; in particular, `μ` is an eigenvalue.
* `LinearPMap.isCompact_Iio_inter_realSpectrum`: for an operator which is bounded below and a
  point `E_F` outside the spectrum, `1_{(-∞, E_F)}(T)` is a spectral projection of this kind (the
  Fermi projection).

## Implementation notes

The functional calculus `cfc₀ T f` is defined for every function `f`. The hypotheses under which it
is meaningful are that `f` is continuous on the spectrum and tends to `0` at infinity along the
spectrum; they are stated as `ContinuousOn f T.realSpectrum` and
`Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)`. These hypotheses (rather than continuity on
`ℝ`) are satisfied by the indicator function of a compact and relatively open part of the spectrum,
so that spectral projections are covered by the general results. For a continuous function `f`
with `Tendsto f (cocompact ℝ) (𝓝 0)` they follow from `Continuous.continuousOn` and
`Tendsto.mono_left` with `inf_le_left`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder

/-- The function `t ↦ (t - z)⁻¹` on the real line vanishes at infinity. -/
theorem Complex.tendsto_inv_ofReal_sub_cocompact (z : ℂ) :
    Tendsto (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp ?_
  rw [← comap_norm_atTop, tendsto_comap_iff]
  refine tendsto_atTop_mono (fun t ↦ ?_)
    (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_norm_cocompact_atTop)
  rw [Function.comp_apply, ← sub_eq_add_neg, ← Complex.norm_real]
  exact norm_sub_norm_le _ _

/-! ### Eigenvectors of normal operators -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An eigenvector of a normal operator `A` with eigenvalue `w` is an eigenvector of the adjoint of
`A` with eigenvalue `conj w`. -/
theorem adjoint_apply_eq_smul_of_isStarNormal {A : E →L[ℂ] E} (hA : IsStarNormal A) {x : E}
    {w : ℂ} (hx : A x = w • x) : adjoint A x = conj w • x := by
  have hc : Commute A (star (algebraMap ℂ (E →L[ℂ] E) w)) := by
    rw [← algebraMap_star_comm]
    exact Algebra.commute_algebraMap_right _ _
  have hN : IsStarNormal (A - algebraMap ℂ (E →L[ℂ] E) w) :=
    have : IsStarNormal (algebraMap ℂ (E →L[ℂ] E) w) := cfc_predicate_algebraMap w
    hc.isStarNormal_sub
  have h0 : (A - algebraMap ℂ (E →L[ℂ] E) w) x = 0 := by
    rw [sub_apply, algebraMap_apply, hx, sub_self]
  have h1 := (IsStarNormal.adjoint_apply_eq_zero_iff hN x).2 h0
  rw [← star_eq_adjoint, star_sub, ← algebraMap_star_comm, sub_apply, algebraMap_apply,
    star_eq_adjoint, sub_eq_zero] at h1
  exact h1

/-- If `x` is an eigenvector of a normal operator `A` with eigenvalue `w`, then `x` is an
eigenvector of `cfc g A` with eigenvalue `g w`. -/
theorem cfc_apply_of_apply_eq_smul_of_isStarNormal {A : E →L[ℂ] E} (g : ℂ → ℂ) {x : E} {w : ℂ}
    (hx : A x = w • x) (hA : IsStarNormal A := by cfc_tac)
    (hg : ContinuousOn g (spectrum ℂ A) := by cfc_cont_tac) :
    cfc g A x = g w • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · rw [map_zero, smul_zero]
  have hw : w ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, isUnit_iff_bijective]
    refine fun hbij ↦ hx0 (hbij.1 ?_)
    rw [map_zero, sub_apply, algebraMap_apply, hx, sub_self]
  have hstar : star A x = conj w • x := by
    rw [star_eq_adjoint]
    exact adjoint_apply_eq_smul_of_isStarNormal hA hx
  have key : ∀ φ : C(spectrum ℂ A, ℂ), cfcHom hA φ x = φ ⟨w, hw⟩ • x := by
    intro φ
    induction φ using ContinuousMap.induction_on_of_compact with
    | const r =>
      have h1 : ContinuousMap.const (spectrum ℂ A) r = algebraMap ℂ C(spectrum ℂ A, ℂ) r := by
        ext
        simp
      rw [ContinuousMap.const_apply, h1, AlgHomClass.commutes, algebraMap_apply]
    | id =>
      rw [cfcHom_id hA, hx]
      rfl
    | star_id =>
      rw [map_star, cfcHom_id hA, hstar]
      rfl
    | add φ ψ hφ hψ =>
      rw [map_add, add_apply, hφ, hψ, ContinuousMap.add_apply, add_smul]
    | mul φ ψ hφ hψ =>
      rw [map_mul, mul_apply_eq_comp, hψ, map_smul, hφ, smul_smul, ContinuousMap.mul_apply,
        mul_comm]
    | frequently φ hφ =>
      have hcl : IsClosed {ψ : C(spectrum ℂ A, ℂ) | cfcHom hA ψ x = ψ ⟨w, hw⟩ • x} :=
        isClosed_eq ((cfcHom_continuous hA).clm_apply continuous_const)
          ((continuous_eval_const _).smul continuous_const)
      exact hcl.mem_of_frequently_of_tendsto hφ Filter.tendsto_id
  rw [cfc_apply g A hA hg]
  exact key _

end ContinuousLinearMap

namespace LinearPMap

/-! ### The resolvent as a bounded operator -/

section Resolvent

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {T : E →ₗ.[𝕜] E} {z w : 𝕜}

/-- The resolvent is injective. -/
theorem resolvent_injective (hz : z ∈ T.resolventSet) : Function.Injective (T.resolvent z) := by
  intro x y hxy
  have h : (⟨T.resolvent z x, resolvent_mem_domain hz x⟩ : T.domain) =
      ⟨T.resolvent z y, resolvent_mem_domain hz y⟩ := Subtype.ext hxy
  calc x = T ⟨T.resolvent z x, resolvent_mem_domain hz x⟩ - z • T.resolvent z x :=
        (apply_resolvent hz x).symm
    _ = T ⟨T.resolvent z y, resolvent_mem_domain hz y⟩ - z • T.resolvent z y := by rw [h, hxy]
    _ = y := apply_resolvent hz y

/-- The kernel of the resolvent is trivial. -/
theorem ker_resolvent (hz : z ∈ T.resolventSet) : (T.resolvent z).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (resolvent_injective hz)

/-- The range of the resolvent is the domain of `T`. -/
theorem range_resolvent (hz : z ∈ T.resolventSet) : (T.resolvent z).range = T.domain := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact resolvent_mem_domain hz y
  · intro hx
    exact ⟨T ⟨x, hx⟩ - z • x, resolvent_apply hz ⟨x, hx⟩⟩

/-- **Spectral mapping** for the resolvent: a nonzero `w` lies in the spectrum of `(T - z)⁻¹` if
and only if `z + w⁻¹` lies in the spectrum of `T`. -/
theorem mem_spectrum_resolvent_iff (hz : z ∈ T.resolventSet) (hw : w ≠ 0) :
    w ∈ _root_.spectrum 𝕜 (T.resolvent z) ↔ z + w⁻¹ ∈ T.spectrum := by
  rw [spectrum.mem_iff, mem_spectrum_iff, not_iff_not]
  set R := T.resolvent z
  have hR := hasResolvent_resolvent hz
  constructor
  · rintro ⟨u, hu⟩
    have hu1 : ∀ y, w • (u⁻¹ : (E →L[𝕜] E)ˣ).val y - R ((u⁻¹ : (E →L[𝕜] E)ˣ).val y) = y := by
      intro y
      have h := congr($(u.mul_inv) y)
      rw [hu, mul_apply_eq_comp] at h
      simpa using h
    have hu2 : ∀ y, (u⁻¹ : (E →L[𝕜] E)ˣ).val (w • y - R y) = y := by
      intro y
      have h := congr($(u.inv_mul) y)
      rw [hu, mul_apply_eq_comp] at h
      simpa using h
    have hmem : ∀ y, w • R ((u⁻¹ : (E →L[𝕜] E)ˣ).val y) ∈ T.domain := fun y ↦
      T.domain.smul_mem w (hR.mem_domain _)
    refine ⟨w • (R * (u⁻¹ : (E →L[𝕜] E)ˣ).val), hmem, fun y ↦ ?_, fun x ↦ ?_⟩
    · have e1 : (⟨(w • (R * (u⁻¹ : (E →L[𝕜] E)ˣ).val)) y, hmem y⟩ : T.domain) =
          w • (⟨R ((u⁻¹ : (E →L[𝕜] E)ˣ).val y), hR.mem_domain _⟩ : T.domain) := rfl
      have hRr := hR.right_inv ((u⁻¹ : (E →L[𝕜] E)ˣ).val y)
      rw [e1, LinearPMap.map_smul]
      simp only [_root_.smul_apply, mul_apply_eq_comp]
      rw [eq_add_of_sub_eq hRr]
      conv_rhs => rw [← hu1 y]
      match_scalars
      · rfl
      · field_simp
        ring
    · have hRa := hR.left_inv x
      set a := T x - z • (x : E)
      have e2 : T x - (z + w⁻¹) • (x : E) = w⁻¹ • (w • a - R a) := by
        rw [hRa]
        simp only [a]
        match_scalars
        · field_simp
        · field_simp
          ring
      simp only [_root_.smul_apply, mul_apply_eq_comp]
      rw [e2, ContinuousLinearMap.map_smul, hu2, ContinuousLinearMap.map_smul, smul_smul,
        mul_inv_cancel₀ hw, one_smul, hRa]
  · intro hl
    set S := T.resolvent (z + w⁻¹)
    have h1 : S - R = w⁻¹ • (S * R) := by
      have := resolvent_sub_resolvent hl hz
      rwa [add_sub_cancel_left] at this
    have h2 : R * S = S * R := resolvent_mul_comm hz hl
    have hSR : S * R = w • (S - R) := by
      rw [h1, smul_smul, mul_inv_cancel₀ hw, one_smul]
    refine ⟨⟨algebraMap 𝕜 _ w - R, w⁻¹ • (1 + w⁻¹ • S), ?_, ?_⟩, rfl⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h2, hSR,
        smul_add, smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring
    · rw [Algebra.algebraMap_eq_smul_one]
      simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hSR,
        smul_add, smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring

end Resolvent

/-! ### The real spectrum -/

section RealSpectrum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {T : E →ₗ.[ℂ] E}

/-- The real spectrum of `T`: the real numbers which lie in the spectrum of `T`. For self-adjoint
operators the spectrum is real, see `IsSelfAdjoint.spectrum_eq_image_realSpectrum`. -/
def realSpectrum (T : E →ₗ.[ℂ] E) : Set ℝ :=
  {t | (t : ℂ) ∈ T.spectrum}

/-- Membership in the real spectrum. -/
theorem mem_realSpectrum_iff {t : ℝ} : t ∈ T.realSpectrum ↔ (t : ℂ) ∈ T.spectrum :=
  Iff.rfl

/-- The real spectrum is closed. -/
theorem isClosed_realSpectrum [CompleteSpace E] : _root_.IsClosed T.realSpectrum :=
  T.isClosed_spectrum.preimage continuous_ofReal

/-- The real spectrum is invariant under unitary equivalence. -/
@[simp]
theorem realSpectrum_conj {U : E ≃ₗᵢ[ℂ] F} : (T.conj U).realSpectrum = T.realSpectrum := by
  ext t
  rw [mem_realSpectrum_iff, mem_realSpectrum_iff, spectrum_conj]

/-- A real number which does not lie in the spectrum is not an eigenvalue. -/
theorem eigenspace_eq_bot_of_notMem_realSpectrum {μ : ℝ} (hμ : μ ∉ T.realSpectrum) :
    T.eigenspace (μ : ℂ) = ⊥ := by
  by_contra h
  exact hμ (HasEigenvalue.mem_spectrum h)

/-- If `μ` is an isolated point of the real spectrum (or does not lie in it), then `{μ}` is
relatively open in the real spectrum. -/
theorem exists_isOpen_inter_realSpectrum_eq_singleton {μ : ℝ}
    (h : ∀ᶠ t in 𝓝[≠] μ, t ∉ T.realSpectrum) :
    ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = {μ} ∩ T.realSpectrum := by
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h
  obtain ⟨U, hU, hUo, hμU⟩ := h
  refine ⟨U, hUo, Set.ext fun t ↦ ⟨fun ⟨htU, ht⟩ ↦ ⟨?_, ht⟩, ?_⟩⟩
  · by_contra htμ
    exact hU t htU htμ ht
  · rintro ⟨rfl, ht⟩
    exact ⟨hμU, ht⟩

/-- If the spectrum of `T` is bounded below and `E_F` does not lie in the spectrum, then the part
of the spectrum below `E_F` is compact. Together with `isOpen_Iio`, this shows that the Fermi
projection `T.spectralProjection (Set.Iio E_F)` is a spectral projection for a compact and
relatively open part of the spectrum. -/
theorem isCompact_Iio_inter_realSpectrum [CompleteSpace E] {c E_F : ℝ}
    (hc : T.realSpectrum ⊆ Set.Ici c) (hE_F : E_F ∉ T.realSpectrum) :
    IsCompact (Set.Iio E_F ∩ T.realSpectrum) := by
  have h : Set.Iio E_F ∩ T.realSpectrum = Set.Icc c E_F ∩ T.realSpectrum := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hc h2, h1.le⟩, h2⟩
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨lt_of_le_of_ne h2 fun h ↦ hE_F (h ▸ h3), h3⟩
  rw [h]
  exact isCompact_Icc.inter_right isClosed_realSpectrum

/-- A function which vanishes on the spectrum outside a compact set vanishes at infinity along the
spectrum. -/
private theorem tendsto_of_eqOn_zero {K : Set ℝ} (hK : IsCompact K) {g : ℝ → ℂ}
    (hg : ∀ t ∈ T.realSpectrum, t ∉ K → g t = 0) :
    Tendsto g (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [inter_mem_inf hK.compl_mem_cocompact (mem_principal_self _)] with t ht
  exact (hg t ht.2 ht.1).symm

variable {Ω : Set ℝ}

/-- The indicator function of a compact and relatively open part of the spectrum is continuous on
the spectrum. -/
private theorem continuousOn_indicator_one (hK : IsCompact (Ω ∩ T.realSpectrum))
    (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω ∩ T.realSpectrum) :
    ContinuousOn (Ω.indicator (1 : ℝ → ℂ)) T.realSpectrum := by
  obtain ⟨O, hO, hOΩ⟩ := hO
  intro t ht
  by_cases htΩ : t ∈ Ω
  · have htO : t ∈ O := by
      have h : t ∈ Ω ∩ T.realSpectrum := ⟨htΩ, ht⟩
      rw [← hOΩ] at h
      exact h.1
    refine (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin T.realSpectrum (hO.mem_nhds htO)] with s hs
      have h : s ∈ O ∩ T.realSpectrum := ⟨hs.2, hs.1⟩
      rw [hOΩ] at h
      rw [Set.indicator_of_mem h.1, Pi.one_apply]
    · rw [Set.indicator_of_mem htΩ, Pi.one_apply]
  · have hmem : (Ω ∩ T.realSpectrum)ᶜ ∈ 𝓝 t :=
      hK.isClosed.isOpen_compl.mem_nhds fun h ↦ htΩ h.1
    refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin T.realSpectrum hmem] with s hs
      exact Set.indicator_of_notMem (fun h ↦ hs.2 ⟨h, hs.1⟩) _
    · exact Set.indicator_of_notMem htΩ _

/-- The indicator function of a compact part of the spectrum vanishes at infinity along the
spectrum. -/
private theorem tendsto_indicator_one (hK : IsCompact (Ω ∩ T.realSpectrum)) :
    Tendsto (Ω.indicator (1 : ℝ → ℂ)) (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0) :=
  tendsto_of_eqOn_zero hK fun _ ht htK ↦ Set.indicator_of_notMem (fun h ↦ htK ⟨h, ht⟩) _

/-- The function `t ↦ t 1_Ω(t)` vanishes at infinity along the spectrum if `Ω ∩ σ(T)` is
compact. -/
private theorem tendsto_mul_indicator_one (hK : IsCompact (Ω ∩ T.realSpectrum)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) * Ω.indicator 1 t) (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0) :=
  tendsto_of_eqOn_zero hK fun _ ht htK ↦ by
    rw [Set.indicator_of_notMem (fun h ↦ htK ⟨h, ht⟩), mul_zero]

end RealSpectrum

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {T : E →ₗ.[ℂ] E}

/-! ### The adjoint of the resolvent -/

/-- For a symmetric operator, the adjoint of the resolvent at `z` is the resolvent at `conj z`
(if both lie in the resolvent set). -/
theorem IsSymmetric.adjoint_resolvent (hT : T.IsSymmetric) {z : ℂ} (hz : z ∈ T.resolventSet)
    (hz' : conj z ∈ T.resolventSet) :
    ContinuousLinearMap.adjoint (T.resolvent z) = T.resolvent (conj z) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  have hx := apply_resolvent hz' x
  have hy := apply_resolvent hz y
  calc ⟪T.resolvent (conj z) x, y⟫_ℂ
      = ⟪T.resolvent (conj z) x, T ⟨T.resolvent z y, resolvent_mem_domain hz y⟩ -
          z • T.resolvent z y⟫_ℂ := by rw [hy]
    _ = ⟪T ⟨T.resolvent (conj z) x, resolvent_mem_domain hz' x⟩ -
          conj z • T.resolvent (conj z) x, T.resolvent z y⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, Complex.conj_conj,
          hT ⟨T.resolvent (conj z) x, resolvent_mem_domain hz' x⟩
            ⟨T.resolvent z y, resolvent_mem_domain hz y⟩]
    _ = ⟪x, T.resolvent z y⟫_ℂ := by rw [hx]

/-- The resolvent set of a self-adjoint operator is invariant under complex conjugation. -/
theorem _root_.IsSelfAdjoint.conj_mem_resolventSet (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∈ T.resolventSet) : conj z ∈ T.resolventSet := by
  by_cases h : z.im = 0
  · rwa [Complex.conj_eq_iff_im.2 h]
  · exact hT.mem_resolventSet_of_im_ne_zero (by rwa [Complex.conj_im, neg_ne_zero])

/-- For a self-adjoint operator, the adjoint of `(T - z)⁻¹` is `(T - conj z)⁻¹`. -/
theorem _root_.IsSelfAdjoint.adjoint_resolvent (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∈ T.resolventSet) :
    ContinuousLinearMap.adjoint (T.resolvent z) = T.resolvent (conj z) :=
  (IsSymmetric.of_isSelfAdjoint hT).adjoint_resolvent hz (hT.conj_mem_resolventSet hz)

/-- The resolvent of a self-adjoint operator is normal. -/
theorem _root_.IsSelfAdjoint.isStarNormal_resolvent (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∈ T.resolventSet) : IsStarNormal (T.resolvent z) := by
  refine ⟨?_⟩
  rw [ContinuousLinearMap.star_eq_adjoint, hT.adjoint_resolvent hz, Commute,
    SemiconjBy, resolvent_mul_comm (hT.conj_mem_resolventSet hz) hz]

/-- The number `i` lies in the resolvent set of a self-adjoint operator. -/
private theorem I_mem_resolventSet (hT : IsSelfAdjoint T) : I ∈ T.resolventSet :=
  hT.mem_resolventSet_of_im_ne_zero (by simp)

/-! ### The spectrum of a self-adjoint operator and of its resolvent -/

/-- The spectrum of a self-adjoint operator is the image of its real spectrum. -/
theorem _root_.IsSelfAdjoint.spectrum_eq_image_realSpectrum (hT : IsSelfAdjoint T) :
    T.spectrum = (↑) '' T.realSpectrum := by
  ext z
  constructor
  · intro hz
    have him : z.im = 0 := hT.spectrum_subset_setOf_im_eq_zero hz
    refine ⟨z.re, ?_, Complex.ext (by simp) (by simp [him])⟩
    rw [mem_realSpectrum_iff]
    convert hz
    exact Complex.ext (by simp) (by simp [him])
  · rintro ⟨t, ht, rfl⟩
    exact ht

/-- The nonzero points of the spectrum of `(T - i)⁻¹` are the numbers `(t - i)⁻¹`, where `t` runs
through the spectrum of the self-adjoint operator `T`. -/
theorem _root_.IsSelfAdjoint.mem_spectrum_resolvent_I_iff (hT : IsSelfAdjoint T) {w : ℂ}
    (hw : w ≠ 0) :
    w ∈ _root_.spectrum ℂ (T.resolvent I) ↔ ∃ t ∈ T.realSpectrum, w = ((t : ℂ) - I)⁻¹ := by
  rw [mem_spectrum_resolvent_iff (I_mem_resolventSet hT) hw, hT.spectrum_eq_image_realSpectrum]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [h, add_sub_cancel_left, inv_inv]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [inv_inv, add_sub_cancel]⟩

/-- A nonzero point `w` of the spectrum of `(T - i)⁻¹` corresponds to the point `i + w⁻¹` of the
spectrum of `T`, which is real. -/
private theorem re_mem_realSpectrum (hT : IsSelfAdjoint T) {w : ℂ}
    (hw : w ∈ _root_.spectrum ℂ (T.resolvent I)) (hw0 : w ≠ 0) :
    (I + w⁻¹).re ∈ T.realSpectrum ∧ (((I + w⁻¹).re : ℝ) : ℂ) = I + w⁻¹ := by
  obtain ⟨t, ht, rfl⟩ := (hT.mem_spectrum_resolvent_I_iff hw0).1 hw
  rw [inv_inv, add_sub_cancel, ofReal_re]
  exact ⟨ht, rfl⟩

/-! ### The functional calculus -/

/-- The function `w ↦ f (Re (i + w⁻¹))`, extended by `0` at `w = 0`. Its value at `(t - i)⁻¹` is
`f t` for real `t`. This is the function of the resolvent `(T - i)⁻¹` which corresponds to the
function `f` of `T`. -/
def cfc₀Fun (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else f (I + w⁻¹).re

/-- The **functional calculus** of a self-adjoint operator `T` for functions `f` which are
continuous on the spectrum of `T` and vanish at infinity: `f(T) = g((T - i)⁻¹)`, where `g` is the
function with `g ((t - i)⁻¹) = f t` and `g 0 = 0`, and `g((T - i)⁻¹)` is defined by the continuous
functional calculus of the bounded normal operator `(T - i)⁻¹`. The operator `f(T)` only depends
on the values of `f` on the spectrum of `T`. It has a junk value if `f` is not continuous on the
spectrum or does not vanish at infinity along it. -/
def cfc₀ (T : E →ₗ.[ℂ] E) (f : ℝ → ℂ) : E →L[ℂ] E :=
  cfc (cfc₀Fun f) (T.resolvent I)

/-- The value of `cfc₀Fun f` at `0`. -/
@[simp]
theorem cfc₀Fun_zero (f : ℝ → ℂ) : cfc₀Fun f 0 = 0 :=
  ite_eq_left rfl

/-- The value of `cfc₀Fun f` at `w ≠ 0`. -/
theorem cfc₀Fun_of_ne_zero (f : ℝ → ℂ) {w : ℂ} (hw : w ≠ 0) : cfc₀Fun f w = f (I + w⁻¹).re :=
  ite_eq_right hw

/-- The functional calculus only depends on the values of `f` on the spectrum. -/
theorem cfc₀_congr (hT : IsSelfAdjoint T) {f f' : ℝ → ℂ} (h : Set.EqOn f f' T.realSpectrum) :
    T.cfc₀ f = T.cfc₀ f' := by
  refine cfc_congr fun w hw ↦ ?_
  by_cases hw0 : w = 0
  · rw [hw0, cfc₀Fun_zero, cfc₀Fun_zero]
  · rw [cfc₀Fun_of_ne_zero _ hw0, cfc₀Fun_of_ne_zero _ hw0]
    exact h (re_mem_realSpectrum hT hw hw0).1

/-- The functional calculus of the zero function. -/
@[simp]
theorem cfc₀_zero (T : E →ₗ.[ℂ] E) : T.cfc₀ 0 = 0 := by
  have h : cfc₀Fun (0 : ℝ → ℂ) = 0 := by
    funext w
    simp [cfc₀Fun]
  rw [cfc₀, h, cfc_zero]

variable {f f' : ℝ → ℂ}

/-- If `f` is continuous on the spectrum of `T` and tends to `0` at infinity along the spectrum,
then the corresponding function `cfc₀Fun f` is continuous on the spectrum of `(T - i)⁻¹`. -/
theorem continuousOn_cfc₀Fun (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) :
    ContinuousOn (cfc₀Fun f) (_root_.spectrum ℂ (T.resolvent I)) := by
  set S := _root_.spectrum ℂ (T.resolvent I)
  have hmaps : ∀ w ∈ S \ {0}, (I + w⁻¹).re ∈ T.realSpectrum := fun w hw ↦
    (re_mem_realSpectrum hT hw.1 hw.2).1
  have heq : ∀ w ∈ S \ {0}, cfc₀Fun f w = f (I + w⁻¹).re := fun w hw ↦
    cfc₀Fun_of_ne_zero f hw.2
  intro w hw
  rw [← continuousWithinAt_sdiff_singleton (y := 0)]
  rcases eq_or_ne w 0 with rfl | hw0
  · have hφ : Tendsto (fun w : ℂ ↦ (I + w⁻¹).re) (𝓝[S \ {0}] 0)
        (cocompact ℝ ⊓ 𝓟 T.realSpectrum) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (eventually_nhdsWithin_of_forall hmaps)⟩
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      have h1 : Tendsto (fun w : ℂ ↦ ‖I + w⁻¹‖) (𝓝[≠] 0) atTop :=
        tendsto_norm_cobounded_atTop.comp
          ((tendsto_const_add_cobounded I).comp tendsto_inv₀_nhdsNE_zero)
      refine (h1.mono_left (nhdsWithin_mono _ fun v (hv : v ∈ S \ {0}) ↦ hv.2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Function.comp_apply, ← Complex.norm_real, (re_mem_realSpectrum hT hw.1 hw.2).2]
    change Tendsto (cfc₀Fun f) (𝓝[S \ {0}] 0) (𝓝 (cfc₀Fun f 0))
    rw [cfc₀Fun_zero]
    refine (hf0.comp hφ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (heq w hw).symm
  · have hc : ContinuousAt (fun w : ℂ ↦ (I + w⁻¹).re) w := by fun_prop (disch := assumption)
    have h3 : ContinuousWithinAt (f ∘ fun w : ℂ ↦ (I + w⁻¹).re) (S \ {0}) w :=
      ContinuousWithinAt.comp (x := w) (hf _ (hmaps w ⟨hw, hw0⟩)) hc.continuousWithinAt hmaps
    exact h3.congr heq (heq w ⟨hw, hw0⟩)

/-- The functional calculus is additive. -/
theorem cfc₀_add (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (hf' : ContinuousOn f' T.realSpectrum)
    (hf'0 : Tendsto f' (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) :
    T.cfc₀ (f + f') = T.cfc₀ f + T.cfc₀ f' := by
  have h : cfc₀Fun (f + f') = fun w ↦ cfc₀Fun f w + cfc₀Fun f' w := by
    funext w
    by_cases hw : w = 0 <;> simp [cfc₀Fun, hw]
  rw [cfc₀, h, cfc_add _ _ _ (continuousOn_cfc₀Fun hT hf hf0) (continuousOn_cfc₀Fun hT hf' hf'0)]
  rfl

/-- The functional calculus is multiplicative. -/
theorem cfc₀_mul (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (hf' : ContinuousOn f' T.realSpectrum)
    (hf'0 : Tendsto f' (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) :
    T.cfc₀ (f * f') = T.cfc₀ f * T.cfc₀ f' := by
  have h : cfc₀Fun (f * f') = fun w ↦ cfc₀Fun f w * cfc₀Fun f' w := by
    funext w
    by_cases hw : w = 0 <;> simp [cfc₀Fun, hw]
  rw [cfc₀, h, cfc_mul _ _ _ (continuousOn_cfc₀Fun hT hf hf0) (continuousOn_cfc₀Fun hT hf' hf'0)]
  rfl

/-- The functional calculus commutes with multiplication by scalars. -/
theorem cfc₀_smul (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) (c : ℂ) :
    T.cfc₀ (c • f) = c • T.cfc₀ f := by
  have h : cfc₀Fun (c • f) = fun w ↦ c • cfc₀Fun f w := by
    funext w
    by_cases hw : w = 0 <;> simp [cfc₀Fun, hw]
  rw [cfc₀, h, cfc_smul c _ _ (continuousOn_cfc₀Fun hT hf hf0)]
  rfl

/-- The functional calculus commutes with negation. -/
theorem cfc₀_neg (T : E →ₗ.[ℂ] E) (f : ℝ → ℂ) : T.cfc₀ (-f) = -T.cfc₀ f := by
  have h : cfc₀Fun (-f) = fun w ↦ -cfc₀Fun f w := by
    funext w
    by_cases hw : w = 0 <;> simp [cfc₀Fun, hw]
  rw [cfc₀, h, cfc_neg]
  rfl

/-- The functional calculus commutes with subtraction. -/
theorem cfc₀_sub (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (hf' : ContinuousOn f' T.realSpectrum)
    (hf'0 : Tendsto f' (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) :
    T.cfc₀ (f - f') = T.cfc₀ f - T.cfc₀ f' := by
  have h : cfc₀Fun (f - f') = fun w ↦ cfc₀Fun f w - cfc₀Fun f' w := by
    funext w
    by_cases hw : w = 0 <;> simp [cfc₀Fun, hw]
  rw [cfc₀, h, cfc_sub _ _ _ (continuousOn_cfc₀Fun hT hf hf0) (continuousOn_cfc₀Fun hT hf' hf'0)]
  rfl

/-- The star (the adjoint) of `f(T)` is `f̄(T)`. -/
theorem star_cfc₀ (T : E →ₗ.[ℂ] E) (f : ℝ → ℂ) : star (T.cfc₀ f) = T.cfc₀ (star ∘ f) := by
  have h : cfc₀Fun (star ∘ f) = fun w ↦ star (cfc₀Fun f w) := by
    funext w
    by_cases hw : w = 0 <;> simp [cfc₀Fun, hw]
  rw [cfc₀, cfc₀, h, cfc_star]

/-- The adjoint of `f(T)` is `f̄(T)`. -/
theorem adjoint_cfc₀ (T : E →ₗ.[ℂ] E) (f : ℝ → ℂ) :
    ContinuousLinearMap.adjoint (T.cfc₀ f) = T.cfc₀ (star ∘ f) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_cfc₀]

/-- For a real function `f`, the operator `f(T)` is self-adjoint. -/
theorem isSelfAdjoint_cfc₀ (T : E →ₗ.[ℂ] E) (f : ℝ → ℝ) :
    IsSelfAdjoint (T.cfc₀ fun t ↦ (f t : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_cfc₀]
  congr 1
  funext t
  simp

/-- For a real function `f` which is nonnegative on the spectrum, the operator `f(T)` is
positive. -/
theorem isPositive_cfc₀ (hT : IsSelfAdjoint T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ T.realSpectrum, 0 ≤ f t) : (T.cfc₀ fun t ↦ (f t : ℂ)).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  refine cfc_nonneg fun w hw ↦ ?_
  by_cases hw0 : w = 0
  · rw [hw0, cfc₀Fun_zero]
  · rw [cfc₀Fun_of_ne_zero _ hw0]
    exact Complex.zero_le_real.2 (hf _ (re_mem_realSpectrum hT hw hw0).1)

/-- The norm of `f(T)` is bounded by every bound of `‖f‖` on the spectrum of `T`. -/
theorem norm_cfc₀_le (hT : IsSelfAdjoint T) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ T.realSpectrum, ‖f t‖ ≤ C) : ‖T.cfc₀ f‖ ≤ C := by
  refine norm_cfc_le hC fun w hw ↦ ?_
  by_cases hw0 : w = 0
  · rwa [hw0, cfc₀Fun_zero, norm_zero]
  · rw [cfc₀Fun_of_ne_zero _ hw0]
    exact h _ (re_mem_realSpectrum hT hw hw0).1

/-- Operators of the functional calculus commute. -/
theorem commute_cfc₀ (T : E →ₗ.[ℂ] E) (f f' : ℝ → ℂ) : Commute (T.cfc₀ f) (T.cfc₀ f') :=
  cfc_commute_cfc _ _ _

/-- The resolvent `(T - z)⁻¹` is the operator `f(T)` for `f t = (t - z)⁻¹`, for every `z` in the
resolvent set (in particular for every non-real `z`, see `cfc₀_resolvent_of_im_ne_zero`, and for
every real `z` in a gap of the spectrum). -/
theorem cfc₀_resolvent (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ T.resolventSet) :
    T.cfc₀ (fun t ↦ ((t : ℂ) - z)⁻¹) = T.resolvent z := by
  have hI := I_mem_resolventSet hT
  set R := T.resolvent I
  set Rz := T.resolvent z
  have hR : IsStarNormal R := hT.isStarNormal_resolvent hI
  set S := _root_.spectrum ℂ R
  have hne : ∀ w ∈ S, 1 + (I - z) * w ≠ 0 := by
    intro w hw h
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨t, ht, rfl⟩ := (hT.mem_spectrum_resolvent_I_iff hw0).1 hw
    have htI : (t : ℂ) - I ≠ 0 := by
      intro h'
      simpa using congrArg Complex.im h'
    have h2 : z = t := by
      field_simp at h
      linear_combination -h
    exact ht (h2 ▸ hz)
  have hcongr : S.EqOn (cfc₀Fun fun t : ℝ ↦ ((t : ℂ) - z)⁻¹)
      (fun w ↦ w * (1 + (I - z) * w)⁻¹) := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [cfc₀Fun, hw0]
    · rw [cfc₀Fun_of_ne_zero _ hw0, (re_mem_realSpectrum hT hw hw0).2,
        show I + w⁻¹ - z = w⁻¹ * (1 + (I - z) * w) by field_simp; ring, mul_inv, inv_inv]
  have hcont : ContinuousOn (fun w ↦ 1 + (I - z) * w) S := by fun_prop
  have hcont' : ContinuousOn (fun w ↦ (1 + (I - z) * w)⁻¹) S := hcont.inv₀ hne
  have hX : cfc (fun w ↦ (1 + (I - z) * w)⁻¹) R * (1 + (I - z) • R) = 1 := by
    have h1 : cfc (fun w ↦ 1 + (I - z) * w) R = 1 + (I - z) • R := by
      rw [cfc_const_add (1 : ℂ) (fun w ↦ (I - z) * w) R, cfc_const_mul_id (I - z) R, map_one]
    rw [← h1, ← cfc_mul _ _ R hcont' hcont,
      cfc_congr (g := fun _ : ℂ ↦ (1 : ℂ)) (fun w hw ↦ inv_mul_cancel₀ (hne w hw)),
      cfc_const_one ℂ R]
  have hRid : Rz - R = (z - I) • (Rz * R) := resolvent_sub_resolvent hz hI
  have hcomm : Rz * R = R * Rz := resolvent_mul_comm hz hI
  have hinv : (1 + (I - z) • R) * (1 + (z - I) • Rz) = 1 := by
    have key : (1 + (I - z) • R) * (1 + (z - I) • Rz) =
        1 + (z - I) • (Rz - R - (z - I) • (Rz * R)) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, smul_smul, ← hcomm]
      module
    rw [key, sub_eq_zero.2 hRid, smul_zero, add_zero]
  rw [cfc₀, cfc_congr hcongr, cfc_mul (fun w ↦ w) _ R (by fun_prop) hcont', cfc_id' ℂ R]
  calc R * cfc (fun w ↦ (1 + (I - z) * w)⁻¹) R
      = R * (cfc (fun w ↦ (1 + (I - z) * w)⁻¹) R * (1 + (I - z) • R)) * (1 + (z - I) • Rz) := by
        rw [mul_assoc, mul_assoc, hinv, mul_one]
    _ = Rz := by
        rw [hX, mul_one, mul_add, mul_one, mul_smul_comm, ← hcomm, ← hRid, add_sub_cancel]

/-- The resolvent `(T - z)⁻¹` for non-real `z` is the operator `f(T)` for `f t = (t - z)⁻¹`. -/
theorem cfc₀_resolvent_of_im_ne_zero (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    T.cfc₀ (fun t ↦ ((t : ℂ) - z)⁻¹) = T.resolvent z :=
  cfc₀_resolvent hT (hT.mem_resolventSet_of_im_ne_zero hz)

/-- An eigenvector of `T` with eigenvalue `μ` is an eigenvector of `f(T)` with eigenvalue
`f μ`. -/
theorem cfc₀_apply_of_mem_eigenspace (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) {μ : ℝ} {x : E}
    (hx : x ∈ T.eigenspace (μ : ℂ)) : T.cfc₀ f x = f μ • x := by
  have hI := I_mem_resolventSet hT
  obtain ⟨hxd, hTx⟩ := hx
  have hμI : (μ : ℂ) - I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have hRx : T.resolvent I x = ((μ : ℂ) - I)⁻¹ • x := by
    have h := resolvent_apply hI ⟨x, hxd⟩
    rw [hTx, ← sub_smul, ContinuousLinearMap.map_smul] at h
    exact (eq_inv_smul_iff₀ hμI).2 h
  rw [cfc₀, ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_isStarNormal _ hRx
    (hT.isStarNormal_resolvent hI) (continuousOn_cfc₀Fun hT hf hf0)]
  simp [cfc₀Fun, hμI]

/-- The functional calculus is invariant under unitary equivalence. -/
theorem cfc₀_conj (hT : IsSelfAdjoint T) (U : E ≃ₗᵢ[ℂ] F) (f : ℝ → ℂ) :
    (T.conj U).cfc₀ f = (U : E →L[ℂ] F) ∘L T.cfc₀ f ∘L (U.symm : F →L[ℂ] E) := by
  have hI := I_mem_resolventSet hT
  have hR : IsStarNormal (T.resolvent I) := hT.isStarNormal_resolvent hI
  have h1 : (T.conj U).resolvent I = U.conjStarAlgEquiv (T.resolvent I) := resolvent_conj I
  have hφ : Continuous U.conjStarAlgEquiv := by
    change Continuous fun A : E →L[ℂ] E ↦ (U : E →L[ℂ] F) ∘L A ∘L (U.symm : F →L[ℂ] E)
    fun_prop
  rw [cfc₀, cfc₀, h1]
  by_cases hc : ContinuousOn (cfc₀Fun f) (_root_.spectrum ℂ (T.resolvent I))
  · rw [← StarAlgHomClass.map_cfc U.conjStarAlgEquiv (cfc₀Fun f) (T.resolvent I) hc hφ]
    rfl
  · have hc' : ¬ ContinuousOn (cfc₀Fun f)
        (_root_.spectrum ℂ (U.conjStarAlgEquiv (T.resolvent I))) := by
      rwa [AlgEquiv.spectrum_eq]
    rw [cfc_apply_of_not_continuousOn _ hc, cfc_apply_of_not_continuousOn _ hc']
    simp

open scoped ZeroAtInfty in
/-- The functional calculus of a self-adjoint operator as a non-unital star algebra homomorphism
on the continuous functions vanishing at infinity. -/
def cfc₀Hom (hT : IsSelfAdjoint T) : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (E →L[ℂ] E) where
  toFun f := T.cfc₀ f
  map_smul' c f :=
    cfc₀_smul hT f.continuous.continuousOn (f.zero_at_infty'.mono_left inf_le_left) c
  map_zero' := cfc₀_zero T
  map_add' f g := cfc₀_add hT f.continuous.continuousOn (f.zero_at_infty'.mono_left inf_le_left)
    g.continuous.continuousOn (g.zero_at_infty'.mono_left inf_le_left)
  map_mul' f g := cfc₀_mul hT f.continuous.continuousOn (f.zero_at_infty'.mono_left inf_le_left)
    g.continuous.continuousOn (g.zero_at_infty'.mono_left inf_le_left)
  map_star' f := (star_cfc₀ T f).symm

open scoped ZeroAtInfty in
/-- The homomorphism `cfc₀Hom hT` maps `f` to `f(T)`. -/
@[simp]
theorem cfc₀Hom_apply (hT : IsSelfAdjoint T) (f : C₀(ℝ, ℂ)) : cfc₀Hom hT f = T.cfc₀ f :=
  rfl

/-! ### The functional calculus and the domain of `T` -/

/-- `f(T)` commutes with the resolvents of `T`. -/
theorem commute_cfc₀_resolvent (hT : IsSelfAdjoint T) (f : ℝ → ℂ) {z : ℂ}
    (hz : z ∈ T.resolventSet) : Commute (T.cfc₀ f) (T.resolvent z) := by
  have hI := I_mem_resolventSet hT
  refine Commute.cfc (resolvent_mul_comm hI hz) ?_ _
  rw [ContinuousLinearMap.star_eq_adjoint, hT.adjoint_resolvent hI]
  exact resolvent_mul_comm (hT.conj_mem_resolventSet hI) hz

/-- `f(T)` maps the domain of `T` into itself. -/
theorem cfc₀_apply_mem_domain_of_mem_domain (hT : IsSelfAdjoint T) (f : ℝ → ℂ) {x : E}
    (hx : x ∈ T.domain) : T.cfc₀ f x ∈ T.domain := by
  have hI := I_mem_resolventSet hT
  have h : T.resolvent I (T ⟨x, hx⟩ - I • x) = x := resolvent_apply hI ⟨x, hx⟩
  have hQR : T.cfc₀ f x = T.resolvent I (T.cfc₀ f (T ⟨x, hx⟩ - I • x)) := by
    conv_lhs => rw [← h]
    rw [← mul_apply_eq_comp, (commute_cfc₀_resolvent hT f hI).eq, mul_apply_eq_comp]
  rw [hQR]
  exact resolvent_mem_domain hI _

/-- `f(T)` commutes with `T`: `T f(T) x = f(T) T x` for `x` in the domain of `T`. -/
theorem apply_cfc₀_apply (hT : IsSelfAdjoint T) (f : ℝ → ℂ) (x : T.domain) :
    T ⟨T.cfc₀ f x, cfc₀_apply_mem_domain_of_mem_domain hT f x.property⟩ = T.cfc₀ f (T x) := by
  have hI := I_mem_resolventSet hT
  have h := resolvent_apply hI x
  have hQR : T.cfc₀ f x = T.resolvent I (T.cfc₀ f (T x - I • (x : E))) := by
    conv_lhs => rw [← h]
    rw [← mul_apply_eq_comp, (commute_cfc₀_resolvent hT f hI).eq, mul_apply_eq_comp]
  have h2 := apply_resolvent hI (T.cfc₀ f (T x - I • (x : E)))
  have e : (⟨T.cfc₀ f x, cfc₀_apply_mem_domain_of_mem_domain hT f x.property⟩ : T.domain) =
      ⟨T.resolvent I (T.cfc₀ f (T x - I • (x : E))), resolvent_mem_domain hI _⟩ :=
    Subtype.ext hQR
  rw [e, eq_add_of_sub_eq h2, ← hQR, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
    sub_add_cancel]

/-- `f(T) = (T - i)⁻¹ g(T)` with `g t = (t - i) f(t)`, if `t ↦ t f(t)` vanishes at infinity. -/
private theorem cfc₀_eq_resolvent_mul (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (hf1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * f t) (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) :
    T.cfc₀ f = T.resolvent I * T.cfc₀ (fun t ↦ (t : ℂ) * f t - I * f t) := by
  have hne : ∀ t : ℝ, (t : ℂ) - I ≠ 0 := fun t h ↦ by simpa using congrArg Complex.im h
  have hf2 : f = (fun t : ℝ ↦ ((t : ℂ) - I)⁻¹) * (fun t : ℝ ↦ (t : ℂ) * f t - I * f t) := by
    funext t
    rw [Pi.mul_apply, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ (hne t), one_mul]
  have hc : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) - I)⁻¹) T.realSpectrum :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) - I).continuousOn.inv₀ fun t _ ↦ hne t
  have hg : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * f t - I * f t) T.realSpectrum :=
    (continuous_ofReal.continuousOn.mul hf).sub (continuousOn_const.mul hf)
  have hg0 : Tendsto (fun t : ℝ ↦ (t : ℂ) * f t - I * f t) (cocompact ℝ ⊓ 𝓟 T.realSpectrum)
      (𝓝 0) := by
    simpa using hf1.sub (hf0.const_mul I)
  conv_lhs => rw [hf2]
  rw [cfc₀_mul hT hc ((Complex.tendsto_inv_ofReal_sub_cocompact I).mono_left inf_le_left) hg hg0,
    cfc₀_resolvent hT (I_mem_resolventSet hT)]

/-- If also `t ↦ t f(t)` vanishes at infinity along the spectrum, then `f(T)` maps into the domain
of `T`. -/
theorem cfc₀_apply_mem_domain (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (hf1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * f t) (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0)) (x : E) :
    T.cfc₀ f x ∈ T.domain := by
  rw [cfc₀_eq_resolvent_mul hT hf hf0 hf1, mul_apply_eq_comp]
  exact resolvent_mem_domain (I_mem_resolventSet hT) _

/-- If also `t ↦ t f(t)` vanishes at infinity along the spectrum, then `T f(T) = g(T)` with
`g t = t f(t)`. -/
theorem apply_cfc₀_apply_eq (hT : IsSelfAdjoint T) (hf : ContinuousOn f T.realSpectrum)
    (hf0 : Tendsto f (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (hf1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * f t) (cocompact ℝ ⊓ 𝓟 T.realSpectrum) (𝓝 0))
    (x : E) :
    T ⟨T.cfc₀ f x, cfc₀_apply_mem_domain hT hf hf0 hf1 x⟩ =
      T.cfc₀ (fun t ↦ (t : ℂ) * f t) x := by
  have hI := I_mem_resolventSet hT
  have h1 := cfc₀_eq_resolvent_mul hT hf hf0 hf1
  set g := fun t : ℝ ↦ (t : ℂ) * f t - I * f t
  have e : (⟨T.cfc₀ f x, cfc₀_apply_mem_domain hT hf hf0 hf1 x⟩ : T.domain) =
      ⟨T.resolvent I (T.cfc₀ g x), resolvent_mem_domain hI _⟩ :=
    Subtype.ext (show T.cfc₀ f x = T.resolvent I (T.cfc₀ g x) by rw [h1, mul_apply_eq_comp])
  have h2 := apply_resolvent hI (T.cfc₀ g x)
  have h3 : T.cfc₀ g = T.cfc₀ (fun t ↦ (t : ℂ) * f t) - I • T.cfc₀ f := by
    rw [← cfc₀_smul hT hf hf0 I]
    exact cfc₀_sub hT (continuous_ofReal.continuousOn.mul hf) hf1 (continuousOn_const.mul hf)
      (by simpa using hf0.const_mul I)
  have h4 : T.resolvent I (T.cfc₀ g x) = T.cfc₀ f x := by rw [h1, mul_apply_eq_comp]
  rw [e, eq_add_of_sub_eq h2, h4, h3, _root_.sub_apply, _root_.smul_apply, sub_add_cancel]

/-! ### Spectral projections -/

/-- The spectral projection `1_Ω(T)` of a self-adjoint operator `T` for the part of the spectrum in
`Ω`. It is meaningful if `Ω ∩ σ(T)` is compact and relatively open in `σ(T)`; otherwise it has a
junk value. -/
def spectralProjection (T : E →ₗ.[ℂ] E) (Ω : Set ℝ) : E →L[ℂ] E :=
  T.cfc₀ (Ω.indicator 1)

variable {Ω Ω₁ Ω₂ : Set ℝ}

/-- Spectral projections are orthogonal projections. -/
theorem isStarProjection_spectralProjection (T : E →ₗ.[ℂ] E) (Ω : Set ℝ) :
    IsStarProjection (T.spectralProjection Ω) := by
  have hg01 : ∀ w, cfc₀Fun (Ω.indicator (1 : ℝ → ℂ)) w = 0 ∨
      cfc₀Fun (Ω.indicator (1 : ℝ → ℂ)) w = 1 := by
    intro w
    by_cases hw : w = 0
    · left
      rw [hw, cfc₀Fun_zero]
    · rw [cfc₀Fun_of_ne_zero _ hw]
      by_cases ht : (I + w⁻¹).re ∈ Ω
      · exact Or.inr (by rw [Set.indicator_of_mem ht, Pi.one_apply])
      · exact Or.inl (Set.indicator_of_notMem ht _)
  set g := cfc₀Fun (Ω.indicator (1 : ℝ → ℂ))
  have hg : ∀ w, g w * g w = g w := fun w ↦ by
    rcases hg01 w with h | h <;> simp [h]
  have hgs : ∀ w, star (g w) = g w := fun w ↦ by
    rcases hg01 w with h | h <;> simp [h]
  refine (isStarProjection_iff _).2 ⟨?_, ?_⟩
  · change cfc g (T.resolvent I) * cfc g (T.resolvent I) = cfc g (T.resolvent I)
    by_cases hc : ContinuousOn g (_root_.spectrum ℂ (T.resolvent I))
    · rw [← cfc_mul _ _ _ hc hc]
      simp only [hg]
    · rw [cfc_apply_of_not_continuousOn _ hc, zero_mul]
  · change star (cfc g (T.resolvent I)) = cfc g (T.resolvent I)
    rw [← cfc_star]
    simp only [hgs]

/-- The spectral projection for the empty set vanishes. -/
@[simp]
theorem spectralProjection_empty (T : E →ₗ.[ℂ] E) : T.spectralProjection ∅ = 0 := by
  rw [spectralProjection, Set.indicator_empty]
  exact cfc₀_zero T

/-- The spectral projection is `f(T)` for every function `f` which is `1` on `Ω ∩ σ(T)` and `0`
on `σ(T) \ Ω`. -/
theorem spectralProjection_eq_cfc₀ (hT : IsSelfAdjoint T) (h1 : ∀ t ∈ Ω ∩ T.realSpectrum, f t = 1)
    (h0 : ∀ t ∈ T.realSpectrum \ Ω, f t = 0) : T.spectralProjection Ω = T.cfc₀ f := by
  refine cfc₀_congr hT fun t ht ↦ ?_
  by_cases htΩ : t ∈ Ω
  · rw [Set.indicator_of_mem htΩ, Pi.one_apply, h1 t ⟨htΩ, ht⟩]
  · rw [Set.indicator_of_notMem htΩ, h0 t ⟨ht, htΩ⟩]

/-- The range of the spectral projection for a compact and relatively open part of the spectrum
is contained in the domain of `T`. -/
theorem spectralProjection_apply_mem_domain (hT : IsSelfAdjoint T)
    (hK : IsCompact (Ω ∩ T.realSpectrum))
    (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω ∩ T.realSpectrum) (x : E) :
    T.spectralProjection Ω x ∈ T.domain :=
  cfc₀_apply_mem_domain hT (continuousOn_indicator_one hK hO) (tendsto_indicator_one hK)
    (tendsto_mul_indicator_one hK) x

/-- On the range of the spectral projection for a compact and relatively open part of the
spectrum, `T` acts as the bounded operator `g(T)` with `g t = t 1_Ω(t)`. -/
theorem apply_spectralProjection_apply_eq (hT : IsSelfAdjoint T)
    (hK : IsCompact (Ω ∩ T.realSpectrum))
    (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω ∩ T.realSpectrum) (x : E) :
    T ⟨T.spectralProjection Ω x, spectralProjection_apply_mem_domain hT hK hO x⟩ =
      T.cfc₀ (fun t ↦ (t : ℂ) * Ω.indicator 1 t) x :=
  apply_cfc₀_apply_eq hT (continuousOn_indicator_one hK hO) (tendsto_indicator_one hK)
    (tendsto_mul_indicator_one hK) x

/-- Spectral projections map the domain of `T` into itself. -/
theorem spectralProjection_apply_mem_domain_of_mem_domain (hT : IsSelfAdjoint T) (Ω : Set ℝ)
    {x : E} (hx : x ∈ T.domain) : T.spectralProjection Ω x ∈ T.domain :=
  cfc₀_apply_mem_domain_of_mem_domain hT _ hx

/-- Spectral projections commute with `T`. -/
theorem apply_spectralProjection_apply (hT : IsSelfAdjoint T) (Ω : Set ℝ) (x : T.domain) :
    T ⟨T.spectralProjection Ω x, spectralProjection_apply_mem_domain_of_mem_domain hT Ω
      x.property⟩ = T.spectralProjection Ω (T x) :=
  apply_cfc₀_apply hT _ x

/-- Spectral projections commute with the resolvents of `T`. -/
theorem commute_spectralProjection_resolvent (hT : IsSelfAdjoint T) (Ω : Set ℝ) {z : ℂ}
    (hz : z ∈ T.resolventSet) : Commute (T.spectralProjection Ω) (T.resolvent z) :=
  commute_cfc₀_resolvent hT _ hz

/-- Spectral projections commute with each other. -/
theorem commute_spectralProjection (T : E →ₗ.[ℂ] E) (Ω₁ Ω₂ : Set ℝ) :
    Commute (T.spectralProjection Ω₁) (T.spectralProjection Ω₂) :=
  commute_cfc₀ T _ _

/-- The spectral projection acts on an eigenvector of `T` with eigenvalue `μ` as multiplication by
`1_Ω(μ)`. -/
theorem spectralProjection_apply_of_mem_eigenspace (hT : IsSelfAdjoint T)
    (hK : IsCompact (Ω ∩ T.realSpectrum))
    (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω ∩ T.realSpectrum) {μ : ℝ} {x : E}
    (hx : x ∈ T.eigenspace (μ : ℂ)) :
    T.spectralProjection Ω x = Ω.indicator (1 : ℝ → ℂ) μ • x :=
  cfc₀_apply_of_mem_eigenspace hT (continuousOn_indicator_one hK hO) (tendsto_indicator_one hK) hx

/-- The range of the spectral projection for an isolated point `μ` of the spectrum (or a point
`μ` which does not lie in the spectrum) is the eigenspace of `μ`. -/
theorem range_spectralProjection_singleton (hT : IsSelfAdjoint T) {μ : ℝ}
    (hμ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = {μ} ∩ T.realSpectrum) :
    (T.spectralProjection {μ}).range = T.eigenspace (μ : ℂ) := by
  have hK : IsCompact ({μ} ∩ T.realSpectrum) :=
    isCompact_singleton.inter_right isClosed_realSpectrum
  have hc := continuousOn_indicator_one hK hμ
  have h0 := tendsto_indicator_one (T := T) hK
  have hmul : (fun t : ℝ ↦ (t : ℂ) * ({μ} : Set ℝ).indicator 1 t) =
      (μ : ℂ) • ({μ} : Set ℝ).indicator 1 := by
    funext t
    by_cases ht : t = μ
    · simp [ht]
    · rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem (show t ∉ ({μ} : Set ℝ) from ht),
        mul_zero, mul_zero]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨spectralProjection_apply_mem_domain hT hK hμ y, ?_⟩
    change T ⟨T.spectralProjection {μ} y, spectralProjection_apply_mem_domain hT hK hμ y⟩ =
      (μ : ℂ) • T.spectralProjection {μ} y
    rw [apply_spectralProjection_apply_eq hT hK hμ y, hmul, cfc₀_smul hT hc h0]
    rfl
  · intro hx
    refine ⟨x, ?_⟩
    change T.cfc₀ _ x = x
    rw [cfc₀_apply_of_mem_eigenspace hT hc h0 hx, Set.indicator_of_mem rfl, Pi.one_apply, one_smul]

/-- The spectral projection for an isolated point `μ` of the spectrum (or a point `μ` which does
not lie in the spectrum) is the orthogonal projection onto the eigenspace of `μ`. -/
theorem spectralProjection_singleton_eq_starProjection (hT : IsSelfAdjoint T) {μ : ℝ}
    (hμ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = {μ} ∩ T.realSpectrum) :
    ∃ _ : (T.eigenspace (μ : ℂ)).HasOrthogonalProjection,
      T.spectralProjection {μ} = (T.eigenspace (μ : ℂ)).starProjection := by
  have h := isStarProjection_iff_eq_starProjection_range.1
    (isStarProjection_spectralProjection T {μ})
  rwa [range_spectralProjection_singleton hT hμ] at h

/-- The spectral projection for a set which does not meet the spectrum vanishes. -/
theorem spectralProjection_eq_zero (hT : IsSelfAdjoint T) (h : Ω ∩ T.realSpectrum = ∅) :
    T.spectralProjection Ω = 0 := by
  rw [spectralProjection, cfc₀_congr hT (f' := 0) fun t ht ↦ ?_, cfc₀_zero]
  have htΩ : t ∉ Ω := fun htΩ ↦ Set.eq_empty_iff_forall_notMem.1 h t ⟨htΩ, ht⟩
  rw [Set.indicator_of_notMem htΩ, Pi.zero_apply]

/-- The spectral projection for a point which does not lie in the spectrum vanishes. -/
theorem spectralProjection_singleton_of_notMem (hT : IsSelfAdjoint T) {μ : ℝ}
    (hμ : μ ∉ T.realSpectrum) : T.spectralProjection {μ} = 0 :=
  spectralProjection_eq_zero hT (Set.singleton_inter_eq_empty.2 hμ)

/-- The spectral projection for a nonempty compact and relatively open part of the spectrum does
not vanish. -/
theorem spectralProjection_ne_zero (hT : IsSelfAdjoint T) (hK : IsCompact (Ω ∩ T.realSpectrum))
    (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω ∩ T.realSpectrum)
    (hne : (Ω ∩ T.realSpectrum).Nonempty) : T.spectralProjection Ω ≠ 0 := by
  obtain ⟨t, htΩ, ht⟩ := hne
  have hR := hT.isStarNormal_resolvent (I_mem_resolventSet hT)
  have htI : (t : ℂ) - I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hw : ((t : ℂ) - I)⁻¹ ∈ _root_.spectrum ℂ (T.resolvent I) :=
    (hT.mem_spectrum_resolvent_I_iff (inv_ne_zero htI)).2 ⟨t, ht, rfl⟩
  have hcont := continuousOn_cfc₀Fun hT (continuousOn_indicator_one hK hO)
    (tendsto_indicator_one hK)
  have h1 : (1 : ℂ) ∈ _root_.spectrum ℂ (T.spectralProjection Ω) := by
    rw [spectralProjection, cfc₀, cfc_map_spectrum _ _ hR hcont]
    refine ⟨_, hw, ?_⟩
    simp [cfc₀Fun, htI, htΩ]
  intro h
  rw [h, spectrum.mem_iff] at h1
  exact h1 (by simp)

/-- The spectral projection for a compact and relatively open part of the spectrum vanishes if and
only if this part is empty. -/
theorem spectralProjection_eq_zero_iff (hT : IsSelfAdjoint T)
    (hK : IsCompact (Ω ∩ T.realSpectrum))
    (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω ∩ T.realSpectrum) :
    T.spectralProjection Ω = 0 ↔ Ω ∩ T.realSpectrum = ∅ :=
  ⟨fun h ↦ Set.not_nonempty_iff_eq_empty.1 fun hne ↦ spectralProjection_ne_zero hT hK hO hne h,
    spectralProjection_eq_zero hT⟩

/-- An isolated point of the spectrum of a self-adjoint operator is an eigenvalue. -/
theorem hasEigenvalue_of_mem_realSpectrum (hT : IsSelfAdjoint T) {μ : ℝ}
    (hμ : μ ∈ T.realSpectrum) (hO : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = {μ} ∩ T.realSpectrum) :
    T.HasEigenvalue (μ : ℂ) := by
  have hK : IsCompact ({μ} ∩ T.realSpectrum) :=
    isCompact_singleton.inter_right isClosed_realSpectrum
  rw [HasEigenvalue, ← range_spectralProjection_singleton hT hO]
  intro h
  refine spectralProjection_ne_zero hT hK hO ⟨μ, rfl, hμ⟩ (ContinuousLinearMap.ext fun x ↦ ?_)
  have hx : T.spectralProjection {μ} x ∈ (T.spectralProjection {μ}).range := ⟨x, rfl⟩
  rw [h] at hx
  simpa using hx

/-- Spectral projections are additive. -/
theorem spectralProjection_union (hT : IsSelfAdjoint T) (hK₁ : IsCompact (Ω₁ ∩ T.realSpectrum))
    (hO₁ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₁ ∩ T.realSpectrum)
    (hK₂ : IsCompact (Ω₂ ∩ T.realSpectrum))
    (hO₂ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₂ ∩ T.realSpectrum) (hd : Disjoint Ω₁ Ω₂) :
    T.spectralProjection (Ω₁ ∪ Ω₂) = T.spectralProjection Ω₁ + T.spectralProjection Ω₂ := by
  rw [spectralProjection, Set.indicator_union_of_disjoint hd]
  exact cfc₀_add hT (continuousOn_indicator_one hK₁ hO₁) (tendsto_indicator_one hK₁)
    (continuousOn_indicator_one hK₂ hO₂) (tendsto_indicator_one hK₂)

/-- The product of two spectral projections is the spectral projection for the intersection. -/
theorem spectralProjection_mul (hT : IsSelfAdjoint T) (hK₁ : IsCompact (Ω₁ ∩ T.realSpectrum))
    (hO₁ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₁ ∩ T.realSpectrum)
    (hK₂ : IsCompact (Ω₂ ∩ T.realSpectrum))
    (hO₂ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₂ ∩ T.realSpectrum) :
    T.spectralProjection Ω₁ * T.spectralProjection Ω₂ = T.spectralProjection (Ω₁ ∩ Ω₂) := by
  rw [spectralProjection, spectralProjection, spectralProjection,
    ← cfc₀_mul hT (continuousOn_indicator_one hK₁ hO₁) (tendsto_indicator_one hK₁)
      (continuousOn_indicator_one hK₂ hO₂) (tendsto_indicator_one hK₂)]
  congr 1
  funext t
  by_cases h1 : t ∈ Ω₁ <;> by_cases h2 : t ∈ Ω₂ <;> simp [h1, h2]

/-- Monotonicity of spectral projections: if `Ω₁ ⊆ Ω₂`, then `1_{Ω₁}(T) 1_{Ω₂}(T) = 1_{Ω₁}(T)`. -/
theorem spectralProjection_mul_of_subset (hT : IsSelfAdjoint T)
    (hK₁ : IsCompact (Ω₁ ∩ T.realSpectrum))
    (hO₁ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₁ ∩ T.realSpectrum)
    (hK₂ : IsCompact (Ω₂ ∩ T.realSpectrum))
    (hO₂ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₂ ∩ T.realSpectrum) (h : Ω₁ ⊆ Ω₂) :
    T.spectralProjection Ω₁ * T.spectralProjection Ω₂ = T.spectralProjection Ω₁ := by
  rw [spectralProjection_mul hT hK₁ hO₁ hK₂ hO₂, Set.inter_eq_left.2 h]

/-- Monotonicity of spectral projections: if `Ω₁ ⊆ Ω₂`, then `1_{Ω₁}(T) ≤ 1_{Ω₂}(T)`. -/
theorem spectralProjection_le_of_subset (hT : IsSelfAdjoint T)
    (hK₁ : IsCompact (Ω₁ ∩ T.realSpectrum))
    (hO₁ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₁ ∩ T.realSpectrum)
    (hK₂ : IsCompact (Ω₂ ∩ T.realSpectrum))
    (hO₂ : ∃ O, IsOpen O ∧ O ∩ T.realSpectrum = Ω₂ ∩ T.realSpectrum) (h : Ω₁ ⊆ Ω₂) :
    T.spectralProjection Ω₁ ≤ T.spectralProjection Ω₂ := by
  rw [ContinuousLinearMap.le_def, spectralProjection, spectralProjection,
    ← cfc₀_sub hT (continuousOn_indicator_one hK₂ hO₂) (tendsto_indicator_one hK₂)
      (continuousOn_indicator_one hK₁ hO₁) (tendsto_indicator_one hK₁)]
  have e : Ω₂.indicator (1 : ℝ → ℂ) - Ω₁.indicator 1 =
      fun t ↦ (((Ω₂ \ Ω₁).indicator (1 : ℝ → ℝ) t : ℝ) : ℂ) := by
    funext t
    by_cases h1 : t ∈ Ω₁
    · simp [h1, h h1]
    · by_cases h2 : t ∈ Ω₂ <;> simp [h1, h2]
  rw [e]
  exact isPositive_cfc₀ hT fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t

/-- Spectral projections are invariant under unitary equivalence. -/
theorem spectralProjection_conj (hT : IsSelfAdjoint T) (U : E ≃ₗᵢ[ℂ] F) (Ω : Set ℝ) :
    (T.conj U).spectralProjection Ω =
      (U : E →L[ℂ] F) ∘L T.spectralProjection Ω ∘L (U.symm : F →L[ℂ] E) :=
  cfc₀_conj hT U _

end Hilbert

end LinearPMap
