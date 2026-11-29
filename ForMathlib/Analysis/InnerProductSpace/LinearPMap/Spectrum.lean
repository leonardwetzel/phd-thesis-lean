/-
Copyright (c) 2026 Leonard Wetzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Wetzel
-/
module

public import Mathlib

/-!
# Spectrum and resolvent of unbounded operators

For a partially defined linear operator `T : E →ₗ.[𝕜] E` on a normed space `E` (an unbounded
operator) we define the resolvent set, the resolvent, the spectrum, eigenspaces and eigenvalues,
and the discrete and the essential spectrum, and we prove their basic properties. For self-adjoint
operators on a complex Hilbert space we show that every non-real number lies in the resolvent set,
with `‖(T - z)⁻¹‖ ≤ |Im z|⁻¹`, and we prove that all these notions are invariant under unitary
equivalence.

This is the first layer of the theory of unbounded operators which is needed for the Landau
Hamiltonian, a self-adjoint operator on `L²(ℝ²)` whose spectrum consists of the Landau levels.

## Main definitions

* `LinearPMap.HasResolvent T z R`: the bounded operator `R` is a two-sided inverse of `T - z`.
* `LinearPMap.resolventSet T`: the set of all `z` such that `T - z` is a bijection from the domain
  of `T` onto `E` with bounded inverse.
* `LinearPMap.resolvent T z`: the resolvent `(T - z)⁻¹`, and `0` outside the resolvent set.
* `LinearPMap.spectrum T`: the complement of the resolvent set.
* `LinearPMap.eigenspace T μ`, `LinearPMap.HasEigenvalue T μ`: eigenspaces and eigenvalues.
* `LinearPMap.discreteSpectrum T`: the isolated points of the spectrum which are eigenvalues of
  finite multiplicity.
* `LinearPMap.essentialSpectrum T`: the spectrum without the discrete spectrum.
* `LinearPMap.conj T U`: the operator `U T U⁻¹` with domain `U '' T.domain`, for a linear isometric
  equivalence `U`.
* `LinearPMap.IsSymmetric T`: `⟪T x, y⟫ = ⟪x, T y⟫` for all `x` and `y` in the domain of `T`.

## Main statements

* `LinearPMap.HasResolvent.isClosed`: an operator with nonempty resolvent set is closed.
* `LinearPMap.mem_resolventSet_iff_surjective_and_exists_le`: `z` lies in the resolvent set iff
  `T - z` is surjective and bounded below.
* `LinearPMap.mem_resolventSet_iff_isClosed_and_bijective`: on a Banach space, `z` lies in the
  resolvent set of `T` if and only if `T` is closed and `T - z` is bijective.
* `LinearPMap.resolvent_sub_resolvent`: the resolvent identity.
* `LinearPMap.isOpen_resolventSet`, `LinearPMap.analyticOnNhd_resolvent`: the resolvent set is
  open and the resolvent is analytic on it.
* `ContinuousLinearMap.spectrum_toPMap_top`: for bounded operators the spectrum agrees with
  `spectrum 𝕜 A`.
* `IsSelfAdjoint.mem_resolventSet_of_im_ne_zero`, `IsSelfAdjoint.norm_resolvent_le`,
  `IsSelfAdjoint.spectrum_subset_setOf_im_eq_zero`: the spectrum of a self-adjoint operator is
  real, and `‖(T - z)⁻¹‖ ≤ |Im z|⁻¹`.
* `IsSelfAdjoint.mem_resolventSet_iff_exists_le`: for a self-adjoint operator, `z` lies in the
  resolvent set if and only if `T - z` is bounded below.
* `LinearPMap.IsSymmetric.conj_eq_of_mem_eigenspace`,
  `LinearPMap.IsSymmetric.orthogonalFamily_eigenspaces`: eigenvalues of symmetric (in particular,
  of self-adjoint) operators are real and their eigenspaces are mutually orthogonal.
* `LinearPMap.adjoint_conj`, `IsSelfAdjoint.conj`, `LinearPMap.spectrum_conj`,
  `LinearPMap.eigenspace_conj`, `LinearPMap.essentialSpectrum_conj`: invariance under unitary
  equivalence.
* `IsSelfAdjoint.eq_of_isSymmetric_of_le`: a self-adjoint operator has no proper symmetric
  extension.

## Implementation notes

The resolvent is `(T - z)⁻¹`. This differs by a sign from `resolvent a z = (z - a)⁻¹` for elements
of Banach algebras, see `ContinuousLinearMap.resolvent_toPMap_top`.

The essential spectrum is defined as the complement of the discrete spectrum in the spectrum. This
is the standard definition for self-adjoint operators, for which it agrees with the other common
definitions (for instance, by Weyl sequences). For operators which are not self-adjoint several
inequivalent definitions of the essential spectrum are in use.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

/-! ### Eigenspaces and eigenvalues -/

section Eigenspace

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- The eigenspace of a partially defined linear operator `T` for `μ`: the submodule of all `x`
in the domain of `T` with `T x = μ • x`. -/
def eigenspace (T : E →ₗ.[R] E) (μ : R) : Submodule R E where
  carrier := {x | ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = μ • x}
  add_mem' := by
    rintro x y ⟨hx, hTx⟩ ⟨hy, hTy⟩
    refine ⟨T.domain.add_mem hx hy, ?_⟩
    rw [smul_add, ← hTx, ← hTy]
    exact T.map_add ⟨x, hx⟩ ⟨y, hy⟩
  zero_mem' := ⟨T.domain.zero_mem, by rw [smul_zero]; exact T.map_zero⟩
  smul_mem' := by
    rintro c x ⟨hx, hTx⟩
    refine ⟨T.domain.smul_mem c hx, ?_⟩
    rw [smul_comm, ← hTx]
    exact T.map_smul c ⟨x, hx⟩

/-- `μ` is an eigenvalue of `T` if the eigenspace of `T` for `μ` is nontrivial. -/
def HasEigenvalue (T : E →ₗ.[R] E) (μ : R) : Prop :=
  T.eigenspace μ ≠ ⊥

variable {T : E →ₗ.[R] E} {μ : R}

/-- Membership in an eigenspace. -/
theorem mem_eigenspace_iff {x : E} :
    x ∈ T.eigenspace μ ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = μ • x :=
  Iff.rfl

/-- An element `x` of the domain lies in the eigenspace for `μ` iff `T x = μ • x`. -/
theorem coe_mem_eigenspace_iff {x : T.domain} :
    (x : E) ∈ T.eigenspace μ ↔ T x = μ • (x : E) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.property, h⟩⟩

/-- `x` lies in the eigenspace for `μ` iff `(x, μ • x)` lies in the graph of `T`. -/
theorem mem_eigenspace_iff_mem_graph {x : E} : x ∈ T.eigenspace μ ↔ (x, μ • x) ∈ T.graph :=
  ⟨fun ⟨hx, hTx⟩ ↦ (image_iff hx).1 hTx.symm,
    fun h ↦ ⟨mem_domain_of_mem_graph h, ((image_iff _).2 h).symm⟩⟩

/-- Eigenspaces are contained in the domain. -/
theorem eigenspace_le_domain : T.eigenspace μ ≤ T.domain :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- `μ` is an eigenvalue iff there is a nonzero `x` in the domain with `T x = μ • x`. -/
theorem hasEigenvalue_iff :
    T.HasEigenvalue μ ↔ ∃ x : T.domain, (x : E) ≠ 0 ∧ T x = μ • (x : E) := by
  rw [HasEigenvalue, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, ⟨hx, hTx⟩, hx0⟩
    exact ⟨⟨x, hx⟩, hx0, hTx⟩
  · rintro ⟨x, hx0, hTx⟩
    exact ⟨x, ⟨x.property, hTx⟩, hx0⟩

/-- For a linear map defined everywhere, the eigenspaces agree with `Module.End.eigenspace`. -/
theorem _root_.LinearMap.eigenspace_toPMap_top (f : E →ₗ[R] E) (μ : R) :
    (f.toPMap ⊤).eigenspace μ = Module.End.eigenspace f μ := by
  ext x
  rw [Module.End.mem_eigenspace_iff, mem_eigenspace_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Submodule.mem_top, h⟩⟩

end Eigenspace

/-! ### Resolvent set, resolvent and spectrum -/

section Banach

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- `T.HasResolvent z R` states that the bounded operator `R` is the resolvent `(T - z)⁻¹` of `T`
at `z`: it maps `E` into the domain of `T` and it is a two-sided inverse of
`T - z : T.domain → E`. -/
structure HasResolvent (T : E →ₗ.[𝕜] E) (z : 𝕜) (R : E →L[𝕜] E) : Prop where
  /-- The resolvent maps `E` into the domain of `T`. -/
  mem_domain (y : E) : R y ∈ T.domain
  /-- The resolvent is a right inverse of `T - z`. -/
  right_inv (y : E) : T ⟨R y, mem_domain y⟩ - z • R y = y
  /-- The resolvent is a left inverse of `T - z`. -/
  left_inv (x : T.domain) : R (T x - z • (x : E)) = x

/-- The resolvent set of `T`: the set of all `z` such that `T - z` is a bijection from the domain
of `T` onto `E` whose inverse is bounded. -/
def resolventSet (T : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {z | ∃ R : E →L[𝕜] E, T.HasResolvent z R}

/-- The spectrum of `T`, the complement of the resolvent set. -/
def spectrum (T : E →ₗ.[𝕜] E) : Set 𝕜 :=
  T.resolventSetᶜ

open Classical in
/-- The resolvent `(T - z)⁻¹` of `T` at `z` as a bounded operator; it is `0` if `z` does not lie in
the resolvent set. Note the sign convention: for elements `a` of a Banach algebra, mathlib's
`resolvent a z` is `(z - a)⁻¹`. -/
def resolvent (T : E →ₗ.[𝕜] E) (z : 𝕜) : E →L[𝕜] E :=
  if h : z ∈ T.resolventSet then Classical.choose h else 0

/-- The discrete spectrum of `T`: the eigenvalues of finite multiplicity which are isolated points
of the spectrum. Here the multiplicity of an eigenvalue is the dimension of its eigenspace, and
every eigenvalue lies in the spectrum, see `HasEigenvalue.mem_spectrum`. -/
def discreteSpectrum (T : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {μ | T.HasEigenvalue μ ∧ FiniteDimensional 𝕜 (T.eigenspace μ) ∧
    ∀ᶠ z in 𝓝[≠] μ, z ∈ T.resolventSet}

/-- The essential spectrum of `T`: the spectrum without the discrete spectrum. For self-adjoint
operators this is the usual essential spectrum. -/
def essentialSpectrum (T : E →ₗ.[𝕜] E) : Set 𝕜 :=
  T.spectrum \ T.discreteSpectrum

variable {T : E →ₗ.[𝕜] E} {z z₀ w μ : 𝕜} {R R' : E →L[𝕜] E}

/-- Membership in the resolvent set. -/
theorem mem_resolventSet_iff : z ∈ T.resolventSet ↔ ∃ R, T.HasResolvent z R :=
  Iff.rfl

/-- Membership in the spectrum. -/
theorem mem_spectrum_iff : z ∈ T.spectrum ↔ z ∉ T.resolventSet :=
  Iff.rfl

/-- A point is not in the spectrum iff it lies in the resolvent set. -/
theorem notMem_spectrum_iff : z ∉ T.spectrum ↔ z ∈ T.resolventSet :=
  not_not

/-- A point at which `T` has a resolvent lies in the resolvent set. -/
theorem HasResolvent.mem_resolventSet (h : T.HasResolvent z R) : z ∈ T.resolventSet :=
  ⟨R, h⟩

/-- A point at which `T` has a resolvent does not lie in the spectrum. -/
theorem HasResolvent.notMem_spectrum (h : T.HasResolvent z R) : z ∉ T.spectrum :=
  notMem_spectrum_iff.2 h.mem_resolventSet

/-- The resolvent solves the equation `(T - z) x = y`: if `T x - z • x = y`, then `R y = x`. -/
theorem HasResolvent.apply_eq_of_sub_smul_eq (h : T.HasResolvent z R) {x : T.domain} {y : E}
    (hxy : T x - z • (x : E) = y) : R y = x := by
  rw [← hxy]
  exact h.left_inv x

/-- If `T` has a resolvent at `z`, then `T - z` is injective. -/
theorem HasResolvent.injective (h : T.HasResolvent z R) :
    Function.Injective fun x : T.domain ↦ T x - z • (x : E) := fun x x' hxx' ↦
  Subtype.ext ((h.left_inv x).symm.trans ((congrArg R hxx').trans (h.left_inv x')))

/-- If `T` has a resolvent at `z`, then `T - z` is surjective. -/
theorem HasResolvent.surjective (h : T.HasResolvent z R) :
    Function.Surjective fun x : T.domain ↦ T x - z • (x : E) := fun y ↦
  ⟨⟨R y, h.mem_domain y⟩, h.right_inv y⟩

/-- The resolvent is unique. -/
theorem HasResolvent.unique (h : T.HasResolvent z R) (h' : T.HasResolvent z R') : R = R' :=
  ContinuousLinearMap.ext fun y ↦
    h.apply_eq_of_sub_smul_eq (x := ⟨R' y, h'.mem_domain y⟩) (h'.right_inv y)

/-- A characterization of the resolvent in terms of the graph of `T`, which avoids dependent
types: `R` is the resolvent of `T` at `z` if and only if the graph of `T` consists of the pairs
`(x, y)` with `R (y - z • x) = x`. -/
theorem hasResolvent_iff_graph :
    T.HasResolvent z R ↔ ∀ p : E × E, p ∈ T.graph ↔ R (p.2 - z • p.1) = p.1 := by
  constructor
  · intro h p
    rw [mem_graph_iff]
    constructor
    · rintro ⟨x, hx1, hx2⟩
      rw [← hx1, ← hx2]
      exact h.left_inv x
    · intro hp
      have hmem : p.1 ∈ T.domain := hp ▸ h.mem_domain _
      refine ⟨⟨p.1, hmem⟩, rfl, ?_⟩
      have h1 := h.right_inv (p.2 - z • p.1)
      have h2 : (⟨R (p.2 - z • p.1), h.mem_domain _⟩ : T.domain) = ⟨p.1, hmem⟩ := Subtype.ext hp
      rw [h2, hp] at h1
      exact sub_left_injective h1
  · intro h
    have hgraph : ∀ y, (R y, y + z • R y) ∈ T.graph := fun y ↦ by
      rw [h]
      simp
    refine ⟨fun y ↦ mem_domain_of_mem_graph (hgraph y), fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [← (image_iff _).2 (hgraph y), add_sub_cancel_right]
    · simpa using (h ((x : E), T x)).1 (T.mem_graph x)

/-- On the resolvent set, `T.resolvent z` is the resolvent of `T` at `z`. -/
theorem hasResolvent_resolvent (hz : z ∈ T.resolventSet) : T.HasResolvent z (T.resolvent z) := by
  rw [resolvent, dite_eq_left hz]
  exact Classical.choose_spec hz

/-- If `R` is the resolvent of `T` at `z`, then `T.resolvent z = R`. -/
theorem HasResolvent.resolvent_eq (h : T.HasResolvent z R) : T.resolvent z = R :=
  (hasResolvent_resolvent h.mem_resolventSet).unique h

/-- The resolvent vanishes on the spectrum (junk value). -/
theorem resolvent_eq_zero (hz : z ∈ T.spectrum) : T.resolvent z = 0 := by
  rw [resolvent, dite_eq_right (show z ∉ T.resolventSet from hz)]

/-- The resolvent maps into the domain of `T`. -/
theorem resolvent_mem_domain (hz : z ∈ T.resolventSet) (y : E) : T.resolvent z y ∈ T.domain :=
  (hasResolvent_resolvent hz).mem_domain y

/-- The resolvent is a right inverse of `T - z`: `(T - z) R(z) y = y`. -/
theorem apply_resolvent (hz : z ∈ T.resolventSet) (y : E) :
    T ⟨T.resolvent z y, resolvent_mem_domain hz y⟩ - z • T.resolvent z y = y :=
  (hasResolvent_resolvent hz).right_inv y

/-- The resolvent is a left inverse of `T - z`: `R(z) (T - z) x = x` for `x` in the domain. -/
theorem resolvent_apply (hz : z ∈ T.resolventSet) (x : T.domain) :
    T.resolvent z (T x - z • (x : E)) = x :=
  (hasResolvent_resolvent hz).left_inv x

/-- An operator with a bounded resolvent at some point is closed. -/
theorem HasResolvent.isClosed (h : T.HasResolvent z R) : T.IsClosed := by
  have hgraph : (T.graph : Set (E × E)) = {p | R (p.2 - z • p.1) = p.1} := by
    ext p
    exact hasResolvent_iff_graph.1 h p
  rw [LinearPMap.IsClosed, hgraph]
  exact isClosed_eq (by fun_prop) continuous_fst

/-- An operator with nonempty resolvent set is closed. -/
theorem isClosed_of_mem_resolventSet (hz : z ∈ T.resolventSet) : T.IsClosed :=
  (hasResolvent_resolvent hz).isClosed

/-- If `T - z` is bijective, then it has a linear inverse. -/
private theorem exists_linearInverse
    (hbij : Function.Bijective fun x : T.domain ↦ T x - z • (x : E)) :
    ∃ R₀ : E →ₗ[𝕜] E, ∃ hR₀ : ∀ y, R₀ y ∈ T.domain,
      (∀ y, T ⟨R₀ y, hR₀ y⟩ - z • R₀ y = y) ∧ ∀ x : T.domain, R₀ (T x - z • (x : E)) = x := by
  let L : T.domain →ₗ[𝕜] E := T.toFun - z • T.domain.subtype
  let e := LinearEquiv.ofBijective L hbij
  refine ⟨T.domain.subtype ∘ₗ e.symm.toLinearMap, fun y ↦ (e.symm y).property, fun y ↦ ?_,
    fun x ↦ ?_⟩
  · exact e.apply_symm_apply y
  · exact congrArg Subtype.val (e.symm_apply_apply x)

/-- If `T - z` is surjective and bounded below, `‖x‖ ≤ C * ‖T x - z • x‖`, then `z` lies in the
resolvent set and the norm of the resolvent is at most `C`. -/
theorem exists_hasResolvent_of_surjective {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖)
    (hsurj : Function.Surjective fun x : T.domain ↦ T x - z • (x : E)) :
    ∃ R : E →L[𝕜] E, T.HasResolvent z R ∧ ‖R‖ ≤ C := by
  let L : T.domain →ₗ[𝕜] E := T.toFun - z • T.domain.subtype
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := hle x
    change ‖(x : E)‖ ≤ C * ‖L x‖ at h
    rw [hx, norm_zero, mul_zero, norm_le_zero_iff] at h
    exact Subtype.ext h
  obtain ⟨R₀, hR₀, hright, hleft⟩ := exists_linearInverse ⟨hinj, hsurj⟩
  have hbound : ∀ y, ‖R₀ y‖ ≤ C * ‖y‖ := fun y ↦ by
    have h := hle ⟨R₀ y, hR₀ y⟩
    change ‖R₀ y‖ ≤ C * ‖T ⟨R₀ y, hR₀ y⟩ - z • R₀ y‖ at h
    rwa [hright y] at h
  exact ⟨R₀.mkContinuous C hbound, ⟨hR₀, hright, hleft⟩, R₀.mkContinuous_norm_le hC hbound⟩

/-- If `T - z` is surjective and bounded below, `‖x‖ ≤ C * ‖T x - z • x‖`, then `z` lies in the
resolvent set. -/
theorem mem_resolventSet_of_surjective {C : ℝ}
    (hle : ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖)
    (hsurj : Function.Surjective fun x : T.domain ↦ T x - z • (x : E)) :
    z ∈ T.resolventSet := by
  have hle' : ∀ x : T.domain, ‖(x : E)‖ ≤ max C 0 * ‖T x - z • (x : E)‖ := fun x ↦
    (hle x).trans (by gcongr; exact le_max_left _ _)
  obtain ⟨R, hR, -⟩ := exists_hasResolvent_of_surjective (le_max_right C 0) hle' hsurj
  exact hR.mem_resolventSet

/-- `z` lies in the resolvent set of `T` if and only if `T - z` is surjective and bounded below,
i.e., a bijection from the domain of `T` onto `E` with bounded inverse. -/
theorem mem_resolventSet_iff_surjective_and_exists_le :
    z ∈ T.resolventSet ↔ Function.Surjective (fun x : T.domain ↦ T x - z • (x : E)) ∧
      ∃ C : ℝ, ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖ := by
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨hR.surjective, ‖R‖, fun x ↦ ?_⟩,
    fun ⟨hsurj, C, hle⟩ ↦ mem_resolventSet_of_surjective hle hsurj⟩
  calc ‖(x : E)‖ = ‖R (T x - z • (x : E))‖ := by rw [hR.left_inv x]
    _ ≤ ‖R‖ * ‖T x - z • (x : E)‖ := R.le_opNorm _

/-- A bound `‖x‖ ≤ C * ‖T x - z • x‖` gives the bound `C` for the norm of the resolvent. -/
theorem norm_resolvent_le_of_le (hz : z ∈ T.resolventSet) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖) : ‖T.resolvent z‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  have h := hle ⟨T.resolvent z y, resolvent_mem_domain hz y⟩
  change ‖T.resolvent z y‖ ≤ C * ‖T ⟨T.resolvent z y, resolvent_mem_domain hz y⟩ -
    z • T.resolvent z y‖ at h
  rwa [apply_resolvent hz] at h

/-- On a Banach space, if `T` is closed and `T - z` is bounded below, then the range of `T - z`
is closed. -/
theorem IsClosed.isClosed_range_sub_smul [CompleteSpace E] (hT : T.IsClosed) {C : ℝ}
    (hle : ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖) :
    _root_.IsClosed (Set.range fun x : T.domain ↦ T x - z • (x : E)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hlim
  choose x hx using hy
  have hdist : ∀ m n, dist (x m : E) (x n) ≤ C * dist (y m) (y n) := by
    intro m n
    rw [dist_eq_norm, dist_eq_norm, ← hx m, ← hx n]
    have h := hle (x m - x n)
    rw [map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm] at h
    exact h
  have hcauchy : CauchySeq fun n ↦ (x n : E) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ hdist p.1 p.2) ?_
    simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 hlim.cauchySeq).const_mul C
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hTx : Tendsto (fun n ↦ T (x n)) atTop (𝓝 (y₀ + z • x₀)) := by
    have h : (fun n ↦ T (x n)) = fun n ↦ y n + z • (x n : E) := by
      funext n
      rw [← hx n, sub_add_cancel]
    rw [h]
    exact hlim.add (hx₀.const_smul z)
  have hmem : (x₀, y₀ + z • x₀) ∈ T.graph :=
    _root_.IsClosed.mem_of_tendsto hT (hx₀.prodMk_nhds hTx)
      (Eventually.of_forall fun n ↦ T.mem_graph (x n))
  obtain ⟨x', hx'1, hx'2⟩ := T.mem_graph_iff.1 hmem
  refine ⟨x', ?_⟩
  simp only at hx'1 hx'2 ⊢
  rw [hx'2, hx'1, add_sub_cancel_right]

/-- On a Banach space, `z` lies in the resolvent set of `T` if and only if `T` is closed and
`T - z` is a bijection from the domain of `T` onto `E` (closed graph theorem). -/
theorem mem_resolventSet_iff_isClosed_and_bijective [CompleteSpace E] :
    z ∈ T.resolventSet ↔
      T.IsClosed ∧ Function.Bijective fun x : T.domain ↦ T x - z • (x : E) := by
  refine ⟨fun ⟨R, h⟩ ↦ ⟨h.isClosed, h.injective, h.surjective⟩, fun ⟨hT, hbij⟩ ↦ ?_⟩
  obtain ⟨R₀, hR₀, hright, hleft⟩ := exists_linearInverse hbij
  have hgraph : (R₀.graph : Set (E × E)) =
      (fun p : E × E ↦ (p.2, p.1 + z • p.2)) ⁻¹' T.graph := by
    ext ⟨y, x⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage, mem_graph_iff]
    constructor
    · rintro rfl
      exact ⟨⟨R₀ y, hR₀ y⟩, rfl, eq_add_of_sub_eq (hright y)⟩
    · rintro ⟨x', rfl, hx'⟩
      rw [← sub_eq_of_eq_add hx', hleft]
  have hcont : Continuous R₀ := R₀.continuous_of_isClosed_graph <| by
    rw [hgraph]
    exact _root_.IsClosed.preimage (by fun_prop) hT
  exact ⟨⟨R₀, hcont⟩, hR₀, hright, hleft⟩

/-- The **resolvent identity** `R(z) - R(w) = (z - w) R(z) R(w)`. -/
theorem resolvent_sub_resolvent (hz : z ∈ T.resolventSet) (hw : w ∈ T.resolventSet) :
    T.resolvent z - T.resolvent w = (z - w) • (T.resolvent z * T.resolvent w) := by
  ext y
  have hRz := hasResolvent_resolvent hz
  have hRw := hasResolvent_resolvent hw
  have key : T.resolvent z (y + (w - z) • T.resolvent w y) = T.resolvent w y := by
    apply hRz.apply_eq_of_sub_smul_eq (x := ⟨T.resolvent w y, hRw.mem_domain y⟩)
    change T ⟨T.resolvent w y, hRw.mem_domain y⟩ - z • T.resolvent w y =
      y + (w - z) • T.resolvent w y
    rw [eq_add_of_sub_eq (hRw.right_inv y), sub_smul]
    abel
  rw [_root_.map_add, _root_.map_smul] at key
  rw [_root_.sub_apply, _root_.smul_apply, mul_apply_eq_comp]
  generalize T.resolvent z (T.resolvent w y) = c at key ⊢
  rw [← key, sub_add_cancel_left, ← neg_smul, neg_sub]

/-- Resolvents at different points commute. -/
theorem resolvent_mul_comm (hz : z ∈ T.resolventSet) (hw : w ∈ T.resolventSet) :
    T.resolvent z * T.resolvent w = T.resolvent w * T.resolvent z := by
  rcases eq_or_ne z w with rfl | hzw
  · rfl
  refine (smul_right_inj (sub_ne_zero.2 hzw)).1 ?_
  rw [← resolvent_sub_resolvent hz hw, ← neg_sub (T.resolvent w) (T.resolvent z),
    resolvent_sub_resolvent hw hz, ← neg_smul, neg_sub]

/-- An auxiliary estimate for the Neumann series of the resolvent. -/
private theorem mul_norm_lt_one_of_mem_ball {R : E →L[𝕜] E}
    (hz : z ∈ Metric.ball z₀ (‖R‖ + 1)⁻¹) : ‖z - z₀‖ * ‖R‖ < 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  calc ‖z - z₀‖ * ‖R‖ ≤ ‖z - z₀‖ * (‖R‖ + 1) := by gcongr; linarith
    _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := by gcongr
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- The resolvent near a point `z₀` of the resolvent set is given by the Neumann series
`R(z) = R(z₀) (1 - (z - z₀) R(z₀))⁻¹`. -/
theorem HasResolvent.hasResolvent_of_norm_lt [CompleteSpace E] (h : T.HasResolvent z₀ R)
    (hz : ‖z - z₀‖ * ‖R‖ < 1) :
    T.HasResolvent z (R * Ring.inverse (1 - (z - z₀) • R)) := by
  set S : E →L[𝕜] E := (z - z₀) • R with hS
  have hSn : ‖S‖ < 1 := by rwa [hS, norm_smul]
  have hU : IsUnit (1 - S) := (Units.oneSub S hSn).isUnit
  set V := Ring.inverse (1 - S)
  have hV1 : ∀ y, V y - S (V y) = y := fun y ↦ by
    simpa [mul_apply_eq_comp] using congr($(Ring.mul_inverse_cancel _ hU) y)
  have hV2 : ∀ y, V (y - S y) = y := fun y ↦ by
    simpa [mul_apply_eq_comp] using congr($(Ring.inverse_mul_cancel _ hU) y)
  have hSapply : ∀ y, S y = (z - z₀) • R y := fun y ↦ rfl
  refine ⟨fun y ↦ h.mem_domain (V y), fun y ↦ ?_, fun x ↦ ?_⟩
  · change T ⟨R (V y), h.mem_domain (V y)⟩ - z • R (V y) = y
    calc T ⟨R (V y), h.mem_domain (V y)⟩ - z • R (V y)
        = (T ⟨R (V y), h.mem_domain (V y)⟩ - z₀ • R (V y)) - (z - z₀) • R (V y) := by
          rw [sub_smul]; abel
      _ = V y - S (V y) := by rw [h.right_inv (V y), hSapply]
      _ = y := hV1 y
  · change R (V (T x - z • (x : E))) = x
    have h1 : T x - z • (x : E) = (T x - z₀ • (x : E)) - S (T x - z₀ • (x : E)) := by
      rw [hSapply, h.left_inv x, sub_smul]; abel
    rw [h1, hV2, h.left_inv x]

/-- The resolvent set is open. -/
theorem isOpen_resolventSet [CompleteSpace E] : IsOpen T.resolventSet := by
  refine Metric.isOpen_iff.2 fun z₀ hz₀ ↦ ?_
  obtain ⟨R, hR⟩ := hz₀
  exact ⟨(‖R‖ + 1)⁻¹, by positivity, fun z hz ↦
    (hR.hasResolvent_of_norm_lt (mul_norm_lt_one_of_mem_ball hz)).mem_resolventSet⟩

/-- The spectrum is closed. -/
theorem isClosed_spectrum [CompleteSpace E] : _root_.IsClosed T.spectrum :=
  isOpen_resolventSet.isClosed_compl

/-- The resolvent is analytic on the resolvent set. -/
theorem analyticOnNhd_resolvent [CompleteSpace E] :
    AnalyticOnNhd 𝕜 T.resolvent T.resolventSet := by
  intro z₀ hz₀
  set R := T.resolvent z₀
  have hR := hasResolvent_resolvent hz₀
  have heq : (fun z ↦ R * Ring.inverse (1 - (z - z₀) • R)) =ᶠ[𝓝 z₀] T.resolvent := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < (‖R‖ + 1)⁻¹)] with z hz
    exact ((hR.hasResolvent_of_norm_lt (mul_norm_lt_one_of_mem_ball hz)).resolvent_eq).symm
  refine AnalyticAt.congr ?_ heq
  have h1 : AnalyticAt 𝕜 (fun z : 𝕜 ↦ 1 - (z - z₀) • R) z₀ := by fun_prop
  have h2 : AnalyticAt 𝕜 Ring.inverse (1 - (z₀ - z₀) • R) := by
    rw [sub_self, zero_smul, sub_zero]
    simpa using analyticAt_inverse (𝕜 := 𝕜) (1 : (E →L[𝕜] E)ˣ)
  exact (analyticAt_const (v := R)).mul
    (AnalyticAt.comp (g := Ring.inverse) (f := fun z : 𝕜 ↦ 1 - (z - z₀) • R) h2 h1)

/-- The resolvent is continuous on the resolvent set. -/
theorem continuousOn_resolvent [CompleteSpace E] : ContinuousOn T.resolvent T.resolventSet :=
  analyticOnNhd_resolvent.continuousOn

/-- Eigenvalues lie in the spectrum. -/
theorem HasEigenvalue.mem_spectrum (h : T.HasEigenvalue μ) : μ ∈ T.spectrum := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx0, hTx⟩ := hasEigenvalue_iff.1 h
  apply hx0
  have h1 := hR.left_inv x
  rwa [hTx, sub_self, _root_.map_zero, eq_comm] at h1

/-- Membership in the discrete spectrum. -/
theorem mem_discreteSpectrum_iff :
    μ ∈ T.discreteSpectrum ↔ T.HasEigenvalue μ ∧ FiniteDimensional 𝕜 (T.eigenspace μ) ∧
      ∀ᶠ z in 𝓝[≠] μ, z ∈ T.resolventSet :=
  Iff.rfl

/-- The discrete spectrum is contained in the spectrum. -/
theorem discreteSpectrum_subset_spectrum : T.discreteSpectrum ⊆ T.spectrum :=
  fun _ h ↦ h.1.mem_spectrum

/-- The essential spectrum is contained in the spectrum. -/
theorem essentialSpectrum_subset_spectrum : T.essentialSpectrum ⊆ T.spectrum :=
  Set.sdiff_subset

/-- The spectrum is the union of the discrete and the essential spectrum. -/
theorem discreteSpectrum_union_essentialSpectrum :
    T.discreteSpectrum ∪ T.essentialSpectrum = T.spectrum :=
  Set.union_sdiff_cancel discreteSpectrum_subset_spectrum

/-- The discrete and the essential spectrum are disjoint. -/
theorem disjoint_discreteSpectrum_essentialSpectrum :
    Disjoint T.discreteSpectrum T.essentialSpectrum :=
  Set.disjoint_sdiff_right

/-- The essential spectrum is the whole spectrum iff the discrete spectrum is empty. -/
theorem essentialSpectrum_eq_spectrum_iff :
    T.essentialSpectrum = T.spectrum ↔ T.discreteSpectrum = ∅ := by
  rw [essentialSpectrum, sdiff_eq_left, Set.disjoint_iff_inter_eq_empty,
    Set.inter_eq_right.2 discreteSpectrum_subset_spectrum]

/-- A point of the spectrum lies in the essential spectrum unless it is an eigenvalue of finite
multiplicity which is isolated in the spectrum. -/
theorem mem_essentialSpectrum_iff :
    μ ∈ T.essentialSpectrum ↔ μ ∈ T.spectrum ∧
      (T.HasEigenvalue μ → FiniteDimensional 𝕜 (T.eigenspace μ) →
        ∃ᶠ z in 𝓝[≠] μ, z ∈ T.spectrum) := by
  simp only [essentialSpectrum, discreteSpectrum, Set.mem_sdiff, Set.mem_ofPred_eq, not_and,
    Filter.not_eventually]
  rfl

end Banach

/-! ### Bounded operators -/

section Bounded

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {z : 𝕜} {R : E →L[𝕜] E}

/-- For a bounded operator `A` defined everywhere, `R` is the resolvent of `A` at `z` iff it is a
two-sided inverse of `A - z • 1`. -/
theorem _root_.ContinuousLinearMap.hasResolvent_toPMap_top_iff (A : E →L[𝕜] E) :
    (A.toPMap ⊤).HasResolvent z R ↔ (A - z • 1) * R = 1 ∧ R * (A - z • 1) = 1 := by
  constructor
  · intro h
    constructor
    · ext y
      simpa [mul_apply_eq_comp] using h.right_inv y
    · ext y
      simpa [mul_apply_eq_comp] using h.left_inv ⟨y, Submodule.mem_top⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
    · simpa [mul_apply_eq_comp] using congr($h1 y)
    · exact (by simpa [mul_apply_eq_comp] using congr($h2 (x : E)) : R (A x - z • (x : E)) = x)

/-- For a bounded operator defined everywhere, the resolvent set agrees with `resolventSet 𝕜 A`. -/
theorem _root_.ContinuousLinearMap.resolventSet_toPMap_top (A : E →L[𝕜] E) :
    (A.toPMap ⊤).resolventSet = _root_.resolventSet 𝕜 A := by
  ext z
  rw [mem_resolventSet_iff, spectrum.mem_resolventSet_iff, ← IsUnit.neg_iff, neg_sub,
    Algebra.algebraMap_eq_smul_one]
  simp_rw [ContinuousLinearMap.hasResolvent_toPMap_top_iff]
  constructor
  · rintro ⟨R, h1, h2⟩
    exact ⟨⟨A - z • 1, R, h1, h2⟩, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨↑u⁻¹, by rw [← hu, u.mul_inv], by rw [← hu, u.inv_mul]⟩

/-- For a bounded operator defined everywhere, the spectrum agrees with `spectrum 𝕜 A`. -/
theorem _root_.ContinuousLinearMap.spectrum_toPMap_top (A : E →L[𝕜] E) :
    (A.toPMap ⊤).spectrum = _root_.spectrum 𝕜 A := by
  rw [spectrum, ContinuousLinearMap.resolventSet_toPMap_top]
  rfl

/-- For a bounded operator defined everywhere, the resolvent `(A - z)⁻¹` is the negative of
`resolvent A z = (z - A)⁻¹`. -/
theorem _root_.ContinuousLinearMap.resolvent_toPMap_top (A : E →L[𝕜] E) (z : 𝕜) :
    (A.toPMap ⊤).resolvent z = -_root_.resolvent A z := by
  by_cases hz : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) z - A)
  · apply HasResolvent.resolvent_eq
    rw [ContinuousLinearMap.hasResolvent_toPMap_top_iff, _root_.resolvent,
      ← Algebra.algebraMap_eq_smul_one, ← neg_sub]
    exact ⟨by rw [neg_mul_neg, Ring.mul_inverse_cancel _ hz],
      by rw [neg_mul_neg, Ring.inverse_mul_cancel _ hz]⟩
  · rw [_root_.resolvent, Ring.inverse_non_unit _ hz, neg_zero]
    apply resolvent_eq_zero
    rw [mem_spectrum_iff, ContinuousLinearMap.resolventSet_toPMap_top]
    exact hz

end Bounded

/-! ### Unitary equivalence -/

section Conj

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The conjugate `U T U⁻¹` of `T` by a linear isometric equivalence `U`; its domain is the image
of the domain of `T` under `U`. -/
def conj (T : E →ₗ.[𝕜] E) (U : E ≃ₗᵢ[𝕜] F) : F →ₗ.[𝕜] F where
  domain := T.domain.comap (U.symm.toLinearEquiv : F →ₗ[𝕜] E)
  toFun := (U.toLinearEquiv : E →ₗ[𝕜] F) ∘ₗ T.toFun ∘ₗ
    (U.symm.toLinearEquiv : F →ₗ[𝕜] E).restrict fun _ hy ↦ hy

variable {T S : E →ₗ.[𝕜] E} {U : E ≃ₗᵢ[𝕜] F} {z μ : 𝕜} {R : E →L[𝕜] E}

/-- Membership in the domain of the conjugate. -/
@[simp]
theorem mem_conj_domain {y : F} : y ∈ (T.conj U).domain ↔ U.symm y ∈ T.domain :=
  Iff.rfl

/-- The domain of `T.conj U` is the image of the domain of `T` under `U`. -/
theorem conj_domain : (T.conj U).domain = T.domain.map (U.toLinearEquiv : E →ₗ[𝕜] F) := by
  ext y
  rw [mem_conj_domain, Submodule.mem_map_equiv]
  rfl

/-- The domain of `T.conj U` is the image of the domain of `T` under `U`. -/
theorem coe_conj_domain : ((T.conj U).domain : Set F) = U '' T.domain := by
  rw [conj_domain, Submodule.map_coe]
  rfl

/-- The conjugate acts as `U ∘ T ∘ U⁻¹`. -/
theorem conj_apply (y : (T.conj U).domain) : T.conj U y = U (T ⟨U.symm y, y.property⟩) :=
  rfl

/-- `(U T U⁻¹) (U x) = U (T x)`. -/
theorem conj_apply_mk (x : T.domain) (hx : U x ∈ (T.conj U).domain) :
    T.conj U ⟨U x, hx⟩ = U (T x) := by
  simp only [conj_apply, LinearIsometryEquiv.symm_apply_apply, Subtype.coe_eta]

/-- The graph of `T.conj U` is the image of the graph of `T` under `U × U`. -/
theorem mem_graph_conj_iff {p : F × F} :
    p ∈ (T.conj U).graph ↔ (U.symm p.1, U.symm p.2) ∈ T.graph := by
  rw [mem_graph_iff, mem_graph_iff]
  constructor
  · rintro ⟨y, hy1, hy2⟩
    refine ⟨⟨U.symm y, y.property⟩, by simp [hy1], ?_⟩
    rw [← hy2, conj_apply, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨x, hx1, hx2⟩
    dsimp only at hx1 hx2
    have hmem : p.1 ∈ (T.conj U).domain := by
      rw [mem_conj_domain, ← hx1]
      exact x.property
    refine ⟨⟨p.1, hmem⟩, rfl, ?_⟩
    have h : (⟨U.symm p.1, hmem⟩ : T.domain) = x := Subtype.ext hx1.symm
    rw [conj_apply]
    simp only [h, hx2, LinearIsometryEquiv.apply_symm_apply]

/-- Conjugation by the identity. -/
@[simp]
theorem conj_refl : T.conj (LinearIsometryEquiv.refl 𝕜 E) = T :=
  LinearPMap.ext (Submodule.ext fun _ ↦ Iff.rfl) fun _ _ _ ↦ rfl

/-- Conjugation by a composition is the composition of the conjugations. -/
theorem conj_conj (U : E ≃ₗᵢ[𝕜] F) (V : F ≃ₗᵢ[𝕜] G) :
    (T.conj U).conj V = T.conj (U.trans V) :=
  LinearPMap.ext (Submodule.ext fun _ ↦ Iff.rfl) fun _ _ _ ↦ rfl

/-- Conjugating back by `U⁻¹` gives the original operator. -/
@[simp]
theorem conj_symm_conj (U : E ≃ₗᵢ[𝕜] F) : (T.conj U).conj U.symm = T := by
  rw [conj_conj, LinearIsometryEquiv.self_trans_symm, conj_refl]

/-- Conjugating by `U⁻¹` and then by `U` gives the original operator. -/
@[simp]
theorem conj_conj_symm (S : F →ₗ.[𝕜] F) (U : E ≃ₗᵢ[𝕜] F) : (S.conj U.symm).conj U = S := by
  rw [conj_conj, LinearIsometryEquiv.symm_trans_self, conj_refl]

/-- Conjugation is monotone with respect to extension of operators. -/
theorem conj_mono (h : S ≤ T) (U : E ≃ₗᵢ[𝕜] F) : S.conj U ≤ T.conj U :=
  ⟨fun _ hy ↦ h.1 hy, fun x y hxy ↦
    congrArg U (h.2 (show U.symm (x : F) = U.symm (y : F) by rw [hxy]))⟩

/-- Conjugation preserves and reflects extension of operators. -/
theorem conj_le_conj_iff : S.conj U ≤ T.conj U ↔ S ≤ T :=
  ⟨fun h ↦ by simpa using conj_mono h U.symm, fun h ↦ conj_mono h U⟩

/-- `S ≤ U T U⁻¹` iff `U⁻¹ S U ≤ T`. -/
theorem le_conj_iff {S : F →ₗ.[𝕜] F} : S ≤ T.conj U ↔ S.conj U.symm ≤ T :=
  ⟨fun h ↦ by simpa using conj_mono h U.symm, fun h ↦ by simpa using conj_mono h U⟩

/-- Conjugation by `U` is injective. -/
theorem conj_injective (U : E ≃ₗᵢ[𝕜] F) : Function.Injective fun T : E →ₗ.[𝕜] E ↦ T.conj U :=
  fun S T h ↦ by simpa using congrArg (fun T ↦ conj T U.symm) h

/-- The conjugate of a closed operator is closed. -/
theorem isClosed_conj (hT : T.IsClosed) (U : E ≃ₗᵢ[𝕜] F) : (T.conj U).IsClosed := by
  have h : ((T.conj U).graph : Set (F × F)) =
      (fun p : F × F ↦ (U.symm p.1, U.symm p.2)) ⁻¹' T.graph := by
    ext p
    exact mem_graph_conj_iff
  rw [LinearPMap.IsClosed, h]
  exact _root_.IsClosed.preimage (by fun_prop) hT

/-- The conjugate of a densely defined operator is densely defined. -/
theorem dense_domain_conj (hT : Dense (T.domain : Set E)) (U : E ≃ₗᵢ[𝕜] F) :
    Dense ((T.conj U).domain : Set F) :=
  hT.preimage U.symm.toHomeomorph.isOpenMap

/-- The eigenspaces of `U T U⁻¹` are the images of the eigenspaces of `T` under `U`. -/
theorem eigenspace_conj (U : E ≃ₗᵢ[𝕜] F) (μ : 𝕜) :
    (T.conj U).eigenspace μ = (T.eigenspace μ).map (U.toLinearEquiv : E →ₗ[𝕜] F) := by
  ext y
  rw [Submodule.mem_map_equiv, mem_eigenspace_iff_mem_graph, mem_eigenspace_iff_mem_graph,
    mem_graph_conj_iff]
  simp only [LinearIsometryEquiv.map_smul]
  rfl

/-- The eigenvalues are invariant under unitary equivalence. -/
theorem hasEigenvalue_conj_iff : (T.conj U).HasEigenvalue μ ↔ T.HasEigenvalue μ := by
  rw [HasEigenvalue, HasEigenvalue, eigenspace_conj, Ne, Ne, Submodule.map_eq_bot_iff]

/-- The multiplicities of eigenvalues are invariant under unitary equivalence. -/
theorem finiteDimensional_eigenspace_conj_iff :
    FiniteDimensional 𝕜 ((T.conj U).eigenspace μ) ↔ FiniteDimensional 𝕜 (T.eigenspace μ) := by
  rw [eigenspace_conj]
  exact ⟨fun _ ↦ (U.toLinearEquiv.submoduleMap _).symm.finiteDimensional,
    fun _ ↦ (U.toLinearEquiv.submoduleMap _).finiteDimensional⟩

/-- If `R` is the resolvent of `T` at `z`, then `U R U⁻¹` is the resolvent of `U T U⁻¹` at `z`. -/
theorem HasResolvent.conj (h : T.HasResolvent z R) (U : E ≃ₗᵢ[𝕜] F) :
    (T.conj U).HasResolvent z ((U : E →L[𝕜] F) ∘L R ∘L (U.symm : F →L[𝕜] E)) := by
  rw [hasResolvent_iff_graph] at h ⊢
  intro q
  rw [mem_graph_conj_iff, h]
  simp only [ContinuousLinearMap.comp_apply]
  exact (U.eq_symm_apply).trans (by simp)

/-- The resolvent set is invariant under unitary equivalence. -/
@[simp]
theorem resolventSet_conj : (T.conj U).resolventSet = T.resolventSet := by
  refine Set.Subset.antisymm (fun z ⟨R, h⟩ ↦ ?_) (fun z ⟨R, h⟩ ↦ (h.conj U).mem_resolventSet)
  simpa using (h.conj U.symm).mem_resolventSet

/-- The spectrum is invariant under unitary equivalence. -/
@[simp]
theorem spectrum_conj : (T.conj U).spectrum = T.spectrum := by
  rw [spectrum, spectrum, resolventSet_conj]

/-- The resolvent of `U T U⁻¹` is `U R(z) U⁻¹`. -/
theorem resolvent_conj (z : 𝕜) :
    (T.conj U).resolvent z = (U : E →L[𝕜] F) ∘L T.resolvent z ∘L (U.symm : F →L[𝕜] E) := by
  by_cases hz : z ∈ T.resolventSet
  · exact ((hasResolvent_resolvent hz).conj U).resolvent_eq
  · rw [resolvent_eq_zero (by rwa [spectrum_conj]), resolvent_eq_zero hz]
    simp

/-- The discrete spectrum is invariant under unitary equivalence. -/
@[simp]
theorem discreteSpectrum_conj : (T.conj U).discreteSpectrum = T.discreteSpectrum := by
  ext μ
  simp only [discreteSpectrum, Set.mem_ofPred_eq, hasEigenvalue_conj_iff, resolventSet_conj,
    finiteDimensional_eigenspace_conj_iff]

/-- The essential spectrum is invariant under unitary equivalence. -/
@[simp]
theorem essentialSpectrum_conj : (T.conj U).essentialSpectrum = T.essentialSpectrum := by
  rw [essentialSpectrum, essentialSpectrum, spectrum_conj, discreteSpectrum_conj]

end Conj

/-! ### Symmetric and self-adjoint operators -/

section Hilbert

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A partially defined operator `T` is symmetric if `⟪T x, y⟫ = ⟪x, T y⟫` for all `x` and `y` in
the domain of `T`. (We do not require that the domain is dense.) -/
def IsSymmetric (T : E →ₗ.[𝕜] E) : Prop :=
  ∀ x y : T.domain, ⟪T x, y⟫_𝕜 = ⟪(x : E), T y⟫_𝕜

variable {T S : E →ₗ.[𝕜] E}

/-- `T` is symmetric iff it is a formal adjoint of itself. -/
theorem isSymmetric_iff_isFormalAdjoint : T.IsSymmetric ↔ T.IsFormalAdjoint T :=
  Iff.rfl

/-- For a symmetric operator, `⟪T x, x⟫` is real. -/
theorem IsSymmetric.conj_inner_apply_self (hT : T.IsSymmetric) (x : T.domain) :
    starRingEnd 𝕜 ⟪T x, (x : E)⟫_𝕜 = ⟪T x, (x : E)⟫_𝕜 := by
  rw [inner_conj_symm, hT]

/-- Eigenvalues of symmetric operators are real. -/
theorem IsSymmetric.conj_eq_of_mem_eigenspace (hT : T.IsSymmetric) {μ : 𝕜} {x : E}
    (hx : x ∈ T.eigenspace μ) (hx0 : x ≠ 0) : starRingEnd 𝕜 μ = μ := by
  obtain ⟨hxd, hTx⟩ := hx
  have h := hT ⟨x, hxd⟩ ⟨x, hxd⟩
  simp only [hTx, inner_smul_left, inner_smul_right] at h
  exact mul_right_cancel₀ (inner_self_ne_zero.2 hx0) h

/-- Eigenvalues of symmetric operators are real. -/
theorem IsSymmetric.conj_eq_of_hasEigenvalue (hT : T.IsSymmetric) {μ : 𝕜}
    (h : T.HasEigenvalue μ) : starRingEnd 𝕜 μ = μ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  exact hT.conj_eq_of_mem_eigenspace hx hx0

/-- Eigenvectors of a symmetric operator for different eigenvalues are orthogonal. -/
theorem IsSymmetric.inner_eq_zero_of_mem_eigenspace (hT : T.IsSymmetric) {μ ν : 𝕜}
    (hμν : μ ≠ ν) {x y : E} (hx : x ∈ T.eigenspace μ) (hy : y ∈ T.eigenspace ν) :
    ⟪x, y⟫_𝕜 = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hμ := hT.conj_eq_of_mem_eigenspace hx hx0
  obtain ⟨hxd, hTx⟩ := hx
  obtain ⟨hyd, hTy⟩ := hy
  have h := hT ⟨x, hxd⟩ ⟨y, hyd⟩
  simp only [hTx, hTy, inner_smul_left, inner_smul_right, hμ] at h
  exact (mul_eq_mul_right_iff.1 h).resolve_left hμν

/-- Eigenspaces of a symmetric operator for different eigenvalues are orthogonal. -/
theorem IsSymmetric.eigenspace_isOrtho (hT : T.IsSymmetric) {μ ν : 𝕜} (hμν : μ ≠ ν) :
    T.eigenspace μ ⟂ T.eigenspace ν :=
  Submodule.isOrtho_iff_inner_eq.2 fun _ hx _ hy ↦ hT.inner_eq_zero_of_mem_eigenspace hμν hx hy

/-- The eigenspaces of a symmetric operator form an orthogonal family. -/
theorem IsSymmetric.orthogonalFamily_eigenspaces (hT : T.IsSymmetric) :
    OrthogonalFamily 𝕜 (fun μ ↦ T.eigenspace μ) fun μ ↦ (T.eigenspace μ).subtypeₗᵢ :=
  fun _ _ hμν x y ↦ hT.inner_eq_zero_of_mem_eigenspace hμν x.property y.property

/-- Formal adjointness is invariant under unitary equivalence. -/
theorem IsFormalAdjoint.conj (h : T.IsFormalAdjoint S) (U : E ≃ₗᵢ[𝕜] F) :
    (T.conj U).IsFormalAdjoint (S.conj U) := by
  intro x y
  calc ⟪T.conj U x, (y : F)⟫_𝕜 = ⟪T ⟨U.symm x, x.property⟩, U.symm y⟫_𝕜 :=
        U.inner_map_eq_flip _ _
    _ = ⟪U.symm x, S ⟨U.symm y, y.property⟩⟫_𝕜 := h ⟨U.symm x, x.property⟩ ⟨U.symm y, y.property⟩
    _ = ⟪U (U.symm x), U (S ⟨U.symm y, y.property⟩)⟫_𝕜 := (U.inner_map_map _ _).symm
    _ = ⟪(x : F), S.conj U y⟫_𝕜 := by rw [U.apply_symm_apply]; rfl

/-- If `S` is a formal adjoint of `U T U⁻¹`, then `U⁻¹ S U` is a formal adjoint of `T`. -/
theorem IsFormalAdjoint.of_conj {U : E ≃ₗᵢ[𝕜] F} {S : F →ₗ.[𝕜] F}
    (h : (T.conj U).IsFormalAdjoint S) : T.IsFormalAdjoint (S.conj U.symm) := by
  simpa using h.conj U.symm

/-- Symmetry is invariant under unitary equivalence. -/
theorem IsSymmetric.conj (hT : T.IsSymmetric) (U : E ≃ₗᵢ[𝕜] F) : (T.conj U).IsSymmetric :=
  IsFormalAdjoint.conj (T := T) (S := T) hT U

variable [CompleteSpace E]

/-- Self-adjoint operators are symmetric. -/
theorem IsSymmetric.of_isSelfAdjoint (hT : IsSelfAdjoint T) : T.IsSymmetric := by
  have h := adjoint_isFormalAdjoint hT.dense_domain
  rwa [isSelfAdjoint_def.1 hT] at h

/-- A densely defined symmetric operator is contained in its adjoint. -/
theorem IsSymmetric.le_adjoint (hT : T.IsSymmetric) (hd : Dense (T.domain : Set E)) : T ≤ T† :=
  IsFormalAdjoint.le_adjoint hd hT

/-- Taking adjoints reverses the order of densely defined operators. -/
theorem adjoint_le_adjoint (h : S ≤ T) (hS : Dense (S.domain : Set E)) : T† ≤ S† := by
  have hT : Dense (T.domain : Set E) := hS.mono h.1
  refine IsFormalAdjoint.le_adjoint hS fun x y ↦ ?_
  rw [h.2 (y := ⟨x, h.1 x.property⟩) rfl]
  exact (adjoint_isFormalAdjoint hT).symm ⟨x, h.1 x.property⟩ y

/-- A self-adjoint operator has no proper symmetric extension. -/
theorem _root_.IsSelfAdjoint.eq_of_isSymmetric_of_le (hT : IsSelfAdjoint T) (hS : S.IsSymmetric)
    (h : T ≤ S) : S = T := by
  have hdT := hT.dense_domain
  have hdS : Dense (S.domain : Set E) := hdT.mono h.1
  refine le_antisymm ?_ h
  calc S ≤ S† := hS.le_adjoint hdS
    _ ≤ T† := adjoint_le_adjoint h hdT
    _ = T := isSelfAdjoint_def.1 hT

/-- The kernel of `T† - conj z` is the orthogonal complement of the range of `T - z`. -/
theorem mem_adjoint_eigenspace_iff (hT : Dense (T.domain : Set E)) {z : 𝕜} {y : E} :
    y ∈ T†.eigenspace (starRingEnd 𝕜 z) ↔ ∀ x : T.domain, ⟪T x - z • (x : E), y⟫_𝕜 = 0 := by
  constructor
  · rintro ⟨hy, hTy⟩ x
    have h : ⟪T† ⟨y, hy⟩, (x : E)⟫_𝕜 = ⟪y, T x⟫_𝕜 := adjoint_isFormalAdjoint hT ⟨y, hy⟩ x
    rw [hTy, inner_smul_left, RCLike.conj_conj] at h
    rw [inner_sub_left, inner_smul_left, ← inner_conj_symm (T x) y, ← h, map_mul,
      inner_conj_symm, sub_self]
  · intro h
    have key : ∀ x : T.domain, ⟪starRingEnd 𝕜 z • y, (x : E)⟫_𝕜 = ⟪y, T x⟫_𝕜 := by
      intro x
      have hx := h x
      rw [inner_sub_left, inner_smul_left, sub_eq_zero] at hx
      rw [inner_smul_left, RCLike.conj_conj, ← inner_conj_symm y (T x), hx, map_mul,
        RCLike.conj_conj, inner_conj_symm]
    have hy : y ∈ T†.domain := mem_adjoint_domain_of_exists y ⟨_, key⟩
    exact ⟨hy, adjoint_apply_eq hT ⟨y, hy⟩ key⟩

variable [CompleteSpace F]

/-- The adjoint of the conjugate is the conjugate of the adjoint. -/
theorem adjoint_conj (hT : Dense (T.domain : Set E)) (U : E ≃ₗᵢ[𝕜] F) :
    (T.conj U)† = T†.conj U := by
  have hTU : Dense ((T.conj U).domain : Set F) := dense_domain_conj hT U
  exact le_antisymm
    (le_conj_iff.2 (IsFormalAdjoint.le_adjoint hT (adjoint_isFormalAdjoint hTU).symm.of_conj))
    (IsFormalAdjoint.le_adjoint hTU ((adjoint_isFormalAdjoint hT).symm.conj U))

/-- Self-adjointness is invariant under unitary equivalence. -/
theorem _root_.IsSelfAdjoint.conj (hT : IsSelfAdjoint T) (U : E ≃ₗᵢ[𝕜] F) :
    IsSelfAdjoint (T.conj U) := by
  rw [isSelfAdjoint_def, adjoint_conj hT.dense_domain, isSelfAdjoint_def.1 hT]

/-- Self-adjointness is invariant under unitary equivalence. -/
theorem isSelfAdjoint_conj_iff {U : E ≃ₗᵢ[𝕜] F} : IsSelfAdjoint (T.conj U) ↔ IsSelfAdjoint T :=
  ⟨fun h ↦ by simpa using h.conj U.symm, fun h ↦ h.conj U⟩

omit [CompleteSpace F] in
/-- A bounded operator defined everywhere is self-adjoint as a partially defined operator if and
only if it is self-adjoint as a bounded operator. -/
theorem _root_.ContinuousLinearMap.isSelfAdjoint_toPMap_top_iff (A : E →L[𝕜] E) :
    IsSelfAdjoint (A.toPMap ⊤) ↔ IsSelfAdjoint A := by
  have hd : Dense ((⊤ : Submodule 𝕜 E) : Set E) := by
    rw [Submodule.top_coe]
    exact dense_univ
  rw [isSelfAdjoint_def, A.toPMap_adjoint_eq_adjoint_toPMap_of_dense hd,
    ContinuousLinearMap.isSelfAdjoint_iff']
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using (LinearPMap.ext_iff.1 h).2 (x := x) (hf := Submodule.mem_top)
    (hg := Submodule.mem_top)

end Hilbert

/-! ### The spectrum of self-adjoint operators is real -/

section Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}

/-- For a symmetric operator on a complex Hilbert space, `⟪T x, x⟫` is real. -/
theorem IsSymmetric.im_inner_apply_self (hT : T.IsSymmetric) (x : T.domain) :
    (⟪T x, (x : E)⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.1 (hT.conj_inner_apply_self x)

/-- For a symmetric operator, `‖(T - z) x‖² = ‖(T - Re z) x‖² + (Im z)² ‖x‖²`. -/
theorem IsSymmetric.norm_sub_smul_sq (hT : T.IsSymmetric) (z : ℂ) (x : T.domain) :
    ‖T x - z • (x : E)‖ ^ 2 =
      ‖T x - (z.re : ℂ) • (x : E)‖ ^ 2 + z.im ^ 2 * ‖(x : E)‖ ^ 2 := by
  have hz : T x - z • (x : E) =
      (T x - (z.re : ℂ) • (x : E)) - ((z.im : ℂ) * Complex.I) • (x : E) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul]
    abel
  have h1 : ⟪T x, (x : E)⟫_ℂ = ((⟪T x, (x : E)⟫_ℂ).re : ℂ) := by
    apply Complex.ext <;> simp [hT.im_inner_apply_self x]
  have hre : RCLike.re ⟪T x - (z.re : ℂ) • (x : E), ((z.im : ℂ) * Complex.I) • (x : E)⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, h1, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  rw [hz, @norm_sub_sq ℂ, hre, norm_smul]
  simp [mul_pow]

/-- For a symmetric operator, `|Im z| ‖x‖ ≤ ‖(T - z) x‖`. -/
theorem IsSymmetric.abs_im_mul_norm_le (hT : T.IsSymmetric) (z : ℂ) (x : T.domain) :
    |z.im| * ‖(x : E)‖ ≤ ‖T x - z • (x : E)‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [hT.norm_sub_smul_sq z x, mul_pow, sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Symmetric operators have no non-real eigenvalues. -/
theorem IsSymmetric.eigenspace_eq_bot (hT : T.IsSymmetric) {μ : ℂ} (hμ : μ.im ≠ 0) :
    T.eigenspace μ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦ by_contra fun hx0 ↦
    hμ (Complex.conj_eq_iff_im.1 (hT.conj_eq_of_mem_eigenspace hx hx0))

/-- Eigenvalues of symmetric operators are real. -/
theorem IsSymmetric.im_eq_zero_of_hasEigenvalue (hT : T.IsSymmetric) {μ : ℂ}
    (h : T.HasEigenvalue μ) : μ.im = 0 :=
  Complex.conj_eq_iff_im.1 (hT.conj_eq_of_hasEigenvalue h)

variable [CompleteSpace E]

/-- For a self-adjoint operator, `T - z` is surjective as soon as it is bounded below: its range
is closed, and the orthogonal complement of the range is the kernel of `T - conj z`. -/
private theorem surjective_of_isSelfAdjoint_of_le (hT : IsSelfAdjoint T) {z : ℂ} {C : ℝ}
    (hle : ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖) :
    Function.Surjective fun x : T.domain ↦ T x - z • (x : E) := by
  have hsym : T.IsSymmetric := .of_isSelfAdjoint hT
  let L : T.domain →ₗ[ℂ] E := T.toFun - z • T.domain.subtype
  have hclosed : _root_.IsClosed (LinearMap.range L : Set E) := by
    rw [LinearMap.coe_range]
    exact hT.isClosed.isClosed_range_sub_smul hle
  have horth : (LinearMap.range L)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_
    have hy' : y ∈ T†.eigenspace (starRingEnd ℂ z) :=
      (mem_adjoint_eigenspace_iff hT.dense_domain).2 fun x ↦
        (Submodule.mem_orthogonal _ _).1 hy _ (LinearMap.mem_range_self L x)
    rw [isSelfAdjoint_def.1 hT] at hy'
    by_contra hy0
    have hz := hsym.conj_eq_of_mem_eigenspace hy' hy0
    rw [RCLike.conj_conj] at hz
    rw [← hz] at hy'
    obtain ⟨hyd, hTy⟩ := hy'
    have h := hle ⟨y, hyd⟩
    change ‖y‖ ≤ C * ‖T ⟨y, hyd⟩ - z • y‖ at h
    rw [hTy, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h
    exact hy0 h
  have htop : LinearMap.range L = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.2 horth
  exact LinearMap.range_eq_top.1 htop

/-- For a self-adjoint operator, `z` lies in the resolvent set if and only if `T - z` is bounded
below, i.e., `‖x‖ ≤ C * ‖T x - z • x‖` for some `C` and all `x` in the domain. -/
theorem _root_.IsSelfAdjoint.mem_resolventSet_iff_exists_le (hT : IsSelfAdjoint T) {z : ℂ} :
    z ∈ T.resolventSet ↔ ∃ C : ℝ, ∀ x : T.domain, ‖(x : E)‖ ≤ C * ‖T x - z • (x : E)‖ := by
  rw [mem_resolventSet_iff_surjective_and_exists_le]
  exact ⟨fun h ↦ h.2, fun ⟨C, hle⟩ ↦ ⟨surjective_of_isSelfAdjoint_of_le hT hle, C, hle⟩⟩

/-- A self-adjoint operator has a resolvent of norm at most `|Im z|⁻¹` at every non-real `z`. -/
private theorem exists_hasResolvent_of_isSelfAdjoint (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z.im ≠ 0) : ∃ R : E →L[ℂ] E, T.HasResolvent z R ∧ ‖R‖ ≤ |z.im|⁻¹ := by
  have hpos : 0 < |z.im| := abs_pos.2 hz
  have hle : ∀ x : T.domain, ‖(x : E)‖ ≤ |z.im|⁻¹ * ‖T x - z • (x : E)‖ := fun x ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact (IsSymmetric.of_isSelfAdjoint hT).abs_im_mul_norm_le z x
  exact exists_hasResolvent_of_surjective (inv_nonneg.2 hpos.le) hle
    (surjective_of_isSelfAdjoint_of_le hT hle)

/-- Every non-real number lies in the resolvent set of a self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.mem_resolventSet_of_im_ne_zero (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z.im ≠ 0) : z ∈ T.resolventSet :=
  let ⟨_, hR, _⟩ := exists_hasResolvent_of_isSelfAdjoint hT hz
  hR.mem_resolventSet

/-- The resolvent of a self-adjoint operator satisfies `‖(T - z)⁻¹‖ ≤ |Im z|⁻¹`. -/
theorem _root_.IsSelfAdjoint.norm_resolvent_le (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    ‖T.resolvent z‖ ≤ |z.im|⁻¹ := by
  obtain ⟨R, hR, hRn⟩ := exists_hasResolvent_of_isSelfAdjoint hT hz
  rwa [hR.resolvent_eq]

/-- The spectrum of a self-adjoint operator is real. -/
theorem _root_.IsSelfAdjoint.spectrum_subset_setOf_im_eq_zero (hT : IsSelfAdjoint T) :
    T.spectrum ⊆ {z | z.im = 0} :=
  fun _ hz ↦ Classical.byContradiction fun h ↦ hz (hT.mem_resolventSet_of_im_ne_zero h)

end Complex

end LinearPMap
