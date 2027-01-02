/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.Particles.Parton.PDF.FactorizationScheme

/-!
# Diffractive parton distributions

A diffractive parton distribution `D_f(β, μ², ξ, t)` is the density of a parton of flavour `f` in
a target that is found again in the final state, as itself or as a low-mass system, after losing
the light-cone fraction `ξ` of its momentum at the invariant momentum transfer `t`. The parton
carries the fraction `β` of the momentum lost, hence the fraction `x = ξ β` of the momentum of the
target. It is a density in `β`, `ξ` and `t`, so that the leading-order diffractive structure
function is `∑_f e_f² β D_f(β, Q², ξ, t)`.

Since the parton cannot carry more momentum than the target loses, the distribution vanishes unless
`0 < β ≤ 1` and `x ≤ ξ ≤ 1`, and since the target-like system is at least as heavy as the target it
vanishes unless `t ≤ 0`. In terms of `(β, ξ, t)` this is the set `diffractiveRegion`. A family of
diffractive parton distributions is explicit data with this support and the factorisation scheme in
which it is defined, the structure `DiffractivePartonDistributions`. At fixed `(ξ, t)` such a family
is a family of functions of `(β, μ²)` of the same type as the inclusive parton densities,
`DiffractivePartonDistributions.slice`, and it is obtained by the change of scheme from an element
of the domain of the scheme. Non-negativity depends on the scheme and is not part of the structure.

The construction of such a family from the final states of a target matrix element is in
`EpsilonEridani.Particles.Parton.Diffractive.Correlator`.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
* J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
  (1998) 3051; erratum Phys. Rev. D **61** (2000) 019902.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open Set

/-- The triples `(β, ξ, t)` with physical momentum fractions, `0 < β ≤ 1` and `0 < ξ ≤ 1`, and a
non-positive momentum transfer, `t ≤ 0`. With `x = ξ β` the fractions are `0 < x ≤ ξ ≤ 1`. -/
def diffractiveRegion : Set (ℝ × ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 ×ˢ Iic 0

@[simp]
theorem mem_diffractiveRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ diffractiveRegion ↔ p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.2 ≤ 0 := by
  simp [diffractiveRegion]

/-- A fraction outside the physical interval puts the triple outside the diffractive region. -/
theorem notMem_diffractiveRegion_of_notMem_Ioc {β ξ t : ℝ} (hβ : β ∉ Ioc (0 : ℝ) 1) :
    (β, ξ, t) ∉ diffractiveRegion :=
  fun hmem => hβ (mem_diffractiveRegion_iff.1 hmem).1

/-- A fraction outside the closed unit interval puts the triple outside the diffractive region. -/
theorem notMem_diffractiveRegion_of_neg_or_one_lt {β ξ t : ℝ} (hβ : β < 0 ∨ 1 < β) :
    (β, ξ, t) ∉ diffractiveRegion := by
  apply notMem_diffractiveRegion_of_notMem_Ioc
  have hIcc : β ∉ Icc (0 : ℝ) 1 := by
    simpa only [mem_Icc, not_and_or, not_le] using hβ
  exact fun hmem => hIcc (mem_Icc_of_Ioc hmem)

/-- For a positive lost fraction `ξ`, the parton fraction `β = x / ξ` is physical exactly when
`0 < x ≤ ξ ≤ 1`, and the momentum transfer when `t ≤ 0`. -/
theorem div_mem_diffractiveRegion_iff {x ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    (x / ξ, ξ, t) ∈ diffractiveRegion ↔ 0 < x ∧ x ≤ ξ ∧ ξ ≤ 1 ∧ t ≤ 0 := by
  simp [div_pos_iff_of_pos_right hξ, div_le_one hξ, hξ, and_assoc]

@[measurability]
theorem measurableSet_diffractiveRegion : MeasurableSet diffractiveRegion :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Iic)

/-- At fixed `(ξ, t)`, changing scheme preserves vanishing outside the diffractive region. -/
theorem transform_eq_zero_of_notMem_diffractiveRegion {Flavor : Type} [Fintype Flavor]
    (Z : PDF.FactorizationScheme Flavor) (p : Z.domain) {β μ2 ξ t : ℝ}
    (hs : ∀ i x, (x, ξ, t) ∉ diffractiveRegion → p.val i x μ2 = 0)
    (f : Flavor) (h : (β, ξ, t) ∉ diffractiveRegion) : Z.transform p f β μ2 = 0 := by
  refine Z.transform_eq_zero (fun i z hz hβz => hs i (β / z) fun hmem => h ?_) f
  obtain ⟨hβ, hξt⟩ := mem_diffractiveRegion_iff.mp hmem
  obtain ⟨hpos, _⟩ := mem_Ioc.mp hβ
  exact mem_diffractiveRegion_iff.mpr
    ⟨mem_Ioc.mpr ⟨(div_pos_iff_of_pos_right hz.1).mp hpos, hβz.trans hz.2⟩, hξt⟩

/-- A family of diffractive parton distributions: a function of the flavour, the parton's fraction
`β` of the momentum lost by the target, the factorisation scale `μ²`, the fraction `ξ` lost by the
target and the momentum transfer `t`, supported in `0 < β ≤ 1`, `0 < ξ ≤ 1`, `t ≤ 0`. It is defined
in a given factorisation scheme: at fixed `(ξ, t)` it is obtained by the finite renormalisation of
that scheme from a member of its `domain`, an input physical-scheme representative. -/
@[ext]
structure DiffractivePartonDistributions (Flavor : Type) [Fintype Flavor] where
  /-- The factorisation scheme in which the distributions are defined. -/
  scheme : PDF.FactorizationScheme Flavor
  /-- The value `D_f(β, μ², ξ, t)`, with arguments in the order `f β μ² ξ t`. -/
  val : Flavor → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The distribution vanishes unless `0 < β ≤ 1`, `0 < ξ ≤ 1` and `t ≤ 0`. -/
  support : ∀ f β μ2 ξ t, (β, ξ, t) ∉ diffractiveRegion → val f β μ2 ξ t = 0
  /-- At fixed `(ξ, t)` the distributions are those in the given scheme of some member of its
  `domain`. -/
  exists_transform_eq : ∀ ξ t, ∃ g : scheme.domain,
    scheme.transform g = fun f β μ2 => val f β μ2 ξ t

namespace DiffractivePartonDistributions

attribute [simp] support

section

variable {Flavor : Type} [Fintype Flavor] (D : DiffractivePartonDistributions Flavor)

/-- **The support in `(x, ξ)`.** At the parton's fraction `x` of the target's momentum, that is at
`β = x / ξ`, a diffractive parton distribution vanishes unless `0 < x ≤ ξ ≤ 1` and `t ≤ 0`. -/
theorem val_div_eq_zero (f : Flavor) {x ξ : ℝ} (μ2 t : ℝ) (h : ¬ (0 < x ∧ x ≤ ξ ∧ ξ ≤ 1 ∧ t ≤ 0)) :
    D.val f (x / ξ) μ2 ξ t = 0 := by
  refine D.support f _ μ2 ξ t fun hmem => h ?_
  exact (div_mem_diffractiveRegion_iff (mem_diffractiveRegion_iff.1 hmem).2.1.1 t).1 hmem

/-- The distributions at fixed diffractive variables `(ξ, t)`, as a family of functions of the
flavour, the momentum fraction `β` and the scale of the same type as the inclusive densities. -/
def slice (ξ t : ℝ) : PDF.Pdf Flavor := fun f β μ2 => D.val f β μ2 ξ t

theorem slice_def (ξ t : ℝ) : D.slice ξ t = fun f β μ2 => D.val f β μ2 ξ t := (rfl)

@[simp]
theorem slice_apply (ξ t : ℝ) (f : Flavor) (β μ2 : ℝ) :
    D.slice ξ t f β μ2 = D.val f β μ2 ξ t := (rfl)

/-- At fixed `(ξ, t)`, the diffractive density vanishes unless `0 < β ≤ 1`. -/
theorem val_eq_zero_of_notMem_Ioc (ξ t : ℝ) (f : Flavor) {β : ℝ} (μ2 : ℝ)
    (hβ : β ∉ Ioc (0 : ℝ) 1) : D.val f β μ2 ξ t = 0 :=
  D.support f β μ2 ξ t (notMem_diffractiveRegion_of_notMem_Ioc hβ)

/-- At fixed `(ξ, t)` there is exactly one member of the domain of the scheme from which the
diffractive parton distributions are obtained by the change of scheme. -/
theorem existsUnique_transform_eq_slice (ξ t : ℝ) :
    ∃! g, D.scheme.transform g = D.slice ξ t := by
  rw [slice_def]
  obtain ⟨g, h⟩ := D.exists_transform_eq ξ t
  exact ⟨g, h, fun g' hg' => D.scheme.transform_injective (hg'.trans h.symm)⟩

/-- At fixed `(ξ, t)`, a family of diffractive parton distributions that is non-negative for
`0 ≤ β ≤ 1` is a family of parton densities in `β`: the support condition is that of the
diffractive distributions. -/
theorem isPartonDensity_slice {ξ t : ℝ}
    (h : ∀ f β μ2, 0 ≤ β → β ≤ 1 → 0 ≤ D.val f β μ2 ξ t) :
    PDF.IsPartonDensity (D.slice ξ t) where
  support f β μ2 hβ := by
    rw [slice_apply]
    exact D.support f β μ2 ξ t (notMem_diffractiveRegion_of_neg_or_one_lt hβ)
  nonneg f β μ2 h₀ h₁ := by
    rw [slice_apply]
    exact h f β μ2 h₀ h₁

end

variable {Flavor : Type} [Fintype Flavor]

/-- Every weighted sum of quark and antiquark densities on a diffractive slice vanishes
outside the diffractive region. -/
theorem sum_mul_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion
    (D : DiffractivePartonDistributions (Species Flavor)) (c : Flavor → ℝ)
    {β : ℝ} (μ2 : ℝ) {ξ t : ℝ} (h : (β, ξ, t) ∉ diffractiveRegion) :
    ∑ i, c i * PDF.quarkAddAntiquark (D.slice ξ t) i β μ2 = 0 := by
  have hval (f : Species Flavor) : D.slice ξ t f β μ2 = 0 := by
    rw [slice_apply]
    exact D.support f β μ2 ξ t h
  exact PDF.sum_mul_quarkAddAntiquark_eq_zero (s := Finset.univ)
    (fun i _ => ⟨hval (.quark i), hval (.antiquark i)⟩) c

end DiffractivePartonDistributions

end EpsilonEridani.Particles.Parton.Diffractive
