/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Kinematics
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regularity of GTMD correlators

For fixed parton species, link path, renormalisation scale and rapidity, a GTMD correlator is a
function of `GTMD.Kinematics`. The analytic assumptions concern both transverse slices and the
joint physical domain. In particular, continuity at zero transverse transfer controls the forward
restriction, while local integrability alone gives no convergence of an integral over the entire
transverse plane.

For a helicity matrix with a self-adjoint insertion, `IsHermitianCorrelator` records longitudinal
support and the conjugate-transpose law under exchange of the hadrons. The separation of these
conditions from `Regularity` follows `VectorTmd.assumptions_iff`. The exchange law is the one in
Meissner, Metz and Schlegel, JHEP **08** (2009) 056, Eq. (2.23) (arXiv:0906.5323).
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

/-- Analytic assumptions on a GTMD correlator or one of its projections, at fixed external
parameters. Transverse slice conditions are required at every physical pair `(x, ξ)`. -/
structure Regularity {E : Type*} [NormedAddCommGroup E] (W : Kinematics → E) : Prop where
  /-- The parton-momentum slice is almost everywhere strongly measurable. -/
  aestronglyMeasurable_kT : ∀ x ξ ΔT, |x| ≤ 1 → |ξ| < 1 →
    AEStronglyMeasurable (fun kT : Transverse => W ⟨x, ξ, kT, ΔT⟩) volume
  /-- The momentum-transfer slice is almost everywhere strongly measurable. -/
  aestronglyMeasurable_deltaT : ∀ x ξ kT, |x| ≤ 1 → |ξ| < 1 →
    AEStronglyMeasurable (fun ΔT : Transverse => W ⟨x, ξ, kT, ΔT⟩) volume
  /-- Joint local integrability in `(x, ξ, kT, ΔT)` with product Lebesgue measure on the physical
  domain. -/
  locallyIntegrableOn : LocallyIntegrableOn
    (fun p : ℝ × ℝ × Transverse × Transverse => W ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
    {p | |p.1| ≤ 1 ∧ |p.2.1| < 1} volume
  /-- The transfer slice is continuous at `ΔT = 0`. -/
  continuousAt_deltaT_zero : ∀ x ξ kT, |x| ≤ 1 → |ξ| < 1 →
    ContinuousAt (fun ΔT : Transverse => W ⟨x, ξ, kT, ΔT⟩) 0

namespace Regularity

variable {E : Type*} [NormedAddCommGroup E] {W : Kinematics → E}

/-- Joint continuity on the physical domain implies GTMD regularity. Only continuity relative
to that domain is required, so this applies to families extended by zero outside it. -/
theorem of_continuousOn
    (h : ContinuousOn
      (fun p : ℝ × ℝ × Transverse × Transverse => W ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
      {p | |p.1| ≤ 1 ∧ |p.2.1| < 1}) : Regularity W := by
  have hdelta (x ξ : ℝ) (kT : Transverse) (hx : |x| ≤ 1) (hξ : |ξ| < 1) :
      Continuous (fun ΔT : Transverse => W ⟨x, ξ, kT, ΔT⟩) := by
    have hs : Continuous (fun ΔT : Transverse => (x, ξ, kT, ΔT)) := by fun_prop
    rw [← continuousOn_univ]
    exact h.comp hs.continuousOn (fun _ _ => ⟨hx, hξ⟩)
  refine ⟨?_, fun x ξ kT hx hξ => (hdelta x ξ kT hx hξ).aestronglyMeasurable, ?_,
    fun x ξ kT hx hξ => (hdelta x ξ kT hx hξ).continuousAt⟩
  · intro x ξ ΔT hx hξ
    have hs : Continuous (fun kT : Transverse => (x, ξ, kT, ΔT)) := by fun_prop
    apply Continuous.aestronglyMeasurable
    rw [← continuousOn_univ]
    exact h.comp hs.continuousOn (fun _ _ => ⟨hx, hξ⟩)
  · have hx : Continuous (fun p : ℝ × ℝ × Transverse × Transverse => |p.1|) := by fun_prop
    have hξ : Continuous (fun p : ℝ × ℝ × Transverse × Transverse => |p.2.1|) := by fun_prop
    exact h.locallyIntegrableOn ((isClosed_le hx continuous_const).measurableSet.inter
      (isOpen_lt hξ continuous_const).measurableSet)

/-- Continuous linear projections preserve regularity, including the joint local integrability
required of a momentum-space correlator. -/
theorem clm_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : Regularity W) (L : E →L[𝕜] F) : Regularity (L ∘ W) where
  aestronglyMeasurable_kT x ξ ΔT hx hξ :=
    L.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable_kT x ξ ΔT hx hξ)
  aestronglyMeasurable_deltaT x ξ kT hx hξ :=
    L.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable_deltaT x ξ kT hx hξ)
  locallyIntegrableOn := L.locallyIntegrableOn_comp h.locallyIntegrableOn
  continuousAt_deltaT_zero x ξ kT hx hξ :=
    L.continuous.continuousAt.comp (h.continuousAt_deltaT_zero x ξ kT hx hξ)

/-- Every entry of a regular GTMD helicity matrix is regular. -/
theorem matrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Kinematics → Matrix ι κ ℂ}
    (h : Regularity W) (i : ι) (j : κ) : Regularity (fun K => W K i j) := by
  let row : Matrix ι κ ℂ →L[ℂ] (κ → ℂ) := ContinuousLinearMap.proj i
  let entry : (κ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hcomp : (entry.comp row) ∘ W = fun K => W K i j := by
    funext K
    rw [Function.comp_apply]
    calc
      _ = entry (row (W K)) := ContinuousLinearMap.comp_apply entry row (W K)
      _ = entry (W K i) := congrArg entry (ContinuousLinearMap.proj_apply i (W K))
      _ = W K i j := ContinuousLinearMap.proj_apply j (W K i)
  rw [← hcomp]
  exact h.clm_comp (entry.comp row)

end Regularity

/-- The physical conditions on a GTMD helicity matrix for a self-adjoint spin insertion. -/
structure IsHermitianCorrelator {ι : Type*} (W : Kinematics → Matrix ι ι ℂ) : Prop where
  /-- At physical skewness, the correlator vanishes outside the quark and antiquark range. -/
  supportX : ∀ K, |K.skewness| < 1 → 1 < |K.x| → W K = 0
  /-- Exchanging the incoming and outgoing states conjugate-transposes the helicity matrix. -/
  reverse_eq_conjTranspose : ∀ K, K.IsPhysical → W K.reverse = (W K)ᴴ

namespace IsHermitianCorrelator

variable {ι : Type*} {W : Kinematics → Matrix ι ι ℂ}

/-- At physical skewness, exchanging the hadrons conjugates a helicity-diagonal entry. -/
theorem diagonal_reverse (h : IsHermitianCorrelator W) {K : Kinematics}
    (hξ : |K.skewness| < 1) (i : ι) :
    W K.reverse i i = conj (W K i i) := by
  by_cases hx : |K.x| ≤ 1
  · rw [h.reverse_eq_conjTranspose K ⟨hx, hξ⟩, Matrix.conjTranspose_apply, starRingEnd_apply]
  · have hx' : 1 < |K.x| := lt_of_not_ge hx
    rw [h.supportX K hξ hx', h.supportX K.reverse (by simpa using hξ) (by simpa using hx')]
    simp

/-- At zero skewness and zero transverse transfer the helicity matrix is Hermitian. -/
theorem isHermitian_forward (h : IsHermitianCorrelator W) {x : ℝ} (kT : Transverse) :
    (W ⟨x, 0, kT, 0⟩).IsHermitian := by
  by_cases hx : |x| ≤ 1
  · have hK : (⟨x, 0, kT, 0⟩ : Kinematics).IsPhysical := ⟨hx, by simp⟩
    have hr : (⟨x, 0, kT, 0⟩ : Kinematics).reverse = ⟨x, 0, kT, 0⟩ := by
      ext <;> simp
    rw [Matrix.IsHermitian, ← h.reverse_eq_conjTranspose _ hK, hr]
  · rw [h.supportX ⟨x, 0, kT, 0⟩ (by simp) (lt_of_not_ge hx)]
    exact Matrix.isHermitian_zero

end IsHermitianCorrelator

/-- The combined physical and analytic assumptions on a helicity-matrix GTMD correlator. -/
structure Assumptions {ι : Type*} [Fintype ι] (W : Kinematics → Matrix ι ι ℂ) : Prop extends
    IsHermitianCorrelator W, Regularity W

/-- The full GTMD assumption bundle is equivalent to its physical and analytic halves. -/
theorem assumptions_iff {ι : Type*} [Fintype ι] {W : Kinematics → Matrix ι ι ℂ} :
    Assumptions W ↔ IsHermitianCorrelator W ∧ Regularity W :=
  ⟨fun h => ⟨h.toIsHermitianCorrelator, h.toRegularity⟩, fun h => ⟨h.1, h.2⟩⟩

end EpsilonEridani.Particles.Parton.GTMD
