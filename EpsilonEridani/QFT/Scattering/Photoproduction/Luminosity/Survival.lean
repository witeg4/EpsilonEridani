/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.Asymptotics
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival

/-!
# Two-photon luminosity with optical-limit and black-disk survival

The optical-limit hadronic survival probability gives strictly positive luminosity for charged
sources at positive coupling, energies, Lorentz factors and radial cuts, and a nonnegative
inelastic nucleon–nucleon cross section. Exchanging the beams, radial cuts and density
profiles exchanges the energies, or equivalently reverses the rapidity at fixed invariant mass.

For the black-disk weight, the energy-weighted luminosity deficit is bounded uniformly in the
energies by a multiple of the excluded-disc area `π (max D 0)²`
(`mul_photonFlux_mul_sub_twoPhotonLuminosity_blackDiskSurvival_le`).
At fixed rapidity this deficit gives the same small-mass leading term as the factorized
luminosity (`tendsto_mul_twoPhotonLuminosityMassRapidity_blackDiskSurvival_div_log_sq`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ}

/-- For positive energies, Lorentz factors and radial cuts, the energy-weighted luminosity
removed by the black-disk cut is bounded uniformly in the energies. The bound is the area
of the excluded disc, with radius `max D 0`, times the mean of the inverse squared radial
cuts and a charge- and coupling-dependent prefactor. -/
theorem mul_photonFlux_mul_sub_twoPhotonLuminosity_blackDiskSurvival_le {D : ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ (blackDiskSurvival D) k₁ k₂) ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        (π * (max D 0) ^ 2 * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  have habs : (fun b ↦ |(1 - blackDiskSurvival D) b|) = (fun b ↦ 1 - blackDiskSurvival D b) := by
    funext b
    simp only [Pi.sub_apply, Pi.one_apply]
    exact abs_of_nonneg (sub_nonneg.mpr blackDiskSurvival_le_one)
  have h := abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le
    (s := s) (t := t) (α := α) hs ht hR₁ hR₂ hk₁ hk₂ (integrable_one_sub_blackDiskSurvival D)
  rw [habs, integral_one_sub_blackDiskSurvival D] at h
  exact (le_abs_self _).trans h

/-- For black-disk survival at fixed rapidity and with positive radial cuts and Lorentz factors,
`W * L / (log W)²` tends to
`8 Z₁² Z₂² α² / π²` as `W → 0⁺`, where `L` is the mass–rapidity luminosity. -/
theorem tendsto_mul_twoPhotonLuminosityMassRapidity_blackDiskSurvival_div_log_sq {D : ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (y : ℝ) :
    Tendsto (fun W ↦ W * twoPhotonLuminosityMassRapidity s t α R₁ R₂
      (blackDiskSurvival D) (W, y) / (log W) ^ 2) (𝓝[>] 0)
      (𝓝 (8 * s.charge ^ 2 * t.charge ^ 2 * α ^ 2 / π ^ 2)) :=
  tendsto_mul_twoPhotonLuminosityMassRapidity_div_log_sq hs ht hR₁ hR₂
    (integrable_one_sub_blackDiskSurvival D) y

open Particles.Nuclei in
/-- The optical-limit survival weight gives strictly positive luminosity for charged sources
at positive coupling, photon energies, Lorentz factors and radial cuts, and a nonnegative
inelastic nucleon–nucleon cross section. -/
theorem twoPhotonLuminosity_survivalFactor_pos {nucA nucB : Nucleus} {σNN : ℝ}
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB)
    (hσ : 0 ≤ σNN) (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hZ₁ : s.charge ≠ 0) (hZ₂ : t.charge ≠ 0) (hα : 0 < α)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_pos_iff hs ht hZ₁ hZ₂ hα hR₁ hR₂ hk₁ hk₂
    (aestronglyMeasurable_survivalFactor ρA ρB)
    (Filter.Eventually.of_forall fun b ↦ (survivalFactor_pos ρA ρB b).le)
    (Filter.Eventually.of_forall (survivalFactor_le_one ρA ρB hσ))]
  simp only [survivalFactor_pos ρA ρB, ofPred_true, univ_inter]
  obtain ⟨b₁, hb₁⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₁
  obtain ⟨b₂, hb₂⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₂
  exact ((isOpen_lt continuous_const continuous_norm).prod
    (isOpen_lt continuous_const continuous_norm)).measure_pos volume ⟨(b₁, b₂), hb₁, hb₂⟩

open Particles.Nuclei in
/-- The optical-limit luminosity is invariant under swapping the beams, their radial cuts and
their photon energies together. For identical sources and densities with equal radial cuts,
this gives symmetry in the two energies. -/
theorem twoPhotonLuminosity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) :
    twoPhotonLuminosity t s α R₂ R₁ (survivalFactor σNN ρB ρA) k₂ k₁ =
      twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_swap]
  simp only [survivalFactor_swap_neg]

open Particles.Nuclei in
/-- Swapping the beams, radial cuts and density profiles and negating rapidity preserves
the optical-limit luminosity. -/
theorem twoPhotonLuminosityMassRapidity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) (W y : ℝ) :
    twoPhotonLuminosityMassRapidity t s α R₂ R₁ (survivalFactor σNN ρB ρA) (W, -y) =
      twoPhotonLuminosityMassRapidity s t α R₁ R₂ (survivalFactor σNN ρA ρB) (W, y) := by
  rw [twoPhotonLuminosityMassRapidity_swap]
  simp only [survivalFactor_swap_neg]

end EpsilonEridani.QFT.Scattering.Photoproduction
