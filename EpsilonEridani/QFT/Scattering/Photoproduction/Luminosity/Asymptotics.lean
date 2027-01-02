/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.Deficit
public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.MassRapidity
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic

/-!
# Small-mass two-photon luminosity

At fixed rapidity, with positive radial cuts and Lorentz factors and a separation weight with
integrable deficit, `W * L / (log W)²` tends to `8 Z₁² Z₂² α² / π²` as `W → 0⁺`, where `L` is
the mass–rapidity luminosity. The uniform estimate
`abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le` in `Luminosity.Deficit` makes the separation
correction vanish in the scaled limit. The limit then comes from the two single-source logarithms
and the photon-pair Jacobian.

The transverse geometry follows Eq. (9) of Shao and d'Enterria, *gamma-UPC*, JHEP **09** (2022)
248. The point-source spectrum follows Bertulani and Baur, Phys. Rep. **163** (1988) 299.
Cahn and Jackson, Phys. Rev. D **42** (1990) 3690, separate the black-disk luminosity into
the factorized single-source contribution and an excluded-overlap correction.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set Topology

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics
open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

variable {s t : ChargedSource} {α R₁ R₂ : ℝ}

/-- At fixed rapidity and with positive radial cuts and Lorentz factors, the limit of
`W * L / (log W)²` as `W → 0⁺` is `8 Z₁² Z₂² α² / π²` for the mass–rapidity luminosity `L`
with an integrable separation deficit. The coefficient is zero if a charge or the coupling
vanishes. -/
theorem tendsto_mul_twoPhotonLuminosityMassRapidity_div_log_sq {P : Space 2 → ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hP : Integrable (1 - P)) (y : ℝ) :
    Tendsto (fun W ↦ W * twoPhotonLuminosityMassRapidity s t α R₁ R₂ P (W, y) /
      (log W) ^ 2) (𝓝[>] 0) (𝓝 (8 * s.charge ^ 2 * t.charge ^ 2 * α ^ 2 / π ^ 2)) := by
  let energy₁ := fun W ↦ (photonPairEnergies (W, y)).1
  let energy₂ := fun W ↦ (photonPairEnergies (W, y)).2
  let F := fun W ↦ s.photonFlux α R₁ (energy₁ W) * t.photonFlux α R₂ (energy₂ W)
  let L := fun W ↦
    twoPhotonLuminosity s t α R₁ R₂ P (energy₁ W) (energy₂ W)
  let C := (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
    ((∫ b, |(1 - P) b|) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2)
  have hprod : Tendsto (fun W ↦ energy₁ W * energy₂ W * F W / (log W) ^ 2) (𝓝[>] 0)
      (𝓝 ((2 * s.charge ^ 2 * α / π) * (2 * t.charge ^ 2 * α / π))) := by
    refine ((s.tendsto_mul_photonFlux_const_mul_div_neg_log hs hR₁ α
      (div_pos (exp_pos y) two_pos)).mul
      (t.tendsto_mul_photonFlux_const_mul_div_neg_log ht hR₂ α
        (div_pos (exp_pos (-y)) two_pos))).congr ?_
    intro W
    have henergy (x : ℝ) : W / 2 * exp x = exp x / 2 * W := by ring
    simp only [F, energy₁, energy₂, photonPairEnergies_def, henergy]
    ring
  have hlog : Tendsto (fun W : ℝ ↦ (log W) ^ 2) (𝓝[>] 0) atTop := by
    simpa only [neg_sq] using tendsto_neg_log_nhdsGT_zero.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)
  have herror : Tendsto (fun W ↦ energy₁ W * energy₂ W * (F W - L W) / (log W) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hbounds : ∀ᶠ W in 𝓝[>] (0 : ℝ),
        |energy₁ W * energy₂ W * (F W - L W)| ≤ C := by
      filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
      have henergy := Set.mem_prod.mp (photonPairEnergies_mem_Ioi_prod_Ioi (p := (W, y)) hW)
      have hk₁ : 0 < energy₁ W := henergy.1
      have hk₂ : 0 < energy₂ W := henergy.2
      exact abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le hs ht hR₁ hR₂ hk₁ hk₂ hP
    exact tendsto_bdd_div_atTop_nhds_zero (hbounds.mono fun _ h ↦ (abs_le.mp h).1)
      (hbounds.mono fun _ h ↦ (abs_le.mp h).2) hlog
  have h := (hprod.sub herror).const_mul 2
  have hcoef : 2 * ((2 * s.charge ^ 2 * α / π) * (2 * t.charge ^ 2 * α / π)) =
      8 * s.charge ^ 2 * t.charge ^ 2 * α ^ 2 / π ^ 2 := by ring
  rw [sub_zero, hcoef] at h
  refine h.congr fun W ↦ ?_
  have hk : energy₁ W * energy₂ W = W ^ 2 / 4 :=
    (eq_div_iff_mul_eq (by norm_num : (4 : ℝ) ≠ 0)).2 (by
      rw [mul_comm _ 4]
      exact four_mul_photonPairEnergies_fst_mul_snd (W, y))
  rw [twoPhotonLuminosityMassRapidity_def, hk]
  -- The luminosities in the two coordinates differ by the Jacobian `W / 2`.
  simp only [L, energy₁, energy₂]
  ring

end EpsilonEridani.QFT.Scattering.Photoproduction
