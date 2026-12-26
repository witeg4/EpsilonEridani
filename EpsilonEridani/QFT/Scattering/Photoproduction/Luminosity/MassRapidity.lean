/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Two-photon luminosity in invariant mass and rapidity

For head-on real photons with energies `k₁, k₂ > 0`, the total invariant mass is
`W = 2 √(k₁ k₂)` and the rapidity along the first beam is `y = ½ log(k₁ / k₂)`. The inverse
map has absolute Jacobian determinant `W / 2` on `W > 0`. The change of variables applies to
the luminosity integrated against a subprocess cross section as well as to the luminosity alone.

## References

* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*,
  Phys. Rep. **458** (2008) 1, section 2.2.
-/

public section

noncomputable section

open Real MeasureTheory Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

/-- Energies of two head-on real photons in terms of the total invariant mass and the rapidity
along the first beam. -/
def photonPairEnergies (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / 2 * exp p.2, p.1 / 2 * exp (-p.2))

/-- The two photon energies at a given invariant mass and rapidity. -/
theorem photonPairEnergies_def (p : ℝ × ℝ) :
    photonPairEnergies p = (p.1 / 2 * exp p.2, p.1 / 2 * exp (-p.2)) := (rfl)

/-- The invariant mass and signed rapidity of two head-on real photons of positive energies. -/
def photonPairMassRapidity (k : ℝ × ℝ) : ℝ × ℝ :=
  (2 * √(k.1 * k.2), log (k.1 / k.2) / 2)

/-- The invariant mass and rapidity expressed through the two photon energies. -/
theorem photonPairMassRapidity_def (k : ℝ × ℝ) :
    photonPairMassRapidity k = (2 * √(k.1 * k.2), log (k.1 / k.2) / 2) := (rfl)

/-- Positive invariant mass gives positive photon energies. -/
theorem photonPairEnergies_mem {p : ℝ × ℝ} (hW : 0 < p.1) :
    photonPairEnergies p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  simp only [photonPairEnergies_def, mem_prod, mem_Ioi]
  exact ⟨by positivity, by positivity⟩

/-- Recovering mass and rapidity from the two energies gives the original coordinates. -/
@[simp]
theorem photonPairMassRapidity_photonPairEnergies {p : ℝ × ℝ} (hW : 0 < p.1) :
    photonPairMassRapidity (photonPairEnergies p) = p := by
  rw [photonPairEnergies_def, photonPairMassRapidity_def]
  have hW₂ : 0 < p.1 / 2 := by positivity
  have hexp : exp p.2 * exp (-p.2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hmass : p.1 / 2 * exp p.2 * (p.1 / 2 * exp (-p.2)) = (p.1 / 2) ^ 2 := by
    calc
      _ = (p.1 / 2) ^ 2 * (exp p.2 * exp (-p.2)) := by ring
      _ = _ := by rw [hexp, mul_one]
  rw [Prod.mk.injEq, hmass, sqrt_sq hW₂.le, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_mul_left _ _ hW₂.ne', log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
  exact ⟨rfl, by ring⟩

private theorem sqrt_mul_exp_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) * exp (log (a / b) / 2) = a := by
  rw [exp_half, exp_log (div_pos ha hb), ← sqrt_mul (mul_nonneg ha.le hb.le)]
  have heq : a * b * (a / b) = a ^ 2 := by field_simp
  rw [heq, sqrt_sq ha.le]

/-- Every pair of positive photon energies is recovered from its mass and rapidity. -/
@[simp]
theorem photonPairEnergies_photonPairMassRapidity {k : ℝ × ℝ}
    (hk₁ : 0 < k.1) (hk₂ : 0 < k.2) :
    photonPairEnergies (photonPairMassRapidity k) = k := by
  rw [photonPairMassRapidity_def, photonPairEnergies_def, Prod.mk.injEq]
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlog : -(log (k.1 / k.2) / 2) = log (k.2 / k.1) / 2 := by
    rw [log_div hk₁.ne' hk₂.ne', log_div hk₂.ne' hk₁.ne']
    ring
  exact ⟨sqrt_mul_exp_half_log_div hk₁ hk₂,
    by rw [hlog, mul_comm k.1 k.2]; exact sqrt_mul_exp_half_log_div hk₂ hk₁⟩

private def photonPairEnergiesDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![exp p.2 / 2, p.1 / 2 * exp p.2;
      exp (-p.2) / 2, -(p.1 / 2 * exp (-p.2))]).toContinuousLinearMap

private theorem hasFDerivAt_photonPairEnergies (p : ℝ × ℝ) :
    HasFDerivAt photonPairEnergies (photonPairEnergiesDerivative p) p := by
  -- Use the standard pair basis, as in Mathlib's `hasFDerivAt_polarCoord_symm`.
  unfold photonPairEnergies photonPairEnergiesDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hhalf := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (2⁻¹ : ℝ)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  convert! (hhalf.mul hy.exp).prodMk (hhalf.mul hy.neg.exp) using 2 <;>
    simp [div_eq_mul_inv, smul_smul, smul_neg, add_comm, mul_comm,
      neg_smul (p.1 * (2 : ℝ)⁻¹ * exp (-p.2)) (ContinuousLinearMap.snd ℝ ℝ ℝ)]

/-- The signed Jacobian of the two photon energies with respect to `(W, y)` is `−W / 2`. -/
theorem det_fderiv_photonPairEnergies (p : ℝ × ℝ) :
    (fderiv ℝ photonPairEnergies p).det = -(p.1 / 2) := by
  rw [(hasFDerivAt_photonPairEnergies p).fderiv, photonPairEnergiesDerivative]
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  calc
    _ = -(p.1 / 2) * (exp p.2 * exp (-p.2)) := by ring
    _ = _ := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Change from the two positive photon energies to positive mass and arbitrary rapidity.
The Bochner integrand acquires the factor `W / 2`. -/
theorem integral_photonPairEnergies (g : ℝ × ℝ → ℝ) :
    ∫ k in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g k =
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), (p.1 / 2) * g (photonPairEnergies p) := by
  have hImage : photonPairEnergies '' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext k
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact photonPairEnergies_mem hp.1
    · intro hk
      refine ⟨photonPairMassRapidity k, ⟨?_, mem_univ _⟩, ?_⟩
      · rw [photonPairMassRapidity_def, mem_Ioi]
        exact mul_pos (by norm_num) (sqrt_pos.2 (mul_pos hk.1 hk.2))
      · exact photonPairEnergies_photonPairMassRapidity hk.1 hk.2
  have hInj : InjOn photonPairEnergies (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    intro p hp q hq h
    simpa only [photonPairMassRapidity_photonPairEnergies hp.1,
      photonPairMassRapidity_photonPairEnergies hq.1] using congrArg photonPairMassRapidity h
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hderiv (p : ℝ × ℝ) :
      HasFDerivAt photonPairEnergies (fderiv ℝ photonPairEnergies p) p := by
    rw [(hasFDerivAt_photonPairEnergies p).fderiv]
    exact hasFDerivAt_photonPairEnergies p
  rw [← hImage, integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ)) hmeas
    (fun p _ ↦ (hderiv p).hasFDerivWithinAt) hInj]
  refine setIntegral_congr_fun hmeas fun p hp ↦ ?_
  have hW : 0 < p.1 := hp.1
  rw [det_fderiv_photonPairEnergies, abs_neg, abs_of_nonneg (by positivity), smul_eq_mul]

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)

/-- The two-photon luminosity per unit invariant mass and rapidity, with the Jacobian included. -/
def twoPhotonLuminosityMassRapidity (s t : ChargedSource) (α R₁ R₂ : ℝ) (P : Space 2 → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  p.1 / 2 * twoPhotonLuminosity s t α R₁ R₂ P (photonPairEnergies p).1 (photonPairEnergies p).2

/-- The mass–rapidity luminosity is the energy luminosity times the Jacobian `W / 2`. -/
theorem twoPhotonLuminosityMassRapidity_def (s t : ChargedSource) (α R₁ R₂ : ℝ)
    (P : Space 2 → ℝ) (p : ℝ × ℝ) :
    twoPhotonLuminosityMassRapidity s t α R₁ R₂ P p =
      p.1 / 2 * twoPhotonLuminosity s t α R₁ R₂ P (photonPairEnergies p).1
        (photonPairEnergies p).2 := (rfl)

/-- Integrating the luminosity against a subprocess cross section gives the same result
in energy coordinates and in mass–rapidity coordinates. The equality uses Mathlib's Bochner
integral convention, which gives zero for a nonintegrable integrand. -/
theorem integral_twoPhotonLuminosity_mul (s t : ChargedSource) (α R₁ R₂ : ℝ)
    (P : Space 2 → ℝ) (σ : ℝ × ℝ → ℝ) :
    ∫ k in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 * σ k =
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        twoPhotonLuminosityMassRapidity s t α R₁ R₂ P p * σ (photonPairEnergies p) := by
  rw [integral_photonPairEnergies]
  simp only [twoPhotonLuminosityMassRapidity_def, mul_assoc]

end EpsilonEridani.QFT.Scattering.Photoproduction
