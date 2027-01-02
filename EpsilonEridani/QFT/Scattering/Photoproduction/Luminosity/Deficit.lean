/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.Basic
import EpsilonEridani.Mathematics.Analysis.ConvolutionExtensions
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The two-photon luminosity deficit

For positive photon energies, radial cuts and Lorentz factors, an integrable separation deficit
gives a uniform bound on the magnitude of the energy-weighted luminosity deficit. The bound is
proportional to the integral of `|1 - P|` and the sum of the inverse squared radial cuts. It
controls the separation correction in the small-mass luminosity limit.

The transverse radial tails use TauCeti's `integrableOn_norm_rpow_compl_closedBall_iff` and
`integral_norm_rpow_compl_closedBall`. The displacement integral uses Mathlib's
`MeasureTheory.Integrable.convolution_integrand` and the product form of Mathlib's
`MeasureTheory.integral_convolution` in `MeasureTheory.integral_prod_bilin_comp_sub`.

## Main statements

* `abs_mul_twoPhotonLuminosity_le_of_integrable` bounds the energy-weighted luminosity
  for an integrable separation weight at positive radial cuts.
* `abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le` bounds the energy-weighted deficit.
* `integrableOn_twoPhotonLuminosity_integrand_of_integrable` gives integrability for an
  integrable separation weight at positive radial cuts.
* `integrableOn_twoPhotonLuminosity_integrand_of_integrable_one_sub` gives integrability at
  positive energies, radial cuts and Lorentz factors when the weight's deviation from one
  is integrable.
-/

public section

noncomputable section

open MeasureTheory Metric Real Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)
open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ}

-- The inverse-square product is bounded by the mean of the two inverse-fourth tails.
private theorem abs_mul_photonFluxImpact_mul_le (r₁ r₂ : ℝ) :
    |k₁ * k₂ * (s.photonFluxImpact α r₁ k₁ * t.photonFluxImpact α r₂ k₂)| ≤
      (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2) / 2 *
        ((r₁ ^ 4)⁻¹ + (r₂ ^ 4)⁻¹) := by
  have hC : 0 ≤ (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2) / 2 := by
    positivity
  calc
    _ = |k₁ * s.photonFluxImpact α r₁ k₁| * |k₂ * t.photonFluxImpact α r₂ k₂| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ (s.charge ^ 2 * |α| / π ^ 2 / r₁ ^ 2) *
        (t.charge ^ 2 * |α| / π ^ 2 / r₂ ^ 2) :=
      mul_le_mul abs_mul_photonFluxImpact_le_div_sq abs_mul_photonFluxImpact_le_div_sq
        (abs_nonneg _) (by positivity)
    _ = (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2) *
        ((r₁ ^ 2)⁻¹ * (r₂ ^ 2)⁻¹) := by ring
    _ ≤ _ := by
      have hsq := two_mul_le_add_sq ((r₁ ^ 2)⁻¹) ((r₂ ^ 2)⁻¹)
      simp only [inv_pow, ← pow_mul] at hsq
      convert mul_le_mul_of_nonneg_left hsq hC using 1
      ring

private def radialTail (R : ℝ) : Space 2 → ℝ :=
  ((closedBall (0 : Space 2) R)ᶜ).indicator (fun b ↦ (‖b‖ ^ 4)⁻¹)

private theorem integrable_and_integral_radialTail {R : ℝ} (hR : 0 < R) :
    Integrable (radialTail R) ∧ (∫ b, radialTail R b) = π / R ^ 2 := by
  have hdim : (-4 : ℝ) < -(Module.finrank ℝ (Space 2) : ℝ) := by
    norm_num [Space.finrank_eq_dim]
  constructor
  · unfold radialTail
    apply IntegrableOn.integrable_indicator _ isClosed_closedBall.measurableSet.compl
    simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).2 hdim
  · dsimp only [radialTail]
    rw [integral_indicator isClosed_closedBall.measurableSet.compl]
    simp_rw [← Real.rpow_ofNat, ← Real.rpow_neg (norm_nonneg _)]
    rw [TauCeti.integral_norm_rpow_compl_closedBall (mu := volume) hdim hR]
    norm_num [Space.finrank_eq_dim, Space.volume_metricBall_two_real, Real.rpow_neg hR.le]
    ring

private def displacementRadialTailSum (R₁ R₂ : ℝ) (g : Space 2 → ℝ)
    (b : Space 2 × Space 2) : ℝ :=
  (radialTail R₁ b.1 + radialTail R₂ b.2) * |g (b.1 - b.2)|

private theorem integrable_and_integral_radialTail_mul_comp_sub
    {R : ℝ} {g : Space 2 → ℝ} (hR : 0 < R) (hg : Integrable g) :
    Integrable (fun b : Space 2 × Space 2 ↦ radialTail R b.2 * g (b.1 - b.2)) ∧
      (∫ b : Space 2 × Space 2, radialTail R b.2 * g (b.1 - b.2)) =
        (π / R ^ 2) * (∫ x, g x) := by
  obtain ⟨hf, hfInt⟩ := integrable_and_integral_radialTail hR
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  constructor
  · simpa only [Measure.volume_eq_prod, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      hf.convolution_integrand L hg
  · simpa only [Measure.volume_eq_prod, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hfInt]
      using integral_prod_bilin_comp_sub L hf hg

private theorem integrable_and_integral_displacementRadialTailSum
    {g : Space 2 → ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hg : Integrable g) :
    Integrable (displacementRadialTailSum R₁ R₂ g) ∧
      (∫ b, displacementRadialTailSum R₁ R₂ g b) =
        (∫ x, |g x|) * (π / R₁ ^ 2 + π / R₂ ^ 2) := by
  let F₁ := fun b : Space 2 × Space 2 ↦ radialTail R₁ b.1 * |g (b.1 - b.2)|
  let F₂ := fun b : Space 2 × Space 2 ↦ radialTail R₂ b.2 * |g (b.1 - b.2)|
  -- Reflect the first weight after swapping coordinates to keep the displacement b₁ - b₂.
  have hgNeg : Integrable (fun x ↦ |g (-x)|) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg.abs
  obtain ⟨h₁, h₁Int⟩ := integrable_and_integral_radialTail_mul_comp_sub hR₁ hgNeg
  obtain ⟨h₂, h₂Int⟩ := integrable_and_integral_radialTail_mul_comp_sub hR₂ hg.abs
  have hF₂ : Integrable F₂ := h₂
  have hF₂Int : ∫ b, F₂ b = (π / R₂ ^ 2) * (∫ x, |g x|) := h₂Int
  have hF₁ : Integrable F₁ := by
    rw [Measure.volume_eq_prod] at h₁ ⊢
    simpa only [F₁, Function.comp_def, Prod.swap, neg_sub] using h₁.swap
  have hF₁Int : ∫ b, F₁ b = (π / R₁ ^ 2) * (∫ x, |g x|) := by
    rw [Measure.volume_eq_prod] at h₁Int ⊢
    have hreflect : (∫ x, |g (-x)|) = ∫ x, |g x| :=
      integral_neg_eq_self (fun x ↦ |g x|) volume
    simpa only [F₁, Prod.swap, neg_sub, hreflect] using
      (integral_prod_swap _).trans h₁Int
  have hsum : displacementRadialTailSum R₁ R₂ g = F₁ + F₂ := by
    funext b
    simp only [displacementRadialTailSum, F₁, F₂, Pi.add_apply, add_mul]
  rw [hsum]
  refine ⟨hF₁.add hF₂, ?_⟩
  simp only [Pi.add_apply, integral_add hF₁ hF₂, hF₁Int, hF₂Int]
  ring

private theorem integrableOn_and_abs_mul_twoPhotonLuminosity_le
    {g : Space 2 → ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hg : Integrable g) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * g (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) ∧
    |k₁ * k₂ * twoPhotonLuminosity s t α R₁ R₂ g k₁ k₂| ≤
      (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2) *
        ((∫ b, |g b|) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  let U := {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}
  let C := (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2)
  obtain ⟨hM, hMInt⟩ := integrable_and_integral_displacementRadialTailSum hR₁ hR₂ hg
  let H := fun b : Space 2 × Space 2 ↦
    k₁ * k₂ * (s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * g (b.1 - b.2))
  have hmajor := hM.const_mul (C / 2)
  have hbound : ∀ᵐ b ∂volume.restrict U,
      |H b| ≤ C / 2 * displacementRadialTailSum R₁ R₂ g b := by
    filter_upwards [ae_restrict_mem (s := U)
      ((isOpen_lt continuous_const continuous_norm).measurableSet.prod
        (isOpen_lt continuous_const continuous_norm).measurableSet)] with b hb
    obtain ⟨hb₁, hb₂⟩ := Set.mem_prod.mp hb
    have hfOn (R : ℝ) (x : Space 2) (hx : R < ‖x‖) : radialTail R x = (‖x‖ ^ 4)⁻¹ := by
      unfold radialTail
      exact indicator_of_mem (by simpa using hx) _
    simp only [H, displacementRadialTailSum, hfOn R₁ b.1 hb₁, hfOn R₂ b.2 hb₂]
    rw [← mul_assoc, abs_mul]
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_right
      (abs_mul_photonFluxImpact_mul_le (s := s) (t := t) (α := α) (k₁ := k₁) (k₂ := k₂)
        ‖b.1‖ ‖b.2‖) (abs_nonneg (g (b.1 - b.2)))
  have hm₁ : Measurable fun b : Space 2 × Space 2 ↦ s.photonFluxImpact α ‖b.1‖ k₁ :=
    measurable_photonFluxImpact.comp (measurable_fst.norm.prodMk measurable_const)
  have hm₂ : Measurable fun b : Space 2 × Space 2 ↦ t.photonFluxImpact α ‖b.2‖ k₂ :=
    measurable_photonFluxImpact.comp (measurable_snd.norm.prodMk measurable_const)
  have hm : AEStronglyMeasurable (fun b : Space 2 × Space 2 ↦ g (b.1 - b.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space 2)) volume)
  have hH : IntegrableOn H U :=
    hmajor.integrableOn.mono' (((hm₁.mul hm₂).aestronglyMeasurable.mul hm).const_mul _).restrict
      (by simpa only [Real.norm_eq_abs] using hbound)
  constructor
  · have hk : k₁ * k₂ ≠ 0 := mul_ne_zero hk₁ hk₂
    exact (integrable_const_mul_iff (IsUnit.mk0 _ hk) _).1 hH
  rw [twoPhotonLuminosity_def, ← integral_const_mul]
  calc
    |∫ b in U, H b| ≤ ∫ b in U, C / 2 * displacementRadialTailSum R₁ R₂ g b := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le hmajor.integrableOn
          (by simpa only [Real.norm_eq_abs] using hbound : ∀ᵐ b ∂volume.restrict U,
            ‖H b‖ ≤ C / 2 * displacementRadialTailSum R₁ R₂ g b)
    _ ≤ ∫ b : Space 2 × Space 2, C / 2 * displacementRadialTailSum R₁ R₂ g b := by
      refine setIntegral_le_integral hmajor (.of_forall fun b ↦ ?_)
      have hf₀ (R : ℝ) (x : Space 2) : 0 ≤ radialTail R x := by
        unfold radialTail
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
      exact mul_nonneg (by dsimp [C]; positivity)
        (mul_nonneg (add_nonneg (hf₀ _ _) (hf₀ _ _)) (abs_nonneg _))
    _ = _ := by rw [integral_const_mul, hMInt]; ring

/-- At positive radial cuts, the luminosity integrand is integrable for any integrable
separation weight and any photon energies and coupling. -/
theorem integrableOn_twoPhotonLuminosity_integrand_of_integrable {g : Space 2 → ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hg : Integrable g) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * g (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simp [photonFluxImpact_def]
  rcases eq_or_ne k₂ 0 with rfl | hk₂
  · simp [photonFluxImpact_def]
  exact (integrableOn_and_abs_mul_twoPhotonLuminosity_le hk₁ hk₂ hR₁ hR₂ hg).1

/-- At positive radial cuts, the magnitude of the energy-weighted luminosity for an integrable
separation weight is bounded uniformly in both energies by the integral of the absolute weight
times the mean of the inverse squared radial cuts and a charge- and coupling-dependent factor. -/
theorem abs_mul_twoPhotonLuminosity_le_of_integrable {g : Space 2 → ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hg : Integrable g) :
    |k₁ * k₂ * twoPhotonLuminosity s t α R₁ R₂ g k₁ k₂| ≤
      (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2) *
        ((∫ b, |g b|) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simp only [zero_mul, abs_zero]
    positivity
  rcases eq_or_ne k₂ 0 with rfl | hk₂
  · simp only [mul_zero, zero_mul, abs_zero]
    positivity
  exact (integrableOn_and_abs_mul_twoPhotonLuminosity_le hk₁ hk₂ hR₁ hR₂ hg).2

/-- A separation weight with integrable deficit gives an integrable luminosity integrand at
positive photon energies, radial cuts and Lorentz factors, for arbitrary coupling. -/
theorem integrableOn_twoPhotonLuminosity_integrand_of_integrable_one_sub {P : Space 2 → ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hP : Integrable (1 - P)) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) := by
  have hone := integrableOn_twoPhotonLuminosity_integrand (s := s) (t := t) (α := α)
    (P := 1) hs ht hR₁ hR₂ hk₁ hk₂ (C := 1)
    aestronglyMeasurable_const (.of_forall fun _ ↦ by simp)
  have hdeficit := integrableOn_twoPhotonLuminosity_integrand_of_integrable
    (s := s) (t := t) (α := α) (k₁ := k₁) (k₂ := k₂) hR₁ hR₂ hP
  convert hone.sub hdeficit using 1
  ext b
  simp only [Pi.sub_apply, ← mul_sub, sub_sub_cancel]

/-- For a weight `P` with integrable deficit `1 - P`, positive photon energies, positive
radial cuts and positive Lorentz factors, the absolute energy-weighted luminosity deficit is
bounded uniformly in the energies. The bound is proportional to the integral of `|1 - P|`
and the inverse squared radial cuts, with a charge- and coupling-dependent prefactor. -/
theorem abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le {P : Space 2 → ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hP : Integrable (1 - P)) :
    |k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂)| ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        ((∫ b, |(1 - P) b|) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  have hweighted := integrableOn_twoPhotonLuminosity_integrand_of_integrable_one_sub
    (s := s) (t := t) (α := α) hs ht hR₁ hR₂ hk₁ hk₂ hP
  rw [photonFlux_mul_sub_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂ hweighted]
  have hbound := abs_mul_twoPhotonLuminosity_le_of_integrable
    (s := s) (t := t) (α := α) (k₁ := k₁) (k₂ := k₂) hR₁ hR₂ hP
  have hC : (s.charge ^ 2 * |α| / π ^ 2) * (t.charge ^ 2 * |α| / π ^ 2) =
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) := by
    calc
      _ = (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2) * |α| ^ 2 := by ring
      _ = _ := by rw [sq_abs]; ring
  simpa only [hC, Pi.sub_apply, Pi.one_apply] using hbound

end EpsilonEridani.QFT.Scattering.Photoproduction
