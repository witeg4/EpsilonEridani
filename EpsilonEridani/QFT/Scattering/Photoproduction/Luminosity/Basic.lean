/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.ImpactParameter
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-photon luminosity with hadronic survival

For two equivalent photons fusing at a common transverse point, let `b₁` and `b₂` be the
displacements from that point to the respective source centres. The no-hadronic-interaction
probability is evaluated at the single beam separation `b₁ - b₂`. The two point-source fluxes
have separate lower radial cuts, since each is singular at its own source centre.

`twoPhotonLuminosity` gives the luminosity per unit of each photon energy. Removing the
survival weight gives the product of the integrated point-source fluxes. The difference
is precisely the luminosity weighted by the probability of an inelastic interaction.

## References

* H.-S. Shao and D. d'Enterria, *gamma-UPC*, JHEP **09** (2022) 248,
  equations (8)–(9), [arXiv:2207.03012](https://arxiv.org/abs/2207.03012).
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)
open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

/-- The two-photon luminosity `d²L/(dk₁ dk₂)` with a separation weight `P`.
The cut `Rᵢ` applies to the distance from source `i` to the fusion point. -/
def twoPhotonLuminosity (s t : ChargedSource) (α R₁ R₂ : ℝ) (P : Space 2 → ℝ)
    (k₁ k₂ : ℝ) : ℝ :=
  ∫ b in {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖},
    s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2)

/-- The defining impact-parameter integral for the two-photon luminosity. -/
theorem twoPhotonLuminosity_def (s t : ChargedSource) (α R₁ R₂ : ℝ) (P : Space 2 → ℝ)
    (k₁ k₂ : ℝ) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      ∫ b in {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖},
        s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2) := (rfl)

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ} {P Q : Space 2 → ℝ}

private theorem integrableOn_fluxImpact_mul (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂)
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integrableOn_photonFluxImpact_norm (s := s) hs hR₁ hk₁).mul_prod
    (integrableOn_photonFluxImpact_norm (s := t) ht hR₂ hk₂)

/-- The luminosity integrand is integrable for positive cuts, energies and Lorentz factors,
and any almost everywhere strongly measurable, bounded separation weight. -/
theorem integrableOn_twoPhotonLuminosity (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : AEStronglyMeasurable P) {C : ℝ} (hC : ∀ b, |P b| ≤ C) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) :=
  (integrableOn_fluxImpact_mul hs ht hR₁ hR₂ hk₁ hk₂).mul_bdd
    (hP.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).restrict
    (Filter.Eventually.of_forall fun b ↦ by simpa [Real.norm_eq_abs] using hC (b.1 - b.2))

/-- Changing the separation weight on a null set leaves the luminosity unchanged. -/
theorem twoPhotonLuminosity_congr (hPQ : P =ᵐ[volume] Q) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      twoPhotonLuminosity s t α R₁ R₂ Q k₁ k₂ := by
  simp only [twoPhotonLuminosity_def]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    ((quasiMeasurePreserving_sub volume volume).ae_eq_comp hPQ)] with b hb
  simp only [Function.comp_apply] at hb
  rw [hb]

/-- The luminosity is jointly measurable in the two photon energies. -/
@[fun_prop]
theorem measurable_twoPhotonLuminosity (hP : AEStronglyMeasurable P) :
    Measurable fun k : ℝ × ℝ ↦ twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 := by
  simp_rw [twoPhotonLuminosity_congr hP.ae_eq_mk, twoPhotonLuminosity_def]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  apply Measurable.stronglyMeasurable
  have hs : Measurable fun p : ℝ × ℝ ↦ s.photonFluxImpact α p.1 p.2 :=
    measurable_photonFluxImpact (s := s)
  have ht : Measurable fun p : ℝ × ℝ ↦ t.photonFluxImpact α p.1 p.2 :=
    measurable_photonFluxImpact (s := t)
  exact ((hs.comp (measurable_snd.fst.norm.prodMk measurable_fst.fst)).mul
    (ht.comp (measurable_snd.snd.norm.prodMk measurable_fst.snd))).mul
    (hP.measurable_mk.comp (measurable_snd.fst.sub measurable_snd.snd))

/-- Exchanging the beams reverses the oriented separation and interchanges the photon energies. -/
theorem twoPhotonLuminosity_swap :
    twoPhotonLuminosity t s α R₂ R₁ Q k₂ k₁ =
      twoPhotonLuminosity s t α R₁ R₂ (fun b ↦ Q (-b)) k₁ k₂ := by
  simp only [twoPhotonLuminosity_def]
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap _ _
    (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * Q (-(b.1 - b.2)))]
  simp only [Prod.swap, neg_sub]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- A nonnegative separation weight gives a nonnegative luminosity. -/
theorem twoPhotonLuminosity_nonneg (hα : 0 ≤ α) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hP : ∀ b, 0 ≤ P b) :
    0 ≤ twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ := by
  rw [twoPhotonLuminosity_def]
  exact integral_nonneg fun b ↦ mul_nonneg
    (mul_nonneg (photonFluxImpact_nonneg (s := s) hα hk₁)
      (photonFluxImpact_nonneg (s := t) hα hk₂)) (hP _)

/-- For charged beams at positive energies, the luminosity is strictly positive exactly when
the surviving part of the allowed impact-parameter domain has positive measure. -/
theorem twoPhotonLuminosity_pos_iff (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hZ₁ : s.charge ≠ 0) (hZ₂ : t.charge ≠ 0) (hα : 0 < α)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : AEStronglyMeasurable P) (hP₀ : ∀ b, 0 ≤ P b) (hP₁ : ∀ b, P b ≤ 1) :
    0 < twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ ↔
      0 < volume ({b : Space 2 × Space 2 | 0 < P (b.1 - b.2)} ∩
        ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖})) := by
  rw [twoPhotonLuminosity_def, integral_pos_iff_support_of_nonneg,
    Measure.restrict_apply' ((isOpen_lt continuous_const continuous_norm).prod
      (isOpen_lt continuous_const continuous_norm)).measurableSet]
  · apply Iff.of_eq
    congr 2
    ext b
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, Function.mem_support]
    constructor
    · rintro ⟨hb, h₁, h₂⟩
      refine ⟨(hP₀ _).lt_of_ne ?_, h₁, h₂⟩
      intro hzero
      exact hb (by rw [← hzero, mul_zero])
    · rintro ⟨hp, h₁, h₂⟩
      have hs' := photonFluxImpact_pos hZ₁ hα hs (hR₁.trans h₁) hk₁
      have ht' := photonFluxImpact_pos hZ₂ hα ht (hR₂.trans h₂) hk₂
      exact ⟨(mul_pos (mul_pos hs' ht') hp).ne', h₁, h₂⟩
  · intro b
    exact mul_nonneg (mul_nonneg (photonFluxImpact_nonneg (s := s) hα.le hk₁.le)
      (photonFluxImpact_nonneg (s := t) hα.le hk₂.le)) (hP₀ _)
  · exact integrableOn_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂ hP
      (fun b ↦ (abs_of_nonneg (hP₀ b)).trans_le (hP₁ b))

/-- With unit survival probability, the two impact parameters integrate independently. -/
@[simp]
theorem twoPhotonLuminosity_one (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    twoPhotonLuminosity s t α R₁ R₂ 1 k₁ k₂ =
      s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ := by
  simp only [twoPhotonLuminosity_def, Pi.one_apply, mul_one]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul
    (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k₁)
    (fun b : Space 2 ↦ t.photonFluxImpact α ‖b‖ k₂),
    ← photonFlux_eq_integral_photonFluxImpact_norm (s := s) hs hR₁ hk₁,
    ← photonFlux_eq_integral_photonFluxImpact_norm (s := t) ht hR₂ hk₂]

/-- The overestimate made by multiplying the two integrated photon fluxes is the
luminosity weighted by the complementary probability of hadronic interaction. -/
theorem photonFlux_mul_sub_twoPhotonLuminosity (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : AEStronglyMeasurable P) (hP₀ : ∀ b, 0 ≤ P b) (hP₁ : ∀ b, P b ≤ 1) :
    s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
        twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      twoPhotonLuminosity s t α R₁ R₂ (1 - P) k₁ k₂ := by
  rw [← twoPhotonLuminosity_one hs ht hR₁ hR₂ hk₁ hk₂]
  simp only [twoPhotonLuminosity_def, Pi.one_apply, Pi.sub_apply, mul_one, mul_sub]
  exact (integral_sub (integrableOn_fluxImpact_mul hs ht hR₁ hR₂ hk₁ hk₂)
    (integrableOn_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂ hP
      (fun b ↦ (abs_of_nonneg (hP₀ b)).trans_le (hP₁ b)))).symm

/-- A survival probability can only lower the luminosity compared with independent fluxes. -/
theorem twoPhotonLuminosity_le_photonFlux_mul (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hα : 0 ≤ α) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : AEStronglyMeasurable P) (hP₀ : ∀ b, 0 ≤ P b) (hP₁ : ∀ b, P b ≤ 1) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ ≤
      s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ := by
  rw [← sub_nonneg, photonFlux_mul_sub_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂ hP hP₀ hP₁]
  exact twoPhotonLuminosity_nonneg hα hk₁.le hk₂.le fun b ↦ sub_nonneg.mpr (hP₁ b)

open Particles.Nuclei in
/-- The luminosity weighted by the optical-limit hadronic survival probability is strictly
positive for charged sources, positive coupling and positive photon energies. -/
theorem twoPhotonLuminosity_survivalFactor_pos {nucA nucB : Nucleus} {σNN : ℝ}
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB)
    (hσ : 0 ≤ σNN) (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hZ₁ : s.charge ≠ 0) (hZ₂ : t.charge ≠ 0) (hα : 0 < α)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_pos_iff hs ht hZ₁ hZ₂ hα hR₁ hR₂ hk₁ hk₂
    (aestronglyMeasurable_survivalFactor ρA ρB)
    (fun b ↦ (survivalFactor_pos ρA ρB b).le) (survivalFactor_le_one ρA ρB hσ)]
  simp only [survivalFactor_pos ρA ρB, ofPred_true, univ_inter]
  obtain ⟨b₁, hb₁⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₁
  obtain ⟨b₂, hb₂⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₂
  exact ((isOpen_lt continuous_const continuous_norm).prod
    (isOpen_lt continuous_const continuous_norm)).measure_pos volume ⟨(b₁, b₂), hb₁, hb₂⟩

open Particles.Nuclei in
/-- The optical-limit luminosity is invariant under swapping the beams and their photon energies.
For identical beams this is symmetry in the two energies. -/
theorem twoPhotonLuminosity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) :
    twoPhotonLuminosity t s α R₂ R₁ (survivalFactor σNN ρB ρA) k₂ k₁ =
      twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_swap]
  simp only [survivalFactor_swap_neg]

end EpsilonEridani.QFT.Scattering.Photoproduction
