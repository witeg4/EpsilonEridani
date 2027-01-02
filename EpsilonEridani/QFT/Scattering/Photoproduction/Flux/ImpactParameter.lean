/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Basic
public import EpsilonEridani.QFT.Scattering.Photoproduction.Field.Spectrum
public import Physlib.SpaceAndTime.Space.Integrals.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Function.L1Space.IntegrableExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.SetExtensions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions

/-!
# The equivalent-photon flux differential in impact parameter

A relativistic point charge `Z` with Lorentz factor `γ` carries, at transverse distance `b` from
its trajectory, an equivalent-photon spectrum whose number of photons per unit photon energy `k`
and per unit transverse area is

  `d³N/(dk d²b) = (Z² α / π²) (1 / (k b²)) ξ² K₁(ξ)²`,  `ξ = k b / γ`,

with `K₁` the modified Bessel function of the second kind of `EpsilonEridani.besselK`. This module
defines it as `ChargedSource.photonFluxImpact`, a function of the magnitude `b` of the separation,
and proves its basic properties and the normalisation that ties it to the integrated flux
`ChargedSource.photonFlux`.

The factor `ξ² / b²` is `k² / γ²`, so the flux is the single Bessel square
`(Z² α k / (π² γ²)) K₁(k b / γ)²` (`ChargedSource.photonFluxImpact_eq_mul_besselK_one_sq`). Hence
it is positive (`ChargedSource.photonFluxImpact_pos`), continuous
(`ChargedSource.continuousOn_photonFluxImpact`) and strictly decreasing in the separation
(`ChargedSource.strictAntiOn_photonFluxImpact`), and the decay bound of `K₁` makes it
exponentially small at rate `2 k / γ` in `b` (`ChargedSource.photonFluxImpact_le_mul_exp_neg`);
once `b` exceeds `γ / k` the algebraic prefactor is at most `4`
(`ChargedSource.photonFluxImpact_le_four_mul_exp_neg`), the impact-parameter form of the
coherence cutoff.

The consistency theorem fixes the relative normalisation of the two forms of the flux: for every
positive photon energy, Lorentz factor and minimum separation `b_min`, the integrated flux is the
integral of `photonFluxImpact` over the separations beyond `b_min`. In polar form this is

  `photonFlux α b_min k = 2π ∫_{b_min}^∞ b photonFluxImpact α b k db`

(`ChargedSource.photonFlux_eq_two_pi_mul_integral_photonFluxImpact`), obtained from the
tail-integral form `Flux.photonFluxProfile_eq_integral` of the integrated profile by the
substitution `t = k b / γ`, which also carries the integrability of `t K₁(t)²`
(`Flux.integrableOn_mul_besselK_one_sq_Ioi`) over to the integrand
(`ChargedSource.integrableOn_mul_photonFluxImpact_Ioi`). As an integral over the transverse
plane `Space 2` with its Lebesgue measure, the factor `2π` is no longer part of the statement
(`ChargedSource.photonFlux_eq_integral_photonFluxImpact_norm`): it is the circumference of the
unit circle, produced by the polar-coordinate formula for radial functions
(`MeasureTheory.setIntegral_lt_norm_fun_norm_addHaar`), and the flux is integrable over the plane
outside the disc of radius `b_min` (`ChargedSource.integrableOn_photonFluxImpact_norm`).

The fluxes with two minimum separations `b_min ≤ R` therefore differ by the integral of the
impact-parameter flux over the annulus between them
(`ChargedSource.photonFlux_sub_photonFlux_eq_setIntegral`), which is at least the area of the
annulus times the impact-parameter flux at its outer edge
(`ChargedSource.mul_photonFluxImpact_le_photonFlux_sub_photonFlux`). Hence a photon-energy
integral that converges with the integrated flux at `b_min` also converges with the
impact-parameter flux at any `R > b_min` (`ChargedSource.integrable_photonFluxImpact_mul`).

The exact field spectrum at finite speed is `photonFluxImpact` multiplied by
`photonFluxImpactSpeedFactor ξ |β|`. At fixed positive `ξ`, this dimensionless correction tends
to one as the speed approaches one.

## References

* C. A. Bertulani and G. Baur, *Electromagnetic processes in relativistic heavy ion collisions*,
  Phys. Rep. **163** (1988) 299, section 2.
* M. Vidović, M. Greiner, C. Best and G. Soff, *Impact-parameter dependence of the electromagnetic
  particle production in ultrarelativistic heavy-ion collisions*, Phys. Rev. C **47** (1993) 2308.
* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*, Phys. Rep. **458**
  (2008) 1, section 2, where the impact-parameter flux appears in this form.
-/

public section

noncomputable section

open Real MeasureTheory Set Metric LorentzGroup Filter Topology

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace Photoproduction
namespace Kinematics.ChargedSource

open Flux

/-- The equivalent-photon flux `d³N/(dk d²b)` of a point source `s` of charge `Z = s.charge` and
Lorentz factor `γ = s.gamma`, at fine-structure constant `α`, transverse separation `b = bSep`
from the trajectory of the source and photon energy `k`:

  `(Z² α / π²) (1 / (k b²)) ξ² K₁(ξ)²`, with `ξ = k b / γ`.

It counts photons per unit photon energy and per unit transverse area. The separation is a
vector in the transverse plane and enters only through its magnitude, which is the argument
`bSep`. -/
def photonFluxImpact (s : ChargedSource) (α bSep k : ℝ) : ℝ :=
  s.charge ^ 2 * α / π ^ 2 / (k * bSep ^ 2) * (k * bSep / s.gamma) ^ 2 *
    besselK 1 (k * bSep / s.gamma) ^ 2

/-- Defining expression for `ChargedSource.photonFluxImpact`. -/
theorem photonFluxImpact_def (s : ChargedSource) (α bSep k : ℝ) :
    s.photonFluxImpact α bSep k =
      s.charge ^ 2 * α / π ^ 2 / (k * bSep ^ 2) * (k * bSep / s.gamma) ^ 2 *
        besselK 1 (k * bSep / s.gamma) ^ 2 := (rfl)

variable {s : ChargedSource} {α bSep bMin R k : ℝ}

/-- The factor `ξ² / bSep²` is `k² / γ²`, so the impact-parameter flux is the single Bessel
square `(Z² α k / (π² γ²)) K₁(k bSep / γ)²`. -/
theorem photonFluxImpact_eq_mul_besselK_one_sq (s : ChargedSource) (α bSep k : ℝ) :
    s.photonFluxImpact α bSep k =
      s.charge ^ 2 * α * k / (π ^ 2 * s.gamma ^ 2) * besselK 1 (k * bSep / s.gamma) ^ 2 := by
  -- Where `k`, `bSep` or `γ` vanishes, both sides are `0`, the Bessel factor being `K₁(0) = 0`.
  rw [photonFluxImpact_def]
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  rcases eq_or_ne bSep 0 with hb | hb
  · simp [hb, besselK_of_nonpos 1 le_rfl]
  rcases eq_or_ne s.gamma 0 with hγ | hγ
  · simp [hγ]
  field_simp

/-- The impact-parameter flux is nonnegative at nonnegative coupling and photon energy. -/
theorem photonFluxImpact_nonneg (hα : 0 ≤ α) (hk : 0 ≤ k) : 0 ≤ s.photonFluxImpact α bSep k := by
  rw [photonFluxImpact_def]
  have := besselK_nonneg 1 (k * bSep / s.gamma)
  positivity

/-- The impact-parameter flux of a charged source is positive at positive coupling, Lorentz
factor, separation and photon energy. -/
theorem photonFluxImpact_pos (hZ : s.charge ≠ 0) (hα : 0 < α) (hγ : 0 < s.gamma)
    (hb : 0 < bSep) (hk : 0 < k) : 0 < s.photonFluxImpact α bSep k := by
  rw [photonFluxImpact_eq_mul_besselK_one_sq]
  have := besselK_pos 1 (show 0 < k * bSep / s.gamma by positivity)
  positivity

/-- **The impact-parameter flux decreases in the separation.** For a charged source (`Z ≠ 0`), at
positive coupling, Lorentz factor and photon energy, it is strictly decreasing in `bSep` on
`(0, ∞)`, because `K₁` is positive and strictly decreasing there. -/
theorem strictAntiOn_photonFluxImpact (hZ : s.charge ≠ 0) (hα : 0 < α) (hγ : 0 < s.gamma)
    (hk : 0 < k) : StrictAntiOn (fun bSep ↦ s.photonFluxImpact α bSep k) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  beta_reduce
  rw [photonFluxImpact_eq_mul_besselK_one_sq, photonFluxImpact_eq_mul_besselK_one_sq]
  have hξa : 0 < k * a / s.gamma := by positivity
  have hξb : 0 < k * b / s.gamma := by positivity
  have hlt : besselK 1 (k * b / s.gamma) < besselK 1 (k * a / s.gamma) :=
    strictAntiOn_besselK 1 hξa hξb (by gcongr)
  have hC : 0 < s.charge ^ 2 * α * k / (π ^ 2 * s.gamma ^ 2) := by positivity
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (besselK_nonneg 1 _) two_ne_zero) hC

/-- At nonnegative coupling the impact-parameter flux is antitone in the separation on `(0, ∞)`. For
a charged source at positive coupling it is strictly so, `strictAntiOn_photonFluxImpact`. -/
theorem antitoneOn_photonFluxImpact (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hk : 0 < k) :
    AntitoneOn (fun bSep ↦ s.photonFluxImpact α bSep k) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  beta_reduce
  rw [photonFluxImpact_eq_mul_besselK_one_sq, photonFluxImpact_eq_mul_besselK_one_sq]
  have hle : besselK 1 (k * b / s.gamma) ≤ besselK 1 (k * a / s.gamma) :=
    (strictAntiOn_besselK 1).antitoneOn (show 0 < k * a / s.gamma by positivity)
      (show 0 < k * b / s.gamma by positivity) (by gcongr)
  have := besselK_nonneg 1 (k * b / s.gamma)
  gcongr

/-- The impact-parameter flux is continuous in the separation on `(0, ∞)`. -/
theorem continuousOn_photonFluxImpact :
    ContinuousOn (fun bSep ↦ s.photonFluxImpact α bSep k) (Ioi 0) := by
  simp_rw [photonFluxImpact_eq_mul_besselK_one_sq, mul_div_right_comm k _ s.gamma]
  refine continuousOn_const.mul fun b (hb : 0 < b) ↦ ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.pow ?_ 2
  rcases eq_or_ne (k / s.gamma) 0 with hc | hc
  · simp only [hc, zero_mul, continuousAt_const]
  · exact (continuousAt_besselK_of_ne_zero 1 (mul_ne_zero hc hb.ne')).comp
      (continuous_const.mul continuous_id).continuousAt

/-- The impact-parameter flux is jointly measurable in the separation and the photon energy. -/
theorem measurable_photonFluxImpact :
    Measurable fun p : ℝ × ℝ ↦ s.photonFluxImpact α p.1 p.2 := by
  simp only [photonFluxImpact_eq_mul_besselK_one_sq]
  have := measurable_besselK 1
  fun_prop

/-- At any real coupling `α` and nonzero separation, the magnitude of the energy-weighted
impact-parameter flux is bounded uniformly in energy by the inverse square of the separation
times `Z² |α| / π²`. Both sides vanish at zero separation under Lean's conventions. -/
theorem abs_mul_photonFluxImpact_le_div_sq :
    |k * s.photonFluxImpact α bSep k| ≤ s.charge ^ 2 * |α| / π ^ 2 / bSep ^ 2 := by
  have harg : k * bSep / s.gamma = (k / s.gamma) * bSep := by ring
  have hflux : k * s.photonFluxImpact α bSep k =
      s.charge ^ 2 * α / π ^ 2 * ((k / s.gamma) ^ 2 * besselK 1 ((k / s.gamma) * bSep) ^ 2) := by
    rw [photonFluxImpact_eq_mul_besselK_one_sq, harg]
    ring
  have hkernel : 0 ≤ (k / s.gamma) ^ 2 * besselK 1 ((k / s.gamma) * bSep) ^ 2 := by positivity
  calc
    |k * s.photonFluxImpact α bSep k| =
        s.charge ^ 2 * |α| / π ^ 2 *
          ((k / s.gamma) ^ 2 * besselK 1 ((k / s.gamma) * bSep) ^ 2) := by
      rw [hflux, abs_mul, abs_of_nonneg hkernel, abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg s.charge), abs_of_nonneg (sq_nonneg π)]
    _ ≤ _ := by
      rw [div_eq_mul_one_div (s.charge ^ 2 * |α| / π ^ 2)]
      exact mul_le_mul_of_nonneg_left (mul_besselK_sq_le_one_div_sq (ν := 1) le_rfl (by simp))
        (by positivity)

/-- **The impact-parameter flux is exponentially suppressed at large separation.** It is bounded
by `exp (-(2 k bSep / γ))`, up to the algebraic prefactor `(1 + γ / (k bSep))²`, at the rate set by
the decay bound of `K₁`. -/
theorem photonFluxImpact_le_mul_exp_neg (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bSep)
    (hk : 0 < k) : s.photonFluxImpact α bSep k ≤
      s.charge ^ 2 * α * k / (π ^ 2 * s.gamma ^ 2) * (1 + s.gamma / (k * bSep)) ^ 2 *
        exp (-(2 * (k * bSep / s.gamma))) := by
  have hξ : 0 < k * bSep / s.gamma := by positivity
  have hC : 0 ≤ s.charge ^ 2 * α * k / (π ^ 2 * s.gamma ^ 2) := by positivity
  have hsq : besselK 1 (k * bSep / s.gamma) ^ 2 ≤
      (exp (-(k * bSep / s.gamma)) * (1 + 1 / (k * bSep / s.gamma))) ^ 2 :=
    pow_le_pow_left₀ (besselK_nonneg 1 _) (besselK_one_le_exp_neg_mul hξ) 2
  rw [photonFluxImpact_eq_mul_besselK_one_sq]
  refine (mul_le_mul_of_nonneg_left hsq hC).trans_eq ?_
  have hexp : exp (-(2 * (k * bSep / s.gamma))) = exp (-(k * bSep / s.gamma)) ^ 2 := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [one_div_div, hexp]
  ring

/-- **The coherence cutoff in impact parameter.** Once the separation exceeds `γ / k`, the
impact-parameter flux is at most `4 (Z² α k / (π² γ²)) exp (-(2 k bSep / γ))`. -/
theorem photonFluxImpact_le_four_mul_exp_neg (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hk : 0 < k)
    (hb : s.gamma / k ≤ bSep) : s.photonFluxImpact α bSep k ≤
      4 * (s.charge ^ 2 * α * k / (π ^ 2 * s.gamma ^ 2)) *
        exp (-(2 * (k * bSep / s.gamma))) := by
  have hb₀ : 0 < bSep := (div_pos hγ hk).trans_le hb
  have hratio : s.gamma / (k * bSep) ≤ 1 := by
    rw [div_le_one (by positivity)]
    rwa [div_le_iff₀ hk, mul_comm] at hb
  have hpre : (1 + s.gamma / (k * bSep)) ^ 2 ≤ 4 := by
    have : 0 ≤ s.gamma / (k * bSep) := by positivity
    nlinarith
  have hC : 0 ≤ s.charge ^ 2 * α * k / (π ^ 2 * s.gamma ^ 2) := by positivity
  refine (photonFluxImpact_le_mul_exp_neg hα hγ hb₀ hk).trans ?_
  rw [mul_comm 4]
  gcongr

/-- Weighted by the separation, the impact-parameter flux is the integrand `t K₁(t)²` of the
integrated profile at `t = (k / γ) bSep`, times `Z² α / (π² γ)`. -/
private theorem mul_photonFluxImpact_eq (hγ : s.gamma ≠ 0) :
    bSep * s.photonFluxImpact α bSep k = s.charge ^ 2 * α / (π ^ 2 * s.gamma) *
      (k / s.gamma * bSep * besselK 1 (k / s.gamma * bSep) ^ 2) := by
  rw [photonFluxImpact_eq_mul_besselK_one_sq, div_mul_eq_mul_div k s.gamma bSep]
  field_simp

/-- Weighted by the separation, the impact-parameter flux is integrable over the separations
beyond a positive minimum separation, at positive Lorentz factor and photon energy. -/
theorem integrableOn_mul_photonFluxImpact_Ioi (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k) :
    IntegrableOn (fun b ↦ b * s.photonFluxImpact α b k) (Ioi bMin) := by
  have hc : 0 < k / s.gamma := div_pos hk hγ
  have hint := integrableOn_mul_besselK_one_sq_Ioi (mul_pos hc hb)
  refine (integrableOn_congr_fun (fun b _ ↦ (mul_photonFluxImpact_eq (α := α) hγ.ne').symm)
    measurableSet_Ioi).1 ?_
  exact ((integrableOn_Ioi_comp_mul_left_iff (fun t ↦ t * besselK 1 t ^ 2) bMin hc).2
    hint).const_mul _

/-- **Consistency of the two forms of the flux**, in polar form. For positive photon energy,
Lorentz factor and minimum separation, the integrated flux is `2π` times the integral of the
impact-parameter flux against `b db` over the separations beyond `b_min`. -/
theorem photonFlux_eq_two_pi_mul_integral_photonFluxImpact (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hk : 0 < k) (α : ℝ) :
    s.photonFlux α bMin k = 2 * π * ∫ b in Ioi bMin, b * s.photonFluxImpact α b k := by
  have hc : 0 < k / s.gamma := div_pos hk hγ
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_photonFluxImpact_eq (α := α) hγ.ne',
    integral_const_mul, integral_comp_mul_left_Ioi (fun t ↦ t * besselK 1 t ^ 2) bMin hc,
    ← photonFluxProfile_eq_integral (mul_pos hc hb), div_mul_eq_mul_div k s.gamma bMin,
    photonFlux_def, smul_eq_mul]
  field_simp

/-- **Consistency of the two forms of the flux**, over the transverse plane. For positive photon
energy, Lorentz factor and minimum separation, the integrated flux is the integral, with respect to
Lebesgue measure on `Space 2`, of the impact-parameter flux over the separations `b` with
`b_min < ‖b‖`. -/
theorem photonFlux_eq_integral_photonFluxImpact_norm (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hk : 0 < k) (α : ℝ) :
    s.photonFlux α bMin k =
      ∫ b in {b : Space 2 | bMin < ‖b‖}, s.photonFluxImpact α ‖b‖ k := by
  rw [photonFlux_eq_two_pi_mul_integral_photonFluxImpact hγ hb hk α,
    setIntegral_lt_norm_fun_norm_addHaar volume (fun r ↦ s.photonFluxImpact α r k) hb.le]
  simp [Space.finrank_eq_dim, Space.volume_metricBall_two_real, mul_assoc]

/-- The impact-parameter flux is integrable, with respect to Lebesgue measure on `Space 2`, over the
separations `b` with `b_min < ‖b‖`, at positive Lorentz factor, minimum separation and photon
energy. -/
theorem integrableOn_photonFluxImpact_norm (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k) :
    IntegrableOn (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k) {b | bMin < ‖b‖} :=
  (integrableOn_lt_norm_fun_norm_addHaar volume (f := fun r ↦ s.photonFluxImpact α r k) hb.le).2
    (by simpa [Space.finrank_eq_dim] using
      integrableOn_mul_photonFluxImpact_Ioi (α := α) hγ hb hk)

/-- The flux carried by the separations between `b_min` and `R`. -/
theorem photonFlux_sub_photonFlux_eq_setIntegral (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hbR : bMin ≤ R) (hk : 0 < k) (α : ℝ) :
    s.photonFlux α bMin k - s.photonFlux α R k =
      ∫ b in {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R}, s.photonFluxImpact α ‖b‖ k := by
  rw [photonFlux_eq_integral_photonFluxImpact_norm hγ hb hk,
    photonFlux_eq_integral_photonFluxImpact_norm hγ (hb.trans_le hbR) hk,
    setIntegral_lt_norm_sub_setIntegral_lt_norm hbR (integrableOn_photonFluxImpact_norm hγ hb hk)]

/-- The flux carried by the separations between `b_min` and `R` is at least the area of that annulus
times the impact-parameter flux at its outer edge. -/
theorem mul_photonFluxImpact_le_photonFlux_sub_photonFlux (hα : 0 ≤ α) (hγ : 0 < s.gamma)
    (hb : 0 < bMin) (hbR : bMin ≤ R) (hk : 0 < k) :
    π * (R ^ 2 - bMin ^ 2) * s.photonFluxImpact α R k ≤
      s.photonFlux α bMin k - s.photonFlux α R k := by
  have hR := hb.trans_le hbR
  have hset : {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} = closedBall 0 R \ closedBall 0 bMin := by
    ext b
    simp [and_comm]
  have hvol : volume.real {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} = π * (R ^ 2 - bMin ^ 2) := by
    rw [hset, measureReal_sdiff (closedBall_subset_closedBall hbR) measurableSet_closedBall
      measure_closedBall_lt_top.ne, Space.volume_real_closedBall_two _ hR.le,
      Space.volume_real_closedBall_two _ hb.le]
    ring
  rw [photonFlux_sub_photonFlux_eq_setIntegral hγ hb hbR hk, ← hvol, mul_comm]
  refine setIntegral_ge_of_const_le_real ?_ ?_ (fun b h ↦ ?_)
    ((integrableOn_photonFluxImpact_norm hγ hb hk).mono_set fun _ h ↦ h.1)
  · exact hset ▸ measurableSet_closedBall.diff measurableSet_closedBall
  · exact hset ▸ (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top |>.ne
  · exact antitoneOn_photonFluxImpact hα hγ hk (hb.trans h.1) hR h.2

/-- The impact-parameter flux at a separation `R > b_min` has an integrable product with a function
`σγ` of the photon energy, such as a real-photon cross section, whenever the integrated flux with
minimum separation `b_min` does. -/
theorem integrable_photonFluxImpact_mul {σγ : ℝ → ℝ} {μ : Measure ℝ} (hα : 0 ≤ α)
    (hγ : 0 < s.gamma) (hb : 0 < bMin) (hbR : bMin < R) (hμ : ∀ᵐ k ∂μ, 0 < k)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σγ k) μ) :
    Integrable (fun k ↦ s.photonFluxImpact α R k * σγ k) μ := by
  have hA : 0 < π * (R ^ 2 - bMin ^ 2) := mul_pos pi_pos (by nlinarith)
  -- The annulus between `b_min` and `R` has positive area `A`, and `A N(R, k) ≤ n(b_min, k)`.
  refine hint.mul_of_norm_le_mul_norm (C := (π * (R ^ 2 - bMin ^ 2))⁻¹)
    (measurable_photonFluxImpact.comp measurable_prodMk_left).aestronglyMeasurable
    (measurable_photonFlux.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [hμ] with k hk
  rw [norm_of_nonneg (photonFluxImpact_nonneg hα hk.le),
    norm_of_nonneg (photonFlux_nonneg hα hk.le), le_inv_mul_iff₀ hA]
  linarith [mul_photonFluxImpact_le_photonFlux_sub_photonFlux hα hγ hb hbR.le hk,
    photonFlux_nonneg (s := s) (bMin := R) hα hk.le]

end Kinematics.ChargedSource

/-- The dimensionless finite-speed correction to the ultra-relativistic impact-parameter flux,
with scaled variable `ξ = k b / γ` and speed `v = |β|`. In the field spectrum
at positive energy and transverse distance, `0 < v < 1`, it accounts for the exact speed
in the prefactor and the Bessel argument. -/
def photonFluxImpactSpeedFactor (ξ v : ℝ) : ℝ :=
  besselK 1 (ξ / v) ^ 2 / (v ^ 3 * besselK 1 ξ ^ 2)

/-- Defining expression for the finite-speed correction to the impact-parameter flux. -/
theorem photonFluxImpactSpeedFactor_def (ξ v : ℝ) :
    photonFluxImpactSpeedFactor ξ v =
      besselK 1 (ξ / v) ^ 2 / (v ^ 3 * besselK 1 ξ ^ 2) := (rfl)

/-- The finite-speed correction is nonnegative at nonnegative speed. -/
theorem photonFluxImpactSpeedFactor_nonneg {ξ v : ℝ} (hv : 0 ≤ v) :
    0 ≤ photonFluxImpactSpeedFactor ξ v := by
  rw [photonFluxImpactSpeedFactor_def]
  positivity

/-- The finite-speed correction is positive at positive scaled variable and speed. -/
theorem photonFluxImpactSpeedFactor_pos {ξ v : ℝ} (hξ : 0 < ξ) (hv : 0 < v) :
    0 < photonFluxImpactSpeedFactor ξ v := by
  rw [photonFluxImpactSpeedFactor_def]
  have := besselK_pos 1 (div_pos hξ hv)
  have := besselK_pos 1 hξ
  positivity

/-- The exact field spectrum is the usual ultra-relativistic impact-parameter flux times
a dimensionless finite-speed correction, with `ξ = k b / γ`. In rationalized units the
Coulomb coefficient satisfies `4π q² = Z² α`. -/
theorem boostedCoulombPhotonSpectrum_eq_photonFluxImpact_mul_photonFluxImpactSpeedFactor
    (source : Kinematics.ChargedSource)
    (q α : ℝ) {β : ℝ} (hβ : |β| < 1) (hβ₀ : β ≠ 0) (hγ : source.gamma = γ β)
    (hq : 4 * π * q ^ 2 = source.charge ^ 2 * α)
    (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) {k : ℝ} (hk : 0 < k) :
    boostedCoulombPhotonSpectrum q hβ s k =
      source.photonFluxImpact α ‖s‖ k *
        photonFluxImpactSpeedFactor (k * ‖s‖ / source.gamma) |β| := by
  rw [boostedCoulombPhotonSpectrum_eq q hβ hβ₀ s hs hb hk,
    source.photonFluxImpact_eq_mul_besselK_one_sq, photonFluxImpactSpeedFactor_def, hγ, ← hq]
  have hv := abs_pos.2 hβ₀
  have hγ₀ := γ_pos hβ
  have hK := besselK_pos 1 (by positivity : 0 < k * ‖s‖ / γ β)
  rw [div_div, mul_comm k ‖s‖]
  field_simp

/-- At every fixed positive scaling variable `ξ = k b / γ`, the dimensionless correction
`photonFluxImpactSpeedFactor` tends to one as the speed approaches one.
This limit allows photon energies and impact parameters that vary with the Lorentz factor,
provided their scaled product is fixed. -/
theorem tendsto_photonFluxImpactSpeedFactor {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun v ↦ photonFluxImpactSpeedFactor ξ v) (𝓝 1) (𝓝 1) := by
  have hK := (besselK_pos 1 hξ).ne'
  have hc : ContinuousAt (fun v : ℝ ↦ ξ / v) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hB : ContinuousAt (fun v : ℝ ↦ besselK 1 (ξ / v)) 1 := by
    refine ContinuousAt.comp ?_ hc
    simpa using continuousAt_besselK_of_ne_zero 1 hξ.ne'
  have hn : ContinuousAt (fun v : ℝ ↦ besselK 1 (ξ / v) ^ 2) 1 := hB.pow 2
  have hd : ContinuousAt (fun v : ℝ ↦ v ^ 3 * besselK 1 ξ ^ 2) 1 := by fun_prop
  have h : ContinuousAt (fun v : ℝ ↦ besselK 1 (ξ / v) ^ 2 /
      (v ^ 3 * besselK 1 ξ ^ 2)) 1 := hn.div hd (by simp [hK])
  simpa [photonFluxImpactSpeedFactor_def, ContinuousAt, hK] using h

end Photoproduction
end Scattering
end QFT
end EpsilonEridani
