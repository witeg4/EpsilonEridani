/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
public import EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Function.L1Space.IntegrableExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Asymptotics
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.Order.Field

/-!
# The integrated equivalent-photon flux of a point source

A relativistic point charge `Z` with Lorentz factor `γ`, viewed at transverse separations beyond a
minimum impact parameter `b_min`, carries an equivalent-photon spectrum whose number of photons per
unit photon energy `k` is

  `n(k) = (2 Z² α / π) (1/k) [ ξ K₀(ξ) K₁(ξ) − (ξ²/2) (K₁(ξ)² − K₀(ξ)²) ]`,  `ξ = k b_min / γ`,

with `K₀` and `K₁` the modified Bessel functions of the second kind of `EpsilonEridani.besselK`.
This module defines the dimensionless bracket as `photonFluxProfile` and the spectrum itself as
`ChargedSource.photonFlux`, and proves the positivity, the large-argument suppression
and the small-argument logarithm of both.

The organising identity is `photonFluxProfile_eq_integral`: for `ξ > 0`,

  `photonFluxProfile ξ = ∫_ξ^∞ t K₁(t)² dt`,

a consequence of `hasDerivAt_photonFluxProfile`, which says that the derivative of the bracket is
`-ξ K₁(ξ)²`; the same derivative makes the integrand integrable there
(`integrableOn_mul_besselK_one_sq_Ioi`). Everything else follows: the profile is positive on
`(0, ∞)` (`photonFluxProfile_pos`), bounded below there by `exp (-2 (ξ + 1)) / (ξ + 1)`
(`exp_neg_div_le_photonFluxProfile`) and strictly decreasing
(`strictAntiOn_photonFluxProfile`); it is suppressed at least like `exp (-2ξ)` at large `ξ`, up to
an algebraic prefactor (`abs_photonFluxProfile_le_mul_exp_neg`, and
`ChargedSource.abs_photonFlux_le_mul_exp_neg` for the spectrum), which is the coherence
cutoff appearing as a decay rather than as a sharp edge; and it grows like `-log ξ` at small
`ξ` (`isEquivalent_photonFluxProfile_neg_log`), so the spectrum behaves as the inverse photon
energy times the logarithm of the ratio of the maximal photon energy `γ / b_min` to the actual one
(`ChargedSource.isEquivalent_photonFlux_mul_log_div`). That logarithm forgets a rescaling of the
argument, `photonFluxProfile (c ξ) ~ photonFluxProfile ξ` as `ξ → 0⁺` for `c > 0`
(`isEquivalent_photonFluxProfile_const_mul_nhdsGT_zero`), so the low-energy spectrum does not
depend on the cutoff to leading order. The charge enters only through the overall `Z²`, so two
sources with the same Lorentz factor have spectra in the ratio of their squared charges
(`ChargedSource.charge_sq_mul_photonFlux_eq_charge_sq_mul`). At nonnegative coupling the spectrum is
nonnegative (`ChargedSource.photonFlux_nonneg`) and decreases as `b_min` is raised
(`ChargedSource.antitoneOn_photonFlux`), so a photon-energy integral that converges with the
spectrum at one `b_min` converges at every larger one
(`ChargedSource.integrable_photonFlux_mul_of_le`).

The charge radius carried by `ChargedSource` plays no role here: this is the point-source
spectrum, and `b_min` is an external cutoff on the impact parameter rather than a property of the
source.

## References

* C. F. von Weizsäcker, *Ausstrahlung bei Stößen sehr schneller Elektronen*, Z. Phys. **88**
  (1934) 612; E. J. Williams, *Nature of the high energy particles of penetrating radiation*,
  Phys. Rev. **45** (1934) 729.
* J. D. Jackson, *Classical Electrodynamics*, 3rd edition, Wiley (1999), chapter 15.
* C. A. Bertulani and G. Baur, *Electromagnetic processes in relativistic heavy ion collisions*,
  Phys. Rep. **163** (1988) 299, where the bracket appears in this form.
* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*, Phys. Rep. **458**
  (2008) 1, section 2.
-/

public section

noncomputable section

open Asymptotics Real MeasureTheory Set Filter Topology

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace Photoproduction
namespace Flux

/-! ### The dimensionless profile -/

/-- The dimensionless profile `ξ K₀(ξ) K₁(ξ) − (ξ²/2) (K₁(ξ)² − K₀(ξ)²)` of the integrated
equivalent-photon flux, as a function of the scaling variable `ξ = k b_min / γ` built from the
photon energy, the minimum impact parameter and the Lorentz factor of the source. For `ξ > 0` it
is `∫_ξ^∞ t K₁(t)² dt` (`photonFluxProfile_eq_integral`); for `ξ ≤ 0` both Bessel factors are `0`
and so is the profile (`photonFluxProfile_of_nonpos`). -/
def photonFluxProfile (ξ : ℝ) : ℝ :=
  ξ * besselK 0 ξ * besselK 1 ξ - ξ ^ 2 / 2 * (besselK 1 ξ ^ 2 - besselK 0 ξ ^ 2)

/-- Defining expression for `photonFluxProfile`. -/
theorem photonFluxProfile_def (ξ : ℝ) : photonFluxProfile ξ =
    ξ * besselK 0 ξ * besselK 1 ξ - ξ ^ 2 / 2 * (besselK 1 ξ ^ 2 - besselK 0 ξ ^ 2) := (rfl)

/-- For `ξ ≤ 0` the profile is `0`, since both Bessel factors are. -/
@[simp]
theorem photonFluxProfile_of_nonpos {ξ : ℝ} (hξ : ξ ≤ 0) : photonFluxProfile ξ = 0 := by
  simp [photonFluxProfile_def, besselK_of_nonpos _ hξ]

/-- The derivative of the profile is the single term `-ξ K₁(ξ)²`. -/
theorem hasDerivAt_photonFluxProfile {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt photonFluxProfile (-(ξ * besselK 1 ξ ^ 2)) ξ := by
  -- The two Bessel derivative relations cancel every contribution but one.
  have hprofile : photonFluxProfile = fun y : ℝ ↦
      y * besselK 0 y * besselK 1 y - y ^ 2 / 2 * (besselK 1 y ^ 2 - besselK 0 y ^ 2) :=
    funext photonFluxProfile_def
  have hξne : ξ ≠ 0 := hξ.ne'
  have h₀ := hasDerivAt_besselK_zero hξ
  have h₁ := hasDerivAt_besselK_one hξ
  have e₁ := ((hasDerivAt_id' (x := ξ)).fun_mul h₀).fun_mul h₁
  have e₂ := ((hasDerivAt_pow 2 ξ).div_const 2).fun_mul ((h₁.fun_pow 2).fun_sub (h₀.fun_pow 2))
  rw [hprofile]
  exact (e₁.fun_sub e₂).congr_deriv (by field_simp; ring)

/-- The profile is continuous on `(0, ∞)`. -/
theorem continuousOn_photonFluxProfile : ContinuousOn photonFluxProfile (Ioi 0) :=
  fun _ hξ ↦ (hasDerivAt_photonFluxProfile hξ).continuousAt.continuousWithinAt

/-- The profile is suppressed at least like `exp (-2ξ)` at large argument, up to an algebraic
prefactor, at the rate set by the decay bound of the two Bessel functions. This upper bound is the
coherence cutoff of the point-source spectrum: a decay, not a sharp edge. -/
theorem abs_photonFluxProfile_le_mul_exp_neg {ξ : ℝ} (hξ : 0 < ξ) :
    |photonFluxProfile ξ| ≤ (1 + ξ) ^ 3 / ξ * exp (-(2 * ξ)) := by
  have hξne : ξ ≠ 0 := hξ.ne'
  have hK₀ := besselK_pos 0 hξ
  have hK₁ := besselK_pos 1 hξ
  have hle : besselK 0 ξ ≤ besselK 1 ξ := besselK_le_besselK (by norm_num) ξ
  have hsq : besselK 0 ξ ^ 2 ≤ besselK 1 ξ ^ 2 := by nlinarith
  have hbound : |photonFluxProfile ξ| ≤ (ξ + ξ ^ 2) * besselK 1 ξ ^ 2 := by
    rw [photonFluxProfile_def, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (mul_nonneg hξ.le hK₀.le) hK₁.le,
        mul_nonneg (sq_nonneg ξ) (sq_nonneg (besselK 0 ξ)),
        mul_nonneg hξ.le (sq_nonneg (besselK 1 ξ)),
        mul_nonneg (sq_nonneg ξ) (sq_nonneg (besselK 1 ξ))]
    · nlinarith [mul_nonneg (mul_nonneg hξ.le hK₁.le) (sub_nonneg.2 hle),
        mul_nonneg (sq_nonneg ξ) (sub_nonneg.2 hsq),
        mul_nonneg (sq_nonneg ξ) (sq_nonneg (besselK 1 ξ))]
  have hexp : besselK 1 ξ ^ 2 ≤ (exp (-ξ) * (1 + 1 / ξ)) ^ 2 := by
    nlinarith [besselK_one_le_exp_neg_mul hξ, besselK_nonneg 1 ξ]
  calc |photonFluxProfile ξ| ≤ (ξ + ξ ^ 2) * besselK 1 ξ ^ 2 := hbound
    _ ≤ (ξ + ξ ^ 2) * (exp (-ξ) * (1 + 1 / ξ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 + ξ) ^ 3 / ξ * exp (-(2 * ξ)) := by
        rw [show exp (-(2 * ξ)) = exp (-ξ) * exp (-ξ) by rw [← exp_add]; congr 1; ring]
        field_simp
        ring

/-- The profile vanishes at large argument. -/
theorem tendsto_photonFluxProfile_atTop_nhds_zero : Tendsto photonFluxProfile atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ξ : ℝ ↦ 8 * (ξ ^ 2 * exp (-ξ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
    have hξ0 : 0 < ξ := lt_of_lt_of_le one_pos hξ
    refine (abs_photonFluxProfile_le_mul_exp_neg hξ0).trans ?_
    have h₁ : (1 + ξ) ^ 3 / ξ ≤ 8 * ξ ^ 2 := by
      rw [div_le_iff₀ hξ0]
      nlinarith [sq_nonneg (ξ - 1), sq_nonneg ξ]
    have h₂ : exp (-(2 * ξ)) ≤ exp (-ξ) := exp_le_exp.2 (by linarith)
    calc (1 + ξ) ^ 3 / ξ * exp (-(2 * ξ)) ≤ 8 * ξ ^ 2 * exp (-ξ) := by gcongr
      _ = 8 * (ξ ^ 2 * exp (-ξ)) := by ring
  · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 8

private theorem continuousWithinAt_neg_photonFluxProfile {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousWithinAt (fun y ↦ -photonFluxProfile y) (Ici ξ) ξ :=
  (continuousOn_photonFluxProfile.continuousAt (Ioi_mem_nhds hξ)).fun_neg.continuousWithinAt

private theorem hasDerivAt_neg_photonFluxProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y ↦ -photonFluxProfile y) (t * besselK 1 t ^ 2) t := by
  simpa using (hasDerivAt_photonFluxProfile ht).fun_neg

private theorem tendsto_neg_photonFluxProfile_atTop_nhds_zero :
    Tendsto (fun t ↦ -photonFluxProfile t) atTop (𝓝 0) := by
  simpa using tendsto_photonFluxProfile_atTop_nhds_zero.neg

private theorem id_mul_besselK_one_sq_nonneg {ξ t : ℝ} (hξ : 0 < ξ) (ht : t ∈ Ioi ξ) :
    0 ≤ t * besselK 1 t ^ 2 :=
  mul_nonneg (hξ.trans ht).le (sq_nonneg _)

/-- **The profile is the tail integral of `t K₁(t)²`** on `(0, ∞)`:
`photonFluxProfile ξ = ∫_ξ^∞ t K₁(t)² dt` for `ξ > 0`. -/
theorem photonFluxProfile_eq_integral {ξ : ℝ} (hξ : 0 < ξ) :
    photonFluxProfile ξ = ∫ t in Ioi ξ, t * besselK 1 t ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_neg_photonFluxProfile hξ)
    (fun _ ht ↦ hasDerivAt_neg_photonFluxProfile (hξ.trans ht))
    (fun _ ↦ id_mul_besselK_one_sq_nonneg hξ) tendsto_neg_photonFluxProfile_atTop_nhds_zero]
  ring

/-- The integrand `t K₁(t)²` of `photonFluxProfile_eq_integral` is integrable on `(ξ, ∞)` for
`ξ > 0`. -/
theorem integrableOn_mul_besselK_one_sq_Ioi {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun t ↦ t * besselK 1 t ^ 2) (Ioi ξ) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_neg_photonFluxProfile hξ)
    (fun _ ht ↦ hasDerivAt_neg_photonFluxProfile (hξ.trans ht))
    (fun _ ↦ id_mul_besselK_one_sq_nonneg hξ) tendsto_neg_photonFluxProfile_atTop_nhds_zero

/-- The profile is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_photonFluxProfile : StrictAntiOn photonFluxProfile (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_photonFluxProfile fun ξ hξ ↦ ?_
  rw [interior_Ioi] at hξ
  have hξ' : 0 < ξ := hξ
  have hK₁ := besselK_pos 1 hξ'
  rw [(hasDerivAt_photonFluxProfile hξ').deriv]
  have : 0 < ξ * besselK 1 ξ ^ 2 := by positivity
  linarith

/-- The profile is nonnegative: on `(0, ∞)` it is a tail integral of a nonnegative function, and
elsewhere it is `0`. -/
theorem photonFluxProfile_nonneg (ξ : ℝ) : 0 ≤ photonFluxProfile ξ := by
  rcases le_or_gt ξ 0 with hξ | hξ
  · rw [photonFluxProfile_of_nonpos hξ]
  rw [photonFluxProfile_eq_integral hξ]
  exact setIntegral_nonneg measurableSet_Ioi fun _ ↦ id_mul_besselK_one_sq_nonneg hξ

/-- The profile is positive on `(0, ∞)`. -/
theorem photonFluxProfile_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < photonFluxProfile ξ := by
  -- The profile is nonnegative and strictly decreasing, so it is strictly above its value one
  -- unit to the right.
  exact (photonFluxProfile_nonneg (ξ + 1)).trans_lt
    (strictAntiOn_photonFluxProfile hξ (mem_Ioi.2 (by linarith)) (by linarith))

/-- **A lower bound on the profile:** `exp (-2 (ξ + 1)) / (ξ + 1) ≤ photonFluxProfile ξ` for
`ξ > 0`. Together with the upper bound `abs_photonFluxProfile_le_mul_exp_neg` it brackets the
profile at finite argument. -/
theorem exp_neg_div_le_photonFluxProfile {ξ : ℝ} (hξ : 0 < ξ) :
    exp (-(2 * (ξ + 1))) / (ξ + 1) ≤ photonFluxProfile ξ := by
  -- Keep the part of the tail integral `∫_ξ^∞ t K₁(t)² dt` over `(ξ, ξ + 1]`, where
  -- `K₁(t) > exp (-t) / t` makes the integrand at least `exp (-2t) / t`, hence at least
  -- `exp (-2 (ξ + 1)) / (ξ + 1)`.
  have hsub : Ioc ξ (ξ + 1) ⊆ Ioi ξ := Ioc_subset_Ioi_self
  have hint := integrableOn_mul_besselK_one_sq_Ioi hξ
  calc exp (-(2 * (ξ + 1))) / (ξ + 1)
      = ∫ _ in Ioc ξ (ξ + 1), exp (-(2 * (ξ + 1))) / (ξ + 1) := by simp
    _ ≤ ∫ t in Ioc ξ (ξ + 1), t * besselK 1 t ^ 2 := by
        refine setIntegral_mono_on integrableOn_const (hint.mono_set hsub) measurableSet_Ioc
          fun t ht ↦ ?_
        have ht0 : 0 < t := hξ.trans ht.1
        calc exp (-(2 * (ξ + 1))) / (ξ + 1) ≤ exp (-(2 * t)) / t := by
              gcongr
              · linarith [ht.2]
              · exact ht.2
          _ = t * (exp (-t) / t) ^ 2 := by
              rw [show -(2 * t) = -t + -t by ring, exp_add]
              field_simp
          _ ≤ t * besselK 1 t ^ 2 := by
              gcongr
              exact (exp_neg_div_lt_besselK_one ht0).le
    _ ≤ ∫ t in Ioi ξ, t * besselK 1 t ^ 2 := by
        refine setIntegral_mono_set hint ?_ (.of_forall hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ξ < t)
        exact mul_nonneg (hξ.trans ht).le (sq_nonneg _)
    _ = photonFluxProfile ξ := (photonFluxProfile_eq_integral hξ).symm

/-- `IsEquivalent.mul` with both sides written as pointwise products. -/
private theorem isEquivalent_fun_mul {l : Filter ℝ} {u u' v v' : ℝ → ℝ} (hu : u ~[l] u')
    (hv : v ~[l] v') : (fun x ↦ u x * v x) ~[l] fun x ↦ u' x * v' x :=
  hu.mul hv

/-- **The profile is logarithmic at the origin:** `photonFluxProfile ξ ~ -log ξ` as `ξ → 0⁺`. -/
theorem isEquivalent_photonFluxProfile_neg_log :
    photonFluxProfile ~[𝓝[>] (0 : ℝ)] fun ξ ↦ -log ξ := by
  -- The leading term `ξ K₁(ξ) · K₀(ξ)` is equivalent to `-log ξ`, since `ξ K₁(ξ) → 1` and
  -- `K₀(ξ) ~ -log ξ`; the remaining `((ξ K₀(ξ))² - (ξ K₁(ξ))²)/2` has a finite limit and is
  -- therefore negligible beside `-log ξ`, which diverges.
  have hone : (fun ξ : ℝ ↦ ξ * besselK 1 ξ) ~[𝓝[>] (0 : ℝ)] Function.const ℝ (1 : ℝ) :=
    (isEquivalent_const_iff_tendsto one_ne_zero).2 tendsto_mul_besselK_one_nhdsGT_zero
  have hlead : (fun ξ : ℝ ↦ ξ * besselK 1 ξ * besselK 0 ξ) ~[𝓝[>] (0 : ℝ)] fun ξ ↦ -log ξ :=
    (isEquivalent_fun_mul hone isEquivalent_besselK_zero_neg_log).congr_right
      (Eventually.of_forall fun ξ ↦ by simp only [Function.const_apply, one_mul])
  have hzero : Tendsto (fun ξ : ℝ ↦ ξ * besselK 0 ξ) (𝓝[>] 0) (𝓝 0) := by
    have hmul : ∀ ξ : ℝ, -(log ξ * ξ ^ (1 : ℝ)) = ξ * -log ξ := fun ξ ↦ by
      rw [Real.rpow_one]; ring
    have heq : (fun ξ : ℝ ↦ ξ * besselK 0 ξ) ~[𝓝[>] (0 : ℝ)] fun ξ : ℝ ↦ ξ * -log ξ :=
      isEquivalent_fun_mul (IsEquivalent.refl (u := fun ξ : ℝ ↦ ξ))
        isEquivalent_besselK_zero_neg_log
    exact heq.tendsto_nhds_iff.2
      (by simpa only [hmul, neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg)
  have hnorm : Tendsto (norm ∘ fun ξ : ℝ ↦ -log ξ) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def, Real.norm_eq_abs] using
      tendsto_abs_atTop_atTop.comp tendsto_neg_log_nhdsGT_zero
  have hrem : (fun ξ : ℝ ↦ ((ξ * besselK 0 ξ) ^ 2 - (ξ * besselK 1 ξ) ^ 2) / 2)
      =o[𝓝[>] (0 : ℝ)] fun ξ ↦ -log ξ := by
    have hlim := ((hzero.pow 2).sub (tendsto_mul_besselK_one_nhdsGT_zero.pow 2)).div_const 2
    exact (hlim.isBigO_one ℝ).trans_isLittleO (isLittleO_const_left.2 (Or.inr hnorm))
  refine (hlead.add_isLittleO hrem).congr_left (Eventually.of_forall fun ξ ↦ ?_)
  rw [Pi.add_apply, photonFluxProfile_def]
  ring

/-- **Rescaling the argument does not change the leading logarithm:** for `c > 0`,
`photonFluxProfile (c ξ) ~ photonFluxProfile ξ` as `ξ → 0⁺`. -/
theorem isEquivalent_photonFluxProfile_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    (fun ξ ↦ photonFluxProfile (c * ξ)) ~[𝓝[>] (0 : ℝ)] photonFluxProfile := by
  have hscale := TauCeti.tendsto_const_mul_nhdsGT_zero hc
  exact ((isEquivalent_photonFluxProfile_neg_log.comp_tendsto hscale).trans
    ((isEquivalent_neg_log_const_mul_nhdsNE_zero hc.ne').mono (nhdsGT_le_nhdsNE 0))).trans
    isEquivalent_photonFluxProfile_neg_log.symm

end Flux

/-! ### The spectrum of a charged source -/

namespace Kinematics.ChargedSource

open Flux

/-- The integrated equivalent-photon flux `n(k)` of a point source `s` of charge `Z = s.charge`
and Lorentz factor `γ = s.gamma`, at fine-structure constant `α`, photon energy `k` and minimum
impact parameter `b_min`:

  `n(k) = (2 Z² α / π) (1/k) photonFluxProfile (k b_min / γ)`.

It counts photons per unit photon energy. -/
def photonFlux (s : ChargedSource) (α bMin k : ℝ) : ℝ :=
  2 * s.charge ^ 2 * α / π / k * photonFluxProfile (k * bMin / s.gamma)

/-- Defining expression for `ChargedSource.photonFlux`. -/
theorem photonFlux_def (s : ChargedSource) (α bMin k : ℝ) :
    s.photonFlux α bMin k =
      2 * s.charge ^ 2 * α / π / k * photonFluxProfile (k * bMin / s.gamma) := (rfl)

variable {s : ChargedSource} {α bMin k : ℝ}

/-- The flux of a charged source is positive throughout the physical range of its arguments. -/
theorem photonFlux_pos (hZ : s.charge ≠ 0) (hγ : 0 < s.gamma) (hα : 0 < α)
    (hb : 0 < bMin) (hk : 0 < k) : 0 < s.photonFlux α bMin k := by
  have hξ : 0 < k * bMin / s.gamma := by positivity
  have hZ' : 0 < s.charge ^ 2 := by positivity
  have hnum : 0 < 2 * s.charge ^ 2 * α / π / k :=
    div_pos (div_pos (mul_pos (mul_pos two_pos hZ') hα) pi_pos) hk
  rw [photonFlux_def]
  exact mul_pos hnum (photonFluxProfile_pos hξ)

/-- The flux is nonnegative at nonnegative coupling and photon energy. -/
theorem photonFlux_nonneg (hα : 0 ≤ α) (hk : 0 ≤ k) : 0 ≤ s.photonFlux α bMin k := by
  rw [photonFlux_def]
  have := photonFluxProfile_nonneg (k * bMin / s.gamma)
  positivity

/-- At nonnegative coupling the flux is antitone in the minimum separation on `(0, ∞)`: raising the
cutoff on the impact parameter discards photons. -/
theorem antitoneOn_photonFlux (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hk : 0 < k) :
    AntitoneOn (fun bMin ↦ s.photonFlux α bMin k) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  beta_reduce
  rw [photonFlux_def, photonFlux_def]
  have hle : photonFluxProfile (k * b / s.gamma) ≤ photonFluxProfile (k * a / s.gamma) :=
    strictAntiOn_photonFluxProfile.antitoneOn (show 0 < k * a / s.gamma by positivity)
      (show 0 < k * b / s.gamma by positivity) (by gcongr)
  gcongr

/-- The flux is jointly measurable in the minimum separation and the photon energy. -/
theorem measurable_photonFlux : Measurable fun p : ℝ × ℝ ↦ s.photonFlux α p.1 p.2 := by
  simp only [photonFlux_def, photonFluxProfile_def]
  have := measurable_besselK 0
  have := measurable_besselK 1
  fun_prop

/-- If the flux with minimum separation `bMin` has an integrable product with a function `σγ` of
the photon energy, such as a real-photon cross section, then so does the flux with any larger
minimum separation `R`. -/
theorem integrable_photonFlux_mul_of_le {R : ℝ} {σγ : ℝ → ℝ} {μ : Measure ℝ} (hα : 0 ≤ α)
    (hγ : 0 < s.gamma) (hb : 0 < bMin) (hbR : bMin ≤ R) (hμ : ∀ᵐ k ∂μ, 0 < k)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σγ k) μ) :
    Integrable (fun k ↦ s.photonFlux α R k * σγ k) μ := by
  have hflux (b : ℝ) : AEStronglyMeasurable (s.photonFlux α b) μ :=
    (measurable_photonFlux.comp measurable_prodMk_left).aestronglyMeasurable
  refine hint.mul_of_norm_le_mul_norm (C := 1) (hflux R) (hflux bMin) ?_
  filter_upwards [hμ] with k hk
  rw [one_mul, norm_of_nonneg (photonFlux_nonneg hα hk.le),
    norm_of_nonneg (photonFlux_nonneg hα hk.le)]
  exact antitoneOn_photonFlux hα hγ hk hb (hb.trans_le hbR) hbR

/-- The flux is continuous in the photon energy on `(0, ∞)`. -/
theorem continuousOn_photonFlux (hγ : 0 < s.gamma) (hb : 0 < bMin) :
    ContinuousOn (fun k ↦ s.photonFlux α bMin k) (Ioi 0) := by
  simp only [photonFlux_def]
  refine (continuousOn_const.div continuousOn_id fun k hk ↦ (mem_Ioi.1 hk).ne').mul
    (continuousOn_photonFluxProfile.comp (by fun_prop) fun k hk ↦ ?_)
  have : 0 < k := hk
  exact mem_Ioi.2 (by positivity)

/-- **The flux is exponentially suppressed above the coherent energy.** At photon energy `k` the
spectrum is bounded by `exp (-(2 k b_min / γ))` up to an algebraic prefactor, so the suppression
in `k` is at least at rate `2 b_min / γ`, twice the inverse of the maximal coherent photon energy
`γ / b_min`. -/
theorem abs_photonFlux_le_mul_exp_neg (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hk : 0 < k) : |s.photonFlux α bMin k| ≤ 2 * s.charge ^ 2 * α / π / k *
      ((1 + k * bMin / s.gamma) ^ 3 / (k * bMin / s.gamma) *
        exp (-(2 * (k * bMin / s.gamma)))) := by
  have hξ : 0 < k * bMin / s.gamma := by positivity
  have hnum : 0 ≤ 2 * s.charge ^ 2 * α / π / k := by positivity
  rw [photonFlux_def, abs_mul, abs_of_nonneg hnum]
  exact mul_le_mul_of_nonneg_left (abs_photonFluxProfile_le_mul_exp_neg hξ) hnum

/-- **The flux is proportional to the squared charge.** Two point sources at the same Lorentz
factor, seen at the same minimum impact parameter and photon energy, have fluxes in the ratio of
their squared charges; stated in cross-multiplied form, so that it needs no non-vanishing
hypothesis. -/
theorem charge_sq_mul_photonFlux_eq_charge_sq_mul (s t : ChargedSource)
    (h : s.gamma = t.gamma) (α bMin k : ℝ) :
    t.charge ^ 2 * s.photonFlux α bMin k
      = s.charge ^ 2 * t.photonFlux α bMin k := by
  rw [photonFlux_def, photonFlux_def, h]
  ring

/-- **The ratio of two spectra is the ratio of the squared charges times the ratio of the
profiles.** At a common photon energy `k`, two point sources with Lorentz factors `γ_s`,
`γ_t` and minimum impact parameters `b_s`, `b_t` have spectra in the ratio
`n_s(k) / n_t(k) = (Z_s² / Z_t²) · P(k b_s / γ_s) / P(k b_t / γ_t)`, where `P` is
`photonFluxProfile`. The identity is algebraic and needs no sign conditions: if `t` is uncharged,
its profile factor vanishes, or `k = 0`, both sides are `0` under the convention `x / 0 = 0`. -/
theorem photonFlux_div_photonFlux (s t : ChargedSource) {bs bt : ℝ} (hα : α ≠ 0) :
    s.photonFlux α bs k / t.photonFlux α bt k = s.charge ^ 2 / t.charge ^ 2 *
      (photonFluxProfile (k * bs / s.gamma) / photonFluxProfile (k * bt / t.gamma)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [photonFlux_def]
  rw [photonFlux_def, photonFlux_def, mul_div_mul_comm]
  congr 1
  rcases eq_or_ne t.charge 0 with ht | ht
  · simp [ht]
  · field_simp

/-- **At small photon energy the flux is the inverse energy times a logarithm.** For a point
source the maximal coherent photon energy is `γ / b_min`, and the spectrum behaves as
`(2 Z² α / π) (1/k) log (γ / (k b_min))`, the logarithm of the ratio of that maximum to the actual
photon energy. -/
theorem isEquivalent_photonFlux_mul_log_div (s : ChargedSource) (hγ : 0 < s.gamma)
    (hb : 0 < bMin) (α : ℝ) :
    (fun k ↦ s.photonFlux α bMin k) ~[𝓝[>] (0 : ℝ)]
      fun k ↦ 2 * s.charge ^ 2 * α / π / k * log (s.gamma / (k * bMin)) := by
  have hscale : Tendsto (fun k : ℝ ↦ k * bMin / s.gamma) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun k : ℝ ↦ k * bMin / s.gamma := by fun_prop
      exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      exact mem_Ioi.2 (by positivity)
  have hprofile := isEquivalent_photonFluxProfile_neg_log.comp_tendsto hscale
  refine (isEquivalent_fun_mul (IsEquivalent.refl (u := fun k : ℝ ↦ 2 * s.charge ^ 2 * α / π / k))
    hprofile).congr_left (Eventually.of_forall fun k ↦ ?_) |>.congr_right
      (Eventually.of_forall fun k ↦ ?_)
  · exact (photonFlux_def s α bMin k).symm
  · simp only [Function.comp_apply]
    rw [← log_inv, inv_div]

/-- For positive Lorentz factor, minimum impact parameter and energy scale `c`,
`(c * k) * s.photonFlux α bMin (c * k) / (-log k)` tends to `2 Z² α / π` as `k → 0⁺`. -/
theorem tendsto_mul_photonFlux_const_mul_div_neg_log (s : ChargedSource) (hγ : 0 < s.gamma)
    (hb : 0 < bMin) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun W ↦ c * W * s.photonFlux α bMin (c * W) / (-log W)) (𝓝[>] 0)
      (𝓝 (2 * s.charge ^ 2 * α / π)) := by
  have hscale : 0 < c * bMin / s.gamma := by positivity
  have hprofile := (isEquivalent_photonFluxProfile_const_mul_nhdsGT_zero hscale).trans
    isEquivalent_photonFluxProfile_neg_log
  have hne := tendsto_neg_log_nhdsGT_zero.eventually_ne_atTop 0
  have h := ((isEquivalent_iff_tendsto_one hne).mp hprofile).const_mul (2 * s.charge ^ 2 * α / π)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
  have harg : (c * bMin / s.gamma) * W = c * W * bMin / s.gamma := by ring
  simp only [Pi.div_apply, photonFlux_def, harg]
  rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hc hW).ne']
  exact (mul_div_assoc _ _ _).symm

end Kinematics.ChargedSource

end Photoproduction
end Scattering
end QFT
end EpsilonEridani
