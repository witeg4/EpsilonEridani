/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Regularity
public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Analysis.Bochner.BochnerTheorem
import EpsilonEridani.Mathematics.Analysis.Bochner.BochnerTheoremExtensions
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous

/-!
# The transverse Wigner distribution and its positivity criterion

A quark Wigner distribution `ρ(x, k_T, b_T)` is a phase-space distribution in the momentum
fraction, the transverse parton momentum and the transverse position of the parton. At zero
skewness it is the two-dimensional Fourier transform of a generalized transverse-momentum-dependent
distribution (GTMD) `W(x, ξ, k_T, Δ_T)` in the transverse momentum transfer `Δ_T`, at `ξ = 0`.
This module defines it for an arbitrary scalar function `W : GTMD.Kinematics → ℂ` — a projection
of the off-forward quark correlator, or one of its amplitudes, at fixed flavour, link path,
helicities and scale — and proves the three properties on which the phase-space interpretation
rests: reality for a conjugate-symmetric profile, the transverse-position marginal, and the Bochner
criterion for non-negativity.

## Convention

The transform is Mathlib's Fourier transform `𝓕` on the transverse plane `GTMD.Transverse`,
applied to the zero-skewness profile `Δ_T ↦ W(x, 0, k_T, Δ_T)`:

```text
wignerTransform W x kT bT = ∫ d²Δ_T exp(-2πi ⟪Δ_T, b_T⟫) W(x, 0, k_T, Δ_T).
```

It is a definition by composition, so Mathlib's inversion and decay theory applies to it as it
stands. The momentum transfer is `Δ = p' - p` (`GTMD.Kinematics.ofMomenta`), and with this sign
the phase `exp(-i Δ_T · b_T)` is the one produced by translating the operator to the transverse
position `b_T` between hadron states localised at the origin (Burkardt; Lorcé and Pasquini,
§II). As for the impact-parameter transform `GPD.impactParameterTransform`, the position
variable `b_T` here is the physical transverse position divided by `2π`, and the transform is
`(2π)²` times the physical density. The skewness is set to `0` inside the definition: the values
of `W` at `ξ ≠ 0` never enter (`wignerTransform_congr`), because at non-zero skewness the variable
conjugate to `Δ_T` is not a transverse position.

The representing measure of Bochner's theorem is written in the convention
`F(v) = ∫ exp(-2πi ⟪v, q⟫) dμ(q)` of `TauCeti.fourierAtom`. Fourier inversion
`W = 𝓕⁻ ρ` therefore represents the zero-skewness profile by the reflected density
`q ↦ ρ(x, k_T, -q)` (`bochnerMeasure_zeroSkewnessProfile`), not by `ρ` itself.

## Main definitions

* `GTMD.zeroSkewnessProfile W x kT`: the function `Δ_T ↦ W(x, 0, k_T, Δ_T)` on the transverse
  plane.
* `GTMD.wignerTransform W x kT bT`: its Fourier transform at the transverse position `b_T`, a
  complex number.
* `GTMD.wigner W x kT bT`: the Wigner distribution, the real part of `wignerTransform`.

## Main results

* `wignerTransform_congr`: the Wigner transform depends on `W` only through its values at zero
  skewness.
* `wignerTransform_add`, `wignerTransform_sub`, `wignerTransform_smul` and their `wigner`
  versions: linearity in `W`, for integrable profiles.
* `ofReal_wigner`: **reality** — the Wigner transform of a conjugate-symmetric transfer profile
  is real. `IsHermitianCorrelator.ofReal_wigner_diagonal` applies this to a helicity-diagonal
  entry using the conjugate-transpose law of the helicity matrix.
* `fourierInv_wignerTransform_apply`: Fourier inversion — the inverse transform of the Wigner
  transform returns `W(x, 0, k_T, Δ_T)` at every `Δ_T` where the profile is continuous.
* `integral_wignerTransform`: the transverse-position marginal of the Wigner transform is the
  forward value `W(x, 0, k_T, 0)`, by Fourier inversion at `Δ_T = 0`; `integral_wigner` is its
  real part. `IsHermitianCorrelator.ofReal_integral_wigner_diagonal` identifies the real Wigner
  marginal with the forward helicity-diagonal entry. `Assumptions.ofReal_integral_wigner_diagonal`
  supplies continuity at zero transfer from the full correlator assumptions.
* `wignerTransform_nonneg`, `wigner_nonneg`: a continuous positive-definite profile has a
  non-negative (in particular real) Wigner transform, hence a non-negative Wigner distribution;
  `wignerTransform_nonneg_of_posSemidef` and `wigner_nonneg_of_posSemidef` take positive
  semidefiniteness of the subtraction kernel instead.
* `integrable_wignerTransform`, `integrable_wigner`: an integrable, continuous, positive-definite
  profile has an integrable Wigner transform, so the marginal theorems apply to it.
* `continuous_and_isPositiveDefiniteSub_zeroSkewnessProfile_iff`: **the positivity criterion** —
  an integrable profile is continuous and positive definite in `Δ_T` exactly when its Wigner
  transform is a non-negative density whose inverse transform returns the profile;
  `continuous_and_posSemidef_zeroSkewnessProfile_iff` is the same in kernel form.
  `isPositiveDefiniteSub_zeroSkewnessProfile_iff` and `posSemidef_zeroSkewnessProfile_iff` only
  require continuity at zero transfer, which `Regularity.continuousAt_zeroSkewnessProfile` supplies.
* `bochnerMeasure_zeroSkewnessProfile`: under the criterion, the Bochner measure
  `TauCeti.bochnerMeasure` of the profile has density `q ↦ ρ(x, k_T, -q)`.

The criterion and the density of the Bochner measure specialise to the zero-skewness profile the
general `L¹` statements
`TauCeti.continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq` and
`TauCeti.bochnerMeasure_eq_withDensity_re_fourier_neg`.

## References

* M. Burkardt, *Impact parameter dependent parton distributions and off-forward parton
  distributions for ζ → 0*, Phys. Rev. D **62** (2000) 071503 (arXiv:hep-ph/0005108).
* A. V. Belitsky, X. Ji and F. Yuan, *Quark imaging in the proton via quantum phase-space
  distributions*, Phys. Rev. D **69** (2004) 074014 (arXiv:hep-ph/0307383).
* C. Lorcé and B. Pasquini, *Quark Wigner distributions and orbital angular momentum*,
  Phys. Rev. D **84** (2011) 014015 (arXiv:1106.0139), §II.
* W. Rudin, *Fourier Analysis on Groups*, Theorem 1.4.3 (Bochner's theorem).
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped FourierTransform ComplexConjugate ComplexOrder

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GTMD

/-! ### The zero-skewness profile -/

/-- The zero-skewness profile of a scalar GTMD function `W` in the transverse momentum transfer:
the function `Δ_T ↦ W(x, 0, k_T, Δ_T)` on the transverse plane, at momentum fraction `x` and
transverse parton momentum `k_T`. -/
def zeroSkewnessProfile (W : Kinematics → ℂ) (x : ℝ) (kT ΔT : Transverse) : ℂ :=
  W ⟨x, 0, kT, ΔT⟩

@[simp]
lemma zeroSkewnessProfile_apply (W : Kinematics → ℂ) (x : ℝ) (kT ΔT : Transverse) :
    zeroSkewnessProfile W x kT ΔT = W ⟨x, 0, kT, ΔT⟩ :=
  (rfl)

/-- For a regular GTMD the zero-skewness transfer profile is continuous at the origin. -/
theorem Regularity.continuousAt_zeroSkewnessProfile {W : Kinematics → ℂ} (h : Regularity W)
    {x : ℝ} (hx : |x| ≤ 1) (kT : Transverse) : ContinuousAt (zeroSkewnessProfile W x kT) 0 := by
  rw [funext (zeroSkewnessProfile_apply W x kT)]
  exact h.continuousAt_deltaT_zero x 0 kT hx (by simp)

/-- The profile depends on `W` only through its values at zero skewness. -/
lemma zeroSkewnessProfile_congr {W W' : Kinematics → ℂ}
    (h : ∀ K ∈ Kinematics.zeroSkewness, W K = W' K) (x : ℝ) (kT : Transverse) :
    zeroSkewnessProfile W x kT = zeroSkewnessProfile W' x kT :=
  funext fun ΔT => h ⟨x, 0, kT, ΔT⟩ (by simp)

/-- The profile of a sum of GTMD functions is the sum of their profiles, as functions. -/
@[simp]
lemma zeroSkewnessProfile_add (W₁ W₂ : Kinematics → ℂ) (x : ℝ) (kT : Transverse) :
    zeroSkewnessProfile (W₁ + W₂) x kT =
      zeroSkewnessProfile W₁ x kT + zeroSkewnessProfile W₂ x kT :=
  funext fun _ => by simp

/-- The profile of a difference of GTMD functions is the difference of their profiles, as
functions. -/
@[simp]
lemma zeroSkewnessProfile_sub (W₁ W₂ : Kinematics → ℂ) (x : ℝ) (kT : Transverse) :
    zeroSkewnessProfile (W₁ - W₂) x kT =
      zeroSkewnessProfile W₁ x kT - zeroSkewnessProfile W₂ x kT :=
  funext fun _ => by simp

/-- The profile of a scalar multiple of a GTMD function is the scalar multiple of its profile. -/
@[simp]
lemma zeroSkewnessProfile_smul (c : ℂ) (W : Kinematics → ℂ) (x : ℝ) (kT : Transverse) :
    zeroSkewnessProfile (c • W) x kT = c • zeroSkewnessProfile W x kT :=
  funext fun _ => by simp

/-- **Conjugate symmetry at zero skewness.** If `W` at the reversed kinematics
`(ξ, Δ_T) ↦ (-ξ, -Δ_T)` is the complex conjugate of `W`, at zero skewness, then each zero-skewness
profile is conjugate-symmetric in `Δ_T`.

For a scalar GTMD function the reversal symmetry is a hypothesis.
`IsHermitianCorrelator.ofReal_wigner_diagonal` obtains it for a helicity-diagonal entry from
`IsHermitianCorrelator.diagonal_reverse`. -/
lemma zeroSkewnessProfile_neg_eq_conj {W : Kinematics → ℂ}
    (hW : ∀ K ∈ Kinematics.zeroSkewness, W K.reverse = conj (W K)) (x : ℝ) (kT ΔT : Transverse) :
    zeroSkewnessProfile W x kT (-ΔT) = conj (zeroSkewnessProfile W x kT ΔT) := by
  have hK : (⟨x, 0, kT, ΔT⟩ : Kinematics).reverse = ⟨x, 0, kT, -ΔT⟩ :=
    Kinematics.ext (by simp) (by simp) (by simp) (by simp)
  simpa only [zeroSkewnessProfile_apply, hK] using hW ⟨x, 0, kT, ΔT⟩ (by simp)

/-! ### The Wigner transform -/

/-- The transverse Wigner transform of a scalar GTMD function `W` at zero skewness: the Fourier
transform `𝓕` of the zero-skewness profile `Δ_T ↦ W(x, 0, k_T, Δ_T)`, evaluated at the transverse
position `b_T`. See the module docstring for the sign of the phase and the `2π` normalisation of
`b_T`. For a non-integrable profile it is Mathlib's junk value `0`
(`wignerTransform_eq_zero_of_not_integrable`). -/
def wignerTransform (W : Kinematics → ℂ) (x : ℝ) (kT bT : Transverse) : ℂ :=
  𝓕 (zeroSkewnessProfile W x kT) bT

lemma wignerTransform_eq_fourier (W : Kinematics → ℂ) (x : ℝ) (kT : Transverse) :
    wignerTransform W x kT = 𝓕 (zeroSkewnessProfile W x kT) :=
  (rfl)

/-- The Wigner transform as the integral of the GTMD at zero skewness against the Fourier atom
`exp(-2πi ⟪b_T, Δ_T⟫)` of `TauCeti.fourierAtom`. -/
lemma wignerTransform_eq_integral_fourierAtom_mul (W : Kinematics → ℂ) (x : ℝ)
    (kT bT : Transverse) :
    wignerTransform W x kT bT = ∫ ΔT, TauCeti.fourierAtom bT ΔT * W ⟨x, 0, kT, ΔT⟩ := by
  rw [wignerTransform_eq_fourier, TauCeti.fourier_eq_integral_fourierAtom_mul]
  simp only [zeroSkewnessProfile_apply]

/-- **The skewness is fixed by the definition.** The Wigner transform depends on `W` only
through its values at zero skewness: two GTMD functions that agree at `ξ = 0` have the same
Wigner transform, whatever their values at `ξ ≠ 0`. -/
theorem wignerTransform_congr {W W' : Kinematics → ℂ}
    (h : ∀ K ∈ Kinematics.zeroSkewness, W K = W' K) :
    wignerTransform W = wignerTransform W' := by
  funext x kT
  rw [wignerTransform_eq_fourier, wignerTransform_eq_fourier, zeroSkewnessProfile_congr h]

/-- For a non-integrable zero-skewness profile the Wigner transform is identically zero, the
value Mathlib assigns to a divergent integral; every statement about it beyond this one needs
integrability of the profile. -/
theorem wignerTransform_eq_zero_of_not_integrable {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (h : ¬Integrable (zeroSkewnessProfile W x kT)) :
    wignerTransform W x kT = 0 := by
  rw [wignerTransform_eq_fourier, Real.fourier_eq_zero_of_not_integrable h]

/-- For an integrable zero-skewness profile the Wigner transform is continuous in the transverse
position. -/
theorem continuous_wignerTransform {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT)) :
    Continuous (wignerTransform W x kT) := by
  rw [wignerTransform_eq_fourier]
  exact hint.continuous_fourier

/-- **Linearity.** The Wigner transform of a sum of two GTMD functions with integrable
zero-skewness profiles is the sum of their Wigner transforms. -/
theorem wignerTransform_add {W₁ W₂ : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (h₁ : Integrable (zeroSkewnessProfile W₁ x kT)) (h₂ : Integrable (zeroSkewnessProfile W₂ x kT))
    (bT : Transverse) :
    wignerTransform (W₁ + W₂) x kT bT =
      wignerTransform W₁ x kT bT + wignerTransform W₂ x kT bT := by
  simp only [wignerTransform_eq_fourier, zeroSkewnessProfile_add, h₁.fourier_add h₂, Pi.add_apply]

/-- **Linearity.** The Wigner transform of a difference of two GTMD functions with integrable
zero-skewness profiles, such as the same projection along two link paths, is the difference of
their Wigner transforms. -/
theorem wignerTransform_sub {W₁ W₂ : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (h₁ : Integrable (zeroSkewnessProfile W₁ x kT)) (h₂ : Integrable (zeroSkewnessProfile W₂ x kT))
    (bT : Transverse) :
    wignerTransform (W₁ - W₂) x kT bT =
      wignerTransform W₁ x kT bT - wignerTransform W₂ x kT bT := by
  simp only [wignerTransform_eq_fourier, zeroSkewnessProfile_sub, h₁.fourier_sub h₂, Pi.sub_apply]

/-- **Homogeneity.** The Wigner transform commutes with complex scalar multiples of `W`. No
integrability is needed. -/
@[simp]
theorem wignerTransform_smul (c : ℂ) (W : Kinematics → ℂ) (x : ℝ) (kT bT : Transverse) :
    wignerTransform (c • W) x kT bT = c * wignerTransform W x kT bT := by
  simp only [wignerTransform_eq_fourier, zeroSkewnessProfile_smul, Real.fourier_const_smul,
    Pi.smul_apply, smul_eq_mul]

/-- **Fourier inversion.** If the zero-skewness profile and the Wigner transform are integrable
and the profile is continuous at `Δ_T`, the inverse Fourier transform of the Wigner transform at
`Δ_T` is the GTMD `W(x, 0, k_T, Δ_T)`. No positive definiteness is needed. -/
theorem fourierInv_wignerTransform_apply {W : Kinematics → ℂ} {x : ℝ} {kT ΔT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (hρint : Integrable (wignerTransform W x kT))
    (hΔ : ContinuousAt (zeroSkewnessProfile W x kT) ΔT) :
    𝓕⁻ (wignerTransform W x kT) ΔT = W ⟨x, 0, kT, ΔT⟩ := by
  rw [wignerTransform_eq_fourier] at hρint ⊢
  exact (hint.fourierInv_fourier_eq hρint hΔ).trans (zeroSkewnessProfile_apply W x kT ΔT)

/-- **The transverse-position marginal.** If the zero-skewness profile and the Wigner transform
are integrable and the profile is continuous at `Δ_T = 0`, the Wigner transform integrates over
the transverse plane to the forward value `W(x, 0, k_T, 0)`. This is Fourier inversion
(`fourierInv_wignerTransform_apply`) at the origin. -/
theorem integral_wignerTransform {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (hρint : Integrable (wignerTransform W x kT))
    (h0 : ContinuousAt (zeroSkewnessProfile W x kT) 0) :
    ∫ bT, wignerTransform W x kT bT = W ⟨x, 0, kT, 0⟩ := by
  rw [← Real.fourierInv_apply_zero]
  exact fourierInv_wignerTransform_apply hint hρint h0

/-! ### Reality -/

/-- The transverse Wigner distribution: the real part of the Wigner transform. Under the
conjugate symmetry of `zeroSkewnessProfile_neg_eq_conj` the Wigner transform is real
(`ofReal_wigner`), so the real part loses nothing. -/
def wigner (W : Kinematics → ℂ) (x : ℝ) (kT bT : Transverse) : ℝ :=
  (wignerTransform W x kT bT).re

lemma wigner_def (W : Kinematics → ℂ) (x : ℝ) (kT bT : Transverse) :
    wigner W x kT bT = (wignerTransform W x kT bT).re :=
  (rfl)

/-- **Reality of the Wigner distribution.** If the zero-skewness profile is conjugate-symmetric,
`W(x, 0, k_T, -Δ_T) = conj W(x, 0, k_T, Δ_T)`, the Wigner transform is real: it is the coercion
of the Wigner distribution. No integrability is needed. The hypothesis follows from the reversal
symmetry `W K.reverse = conj (W K)` at zero skewness by `zeroSkewnessProfile_neg_eq_conj`.
`IsHermitianCorrelator.ofReal_wigner_diagonal` supplies the helicity-diagonal case from the
Hermitian-correlator assumptions. -/
theorem ofReal_wigner {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hW : ∀ ΔT, zeroSkewnessProfile W x kT (-ΔT) = conj (zeroSkewnessProfile W x kT ΔT))
    (bT : Transverse) :
    (wigner W x kT bT : ℂ) = wignerTransform W x kT bT := by
  rw [wigner_def, wignerTransform_eq_fourier]
  exact (TauCeti.fourier_eq_re_of_map_neg_eq_conj _ hW bT).symm

/-- The Wigner transform of a helicity-diagonal entry of a Hermitian GTMD correlator is real. -/
theorem IsHermitianCorrelator.ofReal_wigner_diagonal {ι : Type*}
    {W : Kinematics → Matrix ι ι ℂ} (h : IsHermitianCorrelator W)
    (i : ι) (x : ℝ) (kT bT : Transverse) :
    (wigner (fun K => W K i i) x kT bT : ℂ) = wignerTransform (fun K => W K i i) x kT bT := by
  refine ofReal_wigner (zeroSkewnessProfile_neg_eq_conj (fun K hK => ?_) x kT) bT
  have hξ : K.skewness = 0 := (Kinematics.mem_zeroSkewness_iff K).1 hK
  exact h.diagonal_reverse (by simp [hξ]) i

/-- For an integrable zero-skewness profile the Wigner distribution is continuous in the
transverse position. -/
theorem continuous_wigner {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT)) :
    Continuous (wigner W x kT) :=
  Complex.continuous_re.comp (continuous_wignerTransform hint)

/-- **The transverse-position marginal of the Wigner distribution.** Under the hypotheses of
`integral_wignerTransform`, the Wigner distribution integrates over the transverse plane to the
real part of the forward value `W(x, 0, k_T, 0)`. -/
theorem integral_wigner {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (hρint : Integrable (wignerTransform W x kT))
    (h0 : ContinuousAt (zeroSkewnessProfile W x kT) 0) :
    ∫ bT, wigner W x kT bT = (W ⟨x, 0, kT, 0⟩).re := by
  simp only [wigner_def]
  rw [← integral_wignerTransform hint hρint h0]
  exact integral_re hρint

/-- The transverse-position marginal of a Hermitian GTMD's helicity-diagonal Wigner distribution
equals the forward helicity-diagonal entry when the transfer profile is continuous at zero and
both the profile and its transform are integrable. -/
theorem IsHermitianCorrelator.ofReal_integral_wigner_diagonal {ι : Type*}
    {W : Kinematics → Matrix ι ι ℂ} (h : IsHermitianCorrelator W) (i : ι) {x : ℝ}
    {kT : Transverse} (hint : Integrable (zeroSkewnessProfile (fun K => W K i i) x kT))
    (hρint : Integrable (wignerTransform (fun K => W K i i) x kT))
    (h0 : ContinuousAt (zeroSkewnessProfile (fun K => W K i i) x kT) 0) :
    (↑(∫ bT, wigner (fun K => W K i i) x kT bT) : ℂ) = W ⟨x, 0, kT, 0⟩ i i := by
  rw [integral_wigner hint hρint h0]
  exact (h.isHermitian_forward kT).coe_re_apply_self i

open scoped Matrix.Norms.Elementwise in
/-- For a regular Hermitian GTMD, the helicity-diagonal Wigner marginal equals the forward entry
when the transfer profile and its transform are integrable. Continuity at zero follows from
regularity on the physical domain and vanishing outside longitudinal support. -/
theorem Assumptions.ofReal_integral_wigner_diagonal {ι : Type*} [Fintype ι]
    {W : Kinematics → Matrix ι ι ℂ} (h : Assumptions W) (i : ι) {x : ℝ}
    {kT : Transverse} (hint : Integrable (zeroSkewnessProfile (fun K => W K i i) x kT))
    (hρint : Integrable (wignerTransform (fun K => W K i i) x kT)) :
    (↑(∫ bT, wigner (fun K => W K i i) x kT bT) : ℂ) = W ⟨x, 0, kT, 0⟩ i i := by
  apply h.toIsHermitianCorrelator.ofReal_integral_wigner_diagonal i hint hρint
  by_cases hx : |x| ≤ 1
  · exact (h.toRegularity.matrix_apply i i).continuousAt_zeroSkewnessProfile hx kT
  · have hzero : zeroSkewnessProfile (fun K => W K i i) x kT = fun _ => 0 := by
      funext ΔT
      rw [zeroSkewnessProfile_apply, h.supportX ⟨x, 0, kT, ΔT⟩ (by simp) (lt_of_not_ge hx)]
      simp
    rw [hzero]
    exact continuousAt_const

/-- **Linearity.** The Wigner distribution of a sum of two GTMD functions with integrable
zero-skewness profiles is the sum of their Wigner distributions. -/
theorem wigner_add {W₁ W₂ : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (h₁ : Integrable (zeroSkewnessProfile W₁ x kT)) (h₂ : Integrable (zeroSkewnessProfile W₂ x kT))
    (bT : Transverse) :
    wigner (W₁ + W₂) x kT bT = wigner W₁ x kT bT + wigner W₂ x kT bT := by
  simp only [wigner_def, wignerTransform_add h₁ h₂, Complex.add_re]

/-- **Linearity.** The Wigner distribution of a difference of two GTMD functions with integrable
zero-skewness profiles is the difference of their Wigner distributions. -/
theorem wigner_sub {W₁ W₂ : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (h₁ : Integrable (zeroSkewnessProfile W₁ x kT)) (h₂ : Integrable (zeroSkewnessProfile W₂ x kT))
    (bT : Transverse) :
    wigner (W₁ - W₂) x kT bT = wigner W₁ x kT bT - wigner W₂ x kT bT := by
  simp only [wigner_def, wignerTransform_sub h₁ h₂, Complex.sub_re]

/-- **Homogeneity.** The Wigner distribution commutes with real scalar multiples of `W`. No
integrability is needed. -/
@[simp]
theorem wigner_smul (c : ℝ) (W : Kinematics → ℂ) (x : ℝ) (kT bT : Transverse) :
    wigner (c • W) x kT bT = c * wigner W x kT bT := by
  have hc : c • W = (c : ℂ) • W := funext fun _ => (Complex.coe_smul c _).symm
  simp only [hc, wigner_def, wignerTransform_smul, Complex.re_ofReal_mul]

/-! ### Positivity -/

/-- **Non-negativity from positive definiteness.** If the zero-skewness profile is continuous and
positive definite, the Wigner transform is non-negative, in particular real. No integrability is
needed: the transform of a non-integrable profile is `0`. -/
theorem wignerTransform_nonneg {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT)) (bT : Transverse) :
    0 ≤ wignerTransform W x kT bT := by
  rw [wignerTransform_eq_fourier]
  exact TauCeti.fourier_nonneg_of_isPositiveDefiniteSub hcont hpd bT

/-- **Non-negativity from positive definiteness.** If the zero-skewness profile is continuous and
positive definite, the Wigner distribution is non-negative. No integrability is needed. -/
theorem wigner_nonneg {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT)) (bT : Transverse) :
    0 ≤ wigner W x kT bT :=
  (Complex.nonneg_iff.mp (wignerTransform_nonneg hcont hpd bT)).1

/-- **Non-negativity from a positive semidefinite kernel.** If the zero-skewness profile is
continuous and its subtraction kernel `(a, b) ↦ W(x, 0, k_T, a - b)` is positive semidefinite, the
Wigner transform is non-negative, in particular real. This is the form used when positivity of
the GTMD is known only as a matrix bound. No integrability is needed. -/
theorem wignerTransform_nonneg_of_posSemidef {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile W x kT (a - b))
    (bT : Transverse) :
    0 ≤ wignerTransform W x kT bT :=
  wignerTransform_nonneg hcont (TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr hpd) bT

/-- **Non-negativity from a positive semidefinite kernel.** If the zero-skewness profile is
continuous and its subtraction kernel `(a, b) ↦ W(x, 0, k_T, a - b)` is positive semidefinite, the
Wigner distribution is non-negative. No integrability is needed. -/
theorem wigner_nonneg_of_posSemidef {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile W x kT (a - b))
    (bT : Transverse) :
    0 ≤ wigner W x kT bT := by
  rw [wigner_def, wignerTransform_eq_fourier]
  exact TauCeti.fourier_re_nonneg_of_posSemidef _ hpd hcont bT

/-- **Integrability from positive definiteness.** If the zero-skewness profile is integrable,
continuous and positive definite, its Wigner transform is integrable, which is the integrability
hypothesis of `integral_wignerTransform`. -/
theorem integrable_wignerTransform {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT)) :
    Integrable (wignerTransform W x kT) := by
  rw [wignerTransform_eq_fourier]
  exact TauCeti.integrable_fourier_of_posSemidef _ hpd.posSemidef hint hcont

/-- If the zero-skewness profile is integrable, continuous and positive definite, the Wigner
distribution is integrable over the transverse plane. -/
theorem integrable_wigner {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT)) :
    Integrable (wigner W x kT) :=
  (integrable_wignerTransform hint hcont hpd).re

/-- **The positivity criterion for the Wigner distribution.** An integrable zero-skewness profile
`F = (Δ_T ↦ W(x, 0, k_T, Δ_T))` is continuous and positive definite in the transverse momentum
transfer if and only if its Wigner transform is a non-negative (in particular real) density in the
transverse position whose inverse Fourier transform is `F`. For an integrable profile at fixed
`(x, k_T)`, non-negativity (hence reality) of the Wigner transform, together with the inversion
clause, is thus equivalent to continuity and positive definiteness of the GTMD in `Δ_T`. Under
these conditions the Wigner transform is integrable (`integrable_wignerTransform`). This is
Bochner's theorem in the `L¹` form
`TauCeti.continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq`. -/
theorem continuous_and_isPositiveDefiniteSub_zeroSkewnessProfile_iff {W : Kinematics → ℂ}
    {x : ℝ} {kT : Transverse} (hint : Integrable (zeroSkewnessProfile W x kT)) :
    Continuous (zeroSkewnessProfile W x kT) ∧
        TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT) ↔
      (∀ bT, 0 ≤ wignerTransform W x kT bT) ∧
        𝓕⁻ (wignerTransform W x kT) = zeroSkewnessProfile W x kT := by
  rw [wignerTransform_eq_fourier]
  exact TauCeti.continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq
    hint

/-- For an integrable transfer profile continuous at the origin, the Wigner transform is
non-negative and inverts to the profile exactly when the profile is positive definite.
Positive definiteness promotes continuity at the origin to continuity everywhere. -/
theorem isPositiveDefiniteSub_zeroSkewnessProfile_iff {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (h0 : ContinuousAt (zeroSkewnessProfile W x kT) 0) :
    TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT) ↔
      (∀ bT, 0 ≤ wignerTransform W x kT bT) ∧
        𝓕⁻ (wignerTransform W x kT) = zeroSkewnessProfile W x kT := by
  rw [← continuous_and_isPositiveDefiniteSub_zeroSkewnessProfile_iff hint]
  exact ⟨fun hpd => ⟨hpd.continuous_of_continuousAt_zero h0, hpd⟩, And.right⟩

/-- **The positivity criterion, kernel form.** The criterion
`continuous_and_isPositiveDefiniteSub_zeroSkewnessProfile_iff` with positive definiteness stated
as positive semidefiniteness of the subtraction kernel `(a, b) ↦ W(x, 0, k_T, a - b)`, the form in
which it meets matrix positivity bounds. -/
theorem continuous_and_posSemidef_zeroSkewnessProfile_iff {W : Kinematics → ℂ} {x : ℝ}
    {kT : Transverse} (hint : Integrable (zeroSkewnessProfile W x kT)) :
    (Continuous (zeroSkewnessProfile W x kT) ∧
        Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile W x kT (a - b)) ↔
      (∀ bT, 0 ≤ wignerTransform W x kT bT) ∧
        𝓕⁻ (wignerTransform W x kT) = zeroSkewnessProfile W x kT := by
  rw [wignerTransform_eq_fourier]
  exact TauCeti.continuous_and_posSemidef_iff_fourier_nonneg_and_fourierInv_fourier_eq hint

/-- For an integrable transfer profile continuous at the origin, the subtraction kernel is
positive semidefinite exactly when the Wigner transform is non-negative and inverts to the
profile. This is the kernel form of `isPositiveDefiniteSub_zeroSkewnessProfile_iff`. -/
theorem posSemidef_zeroSkewnessProfile_iff {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (h0 : ContinuousAt (zeroSkewnessProfile W x kT) 0) :
    (Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile W x kT (a - b)) ↔
      (∀ bT, 0 ≤ wignerTransform W x kT bT) ∧
        𝓕⁻ (wignerTransform W x kT) = zeroSkewnessProfile W x kT :=
  TauCeti.isPositiveDefiniteSub_iff_posSemidef.symm.trans
    (isPositiveDefiniteSub_zeroSkewnessProfile_iff hint h0)

/-- **The Bochner measure of the profile.** If the zero-skewness profile is integrable, continuous
and positive definite, its Bochner representing measure `TauCeti.bochnerMeasure`, the unique finite
measure `μ` with `W(x, 0, k_T, Δ_T) = ∫ exp(-2πi ⟪Δ_T, q⟫) dμ(q)`, has density
`q ↦ ρ(x, k_T, -q)` with respect to Lebesgue measure. Both `wignerTransform` and
`TauCeti.fourierAtom` carry the phase `exp(-2πi ⟪·, ·⟫)`; the reflection `q ↦ -q` arises because
Fourier inversion recovers the profile as `𝓕⁻ ρ`, whose phase is `exp(+2πi ⟪·, ·⟫)`. -/
theorem bochnerMeasure_zeroSkewnessProfile {W : Kinematics → ℂ} {x : ℝ} {kT : Transverse}
    (hint : Integrable (zeroSkewnessProfile W x kT))
    (hcont : Continuous (zeroSkewnessProfile W x kT))
    (hpd : TauCeti.IsPositiveDefiniteSub (zeroSkewnessProfile W x kT)) :
    TauCeti.bochnerMeasure (zeroSkewnessProfile W x kT) =
      volume.withDensity fun q => ENNReal.ofReal (wigner W x kT (-q)) := by
  simpa only [wigner_def, wignerTransform_eq_fourier] using
    TauCeti.bochnerMeasure_eq_withDensity_re_fourier_neg hint hcont hpd

end GTMD
end Parton
end Particles
end EpsilonEridani
