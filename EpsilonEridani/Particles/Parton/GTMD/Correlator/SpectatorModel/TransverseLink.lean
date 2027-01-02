/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.GaugePotential
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.AtCutoff

/-!
# The transverse staple link in the spectator correlator

The model uses `TMD.LinkPath.staplePathAtCutoff` with the minus-coordinate form and its
normalized direction `ofLightFront 0 1 0`. The legs preserve the shared plus coordinate of the
light-front field points and end at minus coordinate `Λ`, so the far segment is purely transverse.
The Wilson link along that segment converges pointwise to `transverseLinkAtFutureInfinity`
at each spectator position.
The two longitudinal links are trivial in the original spectator representative, which is in
light-cone gauge. Deleting the far segment in that representative gives the same correlator as
setting the link parameter `q` to zero, with the original fields and target states. The correlators
for the common-minus-cutoff staple and the equal-leg-length staple converge to the same complex
value in each spin channel
(`tendsto_correlatorAtMinusCutoff` and `tendsto_correlator`).

The full correlator is invariant under simultaneous gauge transformations of the quark fields
and the link. The transformation `decayingLorenzGaugePhase` gives a Lorenz-gauge potential
that vanishes as the minus coordinate tends to infinity at fixed spectator, plus and
transverse coordinates.
The transformation makes the far segment trivial at every common minus cutoff.
Its transformed legs give the full correlator.

By `GTMD.SpectatorModel.tendsto_correlator`, the surviving phase shifts the limiting transverse
Gaussian by `-q`. When the spin insertion has positive real weight, the real part of the full
correlator is strictly smaller in the limit if the shift increases the squared distance to the
Gaussian centre. At the target transverse momentum every nonzero `q` increases that distance.

## Main definitions

* `GTMD.SpectatorModel.correlatorAtMinusCutoff` uses both far endpoints
  at the same minus coordinate.
* `GTMD.SpectatorModel.correlatorWithoutTransverseLink` uses the two legs in the original
  light-cone gauge.
* `GTMD.SpectatorModel.decayingLorenzGaugeCorrelator` uses the transformed legs to give the full
  correlator in the decaying Lorenz gauge.

## Main results

* `GTMD.SpectatorModel.gauge_link_transverse_not_removable` proves that removing the transverse
  link in the original light-cone gauge gives a strictly larger real-part limit than the full
  correlator computed from the Lorenz-gauge legs. The comparison is at the target transverse
  momentum for a nonzero shift and positive real spin weight.

## References

* A. V. Belitsky, X. Ji and F. Yuan, *Final state interactions and gauge invariant parton
  distributions*, Nucl. Phys. B 656 (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open Fermion Fermion.Dirac Filter Gaussian LightFront Lorentz.Vector MeasureTheory Topology
open LinearMap.BilinForm.LightConeBasis
open scoped InnerProductSpace

local notation "E[" i "," j "]" =>
  chiralBasis.end (i, j)

local notation "minusCutoffEndpoint" =>
  Module.Dual.cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0)

local notation "minusCutoffStaple" =>
  TMD.LinkPath.staplePathAtCutoff (minus (minkowskiAxis 2)) (ofLightFront 0 1 0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the model's light-cone gauge, the common-cutoff staple is the transverse link
at the same cutoff and zero longitudinal field separation. -/
theorem pathLink_staplePathAtCutoff_ofLightFront (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) :
    (gaugeLink q).pathLink (minusCutoffStaple Λ
      (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))) = stapleLink q Λ (0, z.2) := by
  rw [TMD.LinkPath.pathLink_staplePathAtCutoff_of_isAxialGauge
    (isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)),
    cutoffEndpoint_ofLightFront_minus, cutoffEndpoint_ofLightFront_minus,
    gaugeLink_atMinusCutoff_eq_stapleLink]

/-- The forward spectator profile using the staple whose two far endpoints have minus
coordinate `Λ`. The legs preserve the fields' shared plus coordinate, so both far endpoints
have the same plus and minus coordinates and their separation is purely transverse. -/
def minusCutoffStapleProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) : ℝ × Transverse → ℂ :=
  quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
    (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val

theorem minusCutoffStapleProfile_def (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    minusCutoffStapleProfile q p u A Λ α β =
      quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
        (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (targetState p α).val (targetState p β).val := (rfl)

/-- At zero transverse separation the common-cutoff staple can be replaced by the straight link. -/
theorem minusCutoffStapleProfile_apply_transverse_zero (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (s : ℝ) :
    minusCutoffStapleProfile q p u A Λ α β (s, 0) =
      quarkLightFrontProfileOfLink phaseMul (quarkField p u) A () (gaugeLink q)
        (targetState p α).val (targetState p β).val (s, 0) := by
  simp only [minusCutoffStapleProfile_def, quarkLightFrontProfileOfLink_def]
  have hZero : (2 : ℝ)⁻¹ • (0 : Transverse) = 0 := smul_zero _
  simp only [hZero, neg_zero]
  rw [TMD.LinkPath.pathLink_staplePathAtCutoff_of_sub_mem_span_singleton _ _ Λ
    (ofLightFront_sub_mem_span_singleton 0 (-(s / 2)) (s / 2) 0)]

/-- At parameter zero, the full staple profile reduces to the zero-link profile at cutoff zero. -/
@[simp]
theorem minusCutoffStapleProfile_zero (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    minusCutoffStapleProfile 0 p u A Λ α β =
      quarkLightFrontProfile (gaugeLink 0) phaseMul (quarkField p u) A ()
        TMD.LinkPath.stapleFuture 0 (targetState p α) (targetState p β) := by
  simp only [minusCutoffStapleProfile_def, quarkLightFrontProfile_gaugeLink_zero,
    TMD.LinkPath.pathLink_staplePathAtCutoff, gaugeLink_zero_apply, mul_one]

private theorem continuous_integral_stapleLink_zero_minus (q : Transverse) (Λ : ℝ) :
    Continuous fun z : ℝ × Transverse => ∫ s : ℝ × Transverse,
      (stapleLink q Λ (0, z.2) s : ℂ) * prodGaussian 2 s :=
  (continuous_integral_stapleLink q Λ).comp (continuous_const.prodMk continuous_snd)

private theorem integrable_minusCutoffStapleProfile_single (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (Λ : ℝ) (α β : ι) (i j : Fin 4) :
    Integrable (minusCutoffStapleProfile q p u E[i,j] Λ α β) := by
  rw [minusCutoffStapleProfile]
  apply integrable_quarkLightFrontProfileOfLink_single p u (α, i) (β, j)
  simpa only [pathLink_staplePathAtCutoff_ofLightFront] using
    (continuous_integral_stapleLink_zero_minus q Λ).aestronglyMeasurable

/-- The profile of the common-minus-cutoff staple is integrable at every cutoff. -/
theorem integrable_minusCutoffStapleProfile (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    Integrable (minusCutoffStapleProfile q p u A Λ α β) := by
  rw [minusCutoffStapleProfile_def]
  apply (forall_integrable_quarkLightFrontProfileOfLink_iff phaseMul (quarkField p u) ()
    (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val).2 _ A
  intro i j
  simpa only [minusCutoffStapleProfile_def] using
    integrable_minusCutoffStapleProfile_single q p u Λ α β i j

/-- The forward correlator for the staple with both far endpoints at minus coordinate `Λ`. -/
def correlatorAtMinusCutoff (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT (minusCutoffStapleProfile q p u A Λ α β)

theorem correlatorAtMinusCutoff_def (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorAtMinusCutoff q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT (minusCutoffStapleProfile q p u A Λ α β) :=
  (rfl)

/-- At parameter zero, the common-cutoff correlator equals the zero-cutoff baseline. -/
@[simp]
theorem correlatorAtMinusCutoff_zero (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorAtMinusCutoff 0 p u A Λ α β x kT = correlator 0 p u A 0 α β x kT := by
  rw [correlatorAtMinusCutoff_def, minusCutoffStapleProfile_zero, correlator_def,
    regularQuarkCorrelator_forward]

/-- The common-minus-cutoff correlator is invariant under a simultaneous gauge transformation
of the fields and the link. -/
theorem correlatorAtMinusCutoff_gaugeLink_smul (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse)
    (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle)) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    quarkCorrelatorFourier (x * plusComponent p) kT
      (quarkLightFrontProfileOfLink ρ ψΩ A ()
        (fun a b => (Ω • gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (targetState p α).val (targetState p β).val) =
      correlatorAtMinusCutoff q p u A Λ α β x kT := by
  rw [correlatorAtMinusCutoff_def, minusCutoffStapleProfile_def]
  simpa only [TMD.LinkPath.pathLink_staplePathAtCutoff_smul] using
    quarkCorrelatorFourier_quarkLightFrontProfileOfLink_mul_mul_inv phaseMul (quarkField p u) A () Ω
      (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
      (targetState p α).val (targetState p β).val (x * plusComponent p) kT

/-- The common-minus-cutoff correlator converges to the same complex limit as the
equal-leg-length correlator in `tendsto_correlator`. -/
theorem tendsto_correlatorAtMinusCutoff (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => correlatorAtMinusCutoff q p u A Λ α β x kT) atTop
      (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
        (momentumDensity q p x kT * spinWeight u A α β))) := by
  rw [← sum_toMatrix_mul_momentumDensity]
  simp only [correlatorAtMinusCutoff_def, minusCutoffStapleProfile_def,
    ← lightFrontFourier_limitProfile q p u x kT]
  have hSum := sum_mul_quarkCorrelatorFourier (x * plusComponent p) kT
    (Finset.univ ×ˢ Finset.univ)
    (fun ij : Fin 4 × Fin 4 => LinearMap.toMatrix chiralBasis chiralBasis A ij.1 ij.2)
    (fun ij z => limitProfile q p u z (α, ij.1) (β, ij.2))
  simp only [Finset.sum_product] at hSum
  rw [← hSum]
  refine tendsto_quarkCorrelatorFourier_quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
    (fun Λ a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val (fun _ => x * plusComponent p) (fun _ => kT) ?_ ?_
  · refine .of_forall fun Λ i j _ => ?_
    simpa only [minusCutoffStapleProfile_def] using
      integrable_minusCutoffStapleProfile_single q p u Λ α β i j
  · intro i j _
    simpa only [quarkCorrelatorFourier_def] using
      (tendsto_quarkCorrelatorFourier_single q p u (α, i) (β, j) x kT
        (link := fun Λ a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (.of_forall fun Λ => by
          simpa only [pathLink_staplePathAtCutoff_ofLightFront] using
            (continuous_integral_stapleLink_zero_minus q Λ).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          simpa only [pathLink_staplePathAtCutoff_ofLightFront] using
            tendsto_integral_stapleLink q (0, z.2)))

/-- The real part of the common-minus-cutoff correlator converges to the same limit as
the equal-leg-length correlator in `tendsto_re_correlator`. -/
theorem tendsto_re_correlatorAtMinusCutoff (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => (correlatorAtMinusCutoff q p u A Λ α β x kT).re) atTop
      (𝓝 ((16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * (spinWeight u A α β).re))) := by
  rw [← re_mul_momentumDensity_spinWeight]
  exact (Complex.continuous_re.tendsto _).comp (tendsto_correlatorAtMinusCutoff q p u A α β x kT)

/-- The forward quark profile retaining the two common-minus-cutoff leg links in the
original light-cone-gauge representative. -/
def profileWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) : ℝ × Transverse → ℂ :=
  quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
    (fun a b => gaugeLink q a (minusCutoffEndpoint Λ a) * gaugeLink q (minusCutoffEndpoint Λ b) b)
    (targetState p α).val (targetState p β).val

theorem profileWithoutTransverseLink_def (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    profileWithoutTransverseLink q p u A Λ α β =
      quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
        (fun a b => gaugeLink q a (minusCutoffEndpoint Λ a) *
          gaugeLink q (minusCutoffEndpoint Λ b) b)
        (targetState p α).val (targetState p β).val := (rfl)

/-- The forward quark correlator with the rung at common minus coordinate `Λ` omitted,
evaluated in the model's light-cone-gauge representative. It uses the two leg links with the
same Fourier normalization, field points and target states as the full correlator. Under a gauge
change, deleting the rung leaves residual gauge factors at the two far endpoints. They cancel
when the gauge transformation takes the same value at both far endpoints. -/
def correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT (profileWithoutTransverseLink q p u A Λ α β)

theorem correlatorWithoutTransverseLink_def (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT
        (profileWithoutTransverseLink q p u A Λ α β) :=
  (rfl)

/-- With the rung omitted, the two trivial legs give the profile of the model with zero link
parameter. -/
@[simp]
theorem profileWithoutTransverseLink_eq_quarkLightFrontProfile_gaugeLink_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    profileWithoutTransverseLink q p u A Λ α β =
      quarkLightFrontProfile (gaugeLink 0) phaseMul (quarkField p u) A ()
        TMD.LinkPath.stapleFuture 0 (targetState p α) (targetState p β) := by
  rw [profileWithoutTransverseLink_def, quarkLightFrontProfile_gaugeLink_zero]
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  have hLink (a b : Lorentz.Vector) :
      gaugeLink q a (minusCutoffEndpoint Λ a) * gaugeLink q (minusCutoffEndpoint Λ b) b = 1 := by
    obtain ⟨ha, hb⟩ := TMD.LinkPath.staplePathAtCutoff_legs_eq_one hAxial
      (minus (minkowskiAxis 2)) Λ a b
    rw [ha, hb, mul_one]
  simp only [hLink]

/-- The omitted-link profile is integrable at every cutoff. -/
theorem integrable_profileWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    Integrable (profileWithoutTransverseLink q p u A Λ α β) := by
  rw [profileWithoutTransverseLink_eq_quarkLightFrontProfile_gaugeLink_zero]
  exact (isCutoffLimit_stapleFuture 0 p u ()).integrable 0 α β A

/-- Omitting the rung at common minus coordinate `Λ` gives the equal-leg-length correlator
at link parameter and cutoff zero, since both surviving leg links are trivial in the model's
light-cone gauge. -/
@[simp]
theorem correlatorWithoutTransverseLink_eq_correlator_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT = correlator 0 p u A 0 α β x kT := by
  rw [correlator_def, regularQuarkCorrelator_forward, correlatorWithoutTransverseLink_def,
    profileWithoutTransverseLink_eq_quarkLightFrontProfile_gaugeLink_zero]

/-- Deleting the transverse link in light-cone gauge gives the limit with zero link parameter. -/
theorem tendsto_correlatorWithoutTransverseLink (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => correlatorWithoutTransverseLink q p u A Λ α β x kT) atTop
      (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ * (momentumDensity 0 p x kT * spinWeight u A α β))) := by
  simpa only [correlatorWithoutTransverseLink_eq_correlator_zero, correlator_zero] using
    tendsto_correlator 0 p u A α β x kT

/-- A gauge transformation agreeing on the far endpoints almost everywhere preserves the
omitted-link correlator. -/
theorem correlatorWithoutTransverseLink_gaugeLink_smul_of_ae_eq
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse)
    (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle))
    (hΩ : ∀ᵐ z : ℝ × Transverse, Ω (ofLightFront 0 Λ (-((2 : ℝ)⁻¹ • z.2))) =
      Ω (ofLightFront 0 Λ ((2 : ℝ)⁻¹ • z.2))) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    quarkCorrelatorFourier (x * plusComponent p) kT
      (quarkLightFrontProfileOfLink ρ ψΩ A ()
        (fun a b => (Ω • gaugeLink q) a (minusCutoffEndpoint Λ a) *
          (Ω • gaugeLink q) (minusCutoffEndpoint Λ b) b)
        (targetState p α).val (targetState p β).val) =
      correlatorWithoutTransverseLink q p u A Λ α β x kT := by
  rw [correlatorWithoutTransverseLink_def, profileWithoutTransverseLink_def]
  refine quarkCorrelatorFourier_quarkLightFrontProfileOfLink_legs_smul_of_ae_eq
    (gaugeLink q) phaseMul (quarkField p u) A () (minusCutoffEndpoint Λ) Ω
    (targetState p α).val (targetState p β).val (x * plusComponent p) kT ?_
  simpa only [cutoffEndpoint_ofLightFront_minus] using hΩ

private theorem exists_tendsto_re_correlatorAtMinusCutoff_lt
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (α β : ι) (hc : 0 < (spinWeight u A α β).re) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (correlator q p u A Λ α β x kT).re) atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorAtMinusCutoff q p u A Λ α β x kT).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α β x kT).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  refine ⟨_, _, tendsto_re_correlator q p u A α β x kT,
    tendsto_re_correlatorAtMinusCutoff q p u A α β x kT, ?_,
    const_mul_momentumDensity_mul_lt_of_norm_sq_lt q p x kT hc hk⟩
  rw [← re_mul_momentumDensity_spinWeight]
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_correlatorWithoutTransverseLink q p u A α β x kT)

/-- The common-minus-cutoff correlator has strictly smaller real part than the
correlator with the transverse link omitted in the model's light-cone-gauge representative.
This holds at every sufficiently large cutoff when the shift increases the squared transverse
distance and the real spin weight is positive. -/
theorem eventually_re_correlatorAtMinusCutoff_lt_re_correlatorWithoutTransverseLink
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (α β : ι) (hc : 0 < (spinWeight u A α β).re) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    ∀ᶠ Λ in atTop, (correlatorAtMinusCutoff q p u A Λ α β x kT).re <
      (correlatorWithoutTransverseLink q p u A Λ α β x kT).re := by
  obtain ⟨_, _, _, hFull, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlatorAtMinusCutoff_lt q p u A α β hc x kT hk
  exact hFull.eventually_lt hOmitted hlt

/-- The full staples in any gauge-equivalent representative have the
same real-part limit. This limit is strictly below the omitted-link limit in the original
light-cone gauge when the shift increases the squared transverse distance and the real
spin weight is positive. -/
theorem exists_tendsto_re_regularQuarkCorrelator_smul_lt_re_correlatorWithoutTransverseLink
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (α β : ι) (hc : 0 < (spinWeight u A α β).re) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2)
    (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle)) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    let v := targetState p α
    let w := targetState p β
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (regularQuarkCorrelator (Ω • gaugeLink q) ρ ψΩ A ()
        TMD.LinkPath.stapleFuture Λ v w
        (integrable_quarkLightFrontProfile_gaugeLink_smul _ _ _ _ _ _ _ _ _
          ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α β A) Ω) x kT).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (quarkCorrelatorFourier (x * plusComponent p) kT
        (quarkLightFrontProfileOfLink ρ ψΩ A ()
          (fun a b => (Ω • gaugeLink q).pathLink (minusCutoffStaple Λ a b)) v.val w.val)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α β x kT).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  obtain ⟨full, omitted, hFull, hTransverse, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlatorAtMinusCutoff_lt q p u A α β hc x kT hk
  refine ⟨full, omitted, hFull.congr fun Λ => ?_, hTransverse.congr fun Λ => ?_, hOmitted, hlt⟩
  · rw [correlator_def]
    exact congrArg Complex.re (regularQuarkCorrelator_gaugeLink_smul (gaugeLink q)
      (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) A ()
      TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β)
      ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α β _) Ω x kT).symm
  · exact congrArg Complex.re
      (correlatorAtMinusCutoff_gaugeLink_smul q p u _ Λ α β x kT Ω).symm

/-- The forward correlator in the decaying Lorenz gauge, evaluated using its two leg links. -/
def decayingLorenzGaugeCorrelator (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  let ρ := phaseMul (E := E) (p := 2) (μ := volume)
  let Ω := decayingLorenzGaugePhase q
  let ψΩ := fun f z =>
    (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
  quarkCorrelatorFourier (x * plusComponent p) kT
    (quarkLightFrontProfileOfLink ρ ψΩ A ()
      (fun a b => (Ω • gaugeLink q) a (minusCutoffEndpoint Λ a) *
        (Ω • gaugeLink q) (minusCutoffEndpoint Λ b) b)
      (targetState p α).val (targetState p β).val)

theorem decayingLorenzGaugeCorrelator_def (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let Ω := decayingLorenzGaugePhase q
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    decayingLorenzGaugeCorrelator q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT
        (quarkLightFrontProfileOfLink ρ ψΩ A ()
          (fun a b => (Ω • gaugeLink q) a (minusCutoffEndpoint Λ a) *
            (Ω • gaugeLink q) (minusCutoffEndpoint Λ b) b)
          (targetState p α).val (targetState p β).val) := (rfl)

/-- The two legs in the decaying Lorenz gauge give the full common-minus-cutoff correlator. -/
theorem decayingLorenzGaugeCorrelator_eq_correlatorAtMinusCutoff
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac)
    (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    decayingLorenzGaugeCorrelator q p u A Λ α β x kT =
      correlatorAtMinusCutoff q p u A Λ α β x kT := by
  simpa only [decayingLorenzGaugeCorrelator_def, TMD.LinkPath.pathLink_staplePathAtCutoff,
    decayingLorenzGaugeLink_eq_one_atMinusCutoff, mul_one] using
    correlatorAtMinusCutoff_gaugeLink_smul q p u A Λ α β x kT (decayingLorenzGaugePhase q)

/-- The correlator computed from the decaying Lorenz-gauge legs has the full staple limit. -/
theorem tendsto_decayingLorenzGaugeCorrelator (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => decayingLorenzGaugeCorrelator q p u A Λ α β x kT) atTop
      (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ * (momentumDensity q p x kT * spinWeight u A α β))) := by
  simpa only [decayingLorenzGaugeCorrelator_eq_correlatorAtMinusCutoff] using
    tendsto_correlatorAtMinusCutoff q p u A α β x kT

/-- In the decaying Lorenz gauge the two-leg correlator has a strictly smaller real-part limit
than the light-cone-gauge correlator with the transverse link deleted, at the target transverse
momentum for a nonzero shift and positive real spin weight. -/
theorem gauge_link_transverse_not_removable {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι)
    (hc : 0 < (spinWeight u A α β).re) (x : ℝ) :
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (decayingLorenzGaugeCorrelator q p u A Λ α β x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α β x (transversePart p)).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  obtain ⟨full, omitted, _, hFull, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlatorAtMinusCutoff_lt q p u A α β hc x (transversePart p)
      (by simpa using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq))
  exact ⟨full, omitted, by simpa only [decayingLorenzGaugeCorrelator_eq_correlatorAtMinusCutoff],
    hOmitted, hlt⟩

/-- The complex limits differ whenever the shift changes the squared transverse distance and
the spin weight is nonzero, including when its real part vanishes. -/
theorem exists_tendsto_decayingLorenzGaugeCorrelator_ne_correlatorWithoutTransverseLink
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι)
    (hc : spinWeight u A α β ≠ 0) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 ≠ ‖kT - transversePart p + q‖ ^ 2) :
    ∃ full omitted : ℂ,
      Tendsto (fun Λ => decayingLorenzGaugeCorrelator q p u A Λ α β x kT) atTop (𝓝 full) ∧
      Tendsto (fun Λ => correlatorWithoutTransverseLink q p u A Λ α β x kT) atTop (𝓝 omitted) ∧
      full ≠ omitted := by
  refine ⟨_, _, tendsto_decayingLorenzGaugeCorrelator q p u A α β x kT,
    tendsto_correlatorWithoutTransverseLink q p u A α β x kT, ?_⟩
  have hNorm : (16 * (Real.pi : ℂ) ^ 3)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
  intro h
  have hd := mul_right_cancel₀ hc (mul_left_cancel₀ hNorm h)
  exact ((momentumDensity_ne_momentumDensity_zero_iff q p x kT).2 hk)
      (Complex.ofReal_injective hd)

/-- A nonzero diagonal spectator amplitude gives the same strict comparison for its matrix unit. -/
theorem gauge_link_transverse_not_removable_diagonal {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0) (x : ℝ) :
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (decayingLorenzGaugeCorrelator q p u E[i,i] Λ α α x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ =>
        (correlatorWithoutTransverseLink q p u E[i,i] Λ α α x (transversePart p)).re)
        atTop (𝓝 omitted) ∧ full < omitted :=
  gauge_link_transverse_not_removable hq p u E[i,i] α α
    (by
      rw [spinWeight_end]
      exact (re_inner_self_pos (𝕜 := ℂ)).2 hu) x

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel
