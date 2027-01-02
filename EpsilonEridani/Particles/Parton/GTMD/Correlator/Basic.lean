/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.Parton.GTMD.Kinematics
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Group.MeasureExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The unintegrated off-forward quark correlator

The generalized transverse-momentum-dependent parton distributions (GTMDs) of a quark are the
amplitudes of the off-forward quark correlator, Fourier transformed over both the light-cone and
the transverse separation of the two quark fields, so that the conjugate momentum variables — the
momentum fraction `x` and the transverse parton momentum `k_T` — are not integrated over,

`W^[Γ](x, k_T) = (1/2) ∫ dz⁻ d²z_T / (2π)³ e^{i k·z} ⟨p'| ψ‾(-z/2) Γ 𝒲[-z/2, z/2] ψ(z/2) |p⟩`

at `z⁺ = 0`, with `k⁺ = x P⁺` for the average hadron momentum `P = (p + p') / 2`. Because the
fields are transversely separated, the gauge link `𝒲` between them is not determined by its
endpoints: it runs along a link path, the future-pointing staple, the past-pointing staple or the
straight line of `TMD.LinkPath`, and the path is an explicit argument of the regular correlator.
In `TMD.LinkPath.cutoffPath`, both far endpoints are displaced by `Λ • n` for `stapleFuture`
and by `-Λ • n` for `staplePast`. The `straight` path ignores `Λ`.
The separate `TMD.LinkPath.staplePathAtCutoff` construction puts both far endpoints at the
coordinate `Λ` when `f n ≠ 0`, where `f` is the cutoff form and `n` is the leg direction.
When `f n = 0`, both legs collapse.
For the explicit spectator model and its common-minus-cutoff staple, the link limit
`GTMD.SpectatorModel.tendsto_gaugeLink_apply_atMinusCutoff` is pointwise in the spectator
position. Its correlator limit is `GTMD.SpectatorModel.tendsto_correlatorAtMinusCutoff`.

The field-theoretic model is the one of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the
quark field maps external states to colour-valued Dirac spinors (`QuarkSpinor`), the spin
endomorphism `A` represents `γ⁰Γ`, and the link is an external classical gauge link
`TMD.GaugeLink` acting on colour through `ρ`. The correlator is set up in the light-front frame:
the separation is `z = ofLightFront 0 z⁻ z_T`, and the staple legs run along the light-like
direction `ofLightFront 0 1 0`, the direction of `z⁻`. The transverse momentum `k_T` is the
transverse momentum of the parton in that frame; when the average hadron momentum has no
transverse part it is the GTMD variable `GTMD.Kinematics.kT` of `GTMD.Kinematics.ofMomenta`
(`GTMD.Kinematics.kT_ofMomenta`, `LightFront.relativeTransverse_of_transversePart_eq_zero`).
The integral is a Bochner integral over `(z⁻, z_T) ∈ ℝ × Transverse`, and the integrability
of the profile is an explicit argument of the regular correlator, as for
`GPD.regularQuarkCorrelator`. Rescaling, exchanging the hadrons and gauge transformations
preserve it (`GTMD.integrable_quarkLightFrontProfile_swap` and its siblings).

The external states are labelled by the hadron momenta, and a family of them indexed by hadron
helicities gives the correlator as a matrix in the helicity indices,
`GTMD.regularQuarkCorrelatorMatrix`. Exchanging the two hadrons is the kinematic reversal
`(ξ, Δ_T) ↦ (-ξ, -Δ_T)` of `GTMD.Kinematics.reverse` (`GTMD.Kinematics.reverse_ofMomenta`).

## Main definitions

* `GTMD.quarkBilocalOfLinkPath`: the quark bilocal `GPD.quarkBilocalOfLink` with the gauge link
  along a link path.
* `GTMD.quarkLightFrontProfile`: the bilocal at the light-front separation `(z⁻, z_T)`.
* `GTMD.quarkLightFrontProfileOfLink`: the profile from a supplied endpoint link function.
* `GTMD.quarkCorrelatorFourier`: the normalized quark correlator transform of a supplied profile.
* `GTMD.lightFrontFourier`: the Fourier transform on light-front separations shared by the
  quark and gluon correlators.
* `GTMD.regularQuarkCorrelator`: the unintegrated off-forward quark correlator.
* `GTMD.regularQuarkCorrelatorMatrix`: the correlator as a matrix in the hadron helicities.

## Main results

* `GTMD.regularQuarkCorrelatorMatrix_swap`: **hermiticity** — exchanging the hadrons and taking
  the adjoint spin insertion gives the conjugate transpose of the helicity matrix, for every link
  path; `GTMD.regularQuarkCorrelatorMatrix_swap_of_chiralAdjoint_eq` is the case of a
  self-adjoint insertion and `GTMD.regularQuarkCorrelatorMatrix_vectorSpinInsertion_swap` the
  vector case `Γ = γ·w`.
* `GTMD.regularQuarkCorrelatorMatrix_swap_ofMomenta`: hermiticity at the GTMD kinematics with no
  transverse average momentum, where exchanging the hadrons is `GTMD.Kinematics.reverse`.
* `GTMD.regularQuarkCorrelator_gaugeLink_smul`, `GTMD.regularQuarkCorrelatorMatrix_gaugeLink_smul`:
  the correlator and its helicity matrix are gauge invariant along every link path.
* `GTMD.regularQuarkCorrelator_endLift`, `GTMD.regularQuarkCorrelatorMatrix_endLift`: acting by a
  spin endomorphism `S` on both fields turns the insertion `A` into `S† A S`.
* `GTMD.regularQuarkCorrelator_forward`: for equal hadron momenta `p` the parton has `k⁺ = x p⁺`.
* `GTMD.regularQuarkCorrelator_ofMomenta`: at the kinematics `GTMD.Kinematics.ofMomenta p p' k`
  with no transverse average momentum, the correlator is evaluated at `k⁺ / P⁺` and the transverse
  part of `k`.
* `GTMD.quarkBilocalOfLinkPath_map`: covariance of the bilocal under a linear map of spacetime
  with simultaneous transport of the fields and link.
* `GTMD.quarkBilocalOfLinkPath_straight`, `GTMD.quarkBilocalOfLinkPath_of_sub_mem_span_singleton`:
  along the straight path, and along every path at separation along the legs, the bilocal is the
  straight-link bilocal `GPD.quarkBilocal`.
* `GTMD.quarkLightFrontProfile_mk_zero`: at zero transverse separation every link path gives
  the straight-link light-cone profile `GPD.quarkLightConeProfile` of the off-forward
  collinear correlator, at the light-cone variable `P⁺ z⁻`.
* `GTMD.regularQuarkCorrelator_eq_integral_minkowskiProduct`: the phase is `e^{i k·z}` for every
  parton momentum `k` with `k⁺ = x P⁺` and transverse part `k_T`.

## References

* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323: the definition of the correlator and its
  hermiticity constraint.
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  arXiv:hep-ph/0307382, §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor) (L : TMD.LinkPath)

/-! ### The bilocal with a link path -/

/-- The flavour-`f` quark bilocal `⟨v| ψ‾(a) Γ 𝒲 ψ(b) |u⟩` between bra `v` and ket `u`, with the
gauge link `𝒲` along the link path `L` from `a` to `b` (`L.cutoffPath n Λ a b`), whose staple legs
run along `n` and are cut off at light-cone distance `Λ`. It is the bilocal
`GPD.quarkBilocalOfLink` with this link element. The spin endomorphism `A` represents `γ⁰Γ`. -/
def quarkBilocalOfLinkPath (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector) (v u : H) : ℂ :=
  GPD.quarkBilocalOfLink ρ ψ A f (W.pathLink (L.cutoffPath n Λ a b)) a b v u

theorem quarkBilocalOfLinkPath_def (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ A f L n Λ a b v u =
      GPD.quarkBilocalOfLink ρ ψ A f (W.pathLink (L.cutoffPath n Λ a b)) a b v u := (rfl)

/-- The bilocal with a link path expanded in chiral spin components. -/
theorem quarkBilocalOfLinkPath_eq_sum (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ A f L n Λ a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i),
          ρ (W.pathLink (L.cutoffPath n Λ a b)) (ψ f b u (chiralBasis.coord j))⟫_ℂ :=
  GPD.quarkBilocalOfLink_eq_sum ρ ψ A f _ a b v u

/-- The elementary chiral spin insertion selects one color pairing of the bilocal. -/
theorem quarkBilocalOfLinkPath_single (i j : Fin 4) (n : Lorentz.Vector) (Λ : ℝ)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ
        (chiralBasis.end (i, j)) f L n Λ a b v u =
      ⟪ψ f a v (chiralBasis.coord i),
        ρ (W.pathLink (L.cutoffPath n Λ a b)) (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  rw [quarkBilocalOfLinkPath_def, GPD.quarkBilocalOfLink_single]

/-- Rescaling the spin insertion rescales the bilocal. -/
@[simp]
theorem quarkBilocalOfLinkPath_smul_spin (c : ℂ) (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ (c • A) f L n Λ a b v u =
      c * quarkBilocalOfLinkPath W ρ ψ A f L n Λ a b v u :=
  GPD.quarkBilocalOfLink_smul_spin ρ ψ A f c _ a b v u

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence,
along every link path. -/
theorem quarkBilocalOfLinkPath_endLift (S : Module.End ℂ Dirac) (n : Lorentz.Vector) (Λ : ℝ)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f L n Λ a b v u =
      quarkBilocalOfLinkPath W ρ ψ (chiralAdjoint S * (A * S)) f L n Λ a b v u :=
  GPD.quarkBilocalOfLink_endLift ρ ψ A f S _ a b v u

variable {W ψ} in
/-- The transformation laws of the links and quark fields imply covariance of the bilocal
along any link path, with the staple direction transformed together with its endpoints. -/
theorem quarkBilocalOfLinkPath_map
    {W' : TMD.GaugeLink Lorentz.Vector G}
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
    (U : H →ₗ[ℂ] H) (S : Module.End ℂ Dirac) (F : Lorentz.Vector →ₗ[ℝ] Lorentz.Vector)
    (hW : ∀ a b, W' (F a) (F b) = W a b)
    (hψ : ∀ a w, ψ' f (F a) (U w) = QuarkSpinor.endLift S (ψ f a w))
    (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W' ρ ψ' A f L (F n) Λ (F a) (F b) (U v) (U u) =
      quarkBilocalOfLinkPath W ρ ψ (chiralAdjoint S * (A * S)) f L n Λ a b v u := by
  rw [← quarkBilocalOfLinkPath_endLift W ρ ψ A f L S]
  simp only [quarkBilocalOfLinkPath_eq_sum, TMD.LinkPath.pathLink_cutoffPath_map W W' F hW,
    hψ, LinearMap.comp_apply]

/-- Along the straight link path the bilocal is the straight-link bilocal. -/
@[simp]
theorem quarkBilocalOfLinkPath_straight (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ A f .straight n Λ a b v u =
      GPD.quarkBilocal W ρ ψ A f a b v u := by
  simp [quarkBilocalOfLinkPath_def, GPD.quarkBilocal_def]

/-- **At separation along the legs every link path gives the straight-link bilocal.** -/
theorem quarkBilocalOfLinkPath_of_sub_mem_span_singleton {n a b : Lorentz.Vector}
    (h : b - a ∈ ℝ ∙ n) (Λ : ℝ) (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ A f L n Λ a b v u = GPD.quarkBilocal W ρ ψ A f a b v u := by
  rw [quarkBilocalOfLinkPath_def, GPD.quarkBilocal_def,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L h]

/-- Conjugation exchanges the states and the field points, keeps the link path, and takes the
adjoint of the spin insertion. -/
theorem quarkBilocalOfLinkPath_swap (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath W ρ ψ (chiralAdjoint A) f L n Λ b a u v =
      conj (quarkBilocalOfLinkPath W ρ ψ A f L n Λ a b v u) := by
  rw [quarkBilocalOfLinkPath_def, quarkBilocalOfLinkPath_def,
    TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv]
  exact GPD.quarkBilocalOfLink_swap ρ ψ A f _ a b v u

/-- **Gauge invariance**: simultaneous gauge transformation of the link and of the quark fields
preserves the bilocal along every link path. -/
@[simp]
theorem quarkBilocalOfLinkPath_gaugeLink_smul (Ω : Lorentz.Vector → G) (n : Lorentz.Vector) (Λ : ℝ)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLinkPath (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f L n Λ a b v u = quarkBilocalOfLinkPath W ρ ψ A f L n Λ a b v u := by
  rw [quarkBilocalOfLinkPath_def, quarkBilocalOfLinkPath_def, TMD.LinkPath.pathLink_cutoffPath_smul]
  exact GPD.quarkBilocalOfLink_mul_mul_inv ρ ψ A f Ω _ a b v u

/-! ### The light-front profile -/

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

/-- The light-front quark bilocal with the link specified as a function of its endpoints.
The separation is `z = ofLightFront 0 z⁻ z_T` and the fields sit at `-z/2` and `z/2`. -/
def quarkLightFrontProfileOfLink (link : Lorentz.Vector → Lorentz.Vector → G)
    (v u : H) (z : ℝ × Transverse) : ℂ :=
  let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
  let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
  GPD.quarkBilocalOfLink ρ ψ A f (link a b) a b v u

theorem quarkLightFrontProfileOfLink_def (link : Lorentz.Vector → Lorentz.Vector → G)
    (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ ψ A f link v u z =
      let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
      let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
      GPD.quarkBilocalOfLink ρ ψ A f (link a b) a b v u := (rfl)

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis
local notation "E[" i "," j "]" =>
  chiralBasis.end (i, j)

/-- An elementary chiral insertion selects a single color pairing in the endpoint-link profile. -/
theorem quarkLightFrontProfileOfLink_single (link : Lorentz.Vector → Lorentz.Vector → G)
    (v u : H) (i j : Fin 4) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u z =
      let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
      let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
      ⟪ψ f a v (chiralBasis.coord i), ρ (link a b) (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  simp only [quarkLightFrontProfileOfLink_def, GPD.quarkBilocalOfLink_single]

/-- Expand an endpoint-link profile into elementary chiral spin insertions. -/
theorem quarkLightFrontProfileOfLink_eq_sum_single (link : Lorentz.Vector → Lorentz.Vector → G)
    (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ ψ A f link v u z =
      ∑ i, ∑ j, mat A i j * quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u z := by
  simp only [quarkLightFrontProfileOfLink_single]
  rw [quarkLightFrontProfileOfLink_def, GPD.quarkBilocalOfLink_eq_sum]

/-- Rescaling the spin insertion rescales the endpoint-link profile. -/
@[simp]
theorem quarkLightFrontProfileOfLink_smul_spin (c : ℂ)
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ ψ (c • A) f link v u z =
      c * quarkLightFrontProfileOfLink ρ ψ A f link v u z := by
  simp only [quarkLightFrontProfileOfLink_def, GPD.quarkBilocalOfLink_smul_spin]

/-- The endpoint-link profile is additive in the spin insertion. -/
@[simp]
theorem quarkLightFrontProfileOfLink_add_spin (A' : Module.End ℂ Dirac)
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ ψ (A + A') f link v u z =
      quarkLightFrontProfileOfLink ρ ψ A f link v u z +
        quarkLightFrontProfileOfLink ρ ψ A' f link v u z := by
  simp only [quarkLightFrontProfileOfLink_def, GPD.quarkBilocalOfLink_add_spin]

private theorem integrable_weighted_quarkLightFrontProfileOfLink_single
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (i j : Fin 4)
    (h : mat A i j ≠ 0 → Integrable (quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u)) :
    Integrable (fun z => mat A i j * quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u z) := by
  by_cases hij : mat A i j = 0
  · simp [hij]
  · exact (h hij).const_mul _

/-- A spin insertion has an integrable profile if each elementary profile with a nonzero
coefficient in the chiral basis is integrable. -/
theorem integrable_quarkLightFrontProfileOfLink_of_single
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H)
    (h : ∀ i j, mat A i j ≠ 0 → Integrable (quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u)) :
    Integrable (quarkLightFrontProfileOfLink ρ ψ A f link v u) := by
  rw [funext (quarkLightFrontProfileOfLink_eq_sum_single ρ ψ A f link v u)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_weighted_quarkLightFrontProfileOfLink_single ρ ψ A f link v u i j (h i j)

/-- Every endpoint-link spin projection is integrable if and only if the elementary
chiral projections are integrable. -/
theorem forall_integrable_quarkLightFrontProfileOfLink_iff
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) :
    (∀ A, Integrable (quarkLightFrontProfileOfLink ρ ψ A f link v u)) ↔
      ∀ i j : Fin 4, Integrable (quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u) := by
  exact ⟨fun h i j => h _, fun h A =>
    integrable_quarkLightFrontProfileOfLink_of_single ρ ψ A f link v u (fun i j _ => h i j)⟩

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence. -/
theorem quarkLightFrontProfileOfLink_endLift (S : Module.End ℂ Dirac)
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z))
      A f link v u z =
        quarkLightFrontProfileOfLink ρ ψ (chiralAdjoint S * (A * S)) f link v u z := by
  simp only [quarkLightFrontProfileOfLink_def, GPD.quarkBilocalOfLink_endLift]

/-- Reversing and inverting the link, taking the spin adjoint, and exchanging the states
conjugates the profile at the reflected separation. -/
theorem quarkLightFrontProfileOfLink_swap (link : Lorentz.Vector → Lorentz.Vector → G)
    (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ ψ (chiralAdjoint A) f (fun a b => (link b a)⁻¹) u v z =
      conj (quarkLightFrontProfileOfLink ρ ψ A f link v u (-z)) := by
  simp only [quarkLightFrontProfileOfLink_def, Prod.fst_neg, Prod.snd_neg, neg_div, neg_neg,
    _root_.smul_neg, GPD.quarkBilocalOfLink_swap]

/-- Transforming the fields and the link at its endpoints preserves the endpoint-link profile. -/
@[simp]
theorem quarkLightFrontProfileOfLink_mul_mul_inv (Ω : Lorentz.Vector → G)
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (z : ℝ × Transverse) :
    quarkLightFrontProfileOfLink ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f (fun a b => Ω a * link a b * (Ω b)⁻¹) v u z =
        quarkLightFrontProfileOfLink ρ ψ A f link v u z := by
  simp only [quarkLightFrontProfileOfLink_def, GPD.quarkBilocalOfLink_mul_mul_inv]

/-- The quark bilocal between the outgoing state `v` of momentum `p'` and the incoming state `u` of
momentum `p`, at the light-front separation `z = ofLightFront 0 z⁻ z_T` (so `z⁺ = 0`) given by
`(z⁻, z_T)`: the fields sit at `-z/2` and `z/2`, and the staple legs run along the light-like
direction `ofLightFront 0 1 0` of `z⁻`. -/
def quarkLightFrontProfile (z : ℝ × Transverse) : ℂ :=
  quarkLightFrontProfileOfLink ρ ψ A f
    (fun a b => W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b)) v.val u.val z

/-- The path-dependent profile uses the cutoff path's link between the two field points. -/
theorem quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink :
    quarkLightFrontProfile W ρ ψ A f L Λ v u =
      quarkLightFrontProfileOfLink ρ ψ A f
        (fun a b => W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b)) v.val u.val := (rfl)

theorem quarkLightFrontProfile_def (z : ℝ × Transverse) :
    quarkLightFrontProfile W ρ ψ A f L Λ v u z =
      quarkBilocalOfLinkPath W ρ ψ A f L (ofLightFront 0 1 0) Λ
        (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
        (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) v.val u.val := by
  rw [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink, quarkLightFrontProfileOfLink_def,
    quarkBilocalOfLinkPath_def]

/-- The elementary chiral spin insertion selects one color pairing of spin components. -/
theorem quarkLightFrontProfile_single (i j : Fin 4) (z : ℝ × Transverse) :
    quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u z =
      ⟪ψ f (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))) v.val (chiralBasis.coord i),
        ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ
          (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
          (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))))
          (ψ f (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) u.val (chiralBasis.coord j))⟫_ℂ := by
  rw [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink, quarkLightFrontProfileOfLink_single]

/-- Expand an arbitrary spin insertion into elementary chiral matrix insertions. -/
theorem quarkLightFrontProfile_eq_sum_single (z : ℝ × Transverse) :
    quarkLightFrontProfile W ρ ψ A f L Λ v u z =
      ∑ i, ∑ j, mat A i j * quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u z := by
  simp only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink]
  exact quarkLightFrontProfileOfLink_eq_sum_single ρ ψ A f _ _ _ z

/-- All spin projections are integrable exactly when the sixteen elementary chiral
projections are integrable. -/
theorem forall_integrable_quarkLightFrontProfile_iff :
    (∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) ↔
      ∀ i j : Fin 4, Integrable (quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u) := by
  simpa only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink] using
    forall_integrable_quarkLightFrontProfileOfLink_iff ρ ψ f
      (fun a b => W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b)) v.val u.val

/-- Rescaling the spin insertion rescales the profile. -/
@[simp]
theorem quarkLightFrontProfile_smul_spin (c : ℂ) (z : ℝ × Transverse) :
    quarkLightFrontProfile W ρ ψ (c • A) f L Λ v u z =
      c * quarkLightFrontProfile W ρ ψ A f L Λ v u z := by
  simp only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink,
    quarkLightFrontProfileOfLink_smul_spin]

/-- Acting by the same spin endomorphism on both fields transforms the insertion of the profile by
congruence. -/
theorem quarkLightFrontProfile_endLift (S : Module.End ℂ Dirac) (z : ℝ × Transverse) :
    quarkLightFrontProfile W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f L Λ v u z =
      quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u z := by
  simp only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink,
    quarkLightFrontProfileOfLink_endLift]

/-- Taking the spin adjoint and exchanging the hadrons conjugates and reflects the profile. -/
theorem quarkLightFrontProfile_swap (z : ℝ × Transverse) :
    quarkLightFrontProfile W ρ ψ (chiralAdjoint A) f L Λ u v z =
      conj (quarkLightFrontProfile W ρ ψ A f L Λ v u (-z)) := by
  simp only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink]
  have hLink : (fun a b => (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ b a))⁻¹) =
      fun a b => W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b) := by
    funext a b
    rw [TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv W L _ Λ a b, inv_inv]
  have h := quarkLightFrontProfileOfLink_swap ρ ψ A f
    (fun a b => W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b)) v.val u.val z
  rwa [hLink] at h

/-- Simultaneous gauge transformation of the link and of the quark fields preserves the
profile. -/
@[simp]
theorem quarkLightFrontProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (z : ℝ × Transverse) :
    quarkLightFrontProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f L Λ v u z = quarkLightFrontProfile W ρ ψ A f L Λ v u z := by
  simp only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink,
    TMD.LinkPath.pathLink_cutoffPath_smul,
    quarkLightFrontProfileOfLink_mul_mul_inv]

/-- **At zero transverse separation every link path gives the collinear profile**: the profile at
`(s, 0)`, that is at `z⁻ = s` and `z_T = 0`, is the straight-link light-cone profile of the
off-forward kinematics of `p` and `p'` in the light-front frame at the light-cone variable `P⁺ s`
of its normalized direction `n̂ = ofLightFront 0 1 0 / P⁺`. -/
theorem quarkLightFrontProfile_mk_zero {M : ℝ} (hp : ⟪p, p⟫ₘ = M ^ 2) (hp' : ⟪p', p'⟫ₘ = M ^ 2)
    (hpos : 0 < plusComponent p) (hpos' : 0 < plusComponent p') (s : ℝ) :
    quarkLightFrontProfile W ρ ψ A f L Λ v u (s, 0) =
      GPD.quarkLightConeProfile W ρ ψ A f (GPD.OffForwardKinematics.ofLightFrontMomenta hp hp' hpos
        hpos') (v.cast (GPD.OffForwardKinematics.pPrime_ofLightFrontMomenta hp hp' hpos hpos').symm)
        (u.cast (GPD.OffForwardKinematics.p_ofLightFrontMomenta hp hp' hpos hpos').symm)
        (plusComponent ((2⁻¹ : ℝ) • (p + p')) * s) := by
  have hP : plusComponent ((2⁻¹ : ℝ) • (p + p')) ≠ 0 := by
    rw [plusComponent_smul, plusComponent_add]
    positivity
  have hmem : ofLightFront 0 (s / 2) ((2 : ℝ)⁻¹ • (0 : Transverse)) -
      ofLightFront 0 (-(s / 2)) (-((2 : ℝ)⁻¹ • (0 : Transverse))) ∈ ℝ ∙ ofLightFront 0 1 0 := by
    simpa only [_root_.smul_zero, neg_zero] using
      ofLightFront_sub_mem_span_singleton 0 (-(s / 2)) (s / 2) 0
  rw [quarkLightFrontProfile_def, quarkBilocalOfLinkPath_of_sub_mem_span_singleton W ρ ψ A f L hmem,
    GPD.quarkLightConeProfile_def,
    GPD.OffForwardKinematics.normalizedLightConeDirection_ofLightFrontMomenta]
  simp only [_root_.smul_zero, neg_zero, MomentumEigenstate.val_cast, smul_smul,
    ofLightFront_zero_left_zero_right_eq_smul (s / 2),
    ofLightFront_zero_left_zero_right_eq_smul (-(s / 2))]
  generalize plusComponent ((2⁻¹ : ℝ) • (p + p')) = P at hP ⊢
  congr 2 <;> field_simp

/-! ### The correlator -/

/-- Lebesgue measure on the light-front separations `(z⁻, z_T)` is invariant under `z ↦ -z`, as the
product of negation-invariant measures (`MeasureTheory.Measure.prod.instIsNegInvariantVolume`).
The instance is spelled out for this product because the term instance search builds for it
exceeds the synthesis size limit, so the general instance is not found automatically. -/
instance instIsNegInvariantVolumeProdTransverse :
    (volume : Measure (ℝ × Transverse)).IsNegInvariant :=
  Measure.prod.instIsNegInvariantVolume

/-- Lebesgue measure on the light-front separations `(z⁻, z_T)` is a Haar measure, as the product of
Haar measures (`MeasureTheory.Measure.prod.instIsAddHaarMeasure`). The instance is spelled out for
the same reason as `instIsNegInvariantVolumeProdTransverse`. -/
instance instIsAddHaarMeasureVolumeProdTransverse :
    (volume : Measure (ℝ × Transverse)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The light-front Fourier transform of a profile at parton plus momentum `kPlus` and
transverse momentum `kT`, with phase `exp(i (k⁺ z⁻ - k_T · z_T))` and Lebesgue measure
on the separations `(z⁻, z_T)`. -/
def lightFrontFourier (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) : ℂ :=
  ∫ z : ℝ × Transverse, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) * φ z

theorem lightFrontFourier_def (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus kT φ =
      ∫ z : ℝ × Transverse, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) * φ z := (rfl)

/-- Profiles that agree almost everywhere have equal light-front Fourier transforms. -/
theorem lightFrontFourier_congr_ae (kPlus : ℝ) (kT : Transverse)
    {φ₁ φ₂ : ℝ × Transverse → ℂ} (h : φ₁ =ᵐ[volume] φ₂) :
    lightFrontFourier kPlus kT φ₁ = lightFrontFourier kPlus kT φ₂ := by
  simp only [lightFrontFourier_def]
  exact integral_congr_ae (h.mono fun z hz => by simp only [hz])

open Filter Topology in
/-- Light-front Fourier transforms converge when the momenta converge, the profiles converge
almost everywhere, and the profiles are eventually measurable and integrably dominated. -/
theorem tendsto_lightFrontFourier {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    {kPlus : X → ℝ} {kT : X → Transverse} {k₀ : ℝ} {q₀ : Transverse}
    {Φ : X → ℝ × Transverse → ℂ} {Φ₀ : ℝ × Transverse → ℂ}
    {bound : ℝ × Transverse → ℝ}
    (hkPlus : Tendsto kPlus l (𝓝 k₀)) (hkT : Tendsto kT l (𝓝 q₀))
    (hΦ : ∀ᶠ y in l, AEStronglyMeasurable (Φ y))
    (hBound : ∀ᶠ y in l, ∀ᵐ z, ‖Φ y z‖ ≤ bound z) (hb : Integrable bound)
    (hLim : ∀ᵐ z, Tendsto (Φ · z) l (𝓝 (Φ₀ z))) :
    Tendsto (fun y => lightFrontFourier (kPlus y) (kT y) (Φ y)) l
      (𝓝 (lightFrontFourier k₀ q₀ Φ₀)) := by
  let phase (p z : ℝ × Transverse) : ℂ :=
    Complex.exp (↑(p.1 * z.1 - ⟪p.2, z.2⟫_ℝ) * Complex.I)
  simp only [lightFrontFourier_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun y z => phase (kPlus y, kT y) z * Φ y z)
    (f := fun z => phase (k₀, q₀) z * Φ₀ z) bound ?_ ?_ hb ?_
  · filter_upwards [hΦ] with y hy
    have hc : Continuous (phase (kPlus y, kT y)) := by
      dsimp [phase]
      fun_prop
    exact hc.aestronglyMeasurable.mul hy
  · filter_upwards [hBound] with y hy
    filter_upwards [hy] with z hz
    simpa only [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hz
  · filter_upwards [hLim] with z hz
    have hc : Continuous (phase · z) := by
      dsimp [phase]
      fun_prop
    exact (hc.continuousAt.tendsto.comp (hkPlus.prodMk_nhds hkT)).mul hz

/-- Multiplying a profile by a constant multiplies its light-front Fourier transform. -/
theorem lightFrontFourier_const_mul (kPlus : ℝ) (kT : Transverse)
    (c : ℂ) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus kT (fun z => c * φ z) = c * lightFrontFourier kPlus kT φ := by
  simp only [lightFrontFourier_def, mul_left_comm _ c, integral_const_mul]

/-- The light-front Fourier transform distributes over finite sums of integrable profiles. -/
theorem lightFrontFourier_finsetSum {ι : Type*} (kPlus : ℝ) (kT : Transverse)
    (s : Finset ι) (φ : ι → ℝ × Transverse → ℂ) (h : ∀ i ∈ s, Integrable (φ i)) :
    lightFrontFourier kPlus kT (fun z => ∑ i ∈ s, φ i z) =
      ∑ i ∈ s, lightFrontFourier kPlus kT (φ i) := by
  let phase : ℝ × Transverse → ℂ := fun z =>
    Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I)
  have hc : Continuous phase := by fun_prop
  have hi (i : ι) (his : i ∈ s) : Integrable (fun z => phase z * φ i z) :=
    (h i his).bdd_mul (c := 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [phase, Complex.norm_exp_ofReal_mul_I, le_refl])
  simp only [lightFrontFourier_def, ← integral_finsetSum s hi, Finset.mul_sum, phase]

/-- The light-front Fourier phase and separation measure are invariant under a simultaneous
transverse linear isometry of momentum and separation. -/
theorem lightFrontFourier_comp_linearIsometry (R : Transverse ≃ₗᵢ[ℝ] Transverse)
    (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus (R kT) φ =
      lightFrontFourier kPlus kT (fun z => φ (z.1, R z.2)) := by
  rw [lightFrontFourier_def, lightFrontFourier_def, Measure.volume_eq_prod,
    ← R.integral_comp_prodMap_id (volume : Measure ℝ)]
  apply integral_congr_ae
  filter_upwards [] with z
  rcases z with ⟨a, b⟩
  simp [LinearIsometryEquiv.inner_map_map]

/-- Conjugating and reflecting a profile conjugates its light-front Fourier transform. -/
theorem lightFrontFourier_eq_conj_of_eq_conj_neg {φ ψ : ℝ × Transverse → ℂ}
    (h : ∀ z, ψ z = conj (φ (-z))) (kPlus : ℝ) (kT : Transverse) :
    lightFrontFourier kPlus kT ψ = conj (lightFrontFourier kPlus kT φ) := by
  simp only [lightFrontFourier_def, h]
  refine integral_mul_conj_neg fun z => ?_
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg,
    Prod.snd_neg, inner_neg_right]
  congr 1
  push_cast
  ring

/-- At zero average transverse hadron momentum, the GTMD variables give the light-front
Fourier arguments, with `x = k⁺ / P⁺` and `kT` the transverse part of `k`. -/
theorem lightFrontFourier_ofMomenta (p p' k : Lorentz.Vector)
    (hT : transversePart (p + p') = 0) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier ((Kinematics.ofMomenta p p' k).x * plusComponent ((2⁻¹ : ℝ) • (p + p')))
        (Kinematics.ofMomenta p p' k).kT φ =
      lightFrontFourier (plusComponent k / plusComponent ((2⁻¹ : ℝ) • (p + p')) *
        plusComponent ((2⁻¹ : ℝ) • (p + p'))) (transversePart k) φ := by
  rw [Kinematics.x_ofMomenta_eq_div, Kinematics.kT_ofMomenta,
    relativeTransverse_of_transversePart_eq_zero _
      (by rw [transversePart_smul, hT, _root_.smul_zero])]

/-- Rescaling the spin insertion preserves integrability of the profile. -/
theorem integrable_quarkLightFrontProfile_smul_spin
    (h : Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) (c : ℂ) :
    Integrable (quarkLightFrontProfile W ρ ψ (c • A) f L Λ v u) := by
  convert h.const_mul c using 1
  funext z
  exact quarkLightFrontProfile_smul_spin W ρ ψ A f L Λ v u c z

/-- Taking the spin adjoint and exchanging the hadrons preserves integrability of the profile. -/
theorem integrable_quarkLightFrontProfile_swap
    (h : Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) :
    Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint A) f L Λ u v) :=
  h.of_eq_conj_neg (quarkLightFrontProfile_swap W ρ ψ A f L Λ v u)

/-- Exchanging the bra and ket preserves integrability of all spin projections. -/
theorem integrable_quarkLightFrontProfile_swap_of_forall
    (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u))
    (A : Module.End ℂ Dirac) :
    Integrable (quarkLightFrontProfile W ρ ψ A f L Λ u v) := by
  simpa using integrable_quarkLightFrontProfile_swap W ρ ψ (chiralAdjoint A) f L Λ v u (h _)

/-- A simultaneous gauge transformation preserves integrability of the profile. -/
theorem integrable_quarkLightFrontProfile_gaugeLink_smul
    (h : Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) (Ω : Lorentz.Vector → G) :
    Integrable (quarkLightFrontProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f L Λ v u) := by
  convert h using 1
  funext z
  exact quarkLightFrontProfile_gaugeLink_smul W ρ ψ A f L Λ v u Ω z

/-- Acting by the same spin endomorphism `S` on both fields preserves integrability of the profile
with the congruent insertion `S† A S`. -/
theorem integrable_quarkLightFrontProfile_endLift (S : Module.End ℂ Dirac)
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u)) :
    Integrable (quarkLightFrontProfile W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z))
      A f L Λ v u) := by
  convert h using 1
  funext z
  exact quarkLightFrontProfile_endLift W ρ ψ A f L Λ v u S z

variable (h : Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u))

/-- The light-front Fourier transform of a quark profile with the correlator normalization
`1/(16π³)`. The longitudinal Fourier variable is the parton's plus momentum. The transform
uses the ordinary Bochner integral and returns zero for nonintegrable profiles. -/
def quarkCorrelatorFourier (kPlus : ℝ) (kT : Transverse) (profile : ℝ × Transverse → ℂ) : ℂ :=
  (16 * (Real.pi : ℂ) ^ 3)⁻¹ * lightFrontFourier kPlus kT profile

theorem quarkCorrelatorFourier_def (kPlus : ℝ) (kT : Transverse) (profile : ℝ × Transverse → ℂ) :
    quarkCorrelatorFourier kPlus kT profile =
      (16 * (Real.pi : ℂ) ^ 3)⁻¹ * lightFrontFourier kPlus kT profile := (rfl)

/-- The normalized Fourier transform depends only on the almost-everywhere profile. -/
theorem quarkCorrelatorFourier_congr_ae (kPlus : ℝ) (kT : Transverse)
    {φ φ' : ℝ × Transverse → ℂ} (h : φ =ᵐ[volume] φ') :
    quarkCorrelatorFourier kPlus kT φ = quarkCorrelatorFourier kPlus kT φ' := by
  simp only [quarkCorrelatorFourier_def, lightFrontFourier_congr_ae kPlus kT h]

/-- Transverse linear isometries act on separation by the same change of variables as on
momentum. -/
theorem quarkCorrelatorFourier_comp_linearIsometry (R : Transverse ≃ₗᵢ[ℝ] Transverse)
    (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) :
    quarkCorrelatorFourier kPlus (R kT) φ =
      quarkCorrelatorFourier kPlus kT (fun z => φ (z.1, R z.2)) := by
  simp only [quarkCorrelatorFourier_def, lightFrontFourier_comp_linearIsometry]

/-- Simultaneous gauge transformation of arbitrary endpoint links and quark fields preserves
the normalized Fourier transform of the profile. -/
theorem quarkCorrelatorFourier_quarkLightFrontProfileOfLink_mul_mul_inv (Ω : Lorentz.Vector → G)
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (kPlus : ℝ) (kT : Transverse) :
    quarkCorrelatorFourier kPlus kT
      (quarkLightFrontProfileOfLink ρ
        (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
        A f (fun a b => Ω a * link a b * (Ω b)⁻¹) v u) =
      quarkCorrelatorFourier kPlus kT (quarkLightFrontProfileOfLink ρ ψ A f link v u) := by
  rw [funext (quarkLightFrontProfileOfLink_mul_mul_inv ρ ψ A f Ω link v u)]

/-- A simultaneous gauge transformation of the fields and the two leg links preserves
their correlator when the far-endpoint gauge factors agree almost everywhere. -/
theorem quarkCorrelatorFourier_quarkLightFrontProfileOfLink_legs_smul_of_ae_eq
    (e : Lorentz.Vector → Lorentz.Vector) (Ω : Lorentz.Vector → G)
    (v u : H) (kPlus : ℝ) (kT : Transverse)
    (hΩ : ∀ᵐ z : ℝ × Transverse,
      Ω (e (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))) =
        Ω (e (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)))) :
    quarkCorrelatorFourier kPlus kT
      (quarkLightFrontProfileOfLink ρ
        (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
        A f (fun a b => (Ω • W) a (e a) * (Ω • W) (e b) b)
        v u) =
      quarkCorrelatorFourier kPlus kT
        (quarkLightFrontProfileOfLink ρ ψ A f
          (fun a b => W a (e a) * W (e b) b) v u) := by
  apply quarkCorrelatorFourier_congr_ae
  refine hΩ.mono fun z hz => ?_
  simp only [quarkLightFrontProfileOfLink_def, TMD.GaugeLink.smul_apply_mul_smul_apply,
    hz, inv_mul_cancel, mul_one, GPD.quarkBilocalOfLink_mul_mul_inv]

/-- Multiplying a profile by a constant multiplies its normalized Fourier transform. -/
theorem quarkCorrelatorFourier_const_mul (kPlus : ℝ) (kT : Transverse)
    (c : ℂ) (φ : ℝ × Transverse → ℂ) :
    quarkCorrelatorFourier kPlus kT (fun z => c * φ z) = c * quarkCorrelatorFourier kPlus kT φ := by
  rw [quarkCorrelatorFourier_def, lightFrontFourier_const_mul, quarkCorrelatorFourier_def,
    mul_left_comm _ c]

/-- The normalized Fourier transform distributes over finite sums of integrable profiles. -/
theorem quarkCorrelatorFourier_finsetSum {ι : Type*} (kPlus : ℝ) (kT : Transverse)
    (s : Finset ι) (φ : ι → ℝ × Transverse → ℂ) (h : ∀ i ∈ s, Integrable (φ i)) :
    quarkCorrelatorFourier kPlus kT (fun z => ∑ i ∈ s, φ i z) =
      ∑ i ∈ s, quarkCorrelatorFourier kPlus kT (φ i) := by
  simp only [quarkCorrelatorFourier_def, lightFrontFourier_finsetSum kPlus kT s φ h, Finset.mul_sum]

/-- The normalization can be factored out of a weighted sum of quark Fourier transforms. -/
theorem sum_mul_quarkCorrelatorFourier {ι : Type*} (kPlus : ℝ) (kT : Transverse)
    (s : Finset ι) (c : ι → ℂ) (φ : ι → ℝ × Transverse → ℂ) :
    (∑ i ∈ s, c i * quarkCorrelatorFourier kPlus kT (φ i)) =
      (16 * (Real.pi : ℂ) ^ 3)⁻¹ * ∑ i ∈ s, c i * lightFrontFourier kPlus kT (φ i) := by
  simp only [quarkCorrelatorFourier_def, Finset.mul_sum,
    mul_left_comm _ ((16 * (Real.pi : ℂ) ^ 3)⁻¹)]

/-- Conjugating and reflecting a profile conjugates its normalized transform. -/
theorem quarkCorrelatorFourier_eq_conj_of_eq_conj_neg {φ ψ : ℝ × Transverse → ℂ}
    (h : ∀ z, ψ z = conj (φ (-z))) (kPlus : ℝ) (kT : Transverse) :
    quarkCorrelatorFourier kPlus kT ψ = conj (quarkCorrelatorFourier kPlus kT φ) := by
  rw [quarkCorrelatorFourier_def, quarkCorrelatorFourier_def, map_mul,
    lightFrontFourier_eq_conj_of_eq_conj_neg h]
  simp [map_ofNat (starRingEnd ℂ) 16]

open Filter Topology in
/-- Dominated convergence for the normalized transform with converging Fourier momenta. -/
theorem tendsto_quarkCorrelatorFourier {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    {kPlus : X → ℝ} {kT : X → Transverse} {k₀ : ℝ} {q₀ : Transverse}
    {Φ : X → ℝ × Transverse → ℂ} {Φ₀ : ℝ × Transverse → ℂ}
    {bound : ℝ × Transverse → ℝ}
    (hkPlus : Tendsto kPlus l (𝓝 k₀)) (hkT : Tendsto kT l (𝓝 q₀))
    (hΦ : ∀ᶠ y in l, AEStronglyMeasurable (Φ y))
    (hBound : ∀ᶠ y in l, ∀ᵐ z, ‖Φ y z‖ ≤ bound z) (hb : Integrable bound)
    (hLim : ∀ᵐ z, Tendsto (Φ · z) l (𝓝 (Φ₀ z))) :
    Tendsto (fun y => quarkCorrelatorFourier (kPlus y) (kT y) (Φ y)) l
      (𝓝 (quarkCorrelatorFourier k₀ q₀ Φ₀)) := by
  simp only [quarkCorrelatorFourier_def]
  exact (tendsto_lightFrontFourier hkPlus hkT hΦ hBound hb hLim).const_mul _

/-- The normalized transform of an endpoint-link profile expands in matrix units when the
elementary profiles with nonzero spin coefficients are integrable. -/
theorem quarkCorrelatorFourier_quarkLightFrontProfileOfLink_eq_sum_single
    (link : Lorentz.Vector → Lorentz.Vector → G) (v u : H) (kPlus : ℝ) (kT : Transverse)
    (h : ∀ i j : Fin 4, mat A i j ≠ 0 →
      Integrable (quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u)) :
    quarkCorrelatorFourier kPlus kT (quarkLightFrontProfileOfLink ρ ψ A f link v u) =
      ∑ i, ∑ j, mat A i j *
        quarkCorrelatorFourier kPlus kT (quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u) := by
  let φ (i j : Fin 4) (z : ℝ × Transverse) :=
    mat A i j * quarkLightFrontProfileOfLink ρ ψ E[i,j] f link v u z
  have hi (i j : Fin 4) : Integrable (φ i j) :=
    integrable_weighted_quarkLightFrontProfileOfLink_single ρ ψ A f link v u i j (h i j)
  have hProfile : quarkLightFrontProfileOfLink ρ ψ A f link v u = fun z => ∑ i, ∑ j, φ i j z :=
    funext (quarkLightFrontProfileOfLink_eq_sum_single ρ ψ A f link v u)
  have hFourier (i : Fin 4) := quarkCorrelatorFourier_finsetSum kPlus kT Finset.univ (φ i)
    (fun j _ => hi i j)
  rw [hProfile, quarkCorrelatorFourier_finsetSum kPlus kT Finset.univ (fun i z => ∑ j, φ i j z)
    (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp only [hFourier, φ, quarkCorrelatorFourier_const_mul]

open Filter Topology in
/-- Assemble the normalized endpoint-link correlator limit from the Fourier limits of its
elementary spin projections with nonzero coefficients whose profiles are eventually integrable. -/
theorem tendsto_quarkCorrelatorFourier_quarkLightFrontProfileOfLink {X : Type*} {l : Filter X}
    (link : X → Lorentz.Vector → Lorentz.Vector → G) (v u : H)
    (kPlus : X → ℝ) (kT : X → Transverse)
    (h : ∀ᶠ y in l, ∀ i j, mat A i j ≠ 0 →
      Integrable (quarkLightFrontProfileOfLink ρ ψ E[i,j] f (link y) v u))
    {F : Fin 4 → Fin 4 → ℂ}
    (hLim : ∀ i j, mat A i j ≠ 0 → Tendsto (fun y => quarkCorrelatorFourier (kPlus y) (kT y)
      (quarkLightFrontProfileOfLink ρ ψ E[i,j] f (link y) v u)) l (𝓝 (F i j))) :
    Tendsto (fun y => quarkCorrelatorFourier (kPlus y) (kT y)
      (quarkLightFrontProfileOfLink ρ ψ A f (link y) v u)) l
      (𝓝 (∑ i, ∑ j, mat A i j * F i j)) := by
  refine Tendsto.congr' (h.mono fun y hy =>
    (quarkCorrelatorFourier_quarkLightFrontProfileOfLink_eq_sum_single ρ ψ A f (link y) v u
      (kPlus y) (kT y) hy).symm) ?_
  have hEntry (i j : Fin 4) :
      Tendsto (fun y => mat A i j * quarkCorrelatorFourier (kPlus y) (kT y)
        (quarkLightFrontProfileOfLink ρ ψ E[i,j] f (link y) v u)) l
        (𝓝 (mat A i j * F i j)) := by
    by_cases hij : mat A i j = 0
    · simpa only [hij, zero_mul] using (tendsto_const_nhds (x := (0 : ℂ)))
    · exact (hLim i j hij).const_mul (mat A i j)
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hEntry i j

/-- **The unintegrated off-forward quark correlator** along the link path `L`, at momentum
fraction `x` and transverse parton momentum `k_T`:
`(1/(16π³)) ∫ dz⁻ d²z_T e^{i (x P⁺ z⁻ - k_T·z_T)} ⟨p'| ψ‾(-z/2) Γ 𝒲_L ψ(z/2) |p⟩`, with
`P⁺ = ((p + p')/2)⁺`. This is the correlator `(1/2) ∫ dz⁻ d²z_T / (2π)³ e^{i k·z} ⋯` of
Meissner, Metz and Schlegel. It is defined for an integrable profile, whose integrability is an
explicit argument. -/
def regularQuarkCorrelator (_h : Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) (x : ℝ)
    (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) kT
    (quarkLightFrontProfile W ρ ψ A f L Λ v u)

theorem regularQuarkCorrelator_def (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W ρ ψ A f L Λ v u h x kT =
      quarkCorrelatorFourier (x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) kT
        (quarkLightFrontProfile W ρ ψ A f L Λ v u) := by
  rw [regularQuarkCorrelator]

/-- Between hadrons of equal momentum `p`, the plus momentum of the parton is `x p⁺`. -/
theorem regularQuarkCorrelator_forward {v u : MomentumEigenstate T p}
    (h : Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W ρ ψ A f L Λ v u h x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT
        (quarkLightFrontProfile W ρ ψ A f L Λ v u) := by
  rw [regularQuarkCorrelator_def, ← two_smul ℝ p, inv_smul_smul₀ two_ne_zero]

/-- The phase of the correlator is `e^{i k·z}` for every parton momentum `k` with plus component
`x P⁺` and transverse part `k_T`, since `z⁺ = 0`. -/
theorem regularQuarkCorrelator_eq_integral_minkowskiProduct {k : Lorentz.Vector} {x : ℝ}
    (hk : plusComponent k = x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) :
    regularQuarkCorrelator W ρ ψ A f L Λ v u h x (transversePart k) =
      (16 * (Real.pi : ℂ) ^ 3)⁻¹ * ∫ z : ℝ × Transverse,
        Complex.exp (↑⟪k, ofLightFront 0 z.1 z.2⟫ₘ * Complex.I) *
          quarkLightFrontProfile W ρ ψ A f L Λ v u z := by
  simp [regularQuarkCorrelator_def, quarkCorrelatorFourier_def, lightFrontFourier_def,
    minkowskiProduct_ofLightFront_right, hk]

/-- **The correlator at the GTMD kinematics of the momenta**: when the average hadron momentum
has no transverse part, the correlator at the momentum fraction and transverse parton momentum of
`GTMD.Kinematics.ofMomenta p p' k` is the correlator at `k⁺ / P⁺` and the transverse part of
`k`. -/
theorem regularQuarkCorrelator_ofMomenta (k : Lorentz.Vector) (hT : transversePart (p + p') = 0) :
    regularQuarkCorrelator W ρ ψ A f L Λ v u h (Kinematics.ofMomenta p p' k).x
        (Kinematics.ofMomenta p p' k).kT =
      regularQuarkCorrelator W ρ ψ A f L Λ v u h
        (plusComponent k / plusComponent ((2⁻¹ : ℝ) • (p + p'))) (transversePart k) := by
  simp only [regularQuarkCorrelator_def, quarkCorrelatorFourier_def,
    lightFrontFourier_ofMomenta p p' k hT]

/-- Rescaling the spin insertion rescales the correlator. -/
@[simp]
theorem regularQuarkCorrelator_smul_spin (c : ℂ) (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W ρ ψ (c • A) f L Λ v u
        (integrable_quarkLightFrontProfile_smul_spin W ρ ψ A f L Λ v u h c) x kT =
      c * regularQuarkCorrelator W ρ ψ A f L Λ v u h x kT := by
  have hP : quarkLightFrontProfile W ρ ψ (c • A) f L Λ v u =
      fun z => c * quarkLightFrontProfile W ρ ψ A f L Λ v u z :=
    funext (quarkLightFrontProfile_smul_spin W ρ ψ A f L Λ v u c)
  simp only [regularQuarkCorrelator, hP, quarkCorrelatorFourier_const_mul]

/-- **Conjugate correlator of a reflected profile.** If a second profile, between states whose
momenta have the same sum `p + p'`, is at every separation `z` the complex conjugate of the profile
of `v`, `u` at `-z`, then its correlator is the complex conjugate of the correlator of `v`, `u`, at
the same `x` and `k_T`. -/
theorem regularQuarkCorrelator_eq_conj_of_profile_eq_conj_neg
    {W' : TMD.GaugeLink Lorentz.Vector G} {ρ' : G →* C ≃ₗᵢ[ℂ] C}
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {A' : Module.End ℂ Dirac}
    {f' : Flavor} {L' : TMD.LinkPath} {Λ' : ℝ} {q q' : Lorentz.Vector}
    {v' : MomentumEigenstate T q'} {u' : MomentumEigenstate T q}
    (h' : Integrable (quarkLightFrontProfile W' ρ' ψ' A' f' L' Λ' v' u')) (hq : q + q' = p + p')
    (hP : ∀ z, quarkLightFrontProfile W' ρ' ψ' A' f' L' Λ' v' u' z =
      conj (quarkLightFrontProfile W ρ ψ A f L Λ v u (-z))) (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W' ρ' ψ' A' f' L' Λ' v' u' h' x kT =
      conj (regularQuarkCorrelator W ρ ψ A f L Λ v u h x kT) := by
  rw [regularQuarkCorrelator_def, regularQuarkCorrelator_def, hq,
    quarkCorrelatorFourier_eq_conj_of_eq_conj_neg hP]

/-- **Hermiticity of the correlator**: exchanging the hadrons and their states and taking the
adjoint spin insertion conjugates the correlator, at the same `x` and `k_T` and along the same
link path. -/
theorem regularQuarkCorrelator_swap (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W ρ ψ (chiralAdjoint A) f L Λ u v
        (integrable_quarkLightFrontProfile_swap W ρ ψ A f L Λ v u h) x kT =
      conj (regularQuarkCorrelator W ρ ψ A f L Λ v u h x kT) :=
  regularQuarkCorrelator_eq_conj_of_profile_eq_conj_neg W ρ ψ A f L Λ v u h _ (add_comm p' p)
    (quarkLightFrontProfile_swap W ρ ψ A f L Λ v u) x kT

/-- Simultaneous gauge transformation of the link and of the quark fields preserves the
correlator. -/
@[simp]
theorem regularQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f L Λ v u (integrable_quarkLightFrontProfile_gaugeLink_smul W ρ ψ A f L Λ v u h Ω) x kT =
      regularQuarkCorrelator W ρ ψ A f L Λ v u h x kT := by
  simp only [regularQuarkCorrelator_def, quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink,
    TMD.LinkPath.pathLink_cutoffPath_smul]
  exact quarkCorrelatorFourier_quarkLightFrontProfileOfLink_mul_mul_inv ρ ψ A f Ω _ _ _ _ _

/-- Acting by the same spin endomorphism `S` on both fields transforms the insertion of the
correlator by congruence. -/
theorem regularQuarkCorrelator_endLift (S : Module.End ℂ Dirac)
    (hS : Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u)) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelator W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f L Λ v u
        (integrable_quarkLightFrontProfile_endLift W ρ ψ A f L Λ v u S hS) x kT =
      regularQuarkCorrelator W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u hS x kT := by
  simp only [regularQuarkCorrelator_def]
  rw [funext (quarkLightFrontProfile_endLift W ρ ψ A f L Λ v u S)]

/-! ### The helicity matrix -/

variable {ι κ : Type*}

/-- The correlator as a matrix in the hadron helicities: for outgoing states `v λ'` of momentum
`p'` and incoming states `u λ` of momentum `p` whose profiles are integrable, the entry
`(λ', λ)` is the correlator between `v λ'` and `u λ`. For a spin-1/2 target both index types are
`Fin 2`. -/
def regularQuarkCorrelatorMatrix (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) : Matrix ι κ ℂ :=
  Matrix.of fun i j => regularQuarkCorrelator W ρ ψ A f L Λ (v i) (u j) (h i j) x kT

@[simp]
theorem regularQuarkCorrelatorMatrix_apply (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) (i : ι) (j : κ) :
    regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h x kT i j =
      regularQuarkCorrelator W ρ ψ A f L Λ (v i) (u j) (h i j) x kT := (rfl)

/-- Replacing the spin insertion by an equal one, with the integrability hypothesis transported
along the equality, does not change the helicity matrix. This is the form in which a computed
identity `A = A'` of insertions is used to rewrite a helicity matrix whose integrability argument
depends on the insertion. -/
theorem regularQuarkCorrelatorMatrix_congr_spin {A' : Module.End ℂ Dirac} (hA : A = A')
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelatorMatrix W ρ ψ A' f L Λ v u (fun i j => hA ▸ h i j) x kT =
      regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h x kT := by
  subst hA
  rfl

/-- Rescaling the spin insertion rescales the helicity matrix. -/
@[simp]
theorem regularQuarkCorrelatorMatrix_smul_spin (c : ℂ) (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelatorMatrix W ρ ψ (c • A) f L Λ v u
        (fun i j => integrable_quarkLightFrontProfile_smul_spin W ρ ψ A f L Λ _ _ (h i j) c) x kT =
      c • regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h x kT := by
  ext i j
  exact regularQuarkCorrelator_smul_spin W ρ ψ A f L Λ (v i) (u j) (h i j) c x kT

/-- **Hermiticity of the helicity matrix**: exchanging the hadrons and taking the adjoint spin
insertion gives the conjugate transpose, along every link path. -/
theorem regularQuarkCorrelatorMatrix_swap (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint A) f L Λ u v
        (fun j i => integrable_quarkLightFrontProfile_swap W ρ ψ A f L Λ _ _ (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h x kT)ᴴ := by
  ext j i
  exact regularQuarkCorrelator_swap W ρ ψ A f L Λ (v i) (u j) (h i j) x kT

/-- **Hermiticity at the GTMD kinematics**: when the average hadron momentum has no transverse
part, so that the GTMD variables `x` and `k_T` of `GTMD.Kinematics.ofMomenta p p' k` are the
light-front momentum fraction and transverse momentum at which the correlator is evaluated
(`GTMD.regularQuarkCorrelator_ofMomenta`), the helicity matrix with the hadrons exchanged, at the
reversed kinematics `(ξ, Δ_T) ↦ (-ξ, -Δ_T)`, is the conjugate transpose of the helicity matrix. -/
theorem regularQuarkCorrelatorMatrix_swap_ofMomenta (hT : transversePart (p + p') = 0)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j)))
    (k : Lorentz.Vector) :
    regularQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint A) f L Λ u v
        (fun j i => integrable_quarkLightFrontProfile_swap W ρ ψ A f L Λ _ _ (h i j))
        (Kinematics.ofMomenta p p' k).reverse.x (Kinematics.ofMomenta p p' k).reverse.kT =
      (regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h (Kinematics.ofMomenta p p' k).x
        (Kinematics.ofMomenta p p' k).kT)ᴴ := by
  ext j i
  rw [Kinematics.reverse_ofMomenta, regularQuarkCorrelatorMatrix_apply,
    Matrix.conjTranspose_apply, regularQuarkCorrelatorMatrix_apply,
    regularQuarkCorrelator_ofMomenta (k := k) (hT := by rwa [add_comm]),
    regularQuarkCorrelator_ofMomenta (k := k) (hT := hT), add_comm p' p]
  exact regularQuarkCorrelator_swap W ρ ψ A f L Λ (v i) (u j) (h i j) _ _

/-- **Hermiticity for a self-adjoint spin insertion**: when the insertion is its own adjoint,
exchanging the hadrons gives the conjugate transpose of the helicity matrix, along every link
path. -/
theorem regularQuarkCorrelatorMatrix_swap_of_chiralAdjoint_eq (hA : chiralAdjoint A = A)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelatorMatrix W ρ ψ A f L Λ u v
        (fun j i => hA ▸ integrable_quarkLightFrontProfile_swap W ρ ψ A f L Λ _ _ (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h x kT)ᴴ := by
  rw [← regularQuarkCorrelatorMatrix_swap W ρ ψ A f L Λ v u h x kT]
  congr 1
  exact hA.symm

/-- **Hermiticity in the vector sector**: for the vector insertion `γ⁰ γ·w`, which is its own
adjoint, exchanging the hadrons gives the conjugate transpose of the helicity matrix. -/
theorem regularQuarkCorrelatorMatrix_vectorSpinInsertion_swap (w : Lorentz.Vector)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j,
      Integrable (quarkLightFrontProfile W ρ ψ (vectorSpinInsertion w) f L Λ (v i) (u j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W ρ ψ (vectorSpinInsertion w) f L Λ u v
        (fun j i => chiralAdjoint_vectorSpinInsertion w ▸
          integrable_quarkLightFrontProfile_swap W ρ ψ _ f L Λ _ _ (h i j)) x kT =
      (regularQuarkCorrelatorMatrix W ρ ψ (vectorSpinInsertion w) f L Λ v u h x kT)ᴴ :=
  regularQuarkCorrelatorMatrix_swap_of_chiralAdjoint_eq W ρ ψ _ f L Λ
    (chiralAdjoint_vectorSpinInsertion w) v u h x kT

/-- Acting by the same spin endomorphism `S` on both fields transforms the insertion of the
helicity matrix by congruence. -/
theorem regularQuarkCorrelatorMatrix_endLift (S : Module.End ℂ Dirac)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j,
      Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ (v i) (u j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f L Λ v u
        (fun i j => integrable_quarkLightFrontProfile_endLift W ρ ψ A f L Λ _ _ S (h i j)) x kT =
      regularQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u h x kT := by
  ext i j
  exact regularQuarkCorrelator_endLift W ρ ψ A f L Λ (v i) (u j) S (h i j) x kT

/-- Simultaneous gauge transformation of the link and of the quark fields preserves the helicity
matrix. -/
@[simp]
theorem regularQuarkCorrelatorMatrix_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v i) (u j))) (x : ℝ)
    (kT : Transverse) :
    regularQuarkCorrelatorMatrix (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f L Λ v u
      (fun i j => integrable_quarkLightFrontProfile_gaugeLink_smul W ρ ψ A f L Λ _ _ (h i j) Ω)
      x kT = regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u h x kT := by
  ext i j
  exact regularQuarkCorrelator_gaugeLink_smul W ρ ψ A f L Λ (v i) (u j) (h i j) Ω x kT

end EpsilonEridani.Particles.Parton.GTMD
