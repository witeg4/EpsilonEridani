/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Covariance
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.DiracMatrix
public import EpsilonEridani.Particles.Parton.TMD.AsymptoticFlatness
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import EpsilonEridani.Particles.Parton.GTMD.Correlator.Fourier
import EpsilonEridani.Relativity.Fermions.Dirac.VectorSpinInsertion
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive-definiteness of the forward quark correlator

Between hadron states of equal momentum, the spin matrix `Φ γ⁰` of the quark correlator `Φ` is
formally a sum over intermediate states `X` of `⟨P, α| ψ†_i(a) |X⟩ ⟨X| ψ_j(b) |P, β⟩`. As a function
of the separation `b - a` in the null plane it is therefore a positive-definite function, and as a
function of the parton momentum `(x, k_T)` it is a positive-semidefinite matrix in the pair of the
hadron label `α` and the Dirac index `i`. The Dirac matrix `Φ` itself, with `ψbar` in place of `ψ†`,
need not be positive semidefinite. This module proves both statements for the correlator
`GTMD.regularQuarkCorrelator` and its spin matrix `GTMD.regularQuarkSpinMatrix`, with a gauge link
along a link path `L`.

The staple between two field points does not factorize into a part at `a` and a part at `b` at a
finite cutoff `Λ` of its legs, because of its rung. The statements are therefore about the limit
`Λ → ∞`, under three hypotheses.

* `GTMD.IsNullPlaneCovariant`: the link and the quark field are covariant under the translations of
  the null plane. The correlator at equal hadron momenta then depends on the separation only.
* `TMD.LinkPath.IsAsymptoticallyFlat`: the gauge link is asymptotically flat along `L`. For a staple
  this is flatness at light-cone infinity, so that the rung factorizes in the limit.
* `GTMD.IsCutoffLimit`: the light-front profiles converge as `Λ → ∞`, with a common integrable
  bound, to a limit that is continuous at zero separation. A correlator with a rapidity divergence
  does not satisfy this, and needs a regulator before the limit is taken.

None of these is a positivity assumption. That the profiles have such a limit is part of the third
hypothesis and is not proved here for a general link. Given this limit, the correlator, the spin
matrix and the Dirac matrix converge as well, by
`GTMD.IsCutoffLimit.tendsto_regularQuarkCorrelator`,
`GTMD.IsCutoffLimit.tendsto_regularQuarkSpinMatrix` and
`GTMD.IsCutoffLimit.tendsto_regularQuarkDiracMatrix`. The model of
`EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic` satisfies all three, with a
limiting staple link that differs from the identity at some separations whenever `q ≠ 0`.

## Main definitions

* `GTMD.IsCutoffLimit`: the third hypothesis. The first is defined in
  `EpsilonEridani.Particles.Parton.GTMD.Correlator.Covariance`.

## Main results

* `GTMD.lightFrontFourier_nonneg_of_isPositiveDefiniteSub`: the light-front Fourier transform of a
  continuous positive-definite profile is non-negative.
* `GTMD.isPositiveDefiniteSub_of_tendsto_quarkLightFrontProfile`: the forward correlator is positive
  definite on the translation group of the null plane.
* `GTMD.IsCutoffLimit.posSemidef_lightFrontFourier`,
  `GTMD.IsCutoffLimit.posSemidef_of_tendsto_regularQuarkSpinMatrix`: positivity in momentum space.
* `GTMD.IsCutoffLimit.nonneg_of_tendsto_regularQuarkCorrelator`: between equal states, the
  correlator with a spin insertion whose chiral matrix is positive semidefinite is non-negative.
* `GTMD.IsCutoffLimit.comp`: the limit restricts to a subfamily of the hadron states.
* `GTMD.IsCutoffLimit.tendsto_regularQuarkSpinMatrix`,
  `GTMD.IsCutoffLimit.tendsto_regularQuarkDiracMatrix`: the spin matrix and the Dirac matrix
  converge as `Λ → ∞`, with limits in terms of the Fourier transforms of the limiting profiles.
* `GTMD.IsCutoffLimit.trace_mul_nonneg_of_tendsto_regularQuarkDiracMatrix`: between equal states,
  `Tr(Γ Φ)` is real and non-negative when the chiral matrix of `γ⁰ Γ` is positive semidefinite.
* `GTMD.IsCutoffLimit.trace_gammaMatrix_mul_nonneg_of_tendsto_regularQuarkDiracMatrix`: between
  equal states, `Tr(γ·w Φ)` is real and non-negative for every `w` in the closed future light cone.
  For the light-like `w` with `γ·w = γ⁺` this is
  `GTMD.IsCutoffLimit.trace_gammaMatrix_ofLightFront_mul_nonneg_of_tendsto_regularQuarkDiracMatrix`.
  For a space-like `w`, positive semidefiniteness of the spin matrix alone permits either sign of
  the trace, by `EpsilonEridani.exists_posSemidef_trace_vectorSpinInsertion_mul_neg_and_pos`.

## References

* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236, for
  the representation of parton distributions as sums over intermediate states.
* A. Bacchetta, M. Boglione, A. Henneman and P. J. Mulders, *Bounds on transverse momentum dependent
  distribution and fragmentation functions*, Phys. Rev. Lett. **85** (2000) 712,
  arXiv:hep-ph/9912490.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront Filter Topology TauCeti
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix FourierTransform Lorentz.Vector

/-! ### Fourier transforms of positive-definite profiles -/

/-- The light-front Fourier transform of a continuous positive-definite profile is non-negative. -/
theorem lightFrontFourier_nonneg_of_isPositiveDefiniteSub {φ : ℝ × Transverse → ℂ}
    (hc : Continuous φ) (hφ : IsPositiveDefiniteSub φ) (kPlus : ℝ) (kT : Transverse) :
    0 ≤ lightFrontFourier kPlus kT φ := by
  -- `ℝ × Transverse` carries the sup norm; the Fourier theory lives on the `L²` product.
  let V := WithLp 2 (ℝ × Transverse)
  have hpd : IsPositiveDefiniteSub fun v : V => φ v.ofLp :=
    hφ.comp_addMonoidHom (WithLp.linearEquiv 2 ℝ (ℝ × Transverse)).toAddMonoidHom
  rw [lightFrontFourier_eq_fourier_withLp, WithLp.coe_addEquiv]
  exact fourier_nonneg_of_isPositiveDefiniteSub
    (hc.comp (WithLp.prod_continuous_ofLp 2 ℝ Transverse)) hpd _

/-! ### Positive-definiteness at light-cone infinity -/

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {W : TMD.GaugeLink Lorentz.Vector G} {ρ : G →* C ≃ₗᵢ[ℂ] C}
  {ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {f : Flavor}
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
  {τ : ℝ × Transverse → C →ₗᵢ[ℂ] C} {p : Lorentz.Vector}

local notation "E[" i "," j "]" =>
  chiralBasis.end (i, j)

variable {ι : Type*} {L : TMD.LinkPath} {v : ι → MomentumEigenstate T p}
  {F : ℝ × Transverse → Matrix (ι × Fin 4) (ι × Fin 4) ℂ}

/-- **The forward correlator is positive definite on the translation group of the null plane.** Let
the link and the quark field be covariant under the null-plane translations
(`IsNullPlaneCovariant`), let the link be asymptotically flat along `L`
(`TMD.LinkPath.IsAsymptoticallyFlat`), and let `F z` be the limit, as the legs of the gauge link are
taken to light-cone infinity, of the matrix of light-front profiles at separation `z`, with row
index the hadron state and Dirac index of the bra and column index those of the ket. Then each
quadratic form of `F` is a positive-definite function of `z = (z⁻, z_T)`. Its restriction to `z⁻ =
0` is positive definite on the transverse translation group, by
`TauCeti.IsPositiveDefiniteSub.comp_addMonoidHom`. -/
theorem isPositiveDefiniteSub_of_tendsto_quarkLightFrontProfile [Fintype ι]
    (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2))
    (hF : ∀ a b z, Tendsto
      (fun Λ => quarkLightFrontProfile W ρ ψ E[a.2,b.2] f L Λ (v a.1) (v b.1) z) atTop
      (𝓝 (F z a b))) (x : ι × Fin 4 → ℂ) :
    IsPositiveDefiniteSub fun z => star x ⬝ᵥ F z *ᵥ x := by
  rw [isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c z
  rw [Finset.sum_comm]
  let N (z : ℝ × Transverse) : Lorentz.Vector := ofLightFront 0 z.1 z.2
  let ξ (i : Fin n) : C := c i • ∑ a, x a • ψ f (N (z i)) (v a.1).val (chiralBasis.coord a.2)
  have hentry (i j : Fin n) (a b : ι × Fin 4) (Λ : ℝ) :
      ⟪ψ f (N (z i)) (v a.1).val (chiralBasis.coord a.2),
        ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ (N (z i)) (N (z j))))
          (ψ f (N (z j)) (v b.1).val (chiralBasis.coord b.2))⟫_ℂ =
      quarkLightFrontProfile W ρ ψ E[a.2,b.2] f L Λ (v a.1) (v b.1) (z j - z i) := by
    rw [← hcov.quarkBilocalOfLinkPath_eq_quarkLightFrontProfile, quarkBilocalOfLinkPath_single]
  refine hflat.sum_nonneg (fun i => ⟨z i, rfl⟩) ξ (K := fun i j => c j * conj (c i) *
    (star x ⬝ᵥ F (z j - z i) *ᵥ x)) fun i j => ?_
  have hinner (Λ : ℝ) : ⟪ξ i, ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ (N (z i))
      (N (z j)))) (ξ j)⟫_ℂ = c j * conj (c i) * ∑ b, ∑ a, star x a *
        quarkLightFrontProfile W ρ ψ E[a.2,b.2] f L Λ (v a.1) (v b.1) (z j - z i) * x b := by
    simp only [ξ, map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      hentry, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [N] at hinner
  simp only [hinner, Matrix.dot_mulVec_eq_sum_sum]
  exact (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun a _ =>
    ((hF a b _).const_mul _).mul_const _).const_mul _

/-! ### Positivity in momentum space -/

/-- `F` is the matrix of light-front profiles of the forward correlator with the legs of the gauge
link at light-cone infinity: the profiles at finite cutoff `Λ` converge to `F` as `Λ → ∞`, pointwise
and with a common integrable bound, and `F` is continuous at zero separation. The row index of `F z`
is the hadron state and Dirac index of the bra, the column index those of the ket. -/
structure IsCutoffLimit (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
    (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor) (L : TMD.LinkPath)
    (v : ι → MomentumEigenstate T p) (F : ℝ × Transverse → Matrix (ι × Fin 4) (ι × Fin 4) ℂ) :
    Prop where
  /-- The profiles at finite cutoff are integrable. -/
  integrable : ∀ Λ α β A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ (v α) (v β))
  /-- The profiles converge pointwise to `F` as the cutoff is removed. -/
  tendsto : ∀ a b z, Tendsto
    (fun Λ => quarkLightFrontProfile W ρ ψ E[a.2,b.2] f L Λ (v a.1) (v b.1) z) atTop (𝓝 (F z a b))
  /-- For large cutoff the profiles have a common integrable bound. -/
  dominated : ∃ g : ℝ × Transverse → ℝ, Integrable g ∧ ∀ᶠ Λ in atTop, ∀ a b : ι × Fin 4,
    ∀ᵐ z, ‖quarkLightFrontProfile W ρ ψ E[a.2,b.2] f L Λ (v a.1) (v b.1) z‖ ≤ g z
  /-- The limit is continuous at coinciding field points. -/
  continuousAt_zero : ∀ a b, ContinuousAt (fun z => F z a b) 0

/-- A simultaneous gauge transformation of the link and of the quark field preserves the limit. -/
@[simp]
theorem isCutoffLimit_gaugeLink_smul_iff (Ω : Lorentz.Vector → G) :
    IsCutoffLimit (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      f L v F ↔ IsCutoffLimit W ρ ψ f L v F := by
  have h (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :=
    funext (quarkLightFrontProfile_gaugeLink_smul W ρ ψ A f L Λ (v α) (v β) Ω)
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    simp only [h] at h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    constructor <;> simpa only [h]

namespace IsCutoffLimit

variable (h : IsCutoffLimit W ρ ψ f L v F)
include h

/-- The limit restricts to a subfamily `v ∘ e` of the hadron states. -/
theorem comp {κ : Type*} (e : κ → ι) : IsCutoffLimit W ρ ψ f L (v ∘ e) fun z =>
    (F z).submatrix (Prod.map e id) (Prod.map e id) where
  integrable Λ α β := h.integrable Λ (e α) (e β)
  tendsto a b := h.tendsto (e a.1, a.2) (e b.1, b.2)
  dominated := by
    obtain ⟨g, hg, hbound⟩ := h.dominated
    exact ⟨g, hg, hbound.mono fun _ hΛ a b => hΛ (e a.1, a.2) (e b.1, b.2)⟩
  continuousAt_zero a b := h.continuousAt_zero (e a.1, a.2) (e b.1, b.2)

/-- The limiting profiles are integrable. -/
theorem integrable_limit (a b : ι × Fin 4) : Integrable fun z => F z a b := by
  obtain ⟨g, hg, hbound⟩ := h.dominated
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.1 hbound
  have hseq : Tendsto (fun n : ℕ => Λ₀ + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  refine hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun Λ => (h.integrable Λ a.1 b.1 E[a.2,b.2]).aestronglyMeasurable)
    (ae_of_all _ (h.tendsto a b))) ?_
  filter_upwards [ae_all_iff.2 fun n : ℕ => hΛ₀ (Λ₀ + n) (by simp) a b] with z hz
  exact le_of_tendsto' ((h.tendsto a b z).comp hseq).norm hz

/-- The light-front Fourier transforms of the profiles converge to that of the limit. -/
theorem tendsto_lightFrontFourier (a b : ι × Fin 4) (kPlus : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => lightFrontFourier kPlus kT
        (quarkLightFrontProfile W ρ ψ E[a.2,b.2] f L Λ (v a.1) (v b.1))) atTop
      (𝓝 (lightFrontFourier kPlus kT fun z => F z a b)) := by
  obtain ⟨g, hg, hbound⟩ := h.dominated
  exact GTMD.tendsto_lightFrontFourier tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun Λ => (h.integrable Λ _ _ _).aestronglyMeasurable)
    (hbound.mono fun _ hΛ => hΛ a b) hg (ae_of_all _ (h.tendsto a b))

/-- **Positivity in momentum space.** Let the link and the quark field be covariant under the
null-plane translations (`IsNullPlaneCovariant`), and let the link be asymptotically flat along `L`
(`TMD.LinkPath.IsAsymptoticallyFlat`). Then the Fourier transform of the limiting profiles, at every
plus momentum and transverse momentum of the parton, is a positive-semidefinite matrix in the pairs
of a hadron state and a Dirac index. -/
theorem posSemidef_lightFrontFourier [Finite ι] (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2)) (kPlus : ℝ) (kT : Transverse) :
    (Matrix.of fun a b => lightFrontFourier kPlus kT fun z => F z a b).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have hpd := isPositiveDefiniteSub_of_tendsto_quarkLightFrontProfile hcov hflat h.tendsto x
  simp only [Matrix.dot_mulVec_eq_sum_sum, mul_right_comm _ (F _ _ _)] at hpd
  have hc := hpd.continuous_of_continuousAt_zero (tendsto_finsetSum _ fun b _ =>
    tendsto_finsetSum _ fun a _ => (h.continuousAt_zero a b).const_mul _)
  have hnonneg := lightFrontFourier_nonneg_of_isPositiveDefiniteSub hc hpd kPlus kT
  rw [lightFrontFourier_finsetSum _ _ _ _ fun b _ => integrable_finsetSum _ fun a _ =>
    (h.integrable_limit a b).const_mul _] at hnonneg
  simp only [lightFrontFourier_finsetSum _ _ _ _ fun a _ => (h.integrable_limit a _).const_mul _,
    lightFrontFourier_const_mul] at hnonneg
  simpa only [Matrix.dot_mulVec_eq_sum_sum, Matrix.of_apply,
    mul_right_comm _ (lightFrontFourier _ _ _)] using hnonneg

/-- The correlator with any spin insertion `A` converges as the cutoff is removed. -/
theorem tendsto_regularQuarkCorrelator (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ)
    (kT : Transverse) :
    Tendsto (fun Λ => regularQuarkCorrelator W ρ ψ A f L Λ (v α) (v β) (h.integrable Λ α β A) x kT)
      atTop (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
        ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
          lightFrontFourier (x * plusComponent p) kT fun z => F z (α, i) (β, j))) := by
  simp only [regularQuarkCorrelator_forward, quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink]
  have hSum := sum_mul_quarkCorrelatorFourier (x * plusComponent p) kT
    (Finset.univ ×ˢ Finset.univ)
    (fun ij : Fin 4 × Fin 4 => LinearMap.toMatrix chiralBasis chiralBasis A ij.1 ij.2)
    (fun ij z => F z (α, ij.1) (β, ij.2))
  simp only [Finset.sum_product] at hSum
  rw [← hSum]
  refine tendsto_quarkCorrelatorFourier_quarkLightFrontProfileOfLink ρ ψ A f
    (fun Λ a b => W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b)) (v α).val (v β).val
    (fun _ => x * plusComponent p) (fun _ => kT) (.of_forall fun Λ i j _ => ?_) ?_
  · simpa only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink]
      using h.integrable Λ α β E[i,j]
  · intro i j _
    simpa only [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink,
      quarkCorrelatorFourier_def] using
      (h.tendsto_lightFrontFourier (α, i) (β, j) (x * plusComponent p) kT).const_mul
        ((16 * (Real.pi : ℂ) ^ 3)⁻¹)

/-- The spin matrix converges as the cutoff is removed. It has its ket index first, so the limit is
`(8 π³)⁻¹` times the transpose, in the Dirac indices, of the light-front Fourier transform of `F` at
`k⁺ = x p⁺`. -/
theorem tendsto_regularQuarkSpinMatrix (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => regularQuarkSpinMatrix W ρ ψ f L Λ (v α) (v β) (h.integrable Λ α β) x kT)
      atTop (𝓝 ((8 * Real.pi ^ 3)⁻¹ • Matrix.of fun i j =>
        lightFrontFourier (x * plusComponent p) kT fun z => F z (α, j) (β, i))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [regularQuarkSpinMatrix_apply, regularQuarkCorrelator_forward,
    quarkCorrelatorFourier_def, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
  convert (h.tendsto_lightFrontFourier (α, j) (β, i) (x * plusComponent p) kT).const_mul
    (((8 * Real.pi ^ 3)⁻¹ : ℝ) : ℂ) using 2 with Λ
  push_cast
  ring

/-- The Dirac matrix converges as the cutoff is removed, to the limit of the spin matrix times
`γ⁰`. -/
theorem tendsto_regularQuarkDiracMatrix (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => regularQuarkDiracMatrix W ρ ψ f L Λ (v α) (v β) (h.integrable Λ α β) x kT)
      atTop (𝓝 (((8 * Real.pi ^ 3)⁻¹ • Matrix.of fun i j =>
        lightFrontFourier (x * plusComponent p) kT fun z => F z (α, j) (β, i)) *
          LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)))) := by
  simp only [regularQuarkDiracMatrix_def]
  exact ((continuous_id.matrix_mul continuous_const).tendsto _).comp
    (h.tendsto_regularQuarkSpinMatrix α β x kT)

/-- **The forward quark spin matrix at light-cone infinity is positive semidefinite.** Let the link
and the quark field be covariant under the null-plane translations (`IsNullPlaneCovariant`), and let
the link be asymptotically flat along `L` (`TMD.LinkPath.IsAsymptoticallyFlat`). Then the limit `Φ`
as `Λ → ∞` of the spin matrices `GTMD.regularQuarkSpinMatrix` between the states `v α` and `v β`, as
a matrix in the pairs of a hadron state and a Dirac index, is positive semidefinite. The spin matrix
has its ket index first, so the entry of `Φ` in row `(α, i)` and column `(β, j)` is its entry `(j,
i)`. -/
theorem posSemidef_of_tendsto_regularQuarkSpinMatrix [Finite ι]
    (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2)) (x : ℝ) (kT : Transverse)
    {Φ : Matrix (ι × Fin 4) (ι × Fin 4) ℂ}
    (hΦ : ∀ a b, Tendsto (fun Λ => regularQuarkSpinMatrix W ρ ψ f L Λ (v a.1) (v b.1)
      (h.integrable Λ a.1 b.1) x kT b.2 a.2) atTop (𝓝 (Φ a b))) : Φ.PosSemidef := by
  have hΦ' : Φ = (8 * Real.pi ^ 3)⁻¹ •
      Matrix.of fun a b => lightFrontFourier (x * plusComponent p) kT fun z => F z a b := by
    ext a b
    exact tendsto_nhds_unique (hΦ a b)
      (((h.tendsto_regularQuarkSpinMatrix a.1 b.1 x kT).apply_nhds b.2).apply_nhds a.2)
  rw [hΦ']
  exact (h.posSemidef_lightFrontFourier hcov hflat _ kT).smul (by positivity)

/-- **Non-negativity of the forward correlator with a positive spin insertion.** Let `F` be the
cutoff limit of the profiles (`IsCutoffLimit`), let the link and the quark field be covariant under
the null-plane translations (`IsNullPlaneCovariant`), and let the link be asymptotically flat along
`L` (`TMD.LinkPath.IsAsymptoticallyFlat`). Let the chiral matrix of the spin insertion `A` be
positive semidefinite, and let the correlator with insertion `A` between the state `v α` and itself
converge to `c` as `Λ → ∞`. Then `c` is real and non-negative. -/
theorem nonneg_of_tendsto_regularQuarkCorrelator
    (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2)) {A : Module.End ℂ Dirac}
    (hA : (LinearMap.toMatrix chiralBasis chiralBasis A).PosSemidef) (α : ι) (x : ℝ)
    (kT : Transverse) {c : ℂ}
    (hc : Tendsto (fun Λ => regularQuarkCorrelator W ρ ψ A f L Λ (v α) (v α)
      (h.integrable Λ α α A) x kT) atTop (𝓝 c)) : 0 ≤ c := by
  rw [tendsto_nhds_unique hc (h.tendsto_regularQuarkCorrelator A α α x kT)]
  have hP := ((h.comp fun _ : Unit => α).posSemidef_lightFrontFourier hcov hflat
    (x * plusComponent p) kT).submatrix (Prod.mk ())
  -- The entrywise pairing of two positive-semidefinite matrices is non-negative (TauCeti).
  have hsum := hA.sum_sum_mul_nonneg hP
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Prod.map_apply, id] at hsum
  exact mul_nonneg (by exact_mod_cast (by positivity : 0 ≤ (16 * Real.pi ^ 3)⁻¹)) hsum

/-- **Non-negativity of a trace of the forward Dirac matrix.** Let `F` be the cutoff limit of the
profiles (`IsCutoffLimit`), let the link and the quark field be covariant under the null-plane
translations (`IsNullPlaneCovariant`), and let the link be asymptotically flat along `L`
(`TMD.LinkPath.IsAsymptoticallyFlat`). Let the Dirac matrix `GTMD.regularQuarkDiracMatrix` between
the state `v α` and itself converge to `Φ` as `Λ → ∞`. Then `Tr(Γ Φ)` is real and non-negative for
every Dirac insertion `Γ` for which the chiral matrix of `γ⁰ Γ` is positive semidefinite. -/
theorem trace_mul_nonneg_of_tendsto_regularQuarkDiracMatrix
    (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2)) {Γ : Module.End ℂ Dirac}
    (hΓ : (LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0) * Γ)).PosSemidef)
    (α : ι) (x : ℝ) (kT : Transverse) {Φ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : Tendsto (fun Λ => regularQuarkDiracMatrix W ρ ψ f L Λ (v α) (v α) (h.integrable Λ α α)
      x kT) atTop (𝓝 Φ)) :
    0 ≤ (LinearMap.toMatrix chiralBasis chiralBasis Γ * Φ).trace := by
  have hcont : Continuous fun M : Matrix (Fin 4) (Fin 4) ℂ =>
      (LinearMap.toMatrix chiralBasis chiralBasis Γ * M).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  have htr := ((hcont.tendsto Φ).comp hΦ).const_mul (2 : ℂ)⁻¹
  simp only [Function.comp_def, trace_mul_regularQuarkDiracMatrix] at htr
  have hc := h.nonneg_of_tendsto_regularQuarkCorrelator hcov hflat hΓ α x kT htr
  simpa using mul_nonneg (zero_le_two (α := ℂ)) hc

/-- **The projection of the forward correlator on a future causal vector is non-negative.** With the
limit `Φ` of the Dirac matrix between equal states, and the cutoff-limit, covariance and flatness
assumptions of `trace_mul_nonneg_of_tendsto_regularQuarkDiracMatrix`, `Tr(γ·w Φ)` is real and
non-negative for every four-vector `w` with `0 ≤ w⁰` and `0 ≤ w · w`. -/
theorem trace_gammaMatrix_mul_nonneg_of_tendsto_regularQuarkDiracMatrix
    (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2)) {w : Lorentz.Vector}
    (hw₀ : 0 ≤ w.timeComponent) (hw : 0 ≤ ⟪w, w⟫ₘ) (α : ι) (x : ℝ) (kT : Transverse)
    {Φ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : Tendsto (fun Λ => regularQuarkDiracMatrix W ρ ψ f L Λ (v α) (v α) (h.integrable Λ α α)
      x kT) atTop (𝓝 Φ)) :
    0 ≤ (LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix w) * Φ).trace := by
  refine h.trace_mul_nonneg_of_tendsto_regularQuarkDiracMatrix hcov hflat ?_ α x kT hΦ
  rw [← vectorSpinInsertion_apply]
  exact (posSemidef_toMatrix_vectorSpinInsertion_iff w).2 ⟨hw₀, hw⟩

/-- The case of `trace_gammaMatrix_mul_nonneg_of_tendsto_regularQuarkDiracMatrix` with
`γ·w = γ⁺`, for the light-front vector `w = ofLightFront 0 1 0` that defines `γ⁺`: `Tr(γ⁺ Φ)` is
real and non-negative. This `w` is also the axis of the legs when `L` is a staple path. In the
leading-twist parametrization of the vector projection, `f₁` is the target-spin average of half
this trace. -/
theorem trace_gammaMatrix_ofLightFront_mul_nonneg_of_tendsto_regularQuarkDiracMatrix
    (hcov : IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2)) (α : ι) (x : ℝ)
    (kT : Transverse) {Φ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : Tendsto (fun Λ => regularQuarkDiracMatrix W ρ ψ f L Λ (v α) (v α) (h.integrable Λ α α)
      x kT) atTop (𝓝 Φ)) :
    0 ≤ (LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix (ofLightFront 0 1 0)) *
      Φ).trace :=
  h.trace_gammaMatrix_mul_nonneg_of_tendsto_regularQuarkDiracMatrix hcov hflat
    (by simp) (by simp) α x kT hΦ

end IsCutoffLimit

end EpsilonEridani.Particles.Parton.GTMD
