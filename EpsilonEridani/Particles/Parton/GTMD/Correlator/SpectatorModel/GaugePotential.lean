/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic
public import Physlib.Mathematics.Calculus.Divergence
import EpsilonEridani.Particles.Parton.TMD.GaugeLink.SeparableIntegral
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# The spectator potential in Lorenz gauge

The theorem `GTMD.SpectatorModel.gaugeLink_apply_eq_exp_neg_integral` identifies the straight
link with the Wilson phase of the spectator potential along the segment.

For each fixed spectator position, `GTMD.SpectatorModel.divergence_gaugePotential` proves that
the divergence of the potential vanishes at every spacetime point. The potential depends only
on the minus coordinate and points in a transverse direction, so the model's light-cone-gauge
representative also satisfies the Lorenz condition. The transformation `decayingLorenzGaugePhase`
gives a second Lorenz-gauge representative with a potential that decays at future light-cone
infinity at fixed transverse position.
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open Filter Topology MeasureTheory LightFront Lorentz.Vector LinearMap.BilinForm.LightConeBasis
open scoped InnerProductSpace

/-- The raised four-potential centred at the spectator's longitudinal position `sMinus`.
Its Minkowski contraction with `w` is `φ(z⁻ - s⁻) ⟪q, w_T⟫`,
where `φ(t) = t / √(1 + t²)`. -/
noncomputable def gaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    Lorentz.Vector :=
  potentialProfile (minusComponent z - sMinus) • ofLightFront 0 0 (-q)

theorem gaugePotential_def (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    gaugePotential q sMinus z =
      potentialProfile (minusComponent z - sMinus) • ofLightFront 0 0 (-q) := (rfl)

/-- The Minkowski contraction of the potential with `w` is `φ(z⁻ - s⁻) ⟪q, w_T⟫`. -/
@[simp]
theorem minkowskiProduct_gaugePotential (q : Transverse) (sMinus : ℝ)
    (z w : Lorentz.Vector) :
    minkowskiProduct (gaugePotential q sMinus z) w =
      potentialProfile (minusComponent z - sMinus) * ⟪q, transversePart w⟫_ℝ := by
  rw [gaugePotential_def, minkowskiProduct_symm, map_smul, minkowskiProduct_symm]
  simp

/-- The straight link is the Abelian Wilson phase of `gaugePotential` along the segment. -/
theorem gaugeLink_apply_eq_exp_neg_integral (q : Transverse) (a b : Lorentz.Vector)
    (s : ℝ × Transverse) :
    gaugeLink q a b s = Circle.exp (-(∫ t in (0 : ℝ)..1,
      minkowskiProduct (gaugePotential q s.1 (a + t • (b - a))) (b - a))) := by
  rw [gaugeLink_apply_eq_ofSeparable, TMD.GaugeLink.ofSeparable_apply_eq_exp_neg_integral]
  · simp only [minkowskiProduct_gaugePotential, minkowskiAxis_two_minus_eq_minusComponent,
      transverseForm_apply, mul_comm]
  · fun_prop
  · intro t _
    have h := (hasDerivAt_sqrt_one_add_sq_potentialProfile (t - s.1)).comp_sub_const t s.1
    exact h.hasDerivWithinAt
  · exact ((contDiff_potentialProfile (n := 0)).continuous.comp
      (continuous_id.sub continuous_const)).intervalIntegrable _ _

/-- The raised model potential satisfies the Lorenz condition: its divergence vanishes at every
spacetime point. -/
@[simp]
theorem divergence_gaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    divergence ℝ (gaugePotential q sMinus) z = 0 := by
  let f := minkowskiProduct (minkowskiAxis (2 : Fin 3)).nPlus
  have hf (w : Lorentz.Vector) : f w = minusComponent w := by simp [f]
  have h := (contDiff_potentialProfile.differentiable_one (f z - sMinus)).hasFDerivAt.comp z
    ((f.hasFDerivAt (x := z)).sub_const sMinus)
  simp only [Function.comp_def, hf] at h
  rw [funext (gaugePotential_def q sMinus)]
  rw [divergence, TauCeti.trace_fderiv_smul_const h.differentiableAt, h.fderiv]
  simp [hf]

/-- The gauge phase that cancels the transverse potential on every fixed-minus plane. -/
noncomputable def decayingLorenzGaugePhase (q : Transverse) (z : Lorentz.Vector) :
    C(ℝ × Transverse, Circle) :=
  ⟨fun s => Circle.exp (-(potentialProfile (minusComponent z - s.1) *
    transverseForm q z)), by
      exact Circle.exp.continuous.comp
        (((contDiff_potentialProfile (n := 0)).continuous.comp
          (continuous_const.sub continuous_fst)).mul continuous_const).neg⟩

@[simp]
theorem decayingLorenzGaugePhase_apply (q : Transverse) (z : Lorentz.Vector) (s : ℝ × Transverse) :
    decayingLorenzGaugePhase q z s =
      Circle.exp (-(potentialProfile (minusComponent z - s.1) * transverseForm q z)) := by
  rw [decayingLorenzGaugePhase]
  rfl

/-- The raised potential after the gauge transformation `decayingLorenzGaugePhase`. -/
noncomputable def decayingLorenzGaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    Lorentz.Vector :=
  (-(√(1 + (minusComponent z - sMinus) ^ 2) ^ 3)⁻¹ * transverseForm q z) •
    (minkowskiAxis (2 : Fin 3)).nPlus

theorem decayingLorenzGaugePotential_def (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    decayingLorenzGaugePotential q sMinus z =
      (-(√(1 + (minusComponent z - sMinus) ^ 2) ^ 3)⁻¹ * transverseForm q z) •
        (minkowskiAxis (2 : Fin 3)).nPlus := (rfl)

/-- The decaying potential contracts with a segment through its minus displacement. -/
@[simp]
theorem minkowskiProduct_decayingLorenzGaugePotential (q : Transverse) (sMinus : ℝ)
    (z w : Lorentz.Vector) :
    minkowskiProduct (decayingLorenzGaugePotential q sMinus z) w =
      -(√(1 + (minusComponent z - sMinus) ^ 2) ^ 3)⁻¹ *
        transverseForm q z * minusComponent w := by
  rw [decayingLorenzGaugePotential_def, minkowskiProduct_symm, map_smul, minkowskiProduct_symm]
  simp

/-- The transformed potential satisfies the Lorenz condition everywhere. -/
@[simp]
theorem divergence_decayingLorenzGaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    divergence ℝ (decayingLorenzGaugePotential q sMinus) z = 0 := by
  let n := (minkowskiAxis (2 : Fin 3)).nPlus
  let f := minkowskiProduct n
  let g := (transverseForm q).toContinuousLinearMap
  have hf (w : Lorentz.Vector) : f w = minusComponent w := by simp [f, n]
  let φ (t : ℝ) := -(√(1 + t ^ 2) ^ 3)⁻¹
  have hφ : Differentiable ℝ φ := by
    have hg : Differentiable ℝ (fun t : ℝ => √(1 + t ^ 2)) := fun t =>
      (hasDerivAt_sqrt_one_add_sq_potentialProfile t).differentiableAt
    exact ((hg.pow 3).inv fun t => pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne').neg
  have h := ((hφ (f z - sMinus)).hasFDerivAt.comp z
    ((f.hasFDerivAt (x := z)).sub_const sMinus)).mul (g.hasFDerivAt (x := z))
  simp only [Function.comp_def, Pi.mul_def] at h
  have hA : decayingLorenzGaugePotential q sMinus = fun w => (φ (f w - sMinus) * g w) • n := by
    funext w
    simp [decayingLorenzGaugePotential_def, φ, hf, g, n]
  rw [hA, divergence, TauCeti.trace_fderiv_smul_const h.differentiableAt, h.fderiv]
  simp [hf, n, g, minkowskiAxis_two_nPlus_eq_ofLightFront]

/-- At fixed transverse and plus positions the transformed potential decays to zero as
the minus coordinate tends to infinity. -/
theorem tendsto_decayingLorenzGaugePotential_atTop
    (q : Transverse) (sMinus zPlus : ℝ) (zT : Transverse) :
    Tendsto (fun Λ => decayingLorenzGaugePotential q sMinus (ofLightFront zPlus Λ zT))
      atTop (𝓝 0) := by
  have ht := tendsto_atTop_add_const_right atTop (-sMinus) tendsto_id
  have hi := (Real.tendsto_div_mul_add_sqrt_sq_add_atTop 1 (β := 0) (by norm_num) 1).comp ht
  have hi' : Tendsto (fun Λ : ℝ => (√(1 + (Λ - sMinus) ^ 2))⁻¹) atTop (𝓝 0) := by
    exact hi.congr fun t => by simp [one_div, sub_eq_add_neg, add_comm]
  simpa [decayingLorenzGaugePotential_def, neg_mul, inv_pow] using
    ((hi'.pow 3).neg.mul_const ⟪q, zT⟫_ℝ).smul_const (minkowskiAxis (2 : Fin 3)).nPlus

/-- The differential of the real gauge exponent is the contraction with the change in
four-potential. -/
theorem hasFDerivAt_decayingLorenzGaugeExponent (q : Transverse) (sMinus : ℝ)
    (z : Lorentz.Vector) :
    HasFDerivAt (fun w => -(potentialProfile (minusComponent w - sMinus) * transverseForm q w))
      (minkowskiProduct (decayingLorenzGaugePotential q sMinus z - gaugePotential q sMinus z))
      z := by
  let f := minkowskiProduct (minkowskiAxis (2 : Fin 3)).nPlus
  let g := (transverseForm q).toContinuousLinearMap
  have hf (w : Lorentz.Vector) : f w = minusComponent w := by simp [f]
  have hp := Real.hasDerivAt_div_sqrt_one_add_sq (f z - sMinus)
  have h := (((hp.hasFDerivAt.comp z ((f.hasFDerivAt (x := z)).sub_const sMinus)).mul
    (g.hasFDerivAt (x := z))).neg)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun w => ?_)
  · ext w
    simp [map_sub, hf, g, LinearMap.coe_toContinuousLinearMap', potentialProfile_def,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring
  · simp [hf, g, LinearMap.coe_toContinuousLinearMap', potentialProfile_def]

private theorem hasDerivAt_gaugePhaseAlong (q : Transverse) (sMinus : ℝ)
    (a w : Lorentz.Vector) (t : ℝ) :
    HasDerivAt (fun r => potentialProfile (minusComponent (a + r • w) - sMinus) *
      transverseForm q (a + r • w))
      (minkowskiProduct (gaugePotential q sMinus (a + t • w)) w -
        minkowskiProduct (decayingLorenzGaugePotential q sMinus (a + t • w)) w) t := by
  have ht : HasDerivAt (fun r : ℝ => a + r • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add a
  have h := HasFDerivAt.comp_hasDerivAt_of_eq t
    (hasFDerivAt_decayingLorenzGaugeExponent q sMinus (a + t • w)) ht rfl
  simpa [Function.comp_def, map_sub, Pi.neg_def] using h.neg

/-- The gauge-transformed straight link is the Wilson phase of the decaying Lorenz potential. -/
theorem decayingLorenzGaugeLink_apply_eq_exp_neg_integral (q : Transverse) (a b : Lorentz.Vector)
    (s : ℝ × Transverse) :
    (decayingLorenzGaugePhase q • gaugeLink q) a b s = Circle.exp (-(∫ t in (0 : ℝ)..1,
      minkowskiProduct (decayingLorenzGaugePotential q s.1 (a + t • (b - a))) (b - a))) := by
  have hMinus : Continuous (fun t : ℝ => minusComponent (a + t • (b - a)) - s.1) := by
    simp only [minusComponent_add, minusComponent_smul]
    fun_prop
  have hA : Continuous (fun t : ℝ =>
      minkowskiProduct (gaugePotential q s.1 (a + t • (b - a))) (b - a)) := by
    simp only [minkowskiProduct_gaugePotential]
    apply Continuous.mul _ continuous_const
    exact (contDiff_potentialProfile (n := 0)).continuous.comp hMinus
  have hB : Continuous (fun t : ℝ =>
      minkowskiProduct (decayingLorenzGaugePotential q s.1 (a + t • (b - a))) (b - a)) := by
    simp only [minkowskiProduct_decayingLorenzGaugePotential]
    apply Continuous.mul (Continuous.mul _ (by fun_prop)) continuous_const
    exact ((((Real.contDiff_sqrt_one_add_sq (n := 0)).continuous.comp hMinus).pow 3).inv₀
      (fun t => pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne')).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_gaugePhaseAlong q s.1 a (b - a) t)
    ((hA.sub hB).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable 0 1) (hB.intervalIntegrable 0 1)] at hFTC
  simp only [TMD.GaugeLink.smul_apply, mul_apply, inv_apply, decayingLorenzGaugePhase_apply,
    gaugeLink_apply_eq_exp_neg_integral, ← Circle.exp_neg, ← Circle.exp_add]
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hFTC
  congr 1
  linarith

/-- The transformed link is trivial between points on the same minus plane. -/
@[simp↓]
theorem decayingLorenzGaugeLink_eq_one_of_minusComponent_eq (q : Transverse) {a b : Lorentz.Vector}
    (h : minusComponent a = minusComponent b) :
    (decayingLorenzGaugePhase q • gaugeLink q) a b = 1 := by
  ext1 s
  rw [decayingLorenzGaugeLink_apply_eq_exp_neg_integral, one_apply]
  simp [minkowskiProduct_decayingLorenzGaugePotential, minusComponent_sub, h]

/-- In the decaying Lorenz gauge the link between the two common-cutoff endpoints is one. -/
@[simp↓]
theorem decayingLorenzGaugeLink_eq_one_atMinusCutoff
    (q : Transverse) (Λ : ℝ) (a b : Lorentz.Vector) :
    (decayingLorenzGaugePhase q • gaugeLink q)
      (Module.Dual.cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0) Λ a)
      (Module.Dual.cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0) Λ b) = 1 := by
  have h (z : Lorentz.Vector) :
      minusComponent
        (Module.Dual.cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0) Λ z) = Λ := by
    simpa only [minkowskiAxis_two_minus_eq_minusComponent] using
      Module.Dual.apply_cutoffEndpoint (f := minus (minkowskiAxis 2))
        (n := ofLightFront 0 1 0) (by simp) Λ z
  exact decayingLorenzGaugeLink_eq_one_of_minusComponent_eq q ((h a).trans (h b).symm)

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel
