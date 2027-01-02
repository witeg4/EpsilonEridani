/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions

/-!
# Covariance of the quark correlator

## Translations of the null plane

If the gauge link and the quark field are covariant under the translations of the null plane
`z⁺ = 0` (`GTMD.IsNullPlaneCovariant`), the bilocal between states of equal momentum depends on the
separation of its two field points only
(`GTMD.IsNullPlaneCovariant.quarkBilocalOfLinkPath_eq_quarkLightFrontProfile`).

## Transverse isometries

A transverse orthogonal transformation acts on both relative transverse momenta while
preserving the momentum fraction and skewness. Given the transformation laws of the quark
field, external states and gauge link, the bilocal transforms by spin congruence, and its
Fourier transform obeys the same law because transverse Lebesgue measure and the Fourier
phase are preserved.

The state action intertwines spacetime translations, so the transformed states carry the
transformed momenta. The field and gauge link can be evaluated in a transformed background.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### Translation covariance along the null plane -/

section NullPlane

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]

/-- Covariance of the gauge link and of the quark field of flavour `f` under the translations
`c = ofLightFront 0 c⁻ c_T` of the null plane `z⁺ = 0`. A translation acts on the external states by
`T` and on the values of the field by the isometry `τ c`, and the link and the field at the
translated points are the transforms of those at the original points. The space `C` carries the
colour and, in an operator interpretation, the states that remain when the quark is removed; `τ c`
is then the translation of these states. -/
structure IsNullPlaneCovariant (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
    (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor)
    (T : Representation ℂ (Multiplicative Lorentz.Vector) H)
    (τ : ℝ × Transverse → C →ₗᵢ[ℂ] C) : Prop where
  /-- The straight links are translation covariant. -/
  link_add : ∀ (c : ℝ × Transverse) (a b : Lorentz.Vector) (ξ : C),
    ρ (W (a + ofLightFront 0 c.1 c.2) (b + ofLightFront 0 c.1 c.2)) (τ c ξ) =
      τ c (ρ (W a b) ξ)
  /-- The quark field is translation covariant. -/
  field_add : ∀ (c : ℝ × Transverse) (a : Lorentz.Vector) (w : H) (ℓ : Module.Dual ℂ Dirac),
    ψ f (a + ofLightFront 0 c.1 c.2) (T (Multiplicative.ofAdd (ofLightFront 0 c.1 c.2)) w) ℓ =
      τ c (ψ f a w ℓ)

variable {W : TMD.GaugeLink Lorentz.Vector G} {ρ : G →* C ≃ₗᵢ[ℂ] C}
  {ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {f : Flavor}
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
  {τ : ℝ × Transverse → C →ₗᵢ[ℂ] C} {p : Lorentz.Vector}

/-- The link along every piecewise-linear path is translation covariant. -/
theorem IsNullPlaneCovariant.pathLink_map_add (h : IsNullPlaneCovariant W ρ ψ f T τ)
    (c : ℝ × Transverse) (l : List Lorentz.Vector) (ξ : C) :
    ρ (W.pathLink (l.map (· + ofLightFront 0 c.1 c.2))) (τ c ξ) = τ c (ρ (W.pathLink l) ξ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, TMD.GaugeLink.pathLink_cons_cons, map_mul,
        LinearIsometryEquiv.coe_mul, Function.comp_apply] at ih ⊢
      rw [ih, h.link_add]

/-- A point of the null plane is the midpoint of an interval ending there plus half the
separation. -/
private theorem ofLightFront_eq_half_sub_add_midpoint (a b : ℝ × Transverse) :
    ofLightFront 0 b.1 b.2 = ofLightFront 0 ((b - a).1 / 2) ((2 : ℝ)⁻¹ • (b - a).2) +
      ofLightFront 0 ((2⁻¹ : ℝ) • (a + b)).1 ((2⁻¹ : ℝ) • (a + b)).2 := by
  simp only [← ofLightFront_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  congr 1
  · simp
  · ring
  · module

/-- **Translation invariance of the forward bilocal.** Between states of equal momentum, the
bilocal with the fields at the points `a` and `b` of the null plane is the light-front profile at
the separation `b - a`. -/
theorem IsNullPlaneCovariant.quarkBilocalOfLinkPath_eq_quarkLightFrontProfile
    (h : IsNullPlaneCovariant W ρ ψ f T τ)
    (A : Module.End ℂ Dirac) (L : TMD.LinkPath) (Λ : ℝ) (v u : MomentumEigenstate T p)
    (a b : ℝ × Transverse) :
    quarkBilocalOfLinkPath W ρ ψ A f L (ofLightFront 0 1 0) Λ (ofLightFront 0 a.1 a.2)
        (ofLightFront 0 b.1 b.2) v.val u.val =
      quarkLightFrontProfile W ρ ψ A f L Λ v u (b - a) := by
  let c : ℝ × Transverse := (2⁻¹ : ℝ) • (a + b)
  let N (z : ℝ × Transverse) : Lorentz.Vector := ofLightFront 0 z.1 z.2
  let e : ℂ := Complex.exp (↑⟪p, N c⟫ₘ * Complex.I)
  have he : conj e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  have hfield (w : MomentumEigenstate T p) (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) :
      e • ψ f (x + N c) w.val ℓ = τ c (ψ f x w.val ℓ) := by
    rw [← h.field_add, w.property, map_smul, LinearMap.smul_apply]
  have hb : ofLightFront 0 b.1 b.2 = _ + N c := ofLightFront_eq_half_sub_add_midpoint a b
  have ha : ofLightFront 0 a.1 a.2 =
      ofLightFront 0 (-((b - a).1 / 2)) (-((2 : ℝ)⁻¹ • (b - a).2)) + N c := by
    convert ofLightFront_eq_half_sub_add_midpoint b a using 3
    · rw [← neg_sub b a, Prod.fst_neg, neg_div]
    · rw [← neg_sub b a, Prod.snd_neg]
      module
    · simp only [c, add_comm a b]
  rw [quarkLightFrontProfile_def, quarkBilocalOfLinkPath_eq_sum, quarkBilocalOfLinkPath_eq_sum,
    ha, hb, ← TMD.LinkPath.map_add_right_cutoffPath]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
  symm
  rw [← (τ c).inner_map_map, ← h.pathLink_map_add, ← hfield, ← hfield, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, he, one_mul]

end NullPlane

/-! ### Covariance under transverse isometries -/

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {W W' : TMD.GaugeLink Lorentz.Vector G} (ρ : G →* C ≃ₗᵢ[ℂ] C)
  {ψ ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  (A : Module.End ℂ Dirac) (f : Flavor) (L : TMD.LinkPath)
  (R : Transverse ≃ₗᵢ[ℝ] Transverse) (U : H →ₗ[ℂ] H) (S : Module.End ℂ Dirac)

variable (hW : ∀ a b, W' (transverseIsometry R a) (transverseIsometry R b) = W a b)
  (hψ : ∀ a w, ψ' f (transverseIsometry R a) (U w) = QuarkSpinor.endLift S (ψ f a w))

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (hU : ∀ a v, T (Multiplicative.ofAdd (transverseIsometry R a)) (U v) =
    U (T (Multiplicative.ofAdd a) v))
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

include hW hψ in
/-- Transverse isometries preserve the light-front hyperplane and staple direction. The profile
at the transformed transverse separation is therefore the original profile with the congruent
spin insertion. -/
theorem quarkLightFrontProfile_transverseIsometry (z : ℝ × Transverse) :
    quarkLightFrontProfile W' ρ ψ' A f L Λ
        (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (z.1, R z.2) =
      quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u z := by
  simp only [quarkLightFrontProfile_def, MomentumEigenstate.val_mapLorentz]
  convert quarkBilocalOfLinkPath_map ρ A f L U S (transverseIsometry R).toLinearMap hW hψ
    (ofLightFront 0 1 0) Λ
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) v.val u.val using 1
  simp [transverseIsometry_apply]

include hW hψ in
/-- Integrability of the congruent profile implies integrability in the transformed
background and states. -/
theorem integrable_quarkLightFrontProfile_transverseIsometry
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u)) :
    Integrable (quarkLightFrontProfile W' ρ ψ' A f L Λ
        (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)) := by
  apply (R.integrable_comp_prodMap_id_iff (volume : Measure ℝ)).mp
  convert h using 1
  funext z
  exact quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u z

include hW hψ in
/-- Integrability of all spin projections is preserved by transverse covariance. -/
theorem forall_integrable_quarkLightFrontProfile_transverseIsometry
    (h : ∀ A, Integrable (quarkLightFrontProfile W ρ ψ A f L Λ v u)) :
    ∀ A, Integrable (quarkLightFrontProfile W' ρ ψ' A f L Λ
      (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
      (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)) :=
  fun A => integrable_quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u (h _)

/-- Covariance of the regular quark correlator under transverse isometries, including
light-front parity. The Fourier phase and the integration measure are both preserved. -/
theorem regularQuarkCorrelator_transverseIsometry
    (h : Integrable (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelator W' ρ ψ' A f L Λ
        (v.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (u.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU)
        (integrable_quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u h)
        x (R kT) =
      regularQuarkCorrelator W ρ ψ (chiralAdjoint S * (A * S)) f L Λ v u h x kT := by
  simp only [regularQuarkCorrelator_def, quarkCorrelatorFourier_comp_linearIsometry,
    plusComponent_smul, plusComponent_add, plusComponent_transverseIsometry,
    quarkLightFrontProfile_transverseIsometry ρ A f L R U S hW hψ hU Λ v u]

/-- Transverse covariance holds entrywise for the helicity matrix, with the incoming and
outgoing helicity families transformed by the state action. -/
theorem regularQuarkCorrelatorMatrix_transverseIsometry {ι κ : Type*}
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j, Integrable
      (quarkLightFrontProfile W ρ ψ (chiralAdjoint S * (A * S)) f L Λ (vs i) (us j)))
    (x : ℝ) (kT : Transverse) :
    regularQuarkCorrelatorMatrix W' ρ ψ' A f L Λ
        (fun i => (vs i).mapLorentz (transverseIsometry R)
          (minkowskiProduct_transverseIsometry R) U hU)
        (fun j => (us j).mapLorentz (transverseIsometry R)
          (minkowskiProduct_transverseIsometry R) U hU)
        (fun i j => integrable_quarkLightFrontProfile_transverseIsometry
          ρ A f L R U S hW hψ hU Λ (vs i) (us j) (h i j)) x (R kT) =
      regularQuarkCorrelatorMatrix W ρ ψ (chiralAdjoint S * (A * S)) f L Λ vs us h x kT := by
  ext i j
  simp only [regularQuarkCorrelatorMatrix_apply]
  exact regularQuarkCorrelator_transverseIsometry ρ A f L R U S hW hψ hU Λ (vs i) (us j)
    (h i j) x kT

end EpsilonEridani.Particles.Parton.GTMD
