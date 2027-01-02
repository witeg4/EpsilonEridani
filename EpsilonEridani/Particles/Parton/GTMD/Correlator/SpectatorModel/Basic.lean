/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Gaussian
public import EpsilonEridani.Mathematics.MeasureTheory.Function.Lp.PhaseMul
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.PositiveDefinite
public import EpsilonEridani.Relativity.LightConeBasis
import TauCeti.Analysis.SpecialFunctions.Sqrt
public import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Sqrt.Extensions

/-!
# A spectator model with a staple-shaped gauge link

This module constructs a quark correlator that satisfies the hypotheses of
`EpsilonEridani.Particles.Parton.GTMD.Correlator.PositiveDefinite` with a future-pointing staple
whose limiting link differs from the identity at some separations whenever `q ≠ 0`.

When the quark is removed from the target, a spectator remains, with a position `s = (s⁻, s_T)` in
the null plane and an internal state in a space `E`. Its state space is `L²(ℝ × ℝ², E)`. The quark
field at `a` leaves the spectator in a Gaussian wave packet centred at `a`, and the gauge link acts
by a phase that depends on the light-cone position of the spectator. The potential
`A(z) · w = φ(z⁻ - s⁻) q · w_T` moves with the spectator, so the model is translation covariant.
Its field strength decreases like `|z⁻ - s⁻|⁻³`, and the staple link has the limit
`exp(-i q · (b_T - a_T))`, which displaces the transverse momentum of the quark by `-q`.

The gauge field is an external abelian field without a rapidity divergence. The model shows that the
hypotheses are consistent. It does not regulate the correlator of quantum chromodynamics, and it
imposes no spectral condition, so its momentum distribution is not supported in `0 ≤ x ≤ 1`.
The `SpectatorModel.GaugePotential` module identifies the straight link as a Wilson phase and
proves the Lorenz condition in `GTMD.SpectatorModel.divergence_gaugePotential`.

## Main definitions

* `GTMD.SpectatorModel.gaugeLink`,
  `GTMD.SpectatorModel.quarkField`,
  `GTMD.SpectatorModel.targetState`: the data of the model.
* `GTMD.SpectatorModel.transverseLinkAtFutureInfinity` gives the limiting far-segment link.
* `GTMD.SpectatorModel.stapleLink` gives the future staple link at equal leg lengths.
* `GTMD.SpectatorModel.correlator`: its forward quark correlator at a finite cutoff of the staple.

## Main results

* `GTMD.SpectatorModel.isNullPlaneCovariant`,
  `GTMD.SpectatorModel.isAsymptoticallyFlat_stapleFuture`,
  `GTMD.SpectatorModel.isCutoffLimit_stapleFuture`: the three hypotheses.
* `GTMD.SpectatorModel.tendsto_correlator`: the limit of the correlator.
* `GTMD.SpectatorModel.eventually_re_correlator_lt_re_correlator_zero` proves
  that the real part of the correlator is eventually smaller than at `q = 0` when
  the real spin weight is positive and the shift increases the squared transverse distance.

## References

* A. V. Belitsky, X. Ji and F. Yuan, *Final state interactions and gauge invariant parton
  distributions*, Nucl. Phys. B 656 (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open Gaussian MeasureTheory Filter Topology Lorentz.Vector LightFront Fermion Fermion.Dirac
open LinearMap.BilinForm.LightConeBasis
open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### The gauge link -/

/-- The light-cone profile `t / √(1 + t²)` of the gauge potential, which tends to `±1` at `±∞`. -/
def potentialProfile (t : ℝ) : ℝ := t / √(1 + t ^ 2)

theorem potentialProfile_def (t : ℝ) : potentialProfile t = t / √(1 + t ^ 2) := (rfl)

/-- The scalar potential profile is smooth. -/
theorem contDiff_potentialProfile {n : WithTop ℕ∞} : ContDiff ℝ n potentialProfile :=
  contDiff_id.div_sqrt_one_add_sq

/-- The scalar potential profile tends to one at future light-cone infinity. -/
theorem tendsto_potentialProfile_atTop : Tendsto potentialProfile atTop (𝓝 1) :=
  Real.tendsto_div_sqrt_one_add_sq_atTop

/-- The scalar potential profile tends to minus one at past light-cone infinity. -/
theorem tendsto_potentialProfile_atBot : Tendsto potentialProfile atBot (𝓝 (-1)) :=
  Real.tendsto_div_sqrt_one_add_sq_atBot

/-- The square-root primitive has derivative equal to the potential profile. -/
theorem hasDerivAt_sqrt_one_add_sq_potentialProfile (t : ℝ) :
    HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (potentialProfile t) t :=
  Real.hasDerivAt_sqrt_one_add_sq t

/-- The link of the potential centred at the light-cone position `s`. The divided difference of
`√(1 + t²)` is written in its symmetric form, which is continuous at coinciding light-cone
positions. -/
private theorem ofSeparable_eq (q : Transverse) (s : ℝ) (a b : Lorentz.Vector) :
    TMD.GaugeLink.ofSeparable (fun t => potentialProfile (t - s)) (fun t => √(1 + (t - s) ^ 2))
      (minkowskiAxis 2).minus (transverseForm q) a b = Circle.exp (-(⟪q, transversePart (b - a)⟫_ℝ *
      ((minusComponent a - s) + (minusComponent b - s)) /
        (√(1 + (minusComponent a - s) ^ 2) + √(1 + (minusComponent b - s) ^ 2)))) := by
  rw [TMD.GaugeLink.ofSeparable_apply]
  simp only [minkowskiAxis_two_minus_eq_minusComponent, transverseForm_apply, potentialProfile]
  congr 2
  have ha := Real.sq_sqrt (show 0 ≤ 1 + (minusComponent a - s) ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ 1 + (minusComponent b - s) ^ 2 by positivity)
  have hpa : 0 < √(1 + (minusComponent a - s) ^ 2) := by positivity
  have hpb : 0 < √(1 + (minusComponent b - s) ^ 2) := by positivity
  split_ifs with h
  · rw [← h]; field_simp
  · have h' := sub_ne_zero.2 (Ne.symm h)
    rw [div_eq_div_iff h' (by positivity)]
    linear_combination ⟪q, transversePart (b - a)⟫_ℝ * (hb - ha)

/-- The gauge link of the model. For a spectator at `s`, it is the link of the abelian potential
`A(z) · w = φ(z⁻ - s⁻) q · w_T` with `φ(t) = t / √(1 + t²)`. The field strength is
`φ'(z⁻ - s⁻) = (1 + (z⁻ - s⁻)²)^(-3/2)` times `q`, so it is centred on the spectator and dies out at
light-cone infinity, where the potential tends to the pure gauge `q`. -/
def gaugeLink (q : Transverse) : TMD.GaugeLink Lorentz.Vector C(ℝ × Transverse, Circle) where
  toFun a b := ⟨fun s => Circle.exp (-(⟪q, transversePart (b - a)⟫_ℝ *
      ((minusComponent a - s.1) + (minusComponent b - s.1)) /
        (√(1 + (minusComponent a - s.1) ^ 2) + √(1 + (minusComponent b - s.1) ^ 2)))), by
    have (s : ℝ × Transverse) : √(1 + (minusComponent a - s.1) ^ 2) +
      √(1 + (minusComponent b - s.1) ^ 2) ≠ 0 := by positivity
    fun_prop (disch := exact this _)⟩
  toFun_swap_eq_inv' a b := by
    ext1 s
    simp only [ContinuousMap.coe_mk, inv_apply, ← ofSeparable_eq]
    exact TMD.GaugeLink.apply_swap_eq_inv _ _ _
  toFun_mul_toFun' a b m hm := by
    ext1 s
    simp only [ContinuousMap.coe_mk, mul_apply, ← ofSeparable_eq]
    exact TMD.GaugeLink.apply_mul_apply_of_mem_segment _ hm

/-- The straight link from `a` to `b` for a spectator at `s`. -/
@[simp]
theorem gaugeLink_apply (q : Transverse) (a b : Lorentz.Vector) (s : ℝ × Transverse) :
    gaugeLink q a b s = Circle.exp (-(⟪q, transversePart (b - a)⟫_ℝ *
      ((minusComponent a - s.1) + (minusComponent b - s.1)) /
        (√(1 + (minusComponent a - s.1) ^ 2) + √(1 + (minusComponent b - s.1) ^ 2)))) := (rfl)

/-- The spectator link at a fixed spectator position is a link of a separable potential. -/
theorem gaugeLink_apply_eq_ofSeparable (q : Transverse) (a b : Lorentz.Vector)
    (s : ℝ × Transverse) :
    gaugeLink q a b s =
      TMD.GaugeLink.ofSeparable (fun t => potentialProfile (t - s.1))
        (fun t => √(1 + (t - s.1) ^ 2)) (minkowskiAxis 2).minus (transverseForm q) a b := by
  rw [gaugeLink_apply]
  exact (ofSeparable_eq q s.1 a b).symm

/-- The spectator link is in axial gauge along any direction whose transverse projection
is orthogonal to the potential's transverse direction `q`. This includes the lightlike
direction of the staple legs, which has zero transverse projection. -/
theorem isAxialGauge_gaugeLink (q : Transverse) {n : Lorentz.Vector}
    (hn : ⟪q, transversePart n⟫_ℝ = 0) :
    (gaugeLink q).IsAxialGauge n := by
  rw [TMD.GaugeLink.isAxialGauge_iff]
  intro a t
  ext1 s
  rw [one_apply, gaugeLink_apply_eq_ofSeparable]
  exact TMD.GaugeLink.isAxialGauge_iff.mp
    (TMD.GaugeLink.isAxialGauge_ofSeparable _ _ (g := transverseForm q) (by simpa using hn)) a t

/-- With the transverse parameter zero the spectator link is the identity. -/
@[simp]
theorem gaugeLink_zero_apply (a b : Lorentz.Vector) : gaugeLink 0 a b = 1 := by
  ext s
  simp

private theorem pathLink_gaugeLink_apply (q : Transverse) (l : List Lorentz.Vector)
    (s : ℝ × Transverse) :
    (gaugeLink q).pathLink l s = (TMD.GaugeLink.ofSeparable (fun t => potentialProfile (t - s.1))
      (fun t => √(1 + (t - s.1) ^ 2)) (minkowskiAxis 2).minus (transverseForm q)).pathLink l := by
  -- Evaluation at the position of the spectator is a homomorphism of the gauge group.
  have h := (gaugeLink q).pathLink_map_hom (TMD.GaugeLink.ofSeparable
    (fun t => potentialProfile (t - s.1)) (fun t => √(1 + (t - s.1) ^ 2)) (minkowskiAxis 2).minus
    (transverseForm q)) id (FunLike.evalMonoidHom C(ℝ × Transverse, Circle) s)
    (fun a b => by simp only [id_eq, FunLike.evalMonoidHom_apply,
      gaugeLink_apply_eq_ofSeparable]) l
  simpa only [List.map_id, FunLike.evalMonoidHom_apply] using h.symm

/-- Translating both ends of a link along the null plane is translating the spectator back. -/
private theorem gaugeLink_add_add (q : Transverse) (a b : Lorentz.Vector) (c s : ℝ × Transverse) :
    gaugeLink q (a + ofLightFront 0 c.1 c.2) (b + ofLightFront 0 c.1 c.2) s =
      gaugeLink q a b (s - c) := by
  have h (x : ℝ) : x + c.1 - s.1 = x - (s.1 - c.1) := by ring
  rw [gaugeLink_apply, gaugeLink_apply, add_sub_add_right_eq_sub]
  simp only [minusComponent_add, minusComponent_ofLightFront, h, Prod.fst_sub]

/-! ### Wave packets of the spectator -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]

private theorem integral_prodGaussian_two :
    (∫ s : ℝ × Transverse, (prodGaussian 2 s : ℂ)) = (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ) := by
  rw [integral_prodGaussian two_pos, finrank_euclideanSpace_fin]
  norm_num

/-- The normalization of the Gaussian in the internal position of the spectator times that of the
Fourier transform of the Gaussian in the separation. -/
private theorem pi_div_two_cpow_mul_pi_div_inv_two_cpow :
    (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ) * (Real.pi / ((2⁻¹ : ℝ) : ℂ)) ^ (3 / 2 : ℂ) =
      (Real.pi : ℂ) ^ 3 := by
  have h1 : ((Real.pi / 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) * ((Real.pi * 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) =
      ((Real.pi ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul_cpow (by positivity), ← Complex.ofReal_mul]
    congr 2; ring
  have h2 : ((Real.pi ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) = (Real.pi : ℂ) ^ 3 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast_mul Real.pi_pos.le]
    norm_num
  rw [← h2, ← h1]
  push_cast
  simp [div_eq_mul_inv]

private theorem memLp_packet (a : ℝ × Transverse) (e : E) :
    MemLp (fun s => (prodGaussian 1 (s - a) : ℂ) • e) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  refine (((integrable_prodGaussian two_pos).comp_sub_right a).mul_const (‖e‖ ^ 2)).congr
    (ae_of_all _ fun s => ?_)
  beta_reduce
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (prodGaussian_nonneg _ _), mul_pow]
  congr 1
  simp only [prodGaussian_apply, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The states of the spectator: square-integrable functions of its position `(s⁻, s_T)` in the null
plane, with values in the space `E` of its internal states. -/
abbrev SpectatorSpace (E : Type*) [NormedAddCommGroup E] : Type _ :=
  Lp E 2 (volume : Measure (ℝ × Transverse))

/-- The state of a spectator in the Gaussian wave packet `exp(-(s - a)²)` centred at the point `a`
of the null plane, with internal state `e`. -/
def packet (a : ℝ × Transverse) : E →ₗ[ℂ] SpectatorSpace E where
  toFun e := (memLp_packet a e).toLp _
  map_add' e e' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun s => smul_add _ _ _)
  map_smul' c e := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun s => smul_comm _ _ _)

/-- The wave function of a wave packet. -/
theorem coeFn_packet (a : ℝ × Transverse) (e : E) :
    packet a e =ᵐ[volume] fun s => (prodGaussian 1 (s - a) : ℂ) • e := (memLp_packet a e).coeFn_toLp

/-- The overlap of two wave packets at separation `z`, with a phase `u` between them. -/
private theorem inner_packet (u : C(ℝ × Transverse, Circle)) (z : ℝ × Transverse) (e e' : E) :
    ⟪packet (-((2⁻¹ : ℝ) • z)) e, phaseMul u (packet ((2⁻¹ : ℝ) • z) e')⟫_ℂ =
      prodGaussian 2⁻¹ z * (∫ s, (u s : ℂ) * prodGaussian 2 s) * ⟪e, e'⟫_ℂ := by
  rw [inner_phaseMul, mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_packet (-((2⁻¹ : ℝ) • z)) e, coeFn_packet ((2⁻¹ : ℝ) • z) e'] with s h h'
  have hg : prodGaussian 1 (s - -((2⁻¹ : ℝ) • z)) * prodGaussian 1 (s - (2⁻¹ : ℝ) • z) =
      prodGaussian 2⁻¹ z * prodGaussian 2 s := by
    simp only [prodGaussian_apply, ← Real.exp_add]
    congr 1
    have hp := parallelogram_law_with_norm ℝ s.2 ((2⁻¹ : ℝ) • z.2)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hp
    simp only [sub_neg_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    linear_combination -hp
  rw [h, h', inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hg' := congrArg (fun x : ℝ => (x : ℂ)) hg
  push_cast at hg'
  linear_combination ((u s : ℂ) * ⟪e, e'⟫_ℂ) * hg'

/-- Translation of the spectator by a vector `c` of the null plane, the `ℂ`-linear form of
`MeasureTheory.Measure.translateLp volume 2 (-c)`. -/
def translate (c : ℝ × Transverse) : SpectatorSpace E →ₗᵢ[ℂ] SpectatorSpace E :=
  Lp.compMeasurePreservingₗᵢ ℂ (· - c) (measurePreserving_sub_right volume c)

/-- Translation moves the argument of the wave function. -/
theorem coeFn_translate (c : ℝ × Transverse) (f : SpectatorSpace E) :
    translate c f =ᵐ[volume] fun s => f (s - c) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume c)

private theorem translate_apply (c : ℝ × Transverse) (f : SpectatorSpace E) :
    translate c f = Lp.compMeasurePreserving (· - c) (measurePreserving_sub_right volume c) f := rfl

/-- Translation by zero is the identity. -/
@[simp]
theorem translate_zero (f : SpectatorSpace E) : translate 0 f = f := by
  simp only [translate_apply, sub_zero]
  exact Lp.compMeasurePreserving_id_apply f

/-- Translations compose by adding their vectors. -/
theorem translate_translate (c c' : ℝ × Transverse) (f : SpectatorSpace E) :
    translate c (translate c' f) = translate (c' + c) f := by
  simp only [translate_apply, ← Lp.compMeasurePreserving_comp_apply, Function.comp_def, sub_sub,
    add_comm c]

/-- Translations move the centre of a wave packet. -/
@[simp]
theorem translate_packet (a c : ℝ × Transverse) (e : E) :
    translate c (packet a e) = packet (a + c) e := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate c (packet a e), coeFn_packet (a + c) e,
    (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae (coeFn_packet a e)]
    with s h h' h''
  rw [h, h', h'', sub_sub, add_comm c]

private theorem phaseMul_translate {u u' : C(ℝ × Transverse, Circle)} {c : ℝ × Transverse}
    (h : ∀ s, u' s = u (s - c)) (f : SpectatorSpace E) :
    phaseMul u' (translate c f) = translate c (phaseMul u f) := by
  obtain rfl : u' = u.comp ⟨(· - c), by fun_prop⟩ := ContinuousMap.ext h
  unfold translate
  exact phaseMul_compMeasurePreservingₗᵢ _ (measurePreserving_sub_right volume c) u f

/-! ### The quark field -/

/-- The translations of a target with states `ι` and momentum `p`, which act by the phase
`exp(i p · c)`. -/
def translationRep (ι : Type*) (p : Lorentz.Vector) :
    Representation ℂ (Multiplicative Lorentz.Vector) (ι → ℂ) where
  toFun c := Complex.exp (↑⟪p, c.toAdd⟫ₘ * Complex.I) • LinearMap.id
  map_one' := by ext1 w; simp
  map_mul' a b := by
    ext1 w
    simp [smul_smul, ← Complex.exp_add, add_mul, add_comm]

omit [Fintype ι] in
/-- A translation acts on every target state by the same phase. -/
@[simp]
theorem translationRep_apply (p : Lorentz.Vector) (c : Lorentz.Vector) (w : ι → ℂ) :
    translationRep ι p (Multiplicative.ofAdd c) w = Complex.exp (↑⟪p, c⟫ₘ * Complex.I) • w := (rfl)

/-- The target state with label `α` and momentum `p`. -/
def targetState [DecidableEq ι] (p : Lorentz.Vector) (α : ι) :
    MomentumEigenstate (translationRep ι p) p :=
  ⟨Pi.single α 1, fun a => translationRep_apply p a _⟩

omit [Fintype ι] in
@[simp]
theorem val_targetState [DecidableEq ι] (p : Lorentz.Vector) (α : ι) :
    (targetState p α).val = Pi.single α 1 := (rfl)

/-- The amplitude to remove a quark, bilinear in the target state and the test functional of the
quark spin. -/
private def amplitude (u : ι × Fin 4 → E) : (ι → ℂ) →ₗ[ℂ] QuarkSpinor E :=
  LinearMap.mk₂ ℂ (fun w ℓ => ∑ a, (w a.1 * ℓ (chiralBasis a.2)) • u a)
    (fun w w' ℓ => by simp [add_mul, add_smul, Finset.sum_add_distrib])
    (fun c w ℓ => by simp [mul_assoc, mul_smul, Finset.smul_sum])
    (fun w ℓ ℓ' => by simp [mul_add, add_smul, Finset.sum_add_distrib])
    (fun c w ℓ => by simp [mul_left_comm _ c, mul_smul, Finset.smul_sum])

private theorem amplitude_single [DecidableEq ι] (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) :
    amplitude u (Pi.single α 1) (chiralBasis.coord i) = u (α, i) := by
  simp only [amplitude, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single (α, i)]
  · simp
  · rintro ⟨β, j⟩ _ h
    by_cases hβ : β = α
    · subst hβ
      have : j ≠ i := fun h' => h (by rw [h'])
      simp [this]
    · simp [hβ]
  · simp

/-- The quark field of the model. Applied at `a` to the target state `α`, its spin component `i`
leaves the spectator in the wave packet centred at the null-plane coordinates of `a`, with internal
state `u (α, i)`, times the phase `exp(-i p · a)`. This phase compensates the phase `exp(i p · c)`
of the target state under a translation by `c`, so that the field is translation covariant. -/
def quarkField (p : Lorentz.Vector) (u : ι × Fin 4 → E) (_ : Unit) (a : Lorentz.Vector) :
    (ι → ℂ) →ₗ[ℂ] QuarkSpinor (SpectatorSpace E) :=
  Complex.exp (-(↑⟪p, a⟫ₘ * Complex.I)) •
    (amplitude u).compr₂ (packet (minusComponent a, transversePart a))

private theorem quarkField_apply (p : Lorentz.Vector) (u : ι × Fin 4 → E) (f : Unit)
    (a : Lorentz.Vector) (w : ι → ℂ) (ℓ : Module.Dual ℂ Dirac) :
    quarkField p u f a w ℓ = Complex.exp (-(↑⟪p, a⟫ₘ * Complex.I)) •
      packet (minusComponent a, transversePart a) (amplitude u w ℓ) := (rfl)

/-- The spin component `i` of the quark field on the target state `α`. -/
@[simp]
theorem quarkField_single_coord [DecidableEq ι] (p : Lorentz.Vector) (u : ι × Fin 4 → E) (f : Unit)
    (a : Lorentz.Vector) (α : ι) (i : Fin 4) :
    quarkField p u f a (Pi.single α 1) (chiralBasis.coord i) =
      Complex.exp (-(↑⟪p, a⟫ₘ * Complex.I)) •
        packet (minusComponent a, transversePart a) (u (α, i)) := by
  rw [quarkField_apply, amplitude_single]

/-- The model is covariant under the translations of the null plane. -/
theorem isNullPlaneCovariant (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E) (f : Unit) :
    IsNullPlaneCovariant (gaugeLink q) phaseMul (quarkField p u) f (translationRep ι p)
      translate where
  link_add c a b ξ := phaseMul_translate (gaugeLink_add_add q a b c) ξ
  field_add c a w ℓ := by
    rw [quarkField_apply, quarkField_apply, translationRep_apply, map_smul,
      LinearMap.smul_apply, map_smul, map_smul, translate_packet, smul_smul, ← Complex.exp_add]
    simp only [minusComponent_add, minusComponent_ofLightFront, transversePart_add,
      transversePart_ofLightFront, map_add]
    congr 2
    push_cast
    ring

/-! ### The limit of the staple -/

local notation "E[" i "," j "]" =>
  chiralBasis.end (i, j)

/-- The spectator transverse link at future light-cone infinity, for transverse separation
`zT` and potential parameter `q`. -/
def transverseLinkAtFutureInfinity (q : Transverse) : AddChar Transverse Circle :=
  Real.probChar.compAddMonoidHom (-(innerₗ Transverse q)).toAddMonoidHom

theorem transverseLinkAtFutureInfinity_apply (q zT : Transverse) :
    transverseLinkAtFutureInfinity q zT = Circle.exp (-⟪q, zT⟫_ℝ) := by
  simp only [transverseLinkAtFutureInfinity, AddChar.compAddMonoidHom_apply,
    Real.probChar_apply', LinearMap.toAddMonoidHom_coe, LinearMap.neg_apply, innerₗ_apply_apply]

/-- The limiting link for zero transverse potential is trivial. -/
@[simp]
theorem transverseLinkAtFutureInfinity_zero_left (zT : Transverse) :
    transverseLinkAtFutureInfinity 0 zT = 1 := by
  simp [transverseLinkAtFutureInfinity_apply]

/-- As the cutoff of the legs is removed, the link along the future-pointing staple from `a` to `b`
tends to the phase `exp(-i q · (b_T - a_T))`, for every position of the spectator. -/
theorem tendsto_pathLink_cutoffPath_stapleFuture_gaugeLink (q : Transverse) (a b : Lorentz.Vector)
    (s : ℝ × Transverse) :
    Tendsto (fun Λ : ℝ => (gaugeLink q).pathLink
      (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ a b) s) atTop
      (𝓝 (transverseLinkAtFutureInfinity q (transversePart (b - a)))) := by
  have h := TMD.LinkPath.tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable
    (n := ofLightFront 0 1 0) (φ := fun t => potentialProfile (t - s.1))
    (Ψ := fun t => √(1 + (t - s.1) ^ 2)) (f := (minkowskiAxis 2).minus) (g := transverseForm q)
    (fun t => (hasDerivAt_sqrt_one_add_sq_potentialProfile (t - s.1)).comp_sub_const t s.1)
    (tendsto_potentialProfile_atTop.comp
      (tendsto_atTop_add_const_right _ (-s.1) tendsto_id)) (by simp) (by simp) a b
  simp only [pathLink_gaugeLink_apply, transverseLinkAtFutureInfinity_apply]
  rwa [mul_one, transverseForm_apply] at h

/-- The gauge link of the model is flat at light-cone infinity. -/
theorem isAsymptoticallyFlat_stapleFuture (q : Transverse) (S : Set Lorentz.Vector) :
    TMD.LinkPath.stapleFuture.IsAsymptoticallyFlat (gaugeLink q)
      (phaseMul (E := E) (p := 2) (μ := volume)) (ofLightFront 0 1 0) S := by
  let u (a b : Lorentz.Vector) : C(ℝ × Transverse, Circle) :=
    .const _ (transverseLinkAtFutureInfinity q (transversePart (b - a)))
  refine TMD.LinkPath.isAsymptoticallyFlat_of_tendsto (U := fun a b => phaseMul (u a b))
    (fun a _ b _ => tendsto_phaseMul (by simp)
      (ae_of_all _ (tendsto_pathLink_cutoffPath_stapleFuture_gaugeLink q a b)))
    fun a _ b _ c _ => ?_
  rw [← map_mul, ← map_mul, ← map_one phaseMul]
  congr 1
  ext1 s
  simp only [u, mul_apply, one_apply, ContinuousMap.const_apply,
    ← AddChar.map_add_eq_mul, ← transversePart_add]
  rw [show (b - a) + (c - b) + (a - c) = 0 by abel, transversePart_zero,
    AddChar.map_zero_eq_one]

/-- The equal-leg-length future staple link between the field points at separation `z`.
The signed parameter `Λ` displaces both far endpoints by `Λ • ofLightFront 0 1 0`. -/
def stapleLink (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) : C(ℝ × Transverse, Circle) :=
  (gaugeLink q).pathLink (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)))

theorem stapleLink_def (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) :
    stapleLink q Λ z = (gaugeLink q).pathLink (TMD.LinkPath.stapleFuture.cutoffPath
      (ofLightFront 0 1 0) Λ (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))) := (rfl)

/-- In the model's light-cone gauge, the future staple link is the segment link between the
two shifted field points. -/
theorem stapleLink_eq_gaugeLink (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) :
    stapleLink q Λ z =
      gaugeLink q (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)) + Λ • ofLightFront 0 1 0)
        (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2) + Λ • ofLightFront 0 1 0) := by
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  rw [stapleLink_def, TMD.LinkPath.cutoffPath_stapleFuture,
    hAxial.pathLink_staplePath_sub_eq_transverseLink, TMD.GaugeLink.transverseLink_def]
  abel_nf

/-- At each spectator position, the equal-leg-length staple evaluates to the Wilson phase
along its far segment. -/
theorem stapleLink_apply (q : Transverse) (Λ : ℝ) (z s : ℝ × Transverse) :
    stapleLink q Λ z s = Circle.exp (-(⟪q, z.2⟫_ℝ *
      ((-(z.1 / 2) + Λ - s.1) + (z.1 / 2 + Λ - s.1)) /
        (√(1 + (-(z.1 / 2) + Λ - s.1) ^ 2) + √(1 + (z.1 / 2 + Λ - s.1) ^ 2)))) := by
  rw [stapleLink_eq_gaugeLink, gaugeLink_apply, add_sub_add_right_eq_sub,
    transversePart_ofLightFront_sub_half z.1 z.2]
  simp

/-- The equal-leg-length staple converges pointwise in the spectator position to the transverse
link at infinity. -/
theorem tendsto_stapleLink (q : Transverse) (z s : ℝ × Transverse) :
    Tendsto (fun Λ => stapleLink q Λ z s) atTop (𝓝 (transverseLinkAtFutureInfinity q z.2)) := by
  have h := tendsto_pathLink_cutoffPath_stapleFuture_gaugeLink q
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) s
  simp only [stapleLink_def]
  rwa [transversePart_ofLightFront_sub_half z.1 z.2] at h

/-- The straight rung is the staple link at zero longitudinal separation. -/
theorem gaugeLink_atMinusCutoff_eq_stapleLink (q : Transverse) (Λ : ℝ)
    (zT : Transverse) :
    gaugeLink q (ofLightFront 0 Λ (-((2 : ℝ)⁻¹ • zT)))
      (ofLightFront 0 Λ ((2 : ℝ)⁻¹ • zT)) = stapleLink q Λ (0, zT) := by
  have hshift (kT : Transverse) :
      ofLightFront 0 0 kT + Λ • ofLightFront 0 1 0 = ofLightFront 0 Λ kT := by
    simpa only [sub_zero] using ofLightFront_add_smul_minus 0 0 Λ kT
  simpa only [zero_div, neg_zero, hshift] using (stapleLink_eq_gaugeLink q Λ (0, zT)).symm

/-- At each spectator position, the Wilson link along the transverse segment at common minus
coordinate `Λ` tends to the model's transverse link at infinity. -/
theorem tendsto_gaugeLink_apply_atMinusCutoff (q zT : Transverse) (s : ℝ × Transverse) :
    Tendsto (fun Λ => gaugeLink q (ofLightFront 0 Λ (-((2 : ℝ)⁻¹ • zT)))
      (ofLightFront 0 Λ ((2 : ℝ)⁻¹ • zT)) s) atTop (𝓝 (transverseLinkAtFutureInfinity q zT)) := by
  simpa only [gaugeLink_atMinusCutoff_eq_stapleLink] using tendsto_stapleLink q (0, zT) s

/-- The matrix-unit spectator profile with a supplied value of the gauge link. -/
private def stapleProfile (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (a b : ι × Fin 4) (z : ℝ × Transverse) (U : C(ℝ × Transverse, Circle)) : ℂ :=
  Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
    (prodGaussian 2⁻¹ z * (∫ s, (U s : ℂ) * prodGaussian 2 s) * ⟪u a, u b⟫_ℂ)

private theorem quarkLightFrontProfileOfLink_eq [DecidableEq ι] (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (f : Unit)
    (link : Lorentz.Vector → Lorentz.Vector → C(ℝ × Transverse, Circle))
    (a b : ι × Fin 4) (z : ℝ × Transverse) :
    let U := link (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))
    quarkLightFrontProfileOfLink phaseMul (quarkField p u) E[a.2,b.2] f link
      (targetState p a.1).val (targetState p b.1).val z =
      stapleProfile p u a b z U := by
  dsimp only
  have h1 : (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))) =
      -(ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) := ofLightFront_zero_left_neg _ _
  have hp : ⟪p, ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)⟫ₘ =
      (plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) / 2 := by
    rw [minkowskiProduct_symm, minkowskiProduct_ofLightFront_left, real_inner_smul_left,
      real_inner_comm]
    ring
  simp only [quarkLightFrontProfileOfLink_single, stapleProfile]
  rw [val_targetState, val_targetState, quarkField_single_coord, quarkField_single_coord,
    map_smul, inner_smul_left, inner_smul_right]
  have hz : ((z.1 / 2, (2 : ℝ)⁻¹ • z.2) : ℝ × Transverse) = (2⁻¹ : ℝ) • z :=
    Prod.ext (div_eq_inv_mul _ _) rfl
  have hz' : ((-(z.1 / 2), -((2 : ℝ)⁻¹ • z.2)) : ℝ × Transverse) = -((2⁻¹ : ℝ) • z) := by
    rw [← hz, Prod.neg_mk]
  simp only [minusComponent_ofLightFront, transversePart_ofLightFront, hz, hz']
  rw [← mul_assoc, inner_packet]
  refine congrArg (· * _) ?_
  rw [h1, map_neg, hp, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem quarkLightFrontProfile_eq [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (f : Unit) (Λ : ℝ) (a b : ι × Fin 4) (z : ℝ × Transverse) :
    quarkLightFrontProfile (gaugeLink q) phaseMul (quarkField p u) E[a.2,b.2] f
        TMD.LinkPath.stapleFuture Λ (targetState p a.1) (targetState p b.1) z =
      stapleProfile p u a b z (stapleLink q Λ z) := by
  rw [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink, quarkLightFrontProfileOfLink_eq,
    stapleLink_def]

/-- The light-front profiles of the model with the legs of the staple at light-cone infinity. The
factor `exp(-i q · z_T)` is the phase of the staple. -/
def limitProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E) (z : ℝ × Transverse) :
    Matrix (ι × Fin 4) (ι × Fin 4) ℂ := Matrix.of fun a b =>
  Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
    (prodGaussian 2⁻¹ z *
      ((transverseLinkAtFutureInfinity q z.2 : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ)) * ⟪u a, u b⟫_ℂ)

omit [Fintype ι] in
theorem limitProfile_apply (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (z : ℝ × Transverse) (a b : ι × Fin 4) :
    limitProfile q p u z a b =
      Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
        (prodGaussian 2⁻¹ z *
          ((transverseLinkAtFutureInfinity q z.2 : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ)) *
          ⟪u a, u b⟫_ℂ) := (rfl)

private theorem norm_phase_mul_prodGaussian_le (w : C(ℝ × Transverse, Circle))
    (s : ℝ × Transverse) :
    ‖(w s : ℂ) * prodGaussian 2 s‖ ≤ prodGaussian 2 s := by
  simp [abs_of_nonneg (prodGaussian_nonneg 2 s)]

private theorem aestronglyMeasurable_phase_mul_prodGaussian (w : C(ℝ × Transverse, Circle)) :
    AEStronglyMeasurable fun s : ℝ × Transverse => (w s : ℂ) * prodGaussian 2 s :=
  (by fun_prop : Continuous fun s : ℝ × Transverse =>
    (w s : ℂ) * prodGaussian 2 s).aestronglyMeasurable

private theorem norm_integral_le (w : C(ℝ × Transverse, Circle)) :
    ‖∫ s, (w s : ℂ) * prodGaussian 2 s‖ ≤ ∫ s : ℝ × Transverse, prodGaussian 2 s :=
  norm_integral_le_of_norm_le (integrable_prodGaussian two_pos)
    (ae_of_all _ (norm_phase_mul_prodGaussian_le w))

omit [Fintype ι] in
private theorem norm_stapleProfile_le (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (a b : ι × Fin 4) (z : ℝ × Transverse) (U : C(ℝ × Transverse, Circle)) :
    ‖stapleProfile p u a b z U‖ ≤
      prodGaussian 2⁻¹ z * ((∫ s : ℝ × Transverse, prodGaussian 2 s) * (‖u a‖ * ‖u b‖)) := by
  have hPhase :
      ‖Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I))‖ =
        1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  simp only [stapleProfile, norm_mul, hPhase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (prodGaussian_nonneg _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_integral_le _) (norm_inner_le_norm _ _)
    (norm_nonneg _) (integral_nonneg fun s => prodGaussian_nonneg 2 s)) (prodGaussian_nonneg _ _)

/-- The unnormalized Gaussian-weighted link integral tends to the limiting phase times the Gaussian
mass. -/
theorem tendsto_integral_stapleLink (q : Transverse) (z : ℝ × Transverse) :
    Tendsto (fun Λ => ∫ s, (stapleLink q Λ z s : ℂ) * prodGaussian 2 s) atTop
      (𝓝 ((transverseLinkAtFutureInfinity q z.2 : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ))) := by
  rw [← integral_prodGaussian_two, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (prodGaussian 2)
    (Eventually.of_forall fun Λ => aestronglyMeasurable_phase_mul_prodGaussian _)
    (Eventually.of_forall fun Λ => ae_of_all _ (norm_phase_mul_prodGaussian_le _))
    (integrable_prodGaussian two_pos) (ae_of_all _ fun s => ?_)
  exact (((by fun_prop : Continuous ((↑) : Circle → ℂ)).tendsto _).comp
    (tendsto_stapleLink q z s)).mul_const _

/-- The unnormalized Gaussian-weighted link integral is continuous in the separation. -/
theorem continuous_integral_stapleLink (q : Transverse) (Λ : ℝ) :
    Continuous fun z => ∫ s, (stapleLink q Λ z s : ℂ) * prodGaussian 2 s := by
  refine continuous_of_dominated (bound := prodGaussian 2)
    (fun z => aestronglyMeasurable_phase_mul_prodGaussian _)
    (fun z => ae_of_all _ (norm_phase_mul_prodGaussian_le _)) (integrable_prodGaussian two_pos)
    (ae_of_all _ fun s => ?_)
  simp only [stapleLink_apply, Circle.coe_exp]
  have (z : ℝ × Transverse) : √(1 + (-(z.1 / 2) + Λ - s.1) ^ 2) +
    √(1 + (z.1 / 2 + Λ - s.1) ^ 2) ≠ 0 := by positivity
  fun_prop (disch := exact this _)

local notation "linkAtSeparation(" link ", " z ")" =>
  link (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))

omit [Fintype ι] in
private theorem integrable_stapleProfile (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (a b : ι × Fin 4) {U : ℝ × Transverse → C(ℝ × Transverse, Circle)}
    (hU : AEStronglyMeasurable fun z => (∫ s, (U z s : ℂ) * prodGaussian 2 s)) :
    Integrable fun z => stapleProfile p u a b z (U z) := by
  refine Integrable.mono' ((integrable_prodGaussian (inv_pos.2 two_pos)).mul_const _)
    ?_ (ae_of_all _ fun z => norm_stapleProfile_le p u a b z _)
  unfold stapleProfile
  refine AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.mul ?_ (by fun_prop))
  exact AEStronglyMeasurable.mul (by fun_prop) hU

omit [Fintype ι] in
private theorem tendsto_stapleProfile {X : Type*} {l : Filter X} (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (a b : ι × Fin 4) (z : ℝ × Transverse)
    {U : X → C(ℝ × Transverse, Circle)}
    (hU : Tendsto (fun y => (∫ s, (U y s : ℂ) * prodGaussian 2 s)) l
      (𝓝 ((transverseLinkAtFutureInfinity q z.2 : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ)))) :
    Tendsto (fun y => stapleProfile p u a b z (U y)) l (𝓝 (limitProfile q p u z a b)) := by
  simp only [stapleProfile, limitProfile_apply]
  exact ((hU.const_mul _).mul_const _).const_mul _

/-- A matrix-unit profile is integrable when its unnormalized Gaussian-weighted link integral is
almost everywhere strongly measurable. -/
theorem integrable_quarkLightFrontProfileOfLink_single [DecidableEq ι]
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (a b : ι × Fin 4)
    {link : Lorentz.Vector → Lorentz.Vector → C(ℝ × Transverse, Circle)}
    (hLink : AEStronglyMeasurable fun z : ℝ × Transverse =>
      (∫ s, (linkAtSeparation(link, z) s : ℂ) * prodGaussian 2 s)) :
    Integrable (quarkLightFrontProfileOfLink phaseMul (quarkField p u) E[a.2,b.2] () link
      (targetState p a.1).val (targetState p b.1).val) := by
  rw [funext (quarkLightFrontProfileOfLink_eq p u () link a b)]
  exact integrable_stapleProfile p u a b hLink

/-- The normalized Fourier transform of a matrix-unit profile converges to the spectator limit.
The Gaussian-weighted link integrals must eventually be almost everywhere strongly measurable in
the separation and converge almost everywhere to the future link phase times the Gaussian mass. -/
theorem tendsto_quarkCorrelatorFourier_single [DecidableEq ι] {X : Type*}
    {l : Filter X} [l.IsCountablyGenerated] (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (a b : ι × Fin 4) (x : ℝ) (kT : Transverse)
    {link : X → Lorentz.Vector → Lorentz.Vector → C(ℝ × Transverse, Circle)}
    (hLink : ∀ᶠ y in l, AEStronglyMeasurable fun z : ℝ × Transverse =>
      (∫ s, (linkAtSeparation(link y, z) s : ℂ) * prodGaussian 2 s))
    (hLim : ∀ᵐ z : ℝ × Transverse, Tendsto (fun y =>
      (∫ s, (linkAtSeparation(link y, z) s : ℂ) * prodGaussian 2 s)) l
      (𝓝 ((transverseLinkAtFutureInfinity q z.2 : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ)))) :
    Tendsto (fun y => quarkCorrelatorFourier (x * plusComponent p) kT
      (quarkLightFrontProfileOfLink phaseMul (quarkField p u) E[a.2,b.2] () (link y)
        (targetState p a.1).val (targetState p b.1).val)) l
      (𝓝 (quarkCorrelatorFourier (x * plusComponent p) kT fun z => limitProfile q p u z a b)) := by
  have hProfile (y : X) := funext (quarkLightFrontProfileOfLink_eq p u () (link y) a b)
  simp only [hProfile]
  exact tendsto_quarkCorrelatorFourier tendsto_const_nhds tendsto_const_nhds
    (hLink.mono fun _ hy => (integrable_stapleProfile p u a b hy).aestronglyMeasurable)
    (.of_forall fun _ => ae_of_all _ fun z => norm_stapleProfile_le p u a b z _)
    ((integrable_prodGaussian (inv_pos.2 two_pos)).mul_const
      ((∫ s : ℝ × Transverse, prodGaussian 2 s) * (‖u a‖ * ‖u b‖)))
    (hLim.mono fun z hz => tendsto_stapleProfile q p u a b z hz)

/-- **The correlator of the model converges as the cutoff of the staple is removed**, with a common
integrable bound. -/
theorem isCutoffLimit_stapleFuture [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (f : Unit) :
    IsCutoffLimit (gaugeLink q) phaseMul (quarkField p u) f TMD.LinkPath.stapleFuture
      (targetState p) (limitProfile q p u) where
  integrable Λ α β := by
    rw [forall_integrable_quarkLightFrontProfile_iff]
    intro i j
    rw [funext (quarkLightFrontProfile_eq q p u f Λ (α, i) (β, j))]
    exact integrable_stapleProfile p u (α, i) (β, j)
      (continuous_integral_stapleLink q Λ).aestronglyMeasurable
  tendsto a b z := by
    simp only [quarkLightFrontProfile_eq]
    exact tendsto_stapleProfile q p u a b z (tendsto_integral_stapleLink q z)
  dominated := ⟨_, (integrable_prodGaussian (inv_pos.2 two_pos)).mul_const
    ((∫ s : ℝ × Transverse, prodGaussian 2 s) * (∑ j, ‖u j‖) ^ 2),
    Eventually.of_forall fun Λ a b => ae_of_all _ fun z => by
      rw [quarkLightFrontProfile_eq]
      have hu (c : ι × Fin 4) : ‖u c‖ ≤ ∑ j, ‖u j‖ :=
        Finset.single_le_sum (f := fun j => ‖u j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
      refine (norm_stapleProfile_le p u a b z _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (integral_nonneg fun s => prodGaussian_nonneg 2 s)) (prodGaussian_nonneg _ _))
      rw [sq]
      exact mul_le_mul (hu a) (hu b) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)⟩
  continuousAt_zero a b := by
    simp only [limitProfile_apply, transverseLinkAtFutureInfinity_apply, Circle.coe_exp]
    fun_prop

/-- The momentum distribution of the quark in the model with the staple at light-cone infinity, up
to normalization. It is a Gaussian in `x p⁺ - p⁺` and in `k_T - p_T + q`: the staple displaces the
transverse momentum by `-q`. -/
def momentumDensity (q : Transverse) (p : Lorentz.Vector) (x : ℝ) (kT : Transverse) : ℝ :=
  Real.pi ^ 3 * prodGaussian 2⁻¹ (x * plusComponent p - plusComponent p, kT - transversePart p + q)

theorem momentumDensity_def (q : Transverse) (p : Lorentz.Vector) (x : ℝ) (kT : Transverse) :
    momentumDensity q p x kT = Real.pi ^ 3 *
      prodGaussian 2⁻¹ (x * plusComponent p - plusComponent p, kT - transversePart p + q) := (rfl)

theorem momentumDensity_pos (q : Transverse) (p : Lorentz.Vector) (x : ℝ) (kT : Transverse) :
    0 < momentumDensity q p x kT := mul_pos (pow_pos Real.pi_pos 3) (prodGaussian_pos _ _)

/-- The shifted Gaussian is smaller exactly when the shift increases the squared transverse
distance to its centre. The longitudinal factor is identical on both sides. -/
theorem momentumDensity_lt_momentumDensity_zero_iff (q : Transverse) (p : Lorentz.Vector)
    (x : ℝ) (kT : Transverse) :
    momentumDensity q p x kT < momentumDensity 0 p x kT ↔
      ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2 := by
  simp only [momentumDensity_def, prodGaussian_apply, add_zero,
    mul_lt_mul_iff_right₀ (pow_pos Real.pi_pos _), Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- The shift changes the Gaussian precisely when it changes the squared transverse distance. -/
theorem momentumDensity_ne_momentumDensity_zero_iff (q : Transverse) (p : Lorentz.Vector)
    (x : ℝ) (kT : Transverse) :
    momentumDensity q p x kT ≠ momentumDensity 0 p x kT ↔
      ‖kT - transversePart p‖ ^ 2 ≠ ‖kT - transversePart p + q‖ ^ 2 := by
  simp only [ne_eq, momentumDensity_def, prodGaussian_apply, add_zero,
    mul_right_inj' (pow_pos Real.pi_pos _).ne', Real.exp_eq_exp]
  constructor <;> intro h heq <;> apply h <;> linarith

/-- A nonzero link parameter strictly lowers the momentum density at the target's transverse
momentum. -/
theorem momentumDensity_lt_momentumDensity_zero_at_transversePart {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (x : ℝ) :
    momentumDensity q p x (transversePart p) < momentumDensity 0 p x (transversePart p) := by
  exact (momentumDensity_lt_momentumDensity_zero_iff _ _ _ _).2
    (by simpa using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq))

/-- The phases of the Fourier transform, of the target momentum and of the staple combine to the
phase of a Fourier transform at the shifted momentum. -/
private theorem cexp_mul_cexp_mul_cexp_eq (q : Transverse) (p : Lorentz.Vector) (x : ℝ)
    (kT : Transverse) (z : ℝ × Transverse) :
    Complex.exp (↑(x * plusComponent p * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) *
      Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
      Complex.exp (↑(-⟪q, z.2⟫_ℝ) * Complex.I) =
      Complex.exp (↑((x * plusComponent p - plusComponent p) * z.1 +
        ⟪-(kT - transversePart p + q), z.2⟫_ℝ) * Complex.I) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [inner_neg_left, inner_add_left, inner_sub_left]
  push_cast; ring

omit [Fintype ι] in
/-- The limiting profiles in momentum space. -/
theorem lightFrontFourier_limitProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (x : ℝ) (kT : Transverse) (a b : ι × Fin 4) :
    lightFrontFourier (x * plusComponent p) kT (fun z => limitProfile q p u z a b) =
      momentumDensity q p x kT * ⟪u a, u b⟫_ℂ := by
  have h := integral_cexp_mul_prodGaussian (inv_pos.2 two_pos)
    (x * plusComponent p - plusComponent p, -(kT - transversePart p + q))
  have hg : prodGaussian (4 * 2⁻¹)⁻¹
      (x * plusComponent p - plusComponent p, -(kT - transversePart p + q)) =
      prodGaussian 2⁻¹ (x * plusComponent p - plusComponent p, kT - transversePart p + q) := by
    simp only [prodGaussian_apply, norm_neg]; norm_num
  rw [hg, finrank_euclideanSpace_fin, show (((2 : ℕ) : ℂ) + 1) / 2 = 3 / 2 by norm_num] at h
  rw [momentumDensity_def, Complex.ofReal_mul, Complex.ofReal_pow,
    ← pi_div_two_cpow_mul_pi_div_inv_two_cpow,
    mul_assoc _ _ (prodGaussian _ _ : ℂ), ← h,
    lightFrontFourier_def, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [limitProfile_apply, transverseLinkAtFutureInfinity_apply, Circle.coe_exp]
  rw [← cexp_mul_cexp_mul_cexp_eq]
  ring

/-! ### The correlator -/

/-- The forward quark correlator of the model between the target states `α` and `β`,
using the future-pointing staple with both far endpoints displaced by
`Λ • ofLightFront 0 1 0` for the signed parameter `Λ`. -/
def correlator [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  regularQuarkCorrelator (gaugeLink q) (phaseMul (E := E) (p := 2) (μ := volume))
    (quarkField p u) A () TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β)
    ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α β A) x kT

theorem correlator_def [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlator q p u A Λ α β x kT =
      regularQuarkCorrelator (gaugeLink q) (phaseMul (E := E) (p := 2) (μ := volume))
        (quarkField p u) A () TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β)
        ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α β A) x kT := (rfl)

/-- At parameter zero, the future-staple profile uses the identity link at any cutoff. -/
theorem quarkLightFrontProfile_gaugeLink_zero [DecidableEq ι] (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    quarkLightFrontProfile (gaugeLink 0) phaseMul (quarkField p u) A ()
      TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β) =
      quarkLightFrontProfileOfLink phaseMul (quarkField p u) A () (fun _ _ => 1)
        (targetState p α).val (targetState p β).val := by
  simp [quarkLightFrontProfile_eq_quarkLightFrontProfileOfLink,
    TMD.GaugeLink.pathLink_staplePath, TMD.GaugeLink.transverseLink_def]

/-- At parameter zero, the equal-leg-length correlator is independent of the cutoff. -/
@[simp]
theorem correlator_zero [DecidableEq ι] (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlator 0 p u A Λ α β x kT = correlator 0 p u A 0 α β x kT := by
  simp only [correlator_def, regularQuarkCorrelator_forward, quarkLightFrontProfile_gaugeLink_zero]

/-- The amplitude weight of a spin insertion between two target states. -/
def spinWeight (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) : ℂ :=
  ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j * ⟪u (α, i), u (β, j)⟫_ℂ

omit [Fintype ι] in
theorem spinWeight_def (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) :
    spinWeight u A α β =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j * ⟪u (α, i), u (β, j)⟫_ℂ := (rfl)

omit [Fintype ι] in
/-- A matrix unit selects the corresponding inner product between the spectator amplitudes. -/
@[simp]
theorem spinWeight_end (u : ι × Fin 4 → E) (α β : ι) (i j : Fin 4) :
    spinWeight u E[i,j] α β = ⟪u (α, i), u (β, j)⟫_ℂ := by
  simp [spinWeight_def, Module.Basis.end_apply, LinearMap.toMatrix_toLin, Matrix.stdBasis_eq_single,
    Matrix.single_apply, ite_and]

omit [Fintype ι] in
/-- Spin weights are additive in the insertion. -/
theorem spinWeight_add (u : ι × Fin 4 → E) (A B : Module.End ℂ Dirac) (α β : ι) :
    spinWeight u (A + B) α β = spinWeight u A α β + spinWeight u B α β := by
  simp [spinWeight_def, add_mul, Finset.sum_add_distrib]

omit [Fintype ι] in
/-- Spin weights are homogeneous in the insertion. -/
theorem spinWeight_smul (u : ι × Fin 4 → E) (c : ℂ) (A : Module.End ℂ Dirac) (α β : ι) :
    spinWeight u (c • A) α β = c * spinWeight u A α β := by
  simp [spinWeight_def, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
/-- The density factors out of the spin sum. -/
theorem sum_toMatrix_mul_momentumDensity (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    (∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        (momentumDensity q p x kT * ⟪u (α, i), u (β, j)⟫_ℂ)) =
      (momentumDensity q p x kT : ℂ) * spinWeight u A α β := by
  simp only [spinWeight_def, Finset.mul_sum, mul_left_comm _ (momentumDensity q p x kT : ℂ)]

/-- The limit of the correlator as the cutoff of the staple is removed. -/
theorem tendsto_correlator [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => correlator q p u A Λ α β x kT) atTop (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
      (momentumDensity q p x kT * spinWeight u A α β))) := by
  have h := (isCutoffLimit_stapleFuture q p u ()).tendsto_regularQuarkCorrelator A α β x kT
  simp only [lightFrontFourier_limitProfile] at h
  simpa only [correlator_def, sum_toMatrix_mul_momentumDensity] using h

omit [Fintype ι] in
/-- The real part of the normalized limit factors into the density and the real spin weight. -/
theorem re_mul_momentumDensity_spinWeight (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    (((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
      (momentumDensity q p x kT * spinWeight u A α β)) : ℂ).re =
      (16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * (spinWeight u A α β).re) := by
  have hNorm : (16 * (Real.pi : ℂ) ^ 3)⁻¹ = Complex.ofReal ((16 * Real.pi ^ 3)⁻¹) := by
    push_cast
    norm_num
  rw [hNorm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- As the cutoff grows, the real part tends to the normalized density times the real spin
weight of the insertion. -/
theorem tendsto_re_correlator [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => (correlator q p u A Λ α β x kT).re) atTop
      (𝓝 ((16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * (spinWeight u A α β).re))) := by
  rw [← re_mul_momentumDensity_spinWeight]
  exact (Complex.continuous_re.tendsto _).comp (tendsto_correlator q p u A α β x kT)

omit [Fintype ι] [InnerProductSpace ℂ E] in
/-- Increasing the squared transverse distance strictly decreases the limit for a positive
real spin weight. -/
theorem const_mul_momentumDensity_mul_lt_of_norm_sq_lt (q : Transverse) (p : Lorentz.Vector)
    (x : ℝ) (kT : Transverse) {c : ℝ} (hc : 0 < c)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    (16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * c) <
      (16 * Real.pi ^ 3)⁻¹ * (momentumDensity 0 p x kT * c) := by
  have hDensity := (momentumDensity_lt_momentumDensity_zero_iff q p x kT).2 hk
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hDensity hc) (by positivity)

/-- If the shift increases the squared transverse distance and the real spin weight is positive,
the real part of the correlator is strictly smaller than at parameter zero for all sufficiently
large cutoffs. -/
theorem eventually_re_correlator_lt_re_correlator_zero [DecidableEq ι] (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι)
    (hc : 0 < (spinWeight u A α β).re) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    ∀ᶠ Λ in atTop, (correlator q p u A Λ α β x kT).re < (correlator 0 p u A Λ α β x kT).re :=
  (tendsto_re_correlator q p u A α β x kT).eventually_lt
    (tendsto_re_correlator 0 p u A α β x kT)
    (const_mul_momentumDensity_mul_lt_of_norm_sq_lt q p x kT hc hk)

/-- At the target transverse momentum, the strict comparison holds for every nonzero shift
if the real spin weight is positive. -/
theorem eventually_re_correlator_lt_re_correlator_zero_at_transversePart
    [DecidableEq ι] {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι)
    (hc : 0 < (spinWeight u A α β).re) (x : ℝ) :
    ∀ᶠ Λ in atTop, (correlator q p u A Λ α β x (transversePart p)).re <
      (correlator 0 p u A Λ α β x (transversePart p)).re :=
  eventually_re_correlator_lt_re_correlator_zero q p u A α β hc x (transversePart p)
    (by simpa using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq))

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel
