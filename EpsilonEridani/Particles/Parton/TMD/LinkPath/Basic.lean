/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import EpsilonEridani.Mathematics.Analysis.Complex.CircleExtensions
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The gauge-link path of an off-forward parton correlator

A gauge-invariant (generalized) transverse-momentum-dependent parton correlator joins its two
quark fields by a gauge link, and which path the link follows is part of the definition of the
distribution. Three paths occur: the future-pointing staple of semi-inclusive deep-inelastic
scattering, whose legs run to light-cone `+∞` along the light-like direction `n`, the
past-pointing staple of the Drell–Yan process, whose legs run to light-cone `-∞`, and the
straight Wilson line between the two field points, which is the light-like line of the collinear
correlator when the field points have no transverse separation. This module records the path as
data, `TMD.LinkPath`, so that a correlator can take it as an explicit argument, and realizes each
path as a piecewise-linear path of `EpsilonEridani.Particles.Parton.TMD.GaugeLink`.

The constructors carry no transverse position of the rung: for field points `x` and `y` the rung
of either staple spans the separation `y - x` at light-cone distance `±∞`, so its transverse
position is determined by the field points, which a correlator integrates over in its Fourier
transform. The realization `LinkPath.cutoffPath L n Λ x y` therefore takes the field points, the
leg direction `n` and a light-cone cutoff `Λ`: the staples have legs `x → x ± Λ n` and
`y ± Λ n → y` joined by their far segment from `x ± Λ n` to `y ± Λ n`. The staples at light-cone
infinity are the limits `Λ → ∞` of these, which are not constructed here (they need not exist
for a general gauge link, `TMD.GaugeLink`).

Reversal `LinkPath.reverse` exchanges the two staples and fixes the straight line; it is an
involution, and on the realized paths it is the reversal `n ↦ -n` of the direction of the legs
(`LinkPath.cutoffPath_reverse`).

The three paths are genuinely different. When the field points are separated along `n`, every
path gives the straight link (`LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton`), so at
zero transverse separation the three agree. Off that line the straight line is not the limit of
either staple: as soon as `n ≠ 0` and `y - x ∉ ℝ ∙ n` there is a gauge link in axial gauge for
`n` (light-cone gauge for light-like `n`) whose staple links both converge as `Λ → ∞`, to limits
different from the straight link (`LinkPath.exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne`).
It is the link `GaugeLink.ofSeparable` of the abelian potential `A(z) · w = arctan (f (z - x)) g w`,
for linear forms with `f n = 1`, `f (y - x) = 0`, `g n = 0` and `g (y - x) = 1`, whose field
strength is integrable over the strip swept by the staple. A linear abelian gauge potential
(`GaugeLink.ofBilin`) cannot serve: its staple link is the straight link times the phase
`exp(∓ i Λ F(n, y - x))` of the flux through the staple
(`LinkPath.pathLink_cutoffPath_stapleFuture_ofBilin`), which has a limit as `Λ → ∞`, namely the
straight link, only when `F(n, y - x) = 0` (`LinkPath.tendsto_pathLink_cutoffPath_ofBilin_iff`
and `Circle.tendsto_exp_mul_atTop_iff`).

The common-coordinate realization in `TMD.LinkPath.AtCutoff` ends both legs at the same
linear level when the direction is transverse to that level set.

## Main definitions

* `TMD.LinkPath`: the future-pointing staple, the past-pointing staple and the straight line.
* `TMD.LinkPath.reverse`: the reversal exchanging the two staples.
* `TMD.LinkPath.cutoffPath`: the corners of a link path between two field points, with the legs
  of the staples cut off at a finite light-cone distance.

## Main results

* `TMD.LinkPath.reverse_reverse`, `TMD.LinkPath.reverse_eq_self_iff`: reversal is an
  involution whose only fixed point is the straight line.
* `TMD.LinkPath.cutoffPath_reverse`: reversal reverses the direction `n` of the legs.
* `TMD.LinkPath.listReverse_cutoffPath`: exchanging the field points reverses the list of corners
  of the realized path.
* `TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv`, `TMD.LinkPath.pathLink_cutoffPath_smul`:
  exchanging the field points inverts the link along every path, and a gauge transformation
  conjugates it by its values at the field points.
* `TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton`: at separation along `n` every
  path gives the straight link.
* `TMD.LinkPath.exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne`: the straight line is not
  the limit of either staple.
* `TMD.LinkPath.tendsto_pathLink_cutoffPath_ofBilin_iff`: for a linear abelian potential the
  staple link tends to the straight link only for vanishing flux.
* `TMD.LinkPath.tendsto_pathLink_staplePath_ofSeparable`, with the cases
  `TMD.LinkPath.tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable` and
  `TMD.LinkPath.tendsto_pathLink_cutoffPath_staplePast_ofSeparable`: the limits of the staple links
  of a separable abelian potential in axial gauge that converges at light-cone infinity.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §13.4.
* A. V. Belitsky, X. Ji and F. Yuan, *Final state interactions and gauge invariant parton
  distributions*, Nucl. Phys. B 656 (2003) 165, arXiv:hep-ph/0208038.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323, §2.
-/

public section

noncomputable section

open Filter Topology

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace TMD

/-- The path of the gauge link joining the two quark fields of a parton correlator. -/
inductive LinkPath where
  /-- The future-pointing staple, whose legs run to light-cone `+∞`: the link of
  semi-inclusive deep-inelastic scattering, resumming final-state interactions. -/
  | stapleFuture : LinkPath
  /-- The past-pointing staple, whose legs run to light-cone `-∞`: the link of the Drell–Yan
  process, resumming initial-state interactions. -/
  | staplePast : LinkPath
  /-- The straight Wilson line between the two field points, light-like at zero transverse
  separation. It has no rung and is not a staple. -/
  | straight : LinkPath
  deriving DecidableEq

namespace LinkPath

/-! ### Reversal -/

/-- The reversal of a link path, exchanging the future- and the past-pointing staples and fixing
the straight line. -/
def reverse : LinkPath → LinkPath
  | stapleFuture => staplePast
  | staplePast => stapleFuture
  | straight => straight

@[simp]
theorem reverse_stapleFuture : stapleFuture.reverse = staplePast := (rfl)

@[simp]
theorem reverse_staplePast : staplePast.reverse = stapleFuture := (rfl)

@[simp]
theorem reverse_straight : straight.reverse = straight := (rfl)

/-- Reversal is an involution. -/
@[simp]
theorem reverse_reverse (L : LinkPath) : L.reverse.reverse = L := by
  cases L <;> simp

/-- Reversal is an involution, as a `Function.Involutive` statement. -/
theorem reverse_involutive : Function.Involutive reverse :=
  reverse_reverse

/-- The straight line is the only link path fixed by reversal. -/
@[simp]
theorem reverse_eq_self_iff {L : LinkPath} : L.reverse = L ↔ L = straight := by
  cases L <;> simp

/-! ### The realized paths -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The corners of the link path `L` from the field point `x` to the field point `y`, with the legs
of the staples along the direction `n` cut off at light-cone distance `Λ`: the future-pointing
staple is `staplePath (Λ • n) (y - x) x y`, through `x + Λ n` and `y + Λ n`, the past-pointing
staple the same with `-Λ` in place of `Λ`, and the straight line the segment `[x, y]`. -/
def cutoffPath (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) : List V :=
  match L with
  | stapleFuture => staplePath (Λ • n) (y - x) x y
  | staplePast => staplePath ((-Λ) • n) (y - x) x y
  | straight => [x, y]

@[simp]
theorem cutoffPath_stapleFuture (n : V) (Λ : ℝ) (x y : V) :
    stapleFuture.cutoffPath n Λ x y = staplePath (Λ • n) (y - x) x y := (rfl)

@[simp]
theorem cutoffPath_staplePast (n : V) (Λ : ℝ) (x y : V) :
    staplePast.cutoffPath n Λ x y = staplePath ((-Λ) • n) (y - x) x y := (rfl)

@[simp]
theorem cutoffPath_straight (n : V) (Λ : ℝ) (x y : V) :
    straight.cutoffPath n Λ x y = [x, y] := (rfl)

/-- Reversal of a link path reverses the light-cone direction of its legs. -/
@[simp]
theorem cutoffPath_reverse (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) :
    L.reverse.cutoffPath n Λ x y = L.cutoffPath (-n) Λ x y := by
  cases L <;> simp [neg_smul, smul_neg]

/-- Exchanging the two field points reverses the corners of a realized link path: the staple
from `y` back to `x` has the same legs as the staple from `x` to `y`. -/
@[simp]
theorem listReverse_cutoffPath (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) :
    (L.cutoffPath n Λ x y).reverse = L.cutoffPath n Λ y x := by
  cases L <;>
    simp only [cutoffPath_stapleFuture, cutoffPath_staplePast, cutoffPath_straight,
      reverse_staplePath, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] <;>
    congr 1 <;> abel

/-- A linear change of coordinates maps the corners of a realized link path to the
corners of the realized path in the transformed coordinates. -/
@[simp]
theorem map_cutoffPath {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    (L : LinkPath) (F : V →ₗ[ℝ] V') (n : V) (Λ : ℝ) (x y : V) :
    (L.cutoffPath n Λ x y).map F = L.cutoffPath (F n) Λ (F x) (F y) := by
  cases L <;> simp [staplePath_def]

/-- Translating both field points by `c` translates the corners of a realized link path by `c`. -/
@[simp]
theorem map_add_right_cutoffPath (L : LinkPath) (n : V) (Λ : ℝ) (x y c : V) :
    (L.cutoffPath n Λ x y).map (· + c) = L.cutoffPath n Λ (x + c) (y + c) := by
  cases L <;> simp only [cutoffPath_stapleFuture, cutoffPath_staplePast, cutoffPath_straight,
    staplePath_def, List.map_cons, List.map_nil, add_sub_add_right_eq_sub, add_right_comm _ _ c]

variable {G : Type*} [Group G]

/-- If a linear change of coordinates transforms straight links by a group homomorphism `θ`,
the link along any realized path transforms by `θ` as well. -/
theorem pathLink_cutoffPath_map_hom {V' G' : Type*} [AddCommGroup V'] [Module ℝ V'] [Group G']
    (W : GaugeLink V G) (W' : GaugeLink V' G') (F : V →ₗ[ℝ] V') (θ : G →* G')
    (hW : ∀ a b, W' (F a) (F b) = θ (W a b))
    (L : LinkPath) (n : V) (Λ : ℝ) (a b : V) :
    W'.pathLink (L.cutoffPath (F n) Λ (F a) (F b)) = θ (W.pathLink (L.cutoffPath n Λ a b)) := by
  rw [← L.map_cutoffPath F]
  exact W.pathLink_map_hom W' F θ hW _

/-- A linear change of coordinates preserving straight links preserves the link along any
realized path, with its endpoints and leg direction transformed together. -/
theorem pathLink_cutoffPath_map {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    (W : GaugeLink V G) (W' : GaugeLink V' G) (F : V →ₗ[ℝ] V')
    (hW : ∀ a b, W' (F a) (F b) = W a b)
    (L : LinkPath) (n : V) (Λ : ℝ) (a b : V) :
    W'.pathLink (L.cutoffPath (F n) Λ (F a) (F b)) = W.pathLink (L.cutoffPath n Λ a b) := by
  simpa only [MonoidHom.id_apply] using
    pathLink_cutoffPath_map_hom W W' F (MonoidHom.id G) hW L n Λ a b

/-- A reflection of all field points reverses the staple direction. If the straight links
transform by a group homomorphism, the realized reversed path transforms by the same map. -/
theorem pathLink_cutoffPath_reverse_of_map_neg {G' : Type*} [Group G']
    (W : GaugeLink V G) (W' : GaugeLink V G') (θ : G →* G')
    (hW : ∀ a b, W' (-a) (-b) = θ (W a b))
    (L : LinkPath) (n : V) (Λ : ℝ) (a b : V) :
    W'.pathLink (L.reverse.cutoffPath n Λ (-a) (-b)) = θ (W.pathLink (L.cutoffPath n Λ a b)) := by
  simpa only [LinearMap.neg_apply, LinearMap.id_apply, cutoffPath_reverse] using
    pathLink_cutoffPath_map_hom W W' (-LinearMap.id : V →ₗ[ℝ] V) θ hW L n Λ a b

/-- **The link from `y` to `x` is the inverse of the link from `x` to `y`** along every link
path, at every cutoff. -/
theorem pathLink_cutoffPath_swap_eq_inv (W : GaugeLink V G) (L : LinkPath) (n : V) (Λ : ℝ)
    (x y : V) :
    W.pathLink (L.cutoffPath n Λ y x) = (W.pathLink (L.cutoffPath n Λ x y))⁻¹ := by
  rw [← listReverse_cutoffPath, GaugeLink.pathLink_reverse]

/-- **Gauge covariance of a realized link path**: under a gauge transformation `Ω` the link along
every link path from `x` to `y` is conjugated by `Ω x` and `Ω y`. -/
@[simp]
theorem pathLink_cutoffPath_smul (Ω : V → G) (W : GaugeLink V G) (L : LinkPath) (n : V) (Λ : ℝ)
    (x y : V) :
    (Ω • W).pathLink (L.cutoffPath n Λ x y) =
      Ω x * W.pathLink (L.cutoffPath n Λ x y) * (Ω y)⁻¹ := by
  cases L <;> simp

/-- Transporting a transformed endpoint by a represented path leaves only the gauge
transformation at the anchor. -/
@[simp↓]
theorem map_pathLink_cutoffPath_smul_mul (L : LinkPath) {H : Type*} [Monoid H]
    (ρ : G →* H) (Ω : V → G) (W : GaugeLink V G) (n : V) (Λ : ℝ) (x y : V) :
    ρ ((Ω • W).pathLink (L.cutoffPath n Λ x y)) * ρ (Ω y) =
      ρ (Ω x) * ρ (W.pathLink (L.cutoffPath n Λ x y)) := by
  cases L <;> simp only [cutoffPath_stapleFuture, cutoffPath_staplePast, cutoffPath_straight,
    staplePath_def] <;> exact W.map_pathLink_smul_mul ρ Ω x _

/-! ### Separation along the legs -/

/-- **At separation along the legs every path gives the straight link.** When the field points
`x` and `y` are separated along the leg direction `n` — at zero transverse separation — every
link path gives the straight link `W x y`, at every cutoff. -/
theorem pathLink_cutoffPath_of_sub_mem_span_singleton (W : GaugeLink V G) (L : LinkPath) {n x y : V}
    (h : y - x ∈ ℝ ∙ n) (Λ : ℝ) :
    W.pathLink (L.cutoffPath n Λ x y) = W x y := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h
  obtain rfl : y = x + s • n := by rw [hs, add_sub_cancel]
  have key (c : ℝ) : W.pathLink (staplePath (c • n) (x + s • n - x) x (x + s • n)) =
      W x (x + s • n) := by
    have e₁ : x + c • n + (x + s • n - x) = x + (c + s) • n := by module
    rw [staplePath_def, e₁]
    simpa using W.pathLink_collinear x n 0 [c, c + s, s]
  cases L
  · exact key Λ
  · exact key (-Λ)
  · simp

/-! ### The staples of a linear abelian gauge potential -/

/-- The future-pointing staple link of a linear abelian gauge potential `A(z) · w = B z w` is the
straight link times `exp(-i Λ F(n, y - x))`, the phase of the flux of the field strength
`F = B - B.flip` through the staple and the straight segment. -/
theorem pathLink_cutoffPath_stapleFuture_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : V) (Λ : ℝ)
    (x y : V) :
    (GaugeLink.ofBilin B).pathLink (stapleFuture.cutoffPath n Λ x y) =
      GaugeLink.ofBilin B x y * Circle.exp (-(Λ * (B - B.flip) n (y - x))) := by
  rw [cutoffPath_stapleFuture, GaugeLink.pathLink_staplePath_ofBilin]
  congr 2
  simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    smul_eq_mul]
  ring

/-- The past-pointing staple link of a linear abelian gauge potential `A(z) · w = B z w` is the
straight link times `exp(i Λ F(n, y - x))`, the phase of the flux of the field strength
`F = B - B.flip` through the staple and the straight segment. -/
theorem pathLink_cutoffPath_staplePast_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : V) (Λ : ℝ)
    (x y : V) :
    (GaugeLink.ofBilin B).pathLink (staplePast.cutoffPath n Λ x y) =
      GaugeLink.ofBilin B x y * Circle.exp (Λ * (B - B.flip) n (y - x)) := by
  simpa using pathLink_cutoffPath_stapleFuture_ofBilin B n (-Λ) x y

/-- **The straight line is the limit of a staple only for vanishing flux.** For the gauge link of
a linear abelian gauge potential `A(z) · w = B z w`, the link along the path `L` with cutoff `Λ`
tends to the straight link `W x y` as `Λ → ∞` exactly when `L` is the straight line or the field
strength `F = B - B.flip` vanishes on the leg direction `n` and the separation `y - x`. -/
theorem tendsto_pathLink_cutoffPath_ofBilin_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : LinkPath)
    (n x y : V) :
    Tendsto (fun Λ => (GaugeLink.ofBilin B).pathLink (L.cutoffPath n Λ x y)) atTop
        (𝓝 (GaugeLink.ofBilin B x y)) ↔
      L = straight ∨ (B - B.flip) n (y - x) = 0 := by
  have hexp (c : ℝ) :
      Tendsto (fun Λ : ℝ => GaugeLink.ofBilin B x y * Circle.exp (Λ * c)) atTop
          (𝓝 (GaugeLink.ofBilin B x y)) ↔ c = 0 := by
    have h₁ := Filter.tendsto_const_mul_iff (GaugeLink.ofBilin B x y) (c := (1 : Circle))
      (f := fun Λ : ℝ => Circle.exp (Λ * c)) (l := atTop)
    rw [mul_one] at h₁
    rw [h₁, Circle.tendsto_exp_mul_atTop_iff, and_iff_left rfl]
  cases L
  · simp_rw [pathLink_cutoffPath_stapleFuture_ofBilin, ← mul_neg]
    rw [hexp, neg_eq_zero]
    simp
  · simp_rw [pathLink_cutoffPath_staplePast_ofBilin, hexp]
    simp
  · simp

/-! ### The staples of a separable abelian gauge potential -/

section OfSeparable

variable {n : V} {φ Ψ : ℝ → ℝ} {ℓ : ℝ} {f g : Module.Dual ℝ V}

/-- The link of a separable potential along a staple with legs `c • n` is the phase of a value of
`φ` between the light-cone positions of the ends of the rung. -/
private theorem exists_pathLink_staplePath_ofSeparable (hΨ : ∀ t, HasDerivAt Ψ (φ t) t)
    (hgn : g n = 0) (c : ℝ) (a b : V) :
    ∃ t ∈ Set.uIcc (f a + c * f n) (f b + c * f n),
      (GaugeLink.ofSeparable φ Ψ f g).pathLink (staplePath (c • n) (b - a) a b) =
        Circle.exp (-(g (b - a) * φ t)) := by
  have hfa : f (a + c • n) = f a + c * f n := by simp
  have hfb : f (a + c • n + (b - a)) = f b + c * f n := by simp; ring
  rw [(GaugeLink.isAxialGauge_ofSeparable φ Ψ hgn).pathLink_staplePath_sub_eq_transverseLink,
    GaugeLink.transverseLink_def, GaugeLink.ofSeparable_apply, hfa, hfb, add_sub_cancel_left]
  split_ifs with h
  · exact ⟨_, Set.left_mem_uIcc, rfl⟩
  · -- The divided difference of `Ψ` is a value of `φ`, by the mean value theorem.
    obtain ⟨t, ht, he⟩ := TauCeti.exists_derivWithin_Icc_eq_slope
      (fun t _ => (hΨ t).differentiableAt.differentiableWithinAt) Set.left_mem_uIcc
      Set.right_mem_uIcc h
    rw [(hΨ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (inf_lt_sup.2 h) t ht)] at he
    exact ⟨t, ht, by rw [mul_div_assoc, he]⟩

/-- **The staple link of a convergent separable potential.** Let `Ψ` be an antiderivative of `φ`,
let `φ` tend to `ℓ` along the filter `F`, and let `g n = 0`. If the light-cone positions of both
ends of the rung of the staple with legs `c i • n` tend to `F`, the link of the abelian potential
`A(z) · w = φ (f z) * g w` along the staple tends to the phase `exp(-i ℓ g (b - a))`. -/
theorem tendsto_pathLink_staplePath_ofSeparable {κ : Type*} {l : Filter κ} {c : κ → ℝ}
    {F : Filter ℝ} [TendstoIxxClass Set.Icc F F] (hΨ : ∀ t, HasDerivAt Ψ (φ t) t)
    (hφ : Tendsto φ F (𝓝 ℓ)) (hgn : g n = 0) {a b : V}
    (ha : Tendsto (fun i => f a + c i * f n) l F) (hb : Tendsto (fun i => f b + c i * f n) l F) :
    Tendsto (fun i => (GaugeLink.ofSeparable φ Ψ f g).pathLink (staplePath (c i • n) (b - a) a b)) l
      (𝓝 (Circle.exp (-(g (b - a) * ℓ)))) := by
  choose t ht he using fun i => exists_pathLink_staplePath_ofSeparable (f := f) hΨ hgn (c i) a b
  simp only [he]
  exact (Circle.exp.continuous.tendsto _).comp
    ((hφ.comp ((ha.uIcc hb).of_smallSets (.of_forall ht))).const_mul _).neg

/-- **The future-pointing staple link of a convergent separable potential** tends to the phase
`exp(-i ℓ g (b - a))` as the cutoff of the legs is removed, for `ℓ` the limit of `φ` at `+∞`. -/
theorem tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable (hΨ : ∀ t, HasDerivAt Ψ (φ t) t)
    (hφ : Tendsto φ atTop (𝓝 ℓ)) (hfn : 0 < f n) (hgn : g n = 0) (a b : V) :
    Tendsto (fun Λ : ℝ => (GaugeLink.ofSeparable φ Ψ f g).pathLink
      (stapleFuture.cutoffPath n Λ a b)) atTop (𝓝 (Circle.exp (-(g (b - a) * ℓ)))) := by
  have h (x : V) : Tendsto (fun Λ => f x + Λ * f n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hfn)
  simpa only [cutoffPath_stapleFuture] using
    tendsto_pathLink_staplePath_ofSeparable hΨ hφ hgn (h a) (h b)

/-- **The past-pointing staple link of a convergent separable potential** tends to the phase
`exp(-i ℓ g (b - a))` as the cutoff of the legs is removed, for `ℓ` the limit of `φ` at `-∞`. -/
theorem tendsto_pathLink_cutoffPath_staplePast_ofSeparable (hΨ : ∀ t, HasDerivAt Ψ (φ t) t)
    (hφ : Tendsto φ atBot (𝓝 ℓ)) (hfn : 0 < f n) (hgn : g n = 0) (a b : V) :
    Tendsto (fun Λ : ℝ => (GaugeLink.ofSeparable φ Ψ f g).pathLink
      (staplePast.cutoffPath n Λ a b)) atTop (𝓝 (Circle.exp (-(g (b - a) * ℓ)))) := by
  have h (x : V) : Tendsto (fun Λ => f x + -Λ * f n) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.atBot_mul_const hfn)
  simpa only [cutoffPath_staplePast] using
    tendsto_pathLink_staplePath_ofSeparable hΨ hφ hgn (h a) (h b)

end OfSeparable

/-! ### A staple at light-cone infinity that differs from the straight line -/

/-- The gauge link of the abelian potential `A(z) · w = arctan (f (z - x)) g w`, with
`Ψ t = s arctan s - log (1 + s²) / 2` for `s = t - f x`, an antiderivative of
`t ↦ arctan (t - f x)`. -/
private def arctanLink (f g : Module.Dual ℝ V) (x : V) : GaugeLink V Circle :=
  GaugeLink.ofSeparable (fun t => Real.arctan (t - f x))
    (fun t => (t - f x) * Real.arctan (t - f x) - Real.log (1 + (t - f x) ^ 2) / 2) f g

/-- For linear forms with `f n = 1`, `f (y - x) = 0`, `g n = 0` and `g (y - x) = 1`, the staple
with legs `c • n` has the link `exp(-i arctan c)` in `arctanLink f g x`. -/
private theorem pathLink_staplePath_arctanLink {f g : Module.Dual ℝ V} {n x y : V} (hfn : f n = 1)
    (hfw : f (y - x) = 0) (hgn : g n = 0) (hgw : g (y - x) = 1) (c : ℝ) :
    (arctanLink f g x).pathLink (staplePath (c • n) (y - x) x y) =
      Circle.exp (-Real.arctan c) := by
  have hy : y - (x + c • n + (y - x)) = (-c) • n := by module
  have hf : f (x + c • n) = f (x + c • n + (y - x)) := by simp [hfw]
  have hc : f (x + c • n + (y - x)) - f x = c := by simp [hfw, hfn]
  have hout : g (x + c • n - x) = 0 := by simp [hgn]
  have hret : g (y - (x + c • n + (y - x))) = 0 := by simp [hy, hgn]
  simp only [GaugeLink.pathLink_staplePath, GaugeLink.transverseLink_def, arctanLink,
    GaugeLink.ofSeparable_apply_eq_one_of_apply_sub_eq_zero _ _ _ _ hout,
    GaugeLink.ofSeparable_apply_eq_one_of_apply_sub_eq_zero _ _ _ _ hret,
    GaugeLink.ofSeparable_apply, hf, ↓reduceIte, add_sub_cancel_left, hgw, hc, one_mul, mul_one]

/-- For linear forms with `f (y - x) = 0`, the straight link from `x` to `y` in
`arctanLink f g x` is trivial. -/
private theorem arctanLink_apply_eq_one {f g : Module.Dual ℝ V} {x y : V} (hfw : f (y - x) = 0) :
    arctanLink f g x x y = 1 := by
  have hf : f x = f y := by rw [map_sub, sub_eq_zero] at hfw; exact hfw.symm
  simp [arctanLink, GaugeLink.ofSeparable_apply, hf]

/-- **The straight line is not the limit of either staple.** For a non-zero leg direction `n` and
field points whose separation `y - x` does not lie along `n`, there is a gauge link, in axial
gauge for `n` (light-cone gauge for light-like `n`), for which each staple link converges as the
cutoff `Λ → ∞`, to a limit different from the straight link `W x y`. It is the link of the
abelian potential `A(z) · w = arctan (f (z - x)) g w`, for linear forms with `f n = 1`,
`f (y - x) = 0`, `g n = 0` and `g (y - x) = 1`: its staple links tend to `exp(∓ i π / 2)` and its
straight link is `1`. Both hypotheses are needed: for `n = 0` the staples degenerate to the segment
`[x, y]`, and for `y - x ∈ ℝ ∙ n` every path gives the straight link
(`pathLink_cutoffPath_of_sub_mem_span_singleton`). -/
theorem exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne {n x y : V} (hn : n ≠ 0)
    (hxy : y - x ∉ ℝ ∙ n) :
    ∃ W : GaugeLink V Circle, W.IsAxialGauge n ∧ ∀ L : LinkPath, L ≠ straight →
      ∃ U : Circle, Tendsto (fun Λ => W.pathLink (L.cutoffPath n Λ x y)) atTop (𝓝 U) ∧
        U ≠ W x y := by
  obtain ⟨g, hg, hgw⟩ := LinearMap.exists_extend_of_notMem (0 : (ℝ ∙ n) →ₗ[ℝ] ℝ) hxy 1
  have hgn : g n = 0 := by
    simpa using LinearMap.congr_fun hg ⟨n, Submodule.mem_span_singleton_self n⟩
  obtain ⟨f, hf, hfn⟩ := LinearMap.exists_extend_of_notMem (0 : (ℝ ∙ (y - x)) →ₗ[ℝ] ℝ)
    (fun h => hxy (Submodule.mem_of_mem_span_singleton_of_ne_zero _
      (Submodule.mem_span_singleton_self n) hn h)) 1
  have hfw : f (y - x) = 0 := by
    simpa using LinearMap.congr_fun hf ⟨y - x, Submodule.mem_span_singleton_self _⟩
  have harctan := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  refine ⟨arctanLink f g x, GaugeLink.isAxialGauge_ofSeparable _ _ hgn, fun L hL => ?_⟩
  rw [arctanLink_apply_eq_one hfw]
  cases L
  · refine ⟨Circle.exp (-(Real.pi / 2)), ?_, Circle.exp_neg_pi_div_two_ne_one⟩
    simp_rw [cutoffPath_stapleFuture, pathLink_staplePath_arctanLink hfn hfw hgn hgw]
    exact (Circle.exp.continuous.tendsto _).comp harctan.neg
  · refine ⟨Circle.exp (Real.pi / 2), ?_, Circle.exp_pi_div_two_ne_one⟩
    simp_rw [cutoffPath_staplePast, pathLink_staplePath_arctanLink hfn hfw hgn hgw,
      Real.arctan_neg, neg_neg]
    exact (Circle.exp.continuous.tendsto _).comp harctan
  · exact absurd rfl hL

end LinkPath

end TMD
end Parton
end Particles
end EpsilonEridani
