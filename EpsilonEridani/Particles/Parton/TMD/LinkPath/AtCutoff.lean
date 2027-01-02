/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Dual.CutoffEndpoint
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.Basic

/-!
# Common-coordinate staple paths

The common-coordinate cutoff moves each field endpoint separately to a prescribed linear level
set when `f n ≠ 0`. Use it when the far segment must stay in that level set at finite cutoff, for
example for a transverse rung between light-front field points. If `f n = 0`, both legs collapse.
-/

public section

namespace EpsilonEridani.Particles.Parton.TMD.LinkPath

open GaugeLink

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A staple whose legs end at the same coordinate `Λ` of the cutoff form `f` when `f n ≠ 0`.
The two far endpoints are computed separately from the field points. If `f n = 0`,
the corners are `[x, x, y, y]`. -/
noncomputable def staplePathAtCutoff (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) : List V :=
  staplePath (((Λ - f x) / f n) • n) (f.cutoffEndpoint n Λ y - f.cutoffEndpoint n Λ x) x y

theorem staplePathAtCutoff_def (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    staplePathAtCutoff f n Λ x y =
      staplePath (((Λ - f x) / f n) • n) (f.cutoffEndpoint n Λ y - f.cutoffEndpoint n Λ x) x y :=
  (rfl)

/-- The corners of the common-cutoff staple are the field points and their far endpoints. -/
theorem staplePathAtCutoff_eq_list (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    staplePathAtCutoff f n Λ x y = [x, f.cutoffEndpoint n Λ x, f.cutoffEndpoint n Λ y, y] := by
  simp [staplePathAtCutoff_def, staplePath_def, Module.Dual.cutoffEndpoint_def]

/-- Rescaling the leg direction by a nonzero scalar preserves the corners. -/
theorem staplePathAtCutoff_smul (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V)
    {c : ℝ} (hc : c ≠ 0) : staplePathAtCutoff f (c • n) Λ x y = staplePathAtCutoff f n Λ x y := by
  simp only [staplePathAtCutoff_eq_list, Module.Dual.cutoffEndpoint_smul _ _ _ _ hc]

/-- Reversing the common-cutoff staple exchanges its field points. -/
@[simp]
theorem listReverse_staplePathAtCutoff (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    (staplePathAtCutoff f n Λ x y).reverse = staplePathAtCutoff f n Λ y x := by
  simp [staplePathAtCutoff_eq_list]

/-- If the field points have the same cutoff coordinate, both legs have the same displacement. -/
theorem staplePathAtCutoff_eq_cutoffPath_stapleFuture (f : Module.Dual ℝ V) (n : V)
    (Λ : ℝ) {x y : V} (h : f x = f y) :
    staplePathAtCutoff f n Λ x y = LinkPath.stapleFuture.cutoffPath n ((Λ - f x) / f n) x y := by
  simp only [staplePathAtCutoff_eq_list, LinkPath.cutoffPath_stapleFuture, staplePath_def,
    Module.Dual.cutoffEndpoint_def, h]
  abel_nf

/-- A linear map preserving the cutoff form maps the staple to the corresponding staple. -/
theorem map_staplePathAtCutoff {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    (f : Module.Dual ℝ V) (g : Module.Dual ℝ V') (F : V →ₗ[ℝ] V') (h : g.comp F = f)
    (n : V) (Λ : ℝ) (x y : V) :
    (staplePathAtCutoff f n Λ x y).map F =
      staplePathAtCutoff g (F n) Λ (F x) (F y) := by
  simp only [staplePathAtCutoff_eq_list, List.map_cons, List.map_nil,
    Module.Dual.map_cutoffEndpoint f g F h]

/-- Translating the staple by `c` shifts its cutoff coordinate by `f c`. -/
@[simp]
theorem map_add_right_staplePathAtCutoff (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y c : V) :
    (staplePathAtCutoff f n Λ x y).map (fun v => v + c) =
      staplePathAtCutoff f n (Λ + f c) (x + c) (y + c) := by
  simp only [staplePathAtCutoff_eq_list, List.map_cons, List.map_nil,
    Module.Dual.cutoffEndpoint_add_right]

/-- Exchanging the field points inverts the common-cutoff staple link. -/
theorem pathLink_staplePathAtCutoff_swap_eq_inv {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    W.pathLink (staplePathAtCutoff f n Λ y x) =
      (W.pathLink (staplePathAtCutoff f n Λ x y))⁻¹ := by
  rw [← listReverse_staplePathAtCutoff, GaugeLink.pathLink_reverse]

/-- The common-cutoff staple link is the ordered product of the outgoing leg, the link
between the far endpoints, and the returning leg. -/
theorem pathLink_staplePathAtCutoff {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    W.pathLink (staplePathAtCutoff f n Λ x y) =
      W x (f.cutoffEndpoint n Λ x) *
        W (f.cutoffEndpoint n Λ x) (f.cutoffEndpoint n Λ y) * W (f.cutoffEndpoint n Λ y) y := by
  simp only [staplePathAtCutoff_eq_list, GaugeLink.pathLink_cons_cons,
    GaugeLink.pathLink_singleton, mul_one, mul_assoc]

/-- Gauge transformations act on a common-cutoff staple link at its field endpoints. -/
@[simp]
theorem pathLink_staplePathAtCutoff_smul {G : Type*} [Group G]
    (Ω : V → G) (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) :
    (Ω • W).pathLink (staplePathAtCutoff f n Λ x y) =
      Ω x * W.pathLink (staplePathAtCutoff f n Λ x y) * (Ω y)⁻¹ := by
  simp only [staplePathAtCutoff_eq_list, GaugeLink.pathLink_smul,
    List.getLast_cons_cons, List.getLast_singleton]

/-- In axial gauge the two legs of the common-cutoff staple have trivial links. -/
theorem staplePathAtCutoff_legs_eq_one {G : Type*} [Group G]
    {W : GaugeLink V G} {n : V} (hW : W.IsAxialGauge n)
    (f : Module.Dual ℝ V) (Λ : ℝ) (x y : V) :
    W x (f.cutoffEndpoint n Λ x) = 1 ∧ W (f.cutoffEndpoint n Λ y) y = 1 := by
  rw [Module.Dual.cutoffEndpoint_def, Module.Dual.cutoffEndpoint_def]
  exact ⟨GaugeLink.isAxialGauge_iff.mp hW x _,
    hW.apply_eq_one_of_sub_eq_smul (t := -((Λ - f y) / f n)) (by module)⟩

/-- In axial gauge the common-cutoff staple reduces to the link between the two computed far
endpoints. -/
theorem pathLink_staplePathAtCutoff_of_isAxialGauge {G : Type*} [Group G]
    {W : GaugeLink V G} {n : V} (hW : W.IsAxialGauge n)
    (f : Module.Dual ℝ V) (Λ : ℝ) (x y : V) :
    W.pathLink (staplePathAtCutoff f n Λ x y) =
      W (f.cutoffEndpoint n Λ x) (f.cutoffEndpoint n Λ y) := by
  obtain ⟨hx, hy⟩ := staplePathAtCutoff_legs_eq_one hW f Λ x y
  rw [pathLink_staplePathAtCutoff, hx, hy, one_mul, mul_one]

/-- If the direction lies in the kernel of the cutoff form, the staple link is the straight link. -/
@[simp]
theorem pathLink_staplePathAtCutoff_of_apply_eq_zero {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) (n : V) (Λ : ℝ) (x y : V) (hn : f n = 0) :
    W.pathLink (staplePathAtCutoff f n Λ x y) = W x y := by
  simp [pathLink_staplePathAtCutoff, hn]

/-- If the field points differ only along the leg direction, the common-cutoff staple
gives the straight link. -/
theorem pathLink_staplePathAtCutoff_of_sub_mem_span_singleton {G : Type*} [Group G]
    (W : GaugeLink V G) (f : Module.Dual ℝ V) {n x y : V} (Λ : ℝ)
    (h : y - x ∈ ℝ ∙ n) :
    W.pathLink (staplePathAtCutoff f n Λ x y) = W x y := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h
  obtain rfl : y = x + s • n := by rw [hs, add_sub_cancel]
  rw [staplePathAtCutoff_eq_list]
  simp only [Module.Dual.cutoffEndpoint_def, add_assoc, ← add_smul]
  simpa using W.pathLink_collinear x n 0 [_, _, _]

end EpsilonEridani.Particles.Parton.TMD.LinkPath
