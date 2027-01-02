/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Cutoff endpoints for linear forms

A line with direction transverse to a linear level set meets the set at a unique endpoint.
-/

public section

namespace Module.Dual

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]

/-- The endpoint reached by moving from `x` along `n` to cutoff coordinate `Λ`
of the linear form `f`, provided `f n ≠ 0`. If `f n = 0`, the endpoint is `x`. -/
def cutoffEndpoint (f : Module.Dual k V) (n : V) (Λ : k) (x : V) : V :=
  x + ((Λ - f x) / f n) • n

theorem cutoffEndpoint_def (f : Module.Dual k V) (n : V) (Λ : k) (x : V) :
    cutoffEndpoint f n Λ x = x + ((Λ - f x) / f n) • n := (rfl)

/-- Rescaling the direction by a nonzero scalar reaches the same far endpoint. -/
theorem cutoffEndpoint_smul (f : Module.Dual k V) (n : V) (Λ : k) (x : V)
    {c : k} (hc : c ≠ 0) : f.cutoffEndpoint (c • n) Λ x = f.cutoffEndpoint n Λ x := by
  simp [cutoffEndpoint_def, smul_smul, div_eq_mul_inv, mul_inv_rev, mul_assoc, hc]

/-- A linear map preserving the cutoff form maps the far endpoint to the new far endpoint. -/
theorem map_cutoffEndpoint {V' : Type*} [AddCommGroup V'] [Module k V']
    (f : Module.Dual k V) (g : Module.Dual k V') (F : V →ₗ[k] V') (h : g.comp F = f)
    (n : V) (Λ : k) (x : V) :
    F (f.cutoffEndpoint n Λ x) = g.cutoffEndpoint (F n) Λ (F x) := by
  have hF (v : V) : g (F v) = f v := LinearMap.congr_fun h v
  simp only [cutoffEndpoint_def, map_add, map_smul, hF]

/-- Translating the starting point by `c` shifts the cutoff coordinate by `f c`. -/
theorem cutoffEndpoint_add_right (f : Module.Dual k V) (n : V) (Λ : k) (x c : V) :
    f.cutoffEndpoint n (Λ + f c) (x + c) = f.cutoffEndpoint n Λ x + c := by
  simp only [cutoffEndpoint_def, map_add, add_sub_add_right_eq_sub]
  exact add_right_comm _ _ _

/-- If the direction lies in the kernel of `f`, the endpoint stays at the original point. -/
@[simp]
theorem cutoffEndpoint_of_apply_eq_zero (f : Module.Dual k V) (n : V) (Λ : k) (x : V)
    (hn : f n = 0) : f.cutoffEndpoint n Λ x = x := by
  simp [cutoffEndpoint_def, hn]

/-- A point already on the cutoff plane stays fixed. -/
@[simp]
theorem cutoffEndpoint_apply_self (f : Module.Dual k V) (n x : V) :
    f.cutoffEndpoint n (f x) x = x := by
  simp [cutoffEndpoint_def]

/-- The far endpoint along a direction transverse to the level set has coordinate `Λ`. -/
@[simp]
theorem apply_cutoffEndpoint {f : Module.Dual k V} {n : V} (hn : f n ≠ 0) (Λ : k) (x : V) :
    f (cutoffEndpoint f n Λ x) = Λ := by
  simp [cutoffEndpoint_def, div_mul_cancel₀ _ hn]

/-- The far endpoint is the unique point on the line through `x` along `n` with coordinate `Λ`. -/
theorem eq_cutoffEndpoint_iff {f : Module.Dual k V} {n : V} (hn : f n ≠ 0) (Λ : k) (x y : V) :
    y = cutoffEndpoint f n Λ x ↔ f y = Λ ∧ y - x ∈ k ∙ n := by
  constructor
  · rintro rfl
    exact ⟨apply_cutoffEndpoint hn _ _, Submodule.mem_span_singleton.mpr
      ⟨(Λ - f x) / f n, by simp [cutoffEndpoint_def]⟩⟩
  · rintro ⟨hy, h⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have ht' : t * f n = Λ - f x := by
      simpa [hy] using congrArg f ht
    rw [cutoffEndpoint_def, ← (eq_div_iff hn).mpr ht', ht, add_sub_cancel]

end Module.Dual
