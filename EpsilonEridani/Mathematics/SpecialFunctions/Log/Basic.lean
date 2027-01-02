/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import EpsilonEridani.Mathematics.Analysis.Real.Sqrt.Extensions

/-!
# Logarithmic limits and bounds

`-log x → ∞` as `x → 0⁺` (`tendsto_neg_log_nhdsGT_zero`), the divergence that logarithmic
small-argument estimates compare against, such as those for the modified Bessel function `K₀`
(`EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic`). At the other end,
`log (x / a) → ∞` as `x → ∞` for every `a ≠ 0` (`tendsto_log_div_const_atTop`), the logarithm
of a large scale measured in units of a fixed one, such as the hard scale over a hadronic scale
in `EpsilonEridani.QFT.Factorization.Theorems.Framework.PowerSuppressed`.
An interval around `log x⁻¹` can also be inverted to an interval for `x`
(`mem_Icc_log_inv_iff`). The exponential of a half-log ratio recovers the first argument
when multiplied by the geometric mean (`sqrt_mul_exp_half_log_div`).
-/

public section

open Real Filter Topology

namespace EpsilonEridani

/-- `-log x → ∞` as `x → 0⁺`, the divergence that every logarithmic small-argument estimate
compares against. -/
theorem tendsto_neg_log_nhdsGT_zero : Tendsto (fun x : ℝ ↦ -log x) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

/-- For `a ≠ 0`, `log (x / a) → ∞` as `x → ∞`: for `a < 0` the quotient tends to `-∞`, and
`log` is even. -/
theorem tendsto_log_div_const_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun x : ℝ ↦ log (x / a)) atTop atTop := by
  rcases ha.lt_or_gt with ha | ha
  · simpa only [Function.comp_def, id_eq, log_neg_eq_log] using tendsto_log_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.atTop_div_const_of_neg ha))
  · exact tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)

/-- For `0 < x`, bounding `η` between `log x⁻¹ - c₁` and `log x⁻¹ + c₂` is equivalent to
bounding `x` between `exp (-η - c₁)` and `exp (c₂ - η)`. -/
theorem mem_Icc_log_inv_iff {x : ℝ} (hx : 0 < x) (η c₁ c₂ : ℝ) :
    η ∈ Set.Icc (log x⁻¹ - c₁) (log x⁻¹ + c₂) ↔
      x ∈ Set.Icc (exp (-η - c₁)) (exp (c₂ - η)) := by
  rw [Set.mem_Icc, Set.mem_Icc, log_inv, ← le_log_iff_exp_le hx, ← log_le_iff_le_exp hx]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- For positive `a` and `b`, multiplying their geometric mean by
`exp (log (a / b) / 2)` recovers `a`. -/
theorem sqrt_mul_exp_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) * exp (log (a / b) / 2) = a := by
  rw [exp_half, exp_log (div_pos ha hb), sqrt_div ha.le, sqrt_mul_mul_sqrt_div_sqrt ha.le hb]

end EpsilonEridani
