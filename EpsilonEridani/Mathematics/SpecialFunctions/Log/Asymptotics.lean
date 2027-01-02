/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# Logarithmic equivalences

Multiplying the argument by a nonzero constant preserves the leading logarithm near zero.
This compares small-argument estimates expressed at different scales.
-/

public section

open Asymptotics Real Filter Topology

namespace EpsilonEridani

/-- A nonzero rescaling preserves the leading logarithm as `x → 0` through nonzero values.
This specializes `TauCeti.Real.isEquivalent_log_of_tendsto_div` to reciprocal magnitudes. -/
theorem isEquivalent_neg_log_const_mul_nhdsNE_zero {c : ℝ} (hc : c ≠ 0) :
    (fun x : ℝ ↦ -log (c * x)) ~[𝓝[≠] 0] fun x ↦ -log x := by
  have hratio : Tendsto (fun x : ℝ ↦ |c * x|⁻¹ / |x|⁻¹) (𝓝[≠] 0) (𝓝 |c|⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [abs_mul, mul_inv, mul_div_cancel_right₀ _ (by positivity : |x|⁻¹ ≠ 0)]
  simpa only [log_inv, log_abs] using
    TauCeti.Real.isEquivalent_log_of_tendsto_div (by positivity) hratio
      (tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero)

end EpsilonEridani
