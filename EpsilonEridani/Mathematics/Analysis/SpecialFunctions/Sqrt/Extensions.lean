/-
Copyright (c) 2027 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Calculus of the real square-root profile

Smoothness and the derivative of the quotient by `√(1 + x²)`.
-/

public section

/-- A smooth real function divided by the square root of one plus its square is smooth. -/
theorem ContDiff.div_sqrt_one_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => f x / √(1 + f x ^ 2)) := by
  simpa only [div_eq_mul_inv] using hf.mul hf.inv_sqrt_one_add_sq

namespace Real

/-- The derivative of `t / √(1 + t²)` is the reciprocal cube of the square root. -/
theorem hasDerivAt_div_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ => x / √(1 + x ^ 2)) ((√(1 + t ^ 2) ^ 3)⁻¹) t := by
  have hd : deriv (fun x : ℝ => √(1 + x ^ 2)) = fun x => x / √(1 + x ^ 2) :=
    funext fun x => (hasDerivAt_sqrt_one_add_sq x).deriv
  refine (contDiff_id.div_sqrt_one_add_sq.differentiable_one t).hasDerivAt.congr_deriv ?_
  simpa only [Function.iterate_succ_apply, Function.iterate_one, Function.iterate_zero, id_eq, hd]
    using iter_deriv_two_sqrt_one_add_sq t

end Real
