/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Notation.Indicator

/-!
# Coefficients of products of variables

A product of distinct variables indexed by a finite set is a squarefree monomial. Its exponent
is the indicator function of the indexing set.
-/

public section

namespace EpsilonEridani.MvPolynomial

open _root_.MvPolynomial

open scoped Classical in
/-- The product of variables in a finite set has coefficient `1` at the indicator exponent
and coefficient `0` at every other exponent. -/
theorem coeff_finprod_X {α R : Type*} [CommSemiring R] (s : Set α) (hs : s.Finite)
    (n : α →₀ ℕ) :
    (∏ᶠ e ∈ s, (X e : MvPolynomial α R)).coeff n = if ⇑n = s.indicator 1 then 1 else 0 := by
  have hind : ⇑(Finsupp.indicator hs.toFinset fun _ _ => 1) = s.indicator 1 := by
    ext x
    simp [Finsupp.indicator_apply, Set.indicator_apply]
  rw [finprod_mem_eq_finite_toFinset_prod _ hs]
  simpa only [pow_one, ← DFunLike.coe_fn_eq, hind] using
    coeff_prod_X_pow (R := R) n (fun _ => 1) hs.toFinset

end EpsilonEridani.MvPolynomial
