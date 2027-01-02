/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
public import EpsilonEridani.Mathematics.Logic.Equiv.Fin.PrefixSet
import EpsilonEridani.Mathematics.Combinatorics.Matroid.OrderedGroundSet

/-!
# Spanning forests of ordered edges

A finite enumeration of the edge set determines a unique spanning forest whose intersection
with every prefix spans that prefix. This is the ordered-base theorem for the cycle matroid, with
`Graph.cycleMatroid_isBase_iff` and `Graph.isSpanningForest_restrict_iff_cycleMatroid_isBasis'`
translating the basis conditions. On a graph with finite vertex set, this forest simultaneously
minimizes the number of omitted edges in every prefix. Its complement supplies the unique
monomial of lowest sector exponents in the first Symanzik polynomial.
-/

public section

open Graph Set

namespace Equiv

/-- For a finite enumeration of the edge set, exactly one spanning forest meets every prefix
in a spanning forest of that prefix. -/
theorem existsUnique_isSpanningForest_forall_restrict_prefixSet
    {α β : Type*} {G : Graph α β} {n : ℕ} (σ : Fin n ≃ E(G)) :
    ∃! T, G.IsSpanningForest T ∧
      ∀ j, (G.restrict (σ.prefixSet j)).IsSpanningForest (T ∩ σ.prefixSet j) := by
  simpa only [cycleMatroid_isBase_iff, isSpanningForest_restrict_iff_cycleMatroid_isBasis'] using
    G.cycleMatroid.existsUnique_isBase_forall_isBasis'_inter_prefixSet
      (cycleMatroid_ground (G := G)) σ

end Equiv
