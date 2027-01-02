/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.SubgraphFactorization
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.HeppSector.Basic
import EpsilonEridani.Mathematics.Graph.OrderedEdges

/-!
# The first Symanzik polynomial in Hepp sector coordinates

For a graph with finitely many vertices and edges, rescaling the edge parameters along a
family of restrictions extracts a monomial in which each rescaling variable is raised to
the loop number of its restriction. The exponent in a forest monomial counts the edges of
the restriction outside the forest. `Graph.IsSpanningForest.loopNumber_restrict_le_ncard`
bounds this count below, and `Graph.IsSpanningForest.ncard_sdiff_inter_eq_loopNumber_restrict_iff`
identifies the forests that attain the bound. The constant term after factoring is the sum
of the original monomials of the forests that attain all the bounds. For an arbitrary family,
this sum is empty if no spanning forest attains every bound.

In the edge order of a Hepp sector, replace the parameter of edge `i` by the product of the
sector variables from `i` onwards. The prefixes admit exactly one spanning forest attaining
all the minima, by `Equiv.existsUnique_isSpanningForest_forall_restrict_prefixSet`. That forest
contributes one after the original edge parameters are specialized to one. The remaining polynomial
has natural coefficients and zero constant term. Extracting the prefix-loop monomial makes explicit
the sector powers contributed by `U` in the Schwinger integrand for ultraviolet power counting.

See K. Hepp, *Proof of the Bogoliubov–Parasiuk theorem on renormalization*, Commun. Math.
Phys. 2 (1966), 301–326.
-/

public section

open EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals Finset Graph MvPolynomial Set

namespace Equiv

variable {α β : Type*} {G : Graph α β} {n : ℕ}

/-- For a graph with finitely many vertices and edges, the first Symanzik polynomial in Hepp
coordinates is the prefix-loop monomial times `1 + P`, where `P` has natural coefficients and
zero constant term. The edge order supplies finiteness of the edges. The identity holds as a
polynomial substitution and at every coordinate value, including on the sector boundary. -/
theorem exists_eval_symanzikU_heppSectorParameters_eq_mul [Finite V(G)] (σ : Fin n ≃ E(G)) :
    ∃ P : MvPolynomial (Fin n) ℕ, constantCoeff P = 0 ∧
      ∀ {A : Type*} [CommSemiring A] (t : Fin n → A),
        eval (σ.heppSectorParameters t) (symanzikU A G) =
          (∏ j, t j ^ loopNumber (G.restrict (σ.prefixSet j))) *
            (1 + eval₂ (Nat.castRingHom A) t P) := by
  classical
  let : Finite E(G) := Finite.of_equiv (Fin n) σ
  obtain ⟨P, hP, hfactor⟩ := exists_eval_symanzikU_rescalingFactor_eq_mul (G := G)
    σ.prefixSet (fun _ => (1 : ℕ))
  obtain ⟨T, hT, huniq⟩ :=
    σ.existsUnique_isSpanningForest_forall_restrict_prefixSet
  have hset : {U | G.IsSpanningForest U ∧
      ∀ j, (G.restrict (σ.prefixSet j)).IsSpanningForest (U ∩ σ.prefixSet j)} = {T} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hT, huniq⟩
  refine ⟨P, hP, ?_⟩
  intro A _ t
  simpa [heppSectorParameters_def, hset] using hfactor (Nat.castRingHom A) t

end Equiv
