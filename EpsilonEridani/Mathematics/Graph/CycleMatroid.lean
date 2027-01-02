/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Graph.LoopNumber
import EpsilonEridani.Mathematics.Graph.Bridge
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import EpsilonEridani.Mathematics.Combinatorics.Matroid.Minor.ContractExtensions

/-!
# Spanning forests and the cycle matroid of a multigraph

A *spanning forest* of a multigraph `G` is a set of edges of `G` that contains no cycle and joins
every pair of vertices that `G` joins, so that it meets every connected component of `G` in a
spanning tree of that component. The *cycle matroid* of a multigraph is the matroid on the edges
whose ground set is `E(G)` and whose independent sets are the sets of edges containing no
cycle. Unlike the cycle matroid of a simple graph, its elements
are the edges themselves: parallel edges are distinct elements, and the loops of the matroid are
the self-loops of the graph.

Its bases are the spanning forests and its coloops are the bridges, the
edges lying in every spanning forest. For finitely many vertices and edges, Euler's identity for
forests then gives the rank formula `r + c = |V|`, with `c` the number of connected components,
so every spanning forest has `|V| - c` edges and its complement has `loopNumber G` edges, the
rank of the dual matroid. Deleting or contracting edges of the graph performs the corresponding
matroid minor operation. The matroid closure of an edge set consists of the edges whose endpoints
are connected by that set. Together with reachability in restricted contractions, this identifies
the closure after graph contraction with Mathlib's `Matroid.contract_closure_eq`.

`Graph.IsSpanningForest` and its basic API (`reachable_restrict_iff`, `componentCount_restrict`,
`ncard_add_componentCount`, `exists_isSpanningForest`) are adapted from TauCeti's
`SimpleGraph.IsSpanningForest` (`TauCeti.Combinatorics.SimpleGraph.SpanningForest`), where a
spanning forest is a subgraph rather than a set of edges. TauCeti's
`TauCeti.SerreGraph.IsSpanningForest` is the analogous notion for a Serre graph with a chosen
orientation; here a spanning forest is a set of edges of a `Graph α β`, with no orientation.
The construction follows the cycle matroid of a simple graph in TauCeti
(`SimpleGraph.cycleMatroid` in `TauCeti.Combinatorics.Matroid.Graphic`): the matroid is finitary,
its independence axioms are facts about forests, and the augmentation axiom is the exchange
property `Graph.IsForest.exists_isLink_not_reachable_of_ncard_lt`, adapted, with the same Euler
identity argument, from TauCeti's `SimpleGraph.IsAcyclic.exists_adj_not_reachable_of_ncard_lt`.
The spanning-forest deletion results use TauCeti's
`Graph.componentCount_deleteEdges_of_subset_bridgeSet_of_finite` and the counting argument of
`Graph.finite_bridgeSet` (both in `TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic`).

## Main definitions

* `Graph.IsSpanningForest G F`: `F` is a spanning forest of `G`.
* `Graph.cycleMatroid G`: the cycle matroid of a multigraph.

## Main results

* `Graph.cycleMatroid_isBase_iff`: the bases of the cycle matroid are the spanning forests.
* `Graph.dual_cycleMatroid_isBase_iff`: the bases of its dual are the sets of edges whose
  complements are spanning forests.
* `Graph.cycleMatroid_isLoop_iff`: the loops of the cycle matroid are the self-loops.
* `Graph.cycleMatroid_isColoop_iff`: the coloops of the cycle matroid are the bridges.
* `Graph.IsBridge.mem_of_isSpanningForest` and `Graph.IsLoopAt.notMem_of_isForest_restrict`:
  a bridge lies in every spanning forest, and a self-loop in no forest of edges.
* `Graph.exists_isSpanningForest`: every multigraph has a spanning forest.
* `Graph.isSpanningForest_iff_componentCount_restrict_eq`: a forest of edges of `G` is spanning
  exactly when it has as many connected components as `G`.
* `Graph.IsSpanningForest.ncard_add_componentCount` and
  `Graph.IsSpanningForest.ncard_sdiff_eq_loopNumber`: a spanning forest has `|V| - c` edges and
  its complement has `loopNumber G` edges.
* `Graph.eRank_cycleMatroid_add_componentCount` and `Graph.eRank_dual_cycleMatroid`: the rank of
  the cycle matroid is `|V| - c` and the rank of its dual is the loop number.
* `Graph.cycleMatroid_delete` and `Graph.cycleMatroid_contract`: deletion and contraction of
  edges commute with the cycle matroid.
* `Graph.IsLoopAt.isSpanningForest_deleteEdges_iff`: deleting a self-loop does not change the
  spanning forests.
* `Graph.isSpanningForest_deleteEdges_singleton_iff`: the spanning forests after deleting a
  non-bridge `e` are the spanning forests not containing `e`.
* `Graph.IsSpanningForest.isSpanningForest_contract_iff` and
  `Graph.isSpanningForest_contract_iff`: if `I` is a spanning forest of `G.restrict F`, for
  instance `F` itself when `F` is a forest, the spanning forests after contracting `F` are the sets
  `J` disjoint from `F` with `J ∪ I` a spanning forest.
* `Graph.cycleMatroid_eq_of_le_of_edgeSet_eq`: isolated vertices do not change the cycle matroid.
* `Graph.IsSpanningForest.inter_subset_edgeSet_restrict` and
  `Graph.IsSpanningForest.isForest_restrict_inter`: the edges of a spanning forest lying in `F`
  form a forest of the spanning subgraph `G.restrict F`.
* `Graph.IsSpanningForest.loopNumber_restrict_le_ncard` and
  `Graph.IsSpanningForest.ncard_sdiff_inter_eq_loopNumber_restrict_iff`: a spanning forest `T`
  leaves at least `loopNumber (G.restrict F)` edges of `F` outside it, with equality exactly when
  `T ∩ F` is a spanning forest of `G.restrict F`.
* `Graph.IsSpanningForest.ncard_sdiff_inter_compl_add_ncard_sdiff_inter`: the edges outside a
  spanning forest, counted outside and inside `F`, number
  `loopNumber (G.restrict F) + loopNumber (G / F)`.
* `Graph.isSpanningForest_restrict_iff_cycleMatroid_isBasis'`: the spanning forests of
  `G.restrict F` are the bases of `F` in the cycle matroid.

## References

* James Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011, Chapters 1 and 5.
* Noboru Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach, 1971, Chapter 1.
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G : Graph α β} {F I : Set β} {e : β}

/-! ### Spanning forests -/

/-- A *spanning forest* of `G` is a set `F` of edges of `G` that contains no cycle and joins every
pair of vertices joined in `G`. It meets each connected component of `G` in a spanning tree of
that component; for a connected graph it is a spanning tree. -/
@[mk_iff]
structure IsSpanningForest (G : Graph α β) (F : Set β) : Prop where
  /-- A spanning forest consists of edges of the graph. -/
  subset_edgeSet : F ⊆ E(G)
  /-- A spanning forest contains no cycle. -/
  isForest : (G.restrict F).IsForest
  /-- A spanning forest joins every pair of vertices that the graph joins. -/
  reachable : ∀ ⦃x y⦄, G.Reachable x y → (G.restrict F).Reachable x y

/-- Two vertices are joined by a spanning forest exactly when they are joined in the graph. -/
theorem IsSpanningForest.reachable_restrict_iff (hF : G.IsSpanningForest F) {x y : α} :
    (G.restrict F).Reachable x y ↔ G.Reachable x y :=
  ⟨fun h => h.mono restrict_le, fun h => hF.reachable h⟩

/-- A spanning forest has as many connected components as the graph. -/
theorem IsSpanningForest.componentCount_restrict (hF : G.IsSpanningForest F) :
    (G.restrict F).componentCount = G.componentCount :=
  componentCount_eq_of_reachable_eq (funext₂ fun _ _ => propext hF.reachable_restrict_iff)

/-- Deleting a finite subset of a spanning forest increases the component count by the number
of deleted edges, provided the original graph has finitely many components. -/
theorem IsSpanningForest.componentCount_restrict_sdiff [Finite G.ConnectedComponent]
    (hF : G.IsSpanningForest F) {D : Set β} (hDF : D ⊆ F) (hD : D.Finite) :
    (G.restrict (F \ D)).componentCount = G.componentCount + D.ncard := by
  have : Finite (G.restrict F).ConnectedComponent :=
    finite_connectedComponent_of_componentCount_le (G := G) (by simp)
      (by rw [hF.componentCount_restrict])
  have hb : D ⊆ (G.restrict F).bridgeSet := fun e he => mem_bridgeSet.mpr
    (hF.isForest.isBridge (by rw [edgeSet_restrict_of_subset hF.subset_edgeSet]; exact hDF he))
  simpa only [restrict_deleteEdges, hF.componentCount_restrict] using
    componentCount_deleteEdges_of_subset_bridgeSet_of_finite hb hD

/-- If the restriction to a subset of a spanning forest has finitely many connected components,
then only finitely many edges of the spanning forest were omitted. -/
theorem IsSpanningForest.finite_sdiff_of_finite_connectedComponent
    (hF : G.IsSpanningForest F) (hIF : I ⊆ F) [Finite (G.restrict I).ConnectedComponent] :
    (F \ I).Finite := by
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective _ (ConnectedComponent.mapOfLE_surjective
      ⟨restrict_le, vertexSet_restrict G I⟩)
  -- An infinite deletion would contain arbitrarily large finite sets of bridges, forcing
  -- arbitrarily many components in the spanning restriction.
  by_contra hinf
  obtain ⟨D, hD, hDfin, hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf
    ((G.restrict I).componentCount + 1)
  have hsub : I ⊆ F \ D := fun e he => ⟨hIF he, fun hd => (hD hd).2 he⟩
  have hle := componentCount_le_of_reachable_le (G := G.restrict I) (H := G.restrict (F \ D))
    (by simp) fun _ _ h => h.mono (G.restrict_mono_right hsub)
  rw [hF.componentCount_restrict_sdiff (hD.trans sdiff_subset) hDfin, hcard] at hle
  omega

/-- A spanning forest of a graph with finitely many vertices has finitely many edges. -/
theorem IsSpanningForest.finite [Finite V(G)] (hF : G.IsSpanningForest F) : F.Finite := by
  simpa only [edgeSet_restrict_of_subset hF.subset_edgeSet] using hF.isForest.finite_edgeSet

/-- The edge set of `G` is a spanning forest exactly when `G` is a forest. -/
@[simp]
theorem isSpanningForest_edgeSet_iff : G.IsSpanningForest E(G) ↔ G.IsForest :=
  ⟨fun h => by simpa using h.isForest,
    fun h => ⟨subset_rfl, by rwa [restrict_self], fun x y hxy => by rwa [restrict_self]⟩⟩

/-- A graph with finitely many edges has finitely many spanning forests. -/
theorem finite_setOf_isSpanningForest [Finite E(G)] : {F | G.IsSpanningForest F}.Finite :=
  (toFinite E(G)).finite_subsets.subset fun _ hF => hF.subset_edgeSet

/-- Convert the sum of omitted-edge products over spanning forests satisfying the predicate
to a sum over the filtered finset of spanning forests. -/
theorem finsum_isSpanningForest_finprod_sdiff_eq_sum_filter {R : Type*}
    [AddCommMonoid R] [CommMonoid R]
    [Finite E(G)] (p : Set β → Prop) [DecidablePred p] (x : β → R) :
    ∑ᶠ T ∈ {T | G.IsSpanningForest T ∧ p T}, ∏ᶠ e ∈ E(G) \ T, x e =
      ∑ T ∈ (finite_setOf_isSpanningForest (G := G)).toFinset.filter p,
        ∏ e ∈ (E(G) \ T).toFinite.toFinset, x e := by
  rw [← finsum_mem_coe_finset]
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    finprod_mem_eq_finite_toFinset_prod _ (E(G) \ _).toFinite]

/-- A set of edges of `G` containing no cycle is a spanning forest exactly when it has as many
connected components as `G`. -/
theorem isSpanningForest_iff_componentCount_restrict_eq [Finite G.ConnectedComponent] :
    G.IsSpanningForest F ↔
    F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = G.componentCount := by
  refine ⟨fun hF => ⟨hF.subset_edgeSet, hF.isForest, hF.componentCount_restrict⟩,
    fun ⟨hFE, hF, hc⟩ => ⟨hFE, hF, fun x y hxy => ?_⟩⟩
  -- The components of `F` map onto those of `G`; as there are equally many, the map is injective.
  have : Finite (G.restrict F).ConnectedComponent :=
    finite_connectedComponent_of_componentCount_le (G := G) (by simp) hc.ge
  have hinj := ((ConnectedComponent.mapOfLE_surjective (G := G) (H := G.restrict F)
    ⟨restrict_le, vertexSet_restrict G F⟩).bijective_of_nat_card_le
      (by rw [← componentCount_def, ← componentCount_def, hc])).1
  have hx : x ∈ V(G.restrict F) := by
    rw [vertexSet_restrict]
    exact hxy.left_mem
  have hy : y ∈ V(G.restrict F) := by
    rw [vertexSet_restrict]
    exact hxy.right_mem
  rw [← connectedComponentOf_eq_connectedComponentOf_iff hx hy]
  apply hinj
  rw [ConnectedComponent.mapOfLE_connectedComponentOf,
    ConnectedComponent.mapOfLE_connectedComponentOf,
    connectedComponentOf_eq_connectedComponentOf_iff]
  exact hxy

/-- In a union along at most one common vertex, a set of actual edges is a spanning forest
exactly when its intersections with the edge sets of the pieces are spanning forests. -/
theorem isSpanningForest_union_iff_of_subsingleton_inter_vertexSet {H : Graph α β}
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H)) (hV : (V(G) ∩ V(H)).Subsingleton)
    (hF : F ⊆ E(G) ∪ E(H)) :
    (Compatible.of_disjoint_edgeSet hE).union.IsSpanningForest F ↔
      G.IsSpanningForest (F ∩ E(G)) ∧ H.IsSpanningForest (F ∩ E(H)) := by
  let h := Compatible.of_disjoint_edgeSet hE
  have hrE : Disjoint E(G.restrict F) E(H.restrict F) :=
    hE.mono restrict_le.edgeSet_mono restrict_le.edgeSet_mono
  have hrV : (V(G.restrict F) ∩ V(H.restrict F)).Subsingleton := by simpa using hV
  have hr : h.union.restrict F = (Compatible.of_disjoint_edgeSet hrE).union :=
    h.restrict_union F
  have hGc := G.componentCount_le_componentCount_restrict F
  have hHc := H.componentCount_le_componentCount_restrict F
  -- The component counts of both restrictions can only increase. In a one-vertex gluing
  -- the same single component identification occurs before and after the restriction.
  have hc : (h.union.restrict F).componentCount = h.union.componentCount ↔
      (G.restrict F).componentCount = G.componentCount ∧
      (H.restrict F).componentCount = H.componentCount := by
    have hcU := h.componentCount_union_of_subsingleton_inter_vertexSet hV
    have hcR :=
      (Compatible.of_disjoint_edgeSet hrE).componentCount_union_of_subsingleton_inter_vertexSet hrV
    rw [vertexSet_restrict, vertexSet_restrict] at hcR
    rw [hr]
    omega
  simp only [isSpanningForest_iff_componentCount_restrict_eq, Compatible.edgeSet_union,
    hF, inter_subset_right, true_and, restrict_inter_edgeSet]
  rw [hc, hr, isForest_union_iff_of_subsingleton_inter_vertexSet hrE hrV]
  tauto

/-- A spanning forest of a finite-vertex graph has as many edges as vertices, less the number of
connected components. -/
theorem IsSpanningForest.ncard_add_componentCount [Finite V(G)]
    (hF : G.IsSpanningForest F) : F.ncard + G.componentCount = V(G).ncard := by
  have h := hF.isForest.ncard_edgeSet_add_componentCount
  rwa [edgeSet_restrict_of_subset hF.subset_edgeSet, hF.componentCount_restrict,
    vertexSet_restrict] at h

/-- The complement of a spanning forest has `loopNumber G` edges. -/
theorem IsSpanningForest.ncard_sdiff_eq_loopNumber [Finite V(G)] [Finite E(G)]
    (hF : G.IsSpanningForest F) : (E(G) \ F).ncard = loopNumber G := by
  have hF' := hF.ncard_add_componentCount
  have hL := loopNumber_add_ncard_vertexSet G
  have hle : F.ncard ≤ E(G).ncard := ncard_le_ncard hF.subset_edgeSet
  rw [ncard_sdiff hF.subset_edgeSet ((toFinite E(G)).subset hF.subset_edgeSet)]
  omega

/-- A spanning forest of a connected graph, that is a spanning tree, has one edge fewer than
the graph has vertices. -/
theorem IsSpanningForest.ncard_add_one_of_connected [Finite V(G)]
    (hF : G.IsSpanningForest F) (hG : G.Connected) : F.ncard + 1 = V(G).ncard := by
  rw [← componentCount_eq_one_iff.mpr hG]
  exact hF.ncard_add_componentCount

/-! ### The cycle matroid -/

/-- The *cycle matroid* of a multigraph: the matroid on the edges whose ground set is `E(G)` and
whose independent sets are the sets of edges of `G` containing no cycle. -/
noncomputable def cycleMatroid (G : Graph α β) : Matroid β :=
  (IndepMatroid.ofFinitaryCardAugment E(G) (fun I => I ⊆ E(G) ∧ (G.restrict I).IsForest)
    ⟨empty_subset _, isForest_of_edgeSet_eq_empty (by simp)⟩
    (fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.anti (G.restrict_mono_right hIJ)⟩)
    (fun _ _ hI hIfin hJ _ hlt => by
      obtain ⟨e, heJ, heI, hf⟩ :=
        exists_isForest_restrict_insert_of_ncard_lt hI.1 hIfin hI.2 hJ.1 hJ.2 hlt
      exact ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, hf⟩)
    (fun I h => ⟨fun e he => singleton_subset_iff.mp
        (h {e} (singleton_subset_iff.mpr he) (finite_singleton e)).1,
      isForest_restrict_iff_forall_finite.mpr fun J hJ hJfin => (h J hJ hJfin).2⟩)
    (fun _ h => h.1)).matroid

/-- The ground set of the cycle matroid is the edge set of the graph. -/
@[simp]
theorem cycleMatroid_ground : (cycleMatroid G).E = E(G) := (rfl)

/-- A set of edges is independent in the cycle matroid exactly when it is a set of edges of the
graph containing no cycle. -/
@[simp]
theorem cycleMatroid_indep_iff :
    (cycleMatroid G).Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsForest := by
  simp [cycleMatroid]

/-- The cycle matroid is finitary: a set of edges is independent when each of its finite subsets
is. -/
instance : (cycleMatroid G).Finitary := by
  unfold cycleMatroid
  infer_instance

/-- The cycle matroid of a multigraph with finitely many edges is finite. -/
instance [Finite E(G)] : (cycleMatroid G).Finite :=
  ⟨by rw [cycleMatroid_ground]; exact toFinite _⟩

/-- A self-loop lies in no set of edges containing no cycle, in particular in no spanning
forest. -/
theorem IsLoopAt.notMem_of_isForest_restrict {x : α} (h : G.IsLoopAt e x)
    (hF : (G.restrict F).IsForest) : e ∉ F := fun heF =>
  have := hF.loopless
  (G.restrict F).not_isLoopAt e x (restrict_isLoopAt.mpr ⟨h, heF⟩)

/-- An edge is a loop of the cycle matroid exactly when it is a self-loop of the graph. -/
@[simp]
theorem cycleMatroid_isLoop_iff : (cycleMatroid G).IsLoop e ↔ ∃ x, G.IsLoopAt e x := by
  rw [← Matroid.singleton_dep, Matroid.dep_iff, cycleMatroid_indep_iff, cycleMatroid_ground,
    singleton_subset_iff]
  constructor
  · rintro ⟨hnot, he⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    refine ⟨x, ?_⟩
    by_contra hloop
    have hne : x ≠ y := fun h => hloop (h ▸ hxy)
    -- An edge with distinct ends added to the empty forest gives a forest.
    refine hnot ⟨he, ?_⟩
    rw [← insert_empty_eq, (isForest_of_edgeSet_eq_empty (by simp)).isForest_restrict_insert_iff
      hxy (notMem_empty e)]
    exact fun h => hne (h.eq_of_edgeSet_eq_empty (by simp))
  · rintro ⟨x, hx⟩
    exact ⟨fun ⟨_, hF⟩ => hx.notMem_of_isForest_restrict hF rfl, hx.edge_mem⟩

/-- An edge that is not a self-loop is independent in the cycle matroid. -/
theorem IsNonloopAt.cycleMatroid_indep_singleton {x : α} (h : G.IsNonloopAt e x) :
    (cycleMatroid G).Indep {e} :=
  Matroid.indep_singleton.mpr <| Matroid.isNonloop_of_not_isLoop h.edge_mem fun hl =>
    have ⟨y, hy⟩ := cycleMatroid_isLoop_iff.mp hl
    h.not_isLoopAt y hy

/-- **The bases of the cycle matroid are the spanning forests.** -/
@[simp]
theorem cycleMatroid_isBase_iff : (cycleMatroid G).IsBase F ↔ G.IsSpanningForest F := by
  constructor
  · intro hB
    have hF := cycleMatroid_indep_iff.mp hB.indep
    refine ⟨hF.1, hF.2, fun x y hxy =>
      hxy.of_forall_isLink_reachable hxy.left_mem fun f a b hf => ?_⟩
    -- An edge of `G` whose ends are not joined by `F` could be added to the base.
    by_contra hab
    have hfF : f ∉ F := fun h => hab (hf.reachable_restrict h)
    exact (hB.insert_dep ⟨hf.edge_mem, hfF⟩).not_indep (cycleMatroid_indep_iff.mpr
      ⟨insert_subset hf.edge_mem hF.1, (hF.2.isForest_restrict_insert_iff hf hfF).mpr hab⟩)
  · intro hF
    refine (cycleMatroid_indep_iff.mpr ⟨hF.subset_edgeSet, hF.isForest⟩).isBase_of_forall_insert
      fun f hf hind => ?_
    -- An edge `f ∉ F` closes a cycle with the path of `F` joining its ends, so `insert f F` is
    -- not a forest.
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet hf.1
    exact (hF.isForest.isForest_restrict_insert_iff hxy hf.2).mp
      (cycleMatroid_indep_iff.mp hind).2 (hF.reachable hxy.reachable)

/-- **The bases of the dual cycle matroid** are the sets of edges `B` whose complement `E(G) \ B`
is a spanning forest. -/
@[simp]
theorem dual_cycleMatroid_isBase_iff {B : Set β} :
    (cycleMatroid G)✶.IsBase B ↔ G.IsSpanningForest (E(G) \ B) ∧ B ⊆ E(G) := by
  rw [Matroid.dual_isBase_iff', cycleMatroid_ground, cycleMatroid_isBase_iff]

/-- The complements of two spanning forests have the same cardinality. -/
theorem _root_.EpsilonEridani.ncard_sdiff_eq_of_isSpanningForest {T : Set β}
    (hF : G.IsSpanningForest F) (hT : G.IsSpanningForest T) :
    (E(G) \ F).ncard = (E(G) \ T).ncard := by
  simpa only [cycleMatroid_ground] using
    (cycleMatroid_isBase_iff.mpr hF).compl_isBase_dual.ncard_eq_ncard_of_isBase
      (cycleMatroid_isBase_iff.mpr hT).compl_isBase_dual

/-- Every multigraph has a spanning forest. -/
theorem exists_isSpanningForest : ∃ F, G.IsSpanningForest F := by
  obtain ⟨B, hB⟩ := (cycleMatroid G).exists_isBase
  exact ⟨B, cycleMatroid_isBase_iff.mp hB⟩

/-- Every acyclic set of edges of a multigraph extends to a spanning forest. -/
theorem exists_isSpanningForest_superset (hFE : F ⊆ E(G)) (hF : (G.restrict F).IsForest) :
    ∃ T, G.IsSpanningForest T ∧ F ⊆ T := by
  simpa only [cycleMatroid_isBase_iff] using
    (cycleMatroid_indep_iff.mpr ⟨hFE, hF⟩).exists_isBase_superset

/-- A forest with finite complement of the same size as a spanning forest's complement
is itself spanning. -/
theorem _root_.EpsilonEridani.isSpanningForest_of_isForest_of_ncard_sdiff_eq {T : Set β}
    (hF : (G.restrict F).IsForest) (hFE : F ⊆ E(G)) (hfin : (E(G) \ F).Finite)
    (hT : G.IsSpanningForest T) (hcard : (E(G) \ F).ncard = (E(G) \ T).ncard) :
    G.IsSpanningForest F := by
  obtain ⟨U, hU, hFU⟩ := exists_isSpanningForest_superset hFE hF
  have heq : E(G) \ U = E(G) \ F :=
    eq_of_subset_of_ncard_le (sdiff_subset_sdiff_right hFU)
      (hcard.trans (EpsilonEridani.ncard_sdiff_eq_of_isSpanningForest hT hU)).le hfin
  have hUF : U = F := by
    simpa only [sdiff_sdiff_cancel_left hU.subset_edgeSet, sdiff_sdiff_cancel_left hFE]
      using congrArg (E(G) \ ·) heq
  exact hUF ▸ hU

/-- A spanning forest of `G` with an edge `e` deleted does not contain `e`. -/
theorem IsSpanningForest.notMem_of_deleteEdges_singleton
    (hF : (G.deleteEdges {e}).IsSpanningForest F) : e ∉ F := fun heF => by
  simpa using hF.subset_edgeSet heF

/-- A spanning forest of `G` with a non-bridge edge `e` deleted is a spanning forest of `G`: the
deletion does not change which vertices are joined. -/
theorem IsSpanningForest.of_deleteEdges_of_not_isBridge
    (hF : (G.deleteEdges {e}).IsSpanningForest F) (he : ¬ G.IsBridge e) :
    G.IsSpanningForest F := by
  have hFe : F ⊆ E(G) \ {e} := by simpa using hF.subset_edgeSet
  have hres := deleteEdges_restrict_of_disjoint (G := G) (subset_sdiff.mp hFe).2
  exact ⟨hFe.trans sdiff_subset, hres ▸ hF.isForest, fun u v huv =>
    hres ▸ hF.reachable ((reachable_deleteEdges_iff_of_not_isBridge he).mpr huv)⟩

/-- **The coloops of the cycle matroid are the bridges.** An edge lies in every spanning forest
exactly when it is a bridge. -/
@[simp]
theorem cycleMatroid_isColoop_iff : (cycleMatroid G).IsColoop e ↔ G.IsBridge e := by
  simp only [Matroid.isColoop_iff_forall_mem_isBase, cycleMatroid_isBase_iff]
  refine ⟨fun h => ?_, fun he F hF => ?_⟩
  · -- A spanning forest of `G` with `e` deleted misses `e`, so if `e` is not a bridge it is a
    -- spanning forest of `G` missing `e`.
    by_contra hnb
    obtain ⟨B, hB⟩ := (G.deleteEdges {e}).exists_isSpanningForest
    exact hB.notMem_of_deleteEdges_singleton (h (hB.of_deleteEdges_of_not_isBridge hnb))
  · -- A spanning forest missing `e` would join the ends of `e` with `e` deleted.
    by_contra heF
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.mem_edgeSet
    have hres := deleteEdges_restrict_of_disjoint (G := G) (disjoint_singleton_right.mpr heF)
    exact he.not_reachable_deleteEdges hxy
      ((hF.reachable hxy.reachable).mono (hres ▸ restrict_le))

/-- A bridge lies in every spanning forest. -/
theorem IsBridge.mem_of_isSpanningForest (he : G.IsBridge e) (hF : G.IsSpanningForest F) :
    e ∈ F :=
  (cycleMatroid_isColoop_iff.mpr he).mem_of_isBase (cycleMatroid_isBase_iff.mpr hF)

/-- Deleting a set of edges from the cycle matroid gives the cycle matroid of the graph with those
edges deleted. -/
@[simp]
theorem cycleMatroid_delete (D : Set β) :
    (cycleMatroid G).delete D = cycleMatroid (G.deleteEdges D) := by
  refine Matroid.ext_indep (by simp) fun I hI => ?_
  rw [Matroid.delete_ground, cycleMatroid_ground] at hI
  have hIe : I ⊆ E(G) := hI.trans sdiff_subset
  have hgraph := deleteEdges_restrict_of_disjoint (G := G) (subset_sdiff.mp hI).2
  simp only [Matroid.delete_indep_iff, cycleMatroid_indep_iff, edgeSet_deleteEdges, hgraph,
    subset_sdiff, hIe, true_and]
  tauto

/-- A spanning forest of `G` disjoint from a set `D` of edges is a spanning forest of the graph
with `D` deleted. -/
theorem IsSpanningForest.deleteEdges {D : Set β} (hF : G.IsSpanningForest F) (hFD : Disjoint F D) :
    (G.deleteEdges D).IsSpanningForest F := by
  have hres := deleteEdges_restrict_of_disjoint (G := G) hFD
  exact ⟨subset_sdiff.mpr ⟨hF.subset_edgeSet, hFD⟩, hres ▸ hF.isForest,
    fun x y hxy => hres ▸ hF.reachable (hxy.mono deleteEdges_le)⟩

/-- **Spanning forests after deleting a non-bridge.** The spanning forests of `G` with a
non-bridge edge `e` deleted are the spanning forests of `G` that do not contain `e`. -/
theorem isSpanningForest_deleteEdges_singleton_iff (he : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).IsSpanningForest F ↔ G.IsSpanningForest F ∧ e ∉ F :=
  ⟨fun hF => ⟨hF.of_deleteEdges_of_not_isBridge he, hF.notMem_of_deleteEdges_singleton⟩,
    fun hF => hF.1.deleteEdges (disjoint_singleton_right.mpr hF.2)⟩

/-- Deleting a self-loop does not change the spanning forests. -/
theorem IsLoopAt.isSpanningForest_deleteEdges_iff {x : α} (h : G.IsLoopAt e x) :
    (G.deleteEdges {e}).IsSpanningForest F ↔ G.IsSpanningForest F :=
  (isSpanningForest_deleteEdges_singleton_iff h.not_isBridge).trans
    (and_iff_left_of_imp fun hF => h.notMem_of_isForest_restrict hF.isForest)

/-- Restricting the graph to `F` restricts its cycle matroid to the actual edges in `F`. -/
@[simp]
theorem cycleMatroid_restrict (F : Set β) :
    (cycleMatroid G).restrict (F ∩ E(G)) = cycleMatroid (G.restrict F) := by
  rw [restrict_eq_deleteEdges, ← cycleMatroid_delete, Matroid.delete_eq_restrict,
    cycleMatroid_ground, sdiff_sdiff_right_self, inter_comm]

/-- The spanning forests of the spanning subgraph `G.restrict F` are the bases of `F` in the cycle
matroid of `G`. -/
theorem isSpanningForest_restrict_iff_cycleMatroid_isBasis' :
    (G.restrict F).IsSpanningForest I ↔ (cycleMatroid G).IsBasis' I F := by
  rw [← cycleMatroid_isBase_iff, ← cycleMatroid_restrict, Matroid.isBase_restrict_iff',
    Matroid.isBasis'_iff_isBasis_inter_ground, Matroid.isBasis'_iff_isBasis_inter_ground,
    cycleMatroid_ground, inter_assoc, inter_self]

/-- An edge belongs to the matroid closure of `F` exactly when its endpoints are joined by
edges of `F`. This includes self-loops even when `F` is empty. -/
theorem IsLink.mem_cycleMatroid_closure_iff {x y : α} (he : G.IsLink e x y) :
    e ∈ (cycleMatroid G).closure F ↔ (G.restrict F).Reachable x y := by
  obtain ⟨I, hI⟩ := (cycleMatroid G).exists_isBasis' F
  have hforest := isSpanningForest_restrict_iff_cycleMatroid_isBasis'.mpr hI
  have hreach : (G.restrict I).Reachable x y ↔ (G.restrict F).Reachable x y := by
    simpa only [restrict_restrict, inter_eq_right.mpr hI.subset] using
      hforest.reachable_restrict_iff (x := x) (y := y)
  rw [← hI.closure_eq_closure, ← hreach]
  by_cases heI : e ∈ I
  · exact iff_of_true ((cycleMatroid G).mem_closure_of_mem' heI (hI.indep.subset_ground heI))
      (he.reachable_restrict heI)
  · have hi := cycleMatroid_indep_iff.mp hI.indep
    rw [hI.indep.mem_closure_iff_of_notMem heI, Matroid.dep_iff, cycleMatroid_indep_iff,
      cycleMatroid_ground, hi.2.isForest_restrict_insert_iff he heI]
    simp only [insert_subset he.edge_mem hi.1, true_and, and_true, not_not]

/-- The closure of `F` in the cycle matroid consists of the edges whose endpoints lie in the
same connected component of the spanning restriction to `F`. -/
@[simp]
theorem mem_cycleMatroid_closure_iff :
    e ∈ (cycleMatroid G).closure F ↔
      ∃ x y, G.IsLink e x y ∧ (G.restrict F).Reachable x y := by
  constructor
  · intro h
    have he := (cycleMatroid G).closure_subset_ground F h
    rw [cycleMatroid_ground] at he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy, hxy.mem_cycleMatroid_closure_iff.mp h⟩
  · rintro ⟨x, y, hxy, h⟩
    exact hxy.mem_cycleMatroid_closure_iff.mpr h

/-- Contracting an arbitrary edge set in the cycle matroid gives the cycle matroid of the
contracted graph. -/
@[simp]
theorem cycleMatroid_contract (F : Set β) :
    (cycleMatroid G).contract F = cycleMatroid (G.contract F) := by
  apply Matroid.ext_closure
  intro I
  ext e
  rw [Matroid.contract_closure_eq, mem_sdiff, mem_cycleMatroid_closure_iff,
    mem_cycleMatroid_closure_iff]
  constructor
  · rintro ⟨⟨x, y, hlink, hreach⟩, heF⟩
    exact ⟨_, _, hlink.contract heF, (reachable_contract_restrict_iff I).mpr hreach⟩
  · rintro ⟨u, v, hlink, hreach⟩
    obtain ⟨heF, x, y, hxy, rfl, rfl⟩ := contract_isLink_iff.mp hlink
    exact ⟨⟨x, y, hxy, (reachable_contract_restrict_iff I).mp hreach⟩, heF⟩

/-- **Spanning forests after contracting an edge set.** If `I` is a spanning forest of the spanning
subgraph `G.restrict F`, the spanning forests of `G` with `F` contracted are the sets `J` disjoint
from `F` for which `J ∪ I` is a spanning forest of `G`. -/
theorem IsSpanningForest.isSpanningForest_contract_iff {J : Set β}
    (hI : (G.restrict F).IsSpanningForest I) :
    (G.contract F).IsSpanningForest J ↔ G.IsSpanningForest (J ∪ I) ∧ Disjoint J F := by
  rw [← cycleMatroid_isBase_iff, ← cycleMatroid_contract,
    (isSpanningForest_restrict_iff_cycleMatroid_isBasis'.mp hI).contract_isBase_iff,
    cycleMatroid_isBase_iff]

/-- **Spanning forests after contracting a forest.** If `I` is a set of edges of `G` containing no
cycle, the spanning forests of `G` with `I` contracted are the sets `F` disjoint from `I` for
which `F ∪ I` is a spanning forest of `G`. -/
theorem isSpanningForest_contract_iff (hI : I ⊆ E(G)) (hIf : (G.restrict I).IsForest) :
    (G.contract I).IsSpanningForest F ↔ G.IsSpanningForest (F ∪ I) ∧ Disjoint F I := by
  have hII := isSpanningForest_edgeSet_iff.mpr hIf
  rw [edgeSet_restrict_of_subset hI] at hII
  exact hII.isSpanningForest_contract_iff

/-- The spanning forests of `G` with an edge `e` that is not a self-loop contracted are the sets
`F` not containing `e` for which `insert e F` is a spanning forest of `G`. -/
theorem IsNonloopAt.isSpanningForest_contract_singleton_iff {x : α} (h : G.IsNonloopAt e x) :
    (G.contract {e}).IsSpanningForest F ↔ G.IsSpanningForest (insert e F) ∧ e ∉ F := by
  obtain ⟨hsub, hforest⟩ := cycleMatroid_indep_iff.mp h.cycleMatroid_indep_singleton
  rw [isSpanningForest_contract_iff hsub hforest, union_singleton, disjoint_singleton_right]

/-- The edges of a spanning forest `T` lying in `F` are edges of the spanning subgraph
`G.restrict F`. -/
theorem IsSpanningForest.inter_subset_edgeSet_restrict {T : Set β}
    (hT : G.IsSpanningForest T) (F : Set β) : T ∩ F ⊆ E(G.restrict F) := by
  rw [edgeSet_restrict]
  exact inter_subset_inter_left _ hT.subset_edgeSet

/-- The edges of a spanning forest `T` lying in `F` form a forest of `G.restrict F`. -/
theorem IsSpanningForest.isForest_restrict_inter {T : Set β} (hT : G.IsSpanningForest T)
    (F : Set β) : ((G.restrict F).restrict (T ∩ F)).IsForest := by
  rw [restrict_restrict]
  exact hT.isForest.anti (G.restrict_mono_right (inter_subset_right.trans inter_subset_left))

/-- **Isolated vertices.** A subgraph with all the edges of the graph has the same cycle matroid. -/
theorem cycleMatroid_eq_of_le_of_edgeSet_eq {H : Graph α β} (hle : H ≤ G) (hE : E(H) = E(G)) :
    cycleMatroid H = cycleMatroid G := by
  refine Matroid.ext_indep (by rw [cycleMatroid_ground, cycleMatroid_ground, hE]) fun I _ => ?_
  have hle' := restrict_mono_left hle I
  have hE' : E(H.restrict I) = E(G.restrict I) := by rw [edgeSet_restrict, edgeSet_restrict, hE]
  -- A cycle of `G.restrict I` uses only edges of `H.restrict I`, so it is a cycle there too.
  rw [cycleMatroid_indep_iff, cycleMatroid_indep_iff, hE]
  refine and_congr_right fun _ => ⟨fun hH => isForest_def.mpr fun _ p hp => ?_, fun hG =>
    hG.anti hle'⟩
  exact isForest_def.mp hH (p.transfer hle' fun e he => hE' ▸ p.edges_subset_edgeSet he)
    ((Walk.isCycle_transfer hle' p _).mpr hp)

variable [Finite V(G)] [Finite E(G)]

/-- The rank of the cycle matroid is the number of vertices less the number of connected
components. -/
theorem eRank_cycleMatroid_add_componentCount :
    (cycleMatroid G).eRank + G.componentCount = V(G).ncard := by
  obtain ⟨B, hB⟩ := (cycleMatroid G).exists_isBase
  have hBfin : B.Finite := (toFinite E(G)).subset hB.subset_ground
  rw [← hB.encard_eq_eRank, ← hBfin.cast_ncard_eq,
    ← (cycleMatroid_isBase_iff.mp hB).ncard_add_componentCount]
  norm_cast

/-- A spanning forest `T` of `G` leaves at least `loopNumber (G.restrict F)` edges of `F` outside
it. -/
theorem IsSpanningForest.loopNumber_restrict_le_ncard {T : Set β} (hT : G.IsSpanningForest T)
    (F : Set β) : loopNumber (G.restrict F) ≤ ((E(G) \ T) ∩ F).ncard := by
  obtain ⟨U, hU, hTU⟩ := exists_isSpanningForest_superset (hT.inter_subset_edgeSet_restrict F)
    (hT.isForest_restrict_inter F)
  rw [← hU.ncard_sdiff_eq_loopNumber, inter_sdiff_distrib_right, ← edgeSet_restrict]
  exact ncard_le_ncard (sdiff_subset_sdiff_right hTU) (toFinite _)

/-- A spanning forest `T` of `G` leaves exactly `loopNumber (G.restrict F)` edges of `F` outside it
exactly when `T ∩ F` is a spanning forest of `G.restrict F`. -/
theorem IsSpanningForest.ncard_sdiff_inter_eq_loopNumber_restrict_iff {T : Set β}
    (hT : G.IsSpanningForest T) (F : Set β) :
    ((E(G) \ T) ∩ F).ncard = loopNumber (G.restrict F) ↔
      (G.restrict F).IsSpanningForest (T ∩ F) := by
  rw [inter_sdiff_distrib_right, ← edgeSet_restrict]
  refine ⟨fun h => ?_, fun h => h.ncard_sdiff_eq_loopNumber⟩
  obtain ⟨U, hU⟩ := (G.restrict F).exists_isSpanningForest
  exact EpsilonEridani.isSpanningForest_of_isForest_of_ncard_sdiff_eq
    (hT.isForest_restrict_inter F) (hT.inter_subset_edgeSet_restrict F) (toFinite _) hU
    (h.trans hU.ncard_sdiff_eq_loopNumber.symm)

/-- The edges outside a spanning forest `T` of `G`, counted outside and inside an edge set `F`,
number `loopNumber (G.restrict F) + loopNumber (G / F)`. -/
theorem IsSpanningForest.ncard_sdiff_inter_compl_add_ncard_sdiff_inter {T : Set β}
    (hT : G.IsSpanningForest T) (F : Set β) :
    ((E(G) \ T) ∩ Fᶜ).ncard + ((E(G) \ T) ∩ F).ncard =
      loopNumber (G.restrict F) + loopNumber (G.contract F) := by
  rw [loopNumber_restrict_add_contract G F, ← hT.ncard_sdiff_eq_loopNumber, ← sdiff_eq, add_comm]
  exact ncard_inter_add_ncard_sdiff_eq_ncard _ _ (toFinite _)

/-- The rank of the dual of the cycle matroid is the loop number. -/
theorem eRank_dual_cycleMatroid : (cycleMatroid G)✶.eRank = loopNumber G := by
  obtain ⟨B, hB⟩ := (cycleMatroid G).exists_isBase
  rw [← hB.encard_compl_eq, cycleMatroid_ground,
    ← ((toFinite E(G)).subset sdiff_subset).cast_ncard_eq,
    (cycleMatroid_isBase_iff.mp hB).ncard_sdiff_eq_loopNumber]

end Graph
