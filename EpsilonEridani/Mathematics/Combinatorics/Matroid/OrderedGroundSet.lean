/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Logic.Equiv.Fin.PrefixSet
public import Mathlib.Combinatorics.Matroid.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Combinatorics.Matroid.MaxWeightBase

/-!
# Bases of ordered matroid ground sets

A finite bijective enumeration of a matroid ground set determines a unique base that meets
every prefix in a basis of that prefix. Thus one base simultaneously attains the rank of
every prefix. For cycle matroids, this gives the ordered spanning forest that spans every
edge prefix in `EpsilonEridani.Mathematics.Graph.OrderedEdges`.

The proof uses TauCeti's `Matroid.exists_isMaxWeightBase`,
`Matroid.isMaxWeightBase_sum_indicator_iff_isBasis'`, `IsChain.sum_indicator_apply_le_iff`,
and `Matroid.IsMaxWeightBase.eq_of_injOn` with the sum of the prefix indicators as weights.
The prefixes together with the empty set form a complete flag. The weight characterization
specializes [Proposition 1](https://doi.org/10.1016/j.jctb.2005.06.004) of *The Bergman complex
of a matroid and phylogenetic trees*, using negated prefix weights for the minimization formulation.
-/

public section

open Set

namespace Matroid

/-- A finite bijective enumeration of the ground set has a unique base that meets every prefix
in a basis of that prefix. -/
theorem existsUnique_isBase_forall_isBasis'_inter_prefixSet
    {β : Type*} {S : Set β} {n : ℕ} (M : Matroid β)
    (hS : M.E = S) (σ : Fin n ≃ S) :
    ∃! B, M.IsBase B ∧ ∀ j, M.IsBasis' (B ∩ σ.prefixSet j) (σ.prefixSet j) := by
  classical
  let : M.Finite := ⟨by
    rw [hS]
    let : Finite S := Finite.of_equiv (Fin n) σ
    exact S.toFinite⟩
  let prefixes := Finset.univ.image σ.prefixSet
  have hmem (j : Fin n) : σ.prefixSet j ∈ prefixes :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hchain : IsChain (· ⊆ ·) (prefixes : Set (Set β)) := by
    simpa only [prefixes, Fintype.coe_image_univ] using σ.prefixSet_monotone.isChain_range
  have hpositive : ∀ F ∈ prefixes, 0 < (fun _ : Set β => (1 : ℕ)) F :=
    fun _ _ => Nat.one_pos
  let w : β → ℕ := ∑ F ∈ prefixes, F.indicator fun _ => 1
  have hmax {B : Set β} : M.IsMaxWeightBase w B ↔
      M.IsBase B ∧ ∀ j, M.IsBasis' (B ∩ σ.prefixSet j) (σ.prefixSet j) := by
    rw [Matroid.isMaxWeightBase_sum_indicator_iff_isBasis' hchain hpositive]
    simp only [prefixes, Finset.forall_mem_image, Finset.mem_univ, true_implies]
  have hinj : InjOn w M.E := by
    rw [hS, Set.injOn_iff_injective, ← σ.injective_comp]
    intro i j hij
    have index_le {k l : Fin n} (hkl : w (σ k) ≤ w (σ l)) : l ≤ k := by
      have hw := (IsChain.sum_indicator_apply_le_iff hchain hpositive).mp hkl _ (hmem k)
      exact (σ.apply_mem_prefixSet_iff l k).mp (hw ((σ.apply_mem_prefixSet_iff k k).mpr le_rfl))
    exact le_antisymm (index_le hij.ge) (index_le hij.le)
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  exact ⟨B, hmax.mp hB, fun B' hB' => (hmax.mpr hB').eq_of_injOn hB hinj⟩

end Matroid
