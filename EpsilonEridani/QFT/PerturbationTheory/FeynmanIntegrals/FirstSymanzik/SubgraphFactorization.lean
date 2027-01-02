/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Duality
public import EpsilonEridani.Mathematics.Algebra.BigOperators.Finset.Rescaling
public import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.WeightedHomogeneousExtensions
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.BasicExtensions
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Factorisation of the first Symanzik polynomial under rescaling of a subgraph

Let `H ≤ G` be a subgraph of a finite multigraph `G`, and rescale the Schwinger parameters of the
edges of `H` by a common factor, `X e ↦ λ X e` for `e ∈ E(H)`. The monomial of the complement of a
spanning forest `T` of `G` acquires the factor `λ ^ k`, with `k` the number of edges of `H`
outside `T`. Since `T ∩ E(H)` contains no cycle, `k ≥ loopNumber H`, with equality exactly when
`T ∩ E(H)` is a spanning forest of `H`. Those spanning forests split as `T = T₁ ∪ T₂` with `T₁` a
spanning forest of `H` and `T₂` one of the quotient `G / H = G.contract E(H)`, and every such pair
occurs. Hence `ρ_λ U_G = λ ^ loopNumber H * (U_H * U_{G/H} + λ * R)` for a polynomial `R` in `λ`
and the edge variables. Dually, under the rescaling of the edges outside `H`, the highest power of
`λ` is `λ ^ loopNumber (G / H)`, with the same coefficient `U_H * U_{G/H}`.

These statements are first recorded through the weighted homogeneous components of Mathlib
(`MvPolynomial.weightedHomogeneousComponent`), for the weight `E(H).indicator 1` counting the
edges of `H` in a monomial, respectively `E(H)ᶜ.indicator 1` counting the others. Under `ρ_λ` the
component of weight `k` is multiplied by `λ ^ k` (TauCeti's
`MvPolynomial.IsWeightedHomogeneous.aeval_pow_mul`), so the vanishing of the components below
`loopNumber H` and the identification of the component at `loopNumber H` give the rescaled form
`ρ_λ U_G = λ ^ loopNumber H * (U_H * U_{G/H} + λ * R)`, with `R` the explicit sum of the higher
components. The statements are evaluations at a point `x : β → A` of any commutative `R`-algebra
`A`, for instance real Schwinger parameters, with the factor `c : A` and `ρ_c` substituting
`c ^ (E(H).indicator 1 e) * x e` for `X e`. Taking `A = MvPolynomial β R` and `x = X` gives the
identity of polynomials; there a constant factor `λ` is the case `c = C λ`, where `ρ_c` is
TauCeti's `MvPolynomial.rescale` by `fun e => λ ^ (E(H).indicator 1 e)`.

The proofs use only the edge set of `H`, so the statements are made for an arbitrary edge set `F`
in place of `E(H)`, with the spanning subgraph `G.restrict F` in place of `H`. For a subgraph
`H ≤ G`, the graph `G.restrict E(H)` has the loop number and the first Symanzik polynomial of `H`
(`Graph.loopNumber_restrict_edgeSet`, `symanzikU_restrict_edgeSet`), which gives the subgraph
form `aeval_pow_indicator_edgeSet_mul_symanzikU`.

This is the `U` part of the combinatorial input to ultraviolet power counting in a Hepp sector,
where the parameters of a nested family of subgraphs are scaled to zero. For simultaneous
rescaling along `F`, the extracted monomial is `∏ j, t j ^ loopNumber (G.restrict (F j))`.
The constant term after factoring is the sum of the monomials of the forests that span
every restriction in the family. The sum is empty if no spanning forest spans every restriction.

## Main results

* `exists_eval_symanzikU_rescalingFactor_eq_mul`: simultaneous rescaling along a finite family
  extracts the product of the loop-number powers.
* `weightedHomogeneousComponent_symanzikU_eq_finsum`: the part of `U_G` with exactly `k`
  variables of edges of a set `S` is the sum over the spanning forests leaving `k` edges of `S`
  outside.
* `symanzikU_restrict_mul_symanzikU_contract`: `U_{G.restrict F} * U_{G/F}` is the sum over the
  spanning forests of `G` meeting `F` in a spanning forest of `G.restrict F`.
* `weightedHomogeneousComponent_symanzikU_eq_zero_of_lt_loopNumber_restrict`: every monomial of
  `U_G` has at least `loopNumber (G.restrict F)` variables of edges of an edge set `F`.
* `weightedHomogeneousComponent_loopNumber_restrict_symanzikU`: the part of `U_G` with exactly
  `loopNumber (G.restrict F)` variables of edges of `F` is `U_{G.restrict F} * U_{G/F}`.
* `weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_loopNumber_contract_lt`: every monomial
  of `U_G` has at most `loopNumber (G / F)` variables of edges outside an edge set `F`.
* `weightedHomogeneousComponent_compl_loopNumber_contract_symanzikU`: the part of `U_G` with
  exactly `loopNumber (G / F)` variables of edges outside `F` is `U_{G.restrict F} * U_{G/F}`.
* `aeval_pow_indicator_mul_symanzikU` and, for a subgraph `H`,
  `aeval_pow_indicator_edgeSet_mul_symanzikU`: rescaling the edges of `H` by `c`,
  `ρ_c U_G = c ^ loopNumber H * (U_H * U_{G/H} + c * R)`, at any point `x` of any `R`-algebra.
* `aeval_pow_indicator_compl_mul_symanzikU`: rescaling the edges outside `F` by `c`, the highest
  power of `c` in `ρ_c U_G` is `c ^ loopNumber (G / F)`, with coefficient
  `U_{G.restrict F} * U_{G/F}`.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §3.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
* K. Hepp, *Proof of the Bogoliubov–Parasiuk theorem on renormalization*, Commun. Math. Phys. 2
  (1966) 301.
-/

public section

open Finset Set Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommSemiring R] {G H : Graph α β}

/-- The component of the first Symanzik polynomial of weight `k`, for the weight counting the
variables of edges in `S`, is the sum of the monomials of the spanning forests leaving exactly `k`
edges of `S` outside. -/
theorem weightedHomogeneousComponent_symanzikU_eq_finsum [Finite E(G)] (S : Set β)
    (k : ℕ) :
    weightedHomogeneousComponent (S.indicator 1) k (symanzikU R G) =
      ∑ᶠ T ∈ {T | G.IsSpanningForest T ∧ ((E(G) \ T) ∩ S).ncard = k},
        ∏ᶠ e ∈ E(G) \ T, (X e : MvPolynomial β R) := by
  classical
  simp only [symanzikU_eq_sum_prod, map_sum, finsum_isSpanningForest_finprod_sdiff_eq_sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  -- The monomial of `T` has weight the number of edges of `S` outside `T`.
  have hhom := isWeightedHomogeneous_prod_X_indicator (R := R) (E(G) \ T).toFinite.toFinset S
  rw [Finite.coe_toFinset] at hhom
  split_ifs with h
  · rw [← h, hhom.weightedHomogeneousComponent_same]
  · exact hhom.weightedHomogeneousComponent_ne _ (Ne.symm h)

/-- **Product of the restriction and the contraction.** `U_{G.restrict F} * U_{G / F}` is the sum
of the monomials of the spanning forests of `G` meeting `F` in a spanning forest of
`G.restrict F`: such a forest is the union of a spanning forest of `G.restrict F` and one of
`G / F`, and its monomial is the product of theirs. -/
theorem symanzikU_restrict_mul_symanzikU_contract [Finite E(G)] (F : Set β) :
    symanzikU R (G.restrict F) * symanzikU R (G.contract F) =
      ∑ᶠ T ∈ {T | G.IsSpanningForest T ∧ (G.restrict F).IsSpanningForest (T ∩ F)},
        ∏ᶠ e ∈ E(G) \ T, (X e : MvPolynomial β R) := by
  refine symanzikU_mul_symanzikU_eq_finsum (by rw [edgeSet_restrict]) (edgeSet_contract G F)
    fun T => ⟨fun hT => ⟨hT.1.subset_edgeSet, hT.2, hT.2.isSpanningForest_contract_iff.mpr
      ⟨by rw [sdiff_union_inter]; exact hT.1, disjoint_sdiff_left⟩⟩, fun ⟨_, hT₁, hT₂⟩ => ?_⟩
  -- `T` is the union of its parts outside and inside `F`.
  have hT := (hT₁.isSpanningForest_contract_iff.mp hT₂).1
  rw [sdiff_union_inter] at hT
  exact ⟨hT, hT₁⟩

/-- The components of the first Symanzik polynomial of weight above `(E(G) ∩ S).ncard`, for the
weight counting the variables of edges in `S`, vanish. -/
private theorem weightedHomogeneousComponent_symanzikU_eq_zero_of_ncard_lt [Finite E(G)]
    {S : Set β} {k : ℕ} (hk : (E(G) ∩ S).ncard < k) :
    weightedHomogeneousComponent (S.indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => absurd hT.2 (ne_of_lt ?_)
  exact (ncard_le_ncard (inter_subset_inter_left _ sdiff_subset) (toFinite _)).trans_lt hk

variable [Finite V(G)] [Finite E(G)]

/-- **Leading power under rescaling of an edge set.** Every monomial of the first Symanzik
polynomial of `G` contains at least `loopNumber (G.restrict F)` variables of edges of an edge set
`F`, for instance the edges of a subgraph: its components of lower weight, for the weight counting
those variables, vanish. -/
theorem weightedHomogeneousComponent_symanzikU_eq_zero_of_lt_loopNumber_restrict {F : Set β}
    {k : ℕ} (hk : k < loopNumber (G.restrict F)) :
    weightedHomogeneousComponent (F.indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => absurd hT.2 (ne_of_gt ?_)
  exact hk.trans_le (hT.1.loopNumber_restrict_le_ncard F)

/-- **Factorisation under rescaling of an edge set.** The part of the first Symanzik polynomial of
`G` with exactly `loopNumber (G.restrict F)` variables of edges of an edge set `F` is
`U_{G.restrict F} * U_{G / F}`. -/
theorem weightedHomogeneousComponent_loopNumber_restrict_symanzikU (F : Set β) :
    weightedHomogeneousComponent (F.indicator 1) (loopNumber (G.restrict F)) (symanzikU R G) =
      symanzikU R (G.restrict F) * symanzikU R (G.contract F) := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum, symanzikU_restrict_mul_symanzikU_contract]
  exact finsum_mem_congr (ext fun T => and_congr_right fun hT =>
    hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff F) fun _ _ => rfl

/-- **Leading power under rescaling of the complement of an edge set.** Every monomial of the first
Symanzik polynomial of `G` contains at most `loopNumber (G / F)` variables of edges outside an
edge set `F`, for instance the edges of a subgraph: its components of higher weight, for the
weight counting those variables, vanish. -/
theorem weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_loopNumber_contract_lt
    {F : Set β} {k : ℕ} (hk : loopNumber (G.contract F) < k) :
    weightedHomogeneousComponent (Fᶜ.indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => ?_
  have hsum := hT.1.ncard_sdiff_inter_compl_add_ncard_sdiff_inter F
  have hL := hT.1.loopNumber_restrict_le_ncard F
  have := hT.2
  omega

/-- **Factorisation under rescaling of the complement of an edge set.** The part of the first
Symanzik polynomial of `G` with exactly `loopNumber (G / F)` variables of edges outside an edge
set `F` is `U_{G.restrict F} * U_{G / F}`. -/
theorem weightedHomogeneousComponent_compl_loopNumber_contract_symanzikU (F : Set β) :
    weightedHomogeneousComponent (Fᶜ.indicator 1) (loopNumber (G.contract F)) (symanzikU R G) =
      symanzikU R (G.restrict F) * symanzikU R (G.contract F) := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum, symanzikU_restrict_mul_symanzikU_contract]
  refine finsum_mem_congr (ext fun T => and_congr_right fun hT => ?_) fun _ _ => rfl
  rw [← hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff]
  have hsum := hT.ncard_sdiff_inter_compl_add_ncard_sdiff_inter F
  omega

/-- **Rescaling an edge set.** Rescaling the parameters `x` of the edges in `F` by `c`,
`x e ↦ c * x e` for `e ∈ F`, turns the value of the first Symanzik polynomial of `G` into
`c ^ L * (U_{G.restrict F}(x) * U_{G / F}(x) + c * R)` with `L = loopNumber (G.restrict F)`,
where `R` collects the values of the components with more than `L` variables of edges in `F`,
each weighted by the excess power of `c`. Taking `x = X` gives the identity of polynomials. -/
theorem aeval_pow_indicator_mul_symanzikU {A : Type*} [CommSemiring A] [Algebra R A]
    (F : Set β) (c : A) (x : β → A) :
    aeval (fun e => c ^ (F.indicator 1 : β → ℕ) e * x e) (symanzikU R G) =
      c ^ loopNumber (G.restrict F) *
        (aeval x (symanzikU R (G.restrict F)) * aeval x (symanzikU R (G.contract F)) +
          c * ∑ m ∈ Finset.range (E(G) ∩ F).ncard, c ^ m * aeval x
            (weightedHomogeneousComponent (F.indicator 1) (loopNumber (G.restrict F) + 1 + m)
              (symanzikU R G))) := by
  set w : β → ℕ := F.indicator 1
  set L := loopNumber (G.restrict F)
  -- Split `U_G` into its components below `L`, at `L`, and above `L`.
  have hsum := sum_range_weightedHomogeneousComponent (n := L + 1 + (E(G) ∩ F).ncard) (w := w)
    (φ := symanzikU R G) fun k hk =>
      weightedHomogeneousComponent_symanzikU_eq_zero_of_ncard_lt (by omega)
  rw [Finset.sum_range_add, Finset.sum_range_succ] at hsum
  -- The components below `L` vanish.
  have hlow : ∑ k ∈ Finset.range L, weightedHomogeneousComponent w k (symanzikU R G) = 0 :=
    Finset.sum_eq_zero fun k hk =>
      weightedHomogeneousComponent_symanzikU_eq_zero_of_lt_loopNumber_restrict
        (Finset.mem_range.mp hk)
  rw [hlow, zero_add] at hsum
  -- Each component of weight `k` picks up `c ^ k` under the rescaling.
  have hscale (k : ℕ) := (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) k
    (symanzikU R G)).aeval_pow_mul c x
  conv_lhs => rw [← hsum]
  simp only [map_add, map_sum, hscale]
  -- The component at `L` is `U_{G.restrict F} * U_{G / F}`.
  rw [weightedHomogeneousComponent_loopNumber_restrict_symanzikU F, map_mul, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => by ring)

/-- **Rescaling a subgraph.** Rescaling the parameters `x` of the edges of a subgraph `H` by `c`,
`x e ↦ c * x e` for `e ∈ E(H)`, turns the value of the first Symanzik polynomial of `G` into
`c ^ loopNumber H * (U_H(x) * U_{G / H}(x) + c * R)`, where `R` collects the values of the
components with more than `loopNumber H` variables of edges of `H`, each weighted by the excess
power of `c`. This is `aeval_pow_indicator_mul_symanzikU` for `F = E(H)`. -/
theorem aeval_pow_indicator_edgeSet_mul_symanzikU {A : Type*} [CommSemiring A] [Algebra R A]
    (hle : H ≤ G) (c : A) (x : β → A) :
    aeval (fun e => c ^ (E(H).indicator 1 : β → ℕ) e * x e) (symanzikU R G) =
      c ^ loopNumber H * (aeval x (symanzikU R H) * aeval x (symanzikU R (G.contract E(H))) +
        c * ∑ m ∈ Finset.range E(H).ncard,
          c ^ m * aeval x (weightedHomogeneousComponent (E(H).indicator 1) (loopNumber H + 1 + m)
            (symanzikU R G))) := by
  have h := aeval_pow_indicator_mul_symanzikU (R := R) (G := G) E(H) c x
  rwa [symanzikU_restrict_edgeSet hle, loopNumber_restrict_edgeSet hle,
    inter_eq_right.mpr hle.edgeSet_mono] at h

/-- **Rescaling the complement of an edge set.** Rescaling the parameters `x` of the edges outside
an edge set `F` by `c`, `x e ↦ c * x e` for `e ∉ F`, turns the value of the first Symanzik
polynomial of `G` into a sum of the powers of `c` up to `c ^ loopNumber (G / F)`, whose
coefficient is `U_{G.restrict F}(x) * U_{G / F}(x)`. Taking `x = X` gives the identity of
polynomials. -/
theorem aeval_pow_indicator_compl_mul_symanzikU {A : Type*} [CommSemiring A] [Algebra R A]
    (F : Set β) (c : A) (x : β → A) :
    aeval (fun e => c ^ (Fᶜ.indicator 1 : β → ℕ) e * x e) (symanzikU R G) =
      ∑ k ∈ Finset.range (loopNumber (G.contract F)),
          c ^ k * aeval x (weightedHomogeneousComponent (Fᶜ.indicator 1) k (symanzikU R G)) +
        c ^ loopNumber (G.contract F) *
          (aeval x (symanzikU R (G.restrict F)) * aeval x (symanzikU R (G.contract F))) := by
  -- The components above `loopNumber (G / F)` vanish.
  have hsum := sum_range_weightedHomogeneousComponent (n := loopNumber (G.contract F) + 1)
    (w := Fᶜ.indicator 1) (φ := symanzikU R G) fun k hk =>
      weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_loopNumber_contract_lt (by omega)
  conv_lhs => rw [← hsum]
  -- Each component of weight `k` picks up `c ^ k` under the rescaling.
  simp only [map_sum, (weightedHomogeneousComponent_isWeightedHomogeneous _ _).aeval_pow_mul]
  rw [Finset.sum_range_succ, weightedHomogeneousComponent_compl_loopNumber_contract_symanzikU F,
    map_mul]

/-- For a graph with finitely many vertices and edges, rescaling along a family of edge sets
extracts the loop-number monomial. The constant term of the quotient in the rescaling variables
is the sum of the omitted-edge monomials of the forests that span every restriction in the
family. This sum is empty if no spanning forest spans every restriction. The remainder `P` has
zero constant term. Taking `x = X` retains the edge variables as polynomial coefficients, and
taking a nested family gives simultaneous subgraph rescaling. -/
theorem exists_eval_symanzikU_rescalingFactor_eq_mul
    {ι : Type*} [Fintype ι] (F : ι → Set β) (x : β → R) :
    ∃ P : MvPolynomial ι R, constantCoeff P = 0 ∧
      ∀ {A : Type*} [CommSemiring A] (f : R →+* A) (t : ι → A),
        eval (fun e => f (x e) * rescalingFactor F t e) (symanzikU A G) =
          (∏ j, t j ^ loopNumber (G.restrict (F j))) *
            (f (∑ᶠ T ∈ {T | G.IsSpanningForest T ∧
                ∀ j, (G.restrict (F j)).IsSpanningForest (T ∩ F j)},
              ∏ᶠ e ∈ E(G) \ T, x e) + eval₂ f t P) := by
  classical
  let forests := (finite_setOf_isSpanningForest (G := G)).toFinset
  let adapted (T : Set β) := ∀ j, (G.restrict (F j)).IsSpanningForest (T ∩ F j)
  let edges (T : Set β) := (E(G) \ T).toFinite.toFinset
  let original (T : Set β) := ∏ e ∈ edges T, x e
  let loops : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => loopNumber (G.restrict (F j))
  let degree (T : Set β) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j => ((E(G) \ T) ∩ F j).ncard
  have hmem {T : Set β} : T ∈ forests ↔ G.IsSpanningForest T := by simp [forests]
  have hbound (T : Set β) (hT : T ∈ forests) : loops ≤ degree T := by
    refine Finsupp.le_def.mpr fun j => ?_
    simpa only [loops, degree, Finsupp.coe_equivFunOnFinite_symm] using
      (hmem.mp hT).loopNumber_restrict_le_ncard (F j)
  have hfilter : forests.filter (fun T => degree T = loops) = forests.filter adapted := by
    refine Finset.filter_congr fun T hT => ?_
    rw [Finsupp.ext_iff]
    simpa only [loops, degree, adapted, Finsupp.coe_equivFunOnFinite_symm] using
      forall_congr' (fun j => (hmem.mp hT).ncard_sdiff_inter_eq_loopNumber_restrict_iff (F j))
  have hdiv : monomial loops 1 ∣ ∑ T ∈ forests, monomial (degree T) (original T) :=
    Finset.dvd_sum fun T hT => monomial_dvd_monomial.mpr ⟨Or.inr (hbound T hT), one_dvd _⟩
  have hcoeff : (∑ T ∈ forests, monomial (degree T) (original T)).coeff loops =
      ∑ T ∈ forests with degree T = loops, original T := by
    simp only [coeff_sum, coeff_monomial, Finset.sum_filter, eq_comm (a := loops)]
  obtain ⟨P, hP, hfactor⟩ := exists_eq_monomial_mul_C_coeff_add _ hdiv
  refine ⟨P, hP, ?_⟩
  intro A _ f t
  let scale (e : β) := f (x e) * rescalingFactor F t e
  have heval (d : ι → ℕ) (c : R) :
      eval₂ f t (monomial (Finsupp.equivFunOnFinite.symm d) c) = f c * ∏ j, t j ^ d j := by
    simp only [eval₂_monomial, Finsupp.prod_pow, Finsupp.coe_equivFunOnFinite_symm]
  have heval_prod (s : Finset β) :
      eval scale (∏ e ∈ s, X e) = f (∏ e ∈ s, x e) * ∏ j, t j ^ ((s : Set β) ∩ F j).ncard := by
    simp only [map_prod, eval_X, scale, Finset.prod_mul_distrib, prod_rescalingFactor]
  have hvalue (T : Set β) :
      eval scale (∏ e ∈ edges T, X e) = eval₂ f t (monomial (degree T) (original T)) := by
    have hedges : (edges T : Set β) = E(G) \ T := Set.Finite.coe_toFinset _
    rw [heval_prod, hedges]
    simp only [degree, heval, original]
  calc
    eval scale (symanzikU A G) = ∑ T ∈ forests, eval₂ f t (monomial (degree T) (original T)) := by
      rw [symanzikU_eq_sum_prod, map_sum]
      exact Finset.sum_congr rfl fun T _ => hvalue T
    _ = eval₂ f t (monomial loops 1 * (C (∑ T ∈ forests with adapted T, original T) + P)) := by
      rw [← eval₂_sum, hfactor, hcoeff, hfilter]
    _ = _ := by
      rw [finsum_isSpanningForest_finprod_sdiff_eq_sum_filter]
      simp only [eval₂_mul, eval₂_add, eval₂_C, loops, heval, map_one, one_mul]
      rfl

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
