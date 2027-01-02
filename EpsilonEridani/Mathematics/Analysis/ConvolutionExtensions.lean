/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration of functions of a difference on product measures

For a right-invariant measure `μ` and a measure `ν` on an additive group, a function `g`
`μ`-integrable on `S` gives, through the difference `u - v`, a function `(u, v) ↦ g (u - v)`
integrable on `s × t` for `μ` on `s` and `ν` on `t` whenever `s - t ⊆ S` and `ν t` is finite. It
is the convolution integrand of the constant `1` on `t` with `g` cut off to `S`
(`MeasureTheory.Integrable.convolution_integrand`), restricted to `s × t`. On `ℝ` with
`s = [a, b]` and `t = [c, d]`, the set `S` is `[a - d, b - c]` (`Set.Icc_sub_Icc_subset`).

## Main statements

* `MeasureTheory.IntegrableOn.integrable_comp_sub_prod`: `(u, v) ↦ g (u - v)` is integrable on
  `s × t` (for `μ` on `s` and `ν` on `t`) when `g` is `μ`-integrable on `S ⊇ s - t` and
  `ν t < ∞`.
* `MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc`: `(u, v) ↦ g (u - v)` is integrable on
  `[a, b] × [c, d]` when `g` is integrable on `[a - d, b - c]`.
* `MeasureTheory.integral_prod_bilin_comp_sub`: on s-finite measures `μ` and `ν`, with `μ`
  right invariant, the integral of `(u, v) ↦ L (f v) (g (u - v))` on `μ.prod ν` is the pairing
  of the integrals of `f` against `ν` and `g` against `μ`, when both inputs are integrable.
-/

public section

open MeasureTheory Set
open scoped Pointwise

/-- For a right-invariant measure `μ` and a measure `ν` on an additive group, a function
`g` `μ`-integrable on a `μ`-null-measurable set `S` gives a function `(u, v) ↦ g (u - v)`
integrable on `s × t` for `μ` on `s` and `ν` on `t`, for `s` null-measurable for `μ` and `t`
null-measurable for `ν`, with `s - t ⊆ S` and `ν t ≠ ∞`. -/
theorem MeasureTheory.IntegrableOn.integrable_comp_sub_prod {G E : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] [NormedAddCommGroup E]
    {μ ν : Measure G} [SFinite μ] [μ.IsAddRightInvariant] {g : G → E}
    {s t S : Set G} (hg : IntegrableOn g S μ) (hS : NullMeasurableSet S μ)
    (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t ν) (htν : ν t ≠ ⊤) (hst : s - t ⊆ S) :
    Integrable (fun p : G × G => g (p.1 - p.2)) ((μ.restrict s).prod (ν.restrict t)) := by
  have : IsFiniteMeasure (ν.restrict t) := isFiniteMeasure_restrict.2 htν
  have hg' : Integrable (S.indicator g) μ := (integrable_indicator_iff₀ hS).2 hg
  -- The norm of `g` cut off to `S`, along `u - v`, is the convolution integrand of `1` on `t`
  -- with that norm.
  have h₁ : Integrable (fun _ : G => (1 : ℝ)) (ν.restrict t) := integrableOn_const htν
  have hn := h₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg'.norm
  simp only [ContinuousLinearMap.mul_apply', one_mul] at hn
  have h := ((integrable_norm_iff (hg'.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_of_right_invariant μ _))).1 hn).restrict (s := s ×ˢ univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem₀ hs),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem₀ ht)] with p h₁ h₂
  exact indicator_of_mem (hst (sub_mem_sub h₁ h₂)) _

/-- A function `g` integrable on `[a - d, b - c]` gives a function `(u, v) ↦ g (u - v)` integrable
on the rectangle `[a, b] × [c, d]`. -/
theorem MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc (a - d) (b - c))) :
    Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) :=
  hg.integrable_comp_sub_prod measurableSet_Icc.nullMeasurableSet
    measurableSet_Icc.nullMeasurableSet measurableSet_Icc.nullMeasurableSet
    measure_Icc_lt_top.ne (Icc_sub_Icc_subset a b c d)

/-- For s-finite measures `μ` and `ν` with `μ` right invariant, integrating the bilinear kernel
`(u, v) ↦ L (f v) (g (u - v))` against `μ.prod ν` gives the pairing of the two integrals,
provided `f` is integrable against `ν` and `g` against `μ`. Mathlib's
`MeasureTheory.Integrable.convolution_integrand` gives product integrability, and
`MeasureTheory.integral_convolution` evaluates the iterated integral. -/
theorem MeasureTheory.integral_prod_bilin_comp_sub {G E E' F 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ ν : Measure G} [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] (L : E →L[𝕜] E' →L[𝕜] F)
    {f : G → E} {g : G → E'} (hf : Integrable f ν) (hg : Integrable g μ) :
    (∫ p : G × G, L (f p.2) (g (p.1 - p.2)) ∂(μ.prod ν)) =
      L (∫ y, f y ∂ν) (∫ x, g x ∂μ) := by
  simpa only [convolution_def] using
    (integral_prod _ (hf.convolution_integrand L hg)).trans (integral_convolution L hf hg)
