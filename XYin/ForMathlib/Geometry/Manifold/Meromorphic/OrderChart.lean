/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Composition

/-!
# Invariance of the meromorphic order under changes of coordinates

An analytic local isomorphism has a nonzero derivative in local coordinates. Using its given
analytic inverse avoids any completeness or characteristic restriction on the base field.
-/

public section

open Filter
open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace 𝕜 N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

-- The given inverse supplies both the nonzero derivative and the converse to pullback.
private theorem meromorphicOrderAt_comp_of_analyticAt_symm_aux (f : 𝕜 → E)
    {e : OpenPartialHomeomorph 𝕜 𝕜} {x : 𝕜} (hx : x ∈ e.source) (he : AnalyticAt 𝕜 e x)
    (he' : AnalyticAt 𝕜 e.symm (e x)) :
    meromorphicOrderAt (f ∘ e) x = meromorphicOrderAt f (e x) := by
  by_cases hf : MeromorphicAt f (e x)
  · have hid : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
    have hd := hid.deriv_eq
    rw [deriv_comp _ he'.differentiableAt he.differentiableAt, deriv_id] at hd
    have hord := he.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (right_ne_zero_of_mul_eq_one hd)
    rw [hf.meromorphicOrderAt_comp he, hord] <;>
      simp [eventuallyConst_iff_analyticOrderAt_sub_eq_top, hord]
  · rw [meromorphicOrderAt_of_not_meromorphicAt hf, meromorphicOrderAt_of_not_meromorphicAt]
    intro h
    have h' : MeromorphicAt (f ∘ e) (e.symm (e x)) := by rwa [e.left_inv hx]
    apply hf
    exact (h'.comp_analyticAt he').congr <|
      (e.eventually_right_inverse' hx).filter_mono nhdsWithin_le_nhds |>.mono fun _ hy ↦
        congrArg f hy

/-- Pulling back by a local analytic isomorphism preserves the meromorphic order. -/
theorem mmeromorphicOrderAt_comp_of_contMDiffAt (f : N → E) {e : OpenPartialHomeomorph M N} {x : M}
    (hx : x ∈ e.source) (he : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e x)
    (he' : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm (e x)) :
    mmeromorphicOrderAt 𝕜 (f ∘ e) x = mmeromorphicOrderAt 𝕜 f (e x) := by
  let a := chartAt 𝕜 x
  let b := chartAt 𝕜 (e x)
  have ha : x ∈ a.source := mem_chart_source 𝕜 x
  have hb : e x ∈ b.source := mem_chart_source 𝕜 (e x)
  let G := (a.symm.trans e).trans b
  have hxG : a x ∈ G.source := by
    change (a x ∈ a.target ∧ a.symm (a x) ∈ e.source) ∧ e (a.symm (a x)) ∈ b.source
    rw [a.left_inv ha]
    exact ⟨⟨a.map_source ha, hx⟩, hb⟩
  have hGx : G (a x) = b (e x) := by simp [G, a.left_inv ha]
  have hG : AnalyticAt 𝕜 G (a x) := he.analyticAt_chart_comp
  have hG' : AnalyticAt 𝕜 G.symm (G (a x)) := by
    rw [hGx]
    simpa only [e.left_inv hx] using! he'.analyticAt_chart_comp
  have heq : (f ∘ e) ∘ a.symm =ᶠ[𝓝 (a x)] (f ∘ b.symm) ∘ G :=
    (G.open_source.eventually_mem hxG).mono fun _ hz ↦ congrArg f (b.left_inv hz.2).symm
  change meromorphicOrderAt ((f ∘ e) ∘ a.symm) (a x) = meromorphicOrderAt (f ∘ b.symm) (b (e x))
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_comp_of_analyticAt_symm_aux _ hxG hG hG', hGx]

/-- The order at a point may be computed in any compatible analytic chart. -/
theorem mmeromorphicOrderAt_eq_of_mem_maximalAtlas (f : M → E) {e : OpenPartialHomeomorph M 𝕜}
    {x : M} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M) (hx : x ∈ e.source) :
    mmeromorphicOrderAt 𝕜 f x = meromorphicOrderAt (f ∘ e.symm) (e x) := by
  have h := mmeromorphicOrderAt_comp_of_contMDiffAt (e := e.symm) f (e.map_source hx)
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))
    (contMDiffAt_of_mem_maximalAtlas he (e.map_target (e.map_source hx)))
  rw [e.left_inv hx] at h
  exact h.symm
