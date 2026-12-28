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

/-- Pulling back by a local analytic isomorphism preserves the meromorphic order. -/
theorem mmeromorphicOrderAt_comp_of_contMDiffAt (f : N → E) {e : OpenPartialHomeomorph M N}
    {x : M} (hx : x ∈ e.source) (he : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e x)
    (he' : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm (e x)) :
    mmeromorphicOrderAt 𝕜 (f ∘ e) x = mmeromorphicOrderAt 𝕜 f (e x) := by
  by_cases hf : MMeromorphicAt 𝕜 f (e x)
  · let a := chartAt 𝕜 x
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
      have h := he'.analyticAt_chart_comp
      rw [e.left_inv hx] at h
      exact h
    have hne : deriv G (a x) ≠ 0 := by
      have hid : G.symm ∘ G =ᶠ[𝓝 (a x)] id := G.eventually_left_inverse hxG
      have hd := hid.deriv_eq
      rw [deriv_comp _ hG'.differentiableAt hG.differentiableAt, deriv_id] at hd
      intro h
      simp [h] at hd
    have heq : (f ∘ e) ∘ a.symm =ᶠ[𝓝 (a x)] (f ∘ b.symm) ∘ G := by
      filter_upwards [G.open_source.mem_nhds hxG] with z hz
      exact congrArg f (b.left_inv hz.2).symm
    have hf' : MeromorphicAt (f ∘ b.symm) (G (a x)) := by rwa [hGx]
    have hord := hG.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hne
    change meromorphicOrderAt ((f ∘ e) ∘ a.symm) (a x) =
      meromorphicOrderAt (f ∘ b.symm) (b (e x))
    rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
      hf'.meromorphicOrderAt_comp hG, hord, hGx]
    · simp
    · simp [eventuallyConst_iff_analyticOrderAt_sub_eq_top, hord]
  · have hn : ¬ MMeromorphicAt 𝕜 (f ∘ e) x := by
      intro h
      have h' : MMeromorphicAt 𝕜 (f ∘ e) (e.symm (e x)) := by rwa [e.left_inv hx]
      apply hf
      apply (h'.comp_contMDiffAt he').congr_nhds
      filter_upwards [e.eventually_right_inverse (e.map_source hx)] with y hy
      exact congrArg f hy
    exact (meromorphicOrderAt_of_not_meromorphicAt hn).trans
      (meromorphicOrderAt_of_not_meromorphicAt hf).symm

/-- The order at a point may be computed in any compatible analytic chart. -/
theorem mmeromorphicOrderAt_eq_of_mem_maximalAtlas (f : M → E)
    {e : OpenPartialHomeomorph M 𝕜} {x : M}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M) (hx : x ∈ e.source) :
    mmeromorphicOrderAt 𝕜 f x = meromorphicOrderAt (f ∘ e.symm) (e x) := by
  have h := mmeromorphicOrderAt_comp_of_contMDiffAt (e := e.symm) f (e.map_source hx)
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))
    (contMDiffAt_of_mem_maximalAtlas he (e.map_target (e.map_source hx)))
  rw [e.left_inv hx] at h
  exact h.symm
