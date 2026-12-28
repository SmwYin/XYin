/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.NormalForm

/-!
# Analytic changes of variables for meromorphic functions

Both meromorphic predicates are preserved by precomposition with an analytic map between
one-dimensional manifolds. In particular, they can be tested in any chart of the analytic
maximal atlas. The charted spaces need no compatibility hypothesis for the local pullback
statement in the preferred coordinates.
-/

public section

open Filter Set
open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace 𝕜 N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Pullback

variable {f : N → E} {g : M → N} {x : M}

/-- The preferred coordinate expression of an analytic map is analytic. -/
theorem ContMDiffAt.analyticAt_chart_comp (hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) :
    AnalyticAt 𝕜 (chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm) (chartAt 𝕜 x x) := by
  have hd := (contMDiffAt_iff.mp hg).2
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hd
  exact hd.analyticAt

omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] in
/-- In a neighbourhood of the chart centre, the target chart cancels its inverse. -/
private theorem chart_comp_eventuallyEq (f : N → E) (hg : ContinuousAt g x) :
    (f ∘ (chartAt 𝕜 (g x)).symm) ∘ (chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm)
      =ᶠ[𝓝 (chartAt 𝕜 x x)] (f ∘ g) ∘ (chartAt 𝕜 x).symm := by
  let e := chartAt 𝕜 x
  have he : x ∈ e.source := mem_chart_source 𝕜 x
  have ht : Tendsto (g ∘ e.symm) (𝓝 (e x)) (𝓝 (g x)) :=
    hg.tendsto.comp (by simpa only [e.left_inv he] using
      (e.symm.continuousAt (e.map_source he)).tendsto)
  filter_upwards [ht.eventually ((chartAt 𝕜 (g x)).eventually_left_inverse
    (mem_chart_source 𝕜 (g x)))] with z hz
  exact congrArg f hz

/-- Pull back a meromorphic function along an analytic map. -/
theorem MMeromorphicAt.comp_contMDiffAt (hf : MMeromorphicAt 𝕜 f (g x))
    (hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) : MMeromorphicAt 𝕜 (f ∘ g) x := by
  have hf' : MeromorphicAt (f ∘ (chartAt 𝕜 (g x)).symm)
      ((chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm) (chartAt 𝕜 x x)) := by
    simp only [Function.comp_apply, (chartAt 𝕜 x).left_inv (mem_chart_source 𝕜 x)]
    exact hf
  exact (hf'.comp_analyticAt hg.analyticAt_chart_comp).congr
    ((chart_comp_eventuallyEq f hg.continuousAt).filter_mono nhdsWithin_le_nhds)

/-- Analytic pullback preserves the normal form, including at a ramification point. -/
theorem MMeromorphicNFAt.comp_contMDiffAt (hf : MMeromorphicNFAt 𝕜 f (g x))
    (hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) : MMeromorphicNFAt 𝕜 (f ∘ g) x := by
  have hf' : MeromorphicNFAt (f ∘ (chartAt 𝕜 (g x)).symm)
      ((chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm) (chartAt 𝕜 x x)) := by
    simp only [Function.comp_apply, (chartAt 𝕜 x).left_inv (mem_chart_source 𝕜 x)]
    exact hf
  exact (meromorphicNFAt_congr (chart_comp_eventuallyEq f hg.continuousAt)).mp
    (hf'.comp_analyticAt hg.analyticAt_chart_comp)

theorem MMeromorphic.comp_contMDiff (hf : MMeromorphic 𝕜 f)
    (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) : MMeromorphic 𝕜 (f ∘ g) :=
  fun x ↦ (hf (g x)).comp_contMDiffAt (hg x)

theorem MMeromorphicNF.comp_contMDiff (hf : MMeromorphicNF 𝕜 f)
    (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) : MMeromorphicNF 𝕜 (f ∘ g) :=
  fun x ↦ (hf (g x)).comp_contMDiffAt (hg x)

theorem MMeromorphicOn.comp_contMDiff {s : Set M} {t : Set N} (hf : MMeromorphicOn 𝕜 f t)
    (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) (hgt : MapsTo g s t) : MMeromorphicOn 𝕜 (f ∘ g) s :=
  fun x hx ↦ (hf (g x) (hgt hx)).comp_contMDiffAt (hg x)

theorem MMeromorphicNFOn.comp_contMDiff {s : Set M} {t : Set N} (hf : MMeromorphicNFOn 𝕜 f t)
    (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) (hgt : MapsTo g s t) : MMeromorphicNFOn 𝕜 (f ∘ g) s :=
  fun x hx ↦ (hf (g x) (hgt hx)).comp_contMDiffAt (hg x)

end Pullback

section Charts

variable {f : M → E} {x : M} {e : OpenPartialHomeomorph M 𝕜}

/-- Meromorphy can be tested in any local analytic coordinate. -/
theorem MMeromorphicAt.iff_of_contMDiffAt (hx : x ∈ e.source)
    (he : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e x)
    (he' : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm (e x)) :
    MMeromorphicAt 𝕜 f x ↔ MeromorphicAt (f ∘ e.symm) (e x) := by
  constructor
  · intro hf
    have h : MMeromorphicAt 𝕜 f (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h.comp_contMDiffAt he'
  · intro hf
    have h : MMeromorphicAt 𝕜 (f ∘ e.symm) (e x) := hf
    apply (h.comp_contMDiffAt he).congr_nhds
    filter_upwards [e.eventually_left_inverse hx] with y hy
    exact congrArg f hy

/-- Normal form can be tested in any local analytic coordinate. -/
theorem MMeromorphicNFAt.iff_of_contMDiffAt (hx : x ∈ e.source)
    (he : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e x)
    (he' : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm (e x)) :
    MMeromorphicNFAt 𝕜 f x ↔ MeromorphicNFAt (f ∘ e.symm) (e x) := by
  constructor
  · intro hf
    have h : MMeromorphicNFAt 𝕜 f (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h.comp_contMDiffAt he'
  · intro hf
    have h : MMeromorphicNFAt 𝕜 (f ∘ e.symm) (e x) := hf
    apply (h.comp_contMDiffAt he).congr
    filter_upwards [e.eventually_left_inverse hx] with y hy
    exact congrArg f hy

theorem MMeromorphicAt.iff_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M) (hx : x ∈ e.source) :
    MMeromorphicAt 𝕜 f x ↔ MeromorphicAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (contMDiffAt_of_mem_maximalAtlas he hx)
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))

theorem MMeromorphicNFAt.iff_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M) (hx : x ∈ e.source) :
    MMeromorphicNFAt 𝕜 f x ↔ MeromorphicNFAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (contMDiffAt_of_mem_maximalAtlas he hx)
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))

end Charts

section Regularity

variable {f : M → E} {x : M}

/-- In the preferred chart, an analytic vector-valued map is analytic over the base field. -/
theorem ContMDiffAt.analyticAt_comp_chart_symm (hf : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x) :
    AnalyticAt 𝕜 (f ∘ (chartAt 𝕜 x).symm) (chartAt 𝕜 x x) := by
  rw [contMDiffAt_iff_source] at hf
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] at hf
  exact hf.analyticAt

theorem ContMDiffAt.mmeromorphicNFAt (hf : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x) :
    MMeromorphicNFAt 𝕜 f x :=
  hf.analyticAt_comp_chart_symm.meromorphicNFAt

theorem ContMDiffAt.mmeromorphicAt (hf : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x) :
    MMeromorphicAt 𝕜 f x :=
  hf.mmeromorphicNFAt.mmeromorphicAt

theorem ContMDiff.mmeromorphicNF (hf : ContMDiff 𝓘(𝕜) 𝓘(𝕜, E) ω f) : MMeromorphicNF 𝕜 f :=
  fun x ↦ (hf x).mmeromorphicNFAt

theorem ContMDiff.mmeromorphic (hf : ContMDiff 𝓘(𝕜) 𝓘(𝕜, E) ω f) : MMeromorphic 𝕜 f :=
  hf.mmeromorphicNF.mmeromorphic

/-- For complete targets, absence of a pole gives analyticity as a map of manifolds. -/
theorem MMeromorphicNFAt.contMDiffAt_of_order_nonneg [CompleteSpace E]
    (hf : MMeromorphicNFAt 𝕜 f x) (ho : 0 ≤ mmeromorphicOrderAt 𝕜 f x) :
    ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x := by
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact ((MeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt hf).mp ho).contDiffAt

/-- Global analyticity is equivalent to normal form and absence of poles.
Testing every point in a chart avoids any completeness assumption on the target. -/
theorem contMDiff_iff_mmeromorphicNF [IsManifold 𝓘(𝕜) ω M] :
    ContMDiff 𝓘(𝕜) 𝓘(𝕜, E) ω f ↔ MMeromorphicNF 𝕜 f ∧ ∀ x, 0 ≤ mmeromorphicOrderAt 𝕜 f x := by
  constructor
  · intro hf
    exact ⟨hf.mmeromorphicNF, fun x ↦ (hf x).analyticAt_comp_chart_symm.meromorphicOrderAt_nonneg⟩
  rintro ⟨hf, ho⟩ x
  let e := chartAt 𝕜 x
  have ha : AnalyticOnNhd 𝕜 (f ∘ e.symm) e.target := by
    intro z hz
    let y := e.symm z
    have hc : AnalyticAt 𝕜 (chartAt 𝕜 y ∘ e.symm) z :=
      ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(𝕜)) (n := ω)
        (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source 𝕜 y)).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas x) hz)).contDiffAt.analyticAt
    have hfy : AnalyticAt 𝕜 (f ∘ (chartAt 𝕜 y).symm) (chartAt 𝕜 y y) :=
      (MeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt (hf y)).mp (ho y)
    apply (hfy.comp (x := z) (f := chartAt 𝕜 y ∘ e.symm) hc).congr
    filter_upwards [(e.symm.continuousAt hz).tendsto.eventually
      ((chartAt 𝕜 y).eventually_left_inverse (mem_chart_source 𝕜 y))] with w hw
    exact congrArg f hw
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact (ha.contDiffOn e.open_target.uniqueDiffOn).contDiffAt
    (e.open_target.mem_nhds (e.map_source (mem_chart_source 𝕜 x)))

end Regularity
