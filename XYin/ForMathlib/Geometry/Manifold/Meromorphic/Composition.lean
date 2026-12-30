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
theorem ContMDiffAt.analyticAt_chart_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] {g : M → N} {x : M}
    (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) ω g x) :
    AnalyticAt 𝕜 (chartAt F (g x) ∘ g ∘ (chartAt E x).symm) (chartAt E x x) := by
  have hd := (contMDiffAt_iff.mp hg).2
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hd
  exact hd.analyticAt

/- In a neighborhood of the chart center, the target chart cancels its inverse. -/
private theorem chart_comp_eventuallyEq_aux {α : Type*} (f : N → α) (hg : ContinuousAt g x) :
    (f ∘ (chartAt 𝕜 (g x)).symm) ∘ (chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm)
      =ᶠ[𝓝 (chartAt 𝕜 x x)] (f ∘ g) ∘ (chartAt 𝕜 x).symm := by
  have ht := hg.tendsto.comp ((chartAt 𝕜 x).tendsto_symm (mem_chart_source 𝕜 x))
  exact (ht.eventually ((chartAt 𝕜 (g x)).eventually_left_inverse
    (mem_chart_source 𝕜 (g x)))).mono fun _ h ↦ congrArg f h

/-- Pull back a meromorphic function along an analytic map. -/
theorem MMeromorphicAt.comp_contMDiffAt (hf : MMeromorphicAt 𝕜 f (g x))
    (hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) : MMeromorphicAt 𝕜 (f ∘ g) x := by
  have hf' : MeromorphicAt (f ∘ (chartAt 𝕜 (g x)).symm)
      ((chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm) (chartAt 𝕜 x x)) := by
    simpa [MMeromorphicAt] using hf
  exact (hf'.comp_analyticAt hg.analyticAt_chart_comp).congr
    ((chart_comp_eventuallyEq_aux f hg.continuousAt).filter_mono nhdsWithin_le_nhds)

/-- Analytic pullback preserves the normal form, including at a ramification point. -/
theorem MMeromorphicNFAt.comp_contMDiffAt (hf : MMeromorphicNFAt 𝕜 f (g x))
    (hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) : MMeromorphicNFAt 𝕜 (f ∘ g) x := by
  have hf' : MeromorphicNFAt (f ∘ (chartAt 𝕜 (g x)).symm)
      ((chartAt 𝕜 (g x) ∘ g ∘ (chartAt 𝕜 x).symm) (chartAt 𝕜 x x)) := by
    simpa [MMeromorphicNFAt] using hf
  exact (meromorphicNFAt_congr (chart_comp_eventuallyEq_aux f hg.continuousAt)).mp
    (hf'.comp_analyticAt hg.analyticAt_chart_comp)

/-- Pull back a globally meromorphic function along an analytic map. -/
theorem MMeromorphic.comp_contMDiff (hf : MMeromorphic 𝕜 f) (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) :
    MMeromorphic 𝕜 (f ∘ g) :=
  fun x ↦ (hf (g x)).comp_contMDiffAt (hg x)

/-- Analytic pullback preserves normal form at every point of the source. -/
theorem MMeromorphicNF.comp_contMDiff (hf : MMeromorphicNF 𝕜 f) (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) :
    MMeromorphicNF 𝕜 (f ∘ g) :=
  fun x ↦ (hf (g x)).comp_contMDiffAt (hg x)

variable {s : Set M} {t : Set N}

/-- Pull back meromorphy on `t` along a map analytic at each point of `s` mapping `s` into `t`. -/
theorem MMeromorphicOn.comp_contMDiffAt (hf : MMeromorphicOn 𝕜 f t)
    (hg : ∀ x ∈ s, ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) (hgt : MapsTo g s t) :
    MMeromorphicOn 𝕜 (f ∘ g) s :=
  fun x hx ↦ (hf (g x) (hgt hx)).comp_contMDiffAt (hg x hx)

/-- Pull back normal form on `t` along a map analytic at each point of `s` mapping `s` into `t`. -/
theorem MMeromorphicNFOn.comp_contMDiffAt (hf : MMeromorphicNFOn 𝕜 f t)
    (hg : ∀ x ∈ s, ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) (hgt : MapsTo g s t) :
    MMeromorphicNFOn 𝕜 (f ∘ g) s :=
  fun x hx ↦ (hf (g x) (hgt hx)).comp_contMDiffAt (hg x hx)

/-- An analytic map carrying `s` into `t` pulls back meromorphy on `t` to meromorphy on `s`. -/
theorem MMeromorphicOn.comp_contMDiff (hf : MMeromorphicOn 𝕜 f t)
    (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) (hgt : MapsTo g s t) : MMeromorphicOn 𝕜 (f ∘ g) s :=
  hf.comp_contMDiffAt (fun x _ ↦ hg x) hgt

/-- A function in normal form on `t` remains in normal form on `s` after analytic pullback. -/
theorem MMeromorphicNFOn.comp_contMDiff (hf : MMeromorphicNFOn 𝕜 f t)
    (hg : ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω g) (hgt : MapsTo g s t) : MMeromorphicNFOn 𝕜 (f ∘ g) s :=
  hf.comp_contMDiffAt (fun x _ ↦ hg x) hgt

end Pullback

section Charts

variable {f : M → E} {x : M} {e : OpenPartialHomeomorph M 𝕜}

/-- Meromorphy can be tested in any local analytic coordinate. -/
theorem MMeromorphicAt.iff_of_contMDiffAt (hx : x ∈ e.source) (he : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e x)
    (he' : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm (e x)) :
    MMeromorphicAt 𝕜 f x ↔ MeromorphicAt (f ∘ e.symm) (e x) := by
  constructor
  · intro hf
    have h : MMeromorphicAt 𝕜 f (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h.comp_contMDiffAt he'
  · intro hf
    have h : MMeromorphicAt 𝕜 (f ∘ e.symm) (e x) := hf
    exact (h.comp_contMDiffAt he).congr_nhds <|
      (e.eventually_left_inverse hx).mono fun _ hy ↦ congrArg f hy

/-- Normal form can be tested in any local analytic coordinate. -/
theorem MMeromorphicNFAt.iff_of_contMDiffAt (hx : x ∈ e.source) (he : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e x)
    (he' : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm (e x)) :
    MMeromorphicNFAt 𝕜 f x ↔ MeromorphicNFAt (f ∘ e.symm) (e x) := by
  constructor
  · intro hf
    have h : MMeromorphicNFAt 𝕜 f (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h.comp_contMDiffAt he'
  · intro hf
    have h : MMeromorphicNFAt 𝕜 (f ∘ e.symm) (e x) := hf
    exact (h.comp_contMDiffAt he).congr <|
      (e.eventually_left_inverse hx).mono fun _ hy ↦ congrArg f hy

/-- Any chart of the maximal analytic atlas can be used to test meromorphy at `x`. -/
theorem MMeromorphicAt.iff_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M)
    (hx : x ∈ e.source) : MMeromorphicAt 𝕜 f x ↔ MeromorphicAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (contMDiffAt_of_mem_maximalAtlas he hx)
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))

/-- Any chart of the maximal analytic atlas detects normal form, including the value at `x`. -/
theorem MMeromorphicNFAt.iff_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M)
    (hx : x ∈ e.source) : MMeromorphicNFAt 𝕜 f x ↔ MeromorphicNFAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (contMDiffAt_of_mem_maximalAtlas he hx)
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))

end Charts

section Regularity

variable {f : M → E} {x : M}

/-- In the preferred chart, an analytic vector-valued map is analytic over the base field. -/
theorem ContMDiffAt.analyticAt_comp_chart_symm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M] {f : M → E} {x : M}
    (hf : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, E) ω f x) :
    AnalyticAt 𝕜 (f ∘ (chartAt F x).symm) (chartAt F x x) :=
  hf.analyticAt_chart_comp

/-- Analyticity at `x` already supplies the value required by meromorphic normal form. -/
theorem ContMDiffAt.mmeromorphicNFAt (hf : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x) :
    MMeromorphicNFAt 𝕜 f x :=
  hf.analyticAt_comp_chart_symm.meromorphicNFAt

/-- A map analytic at a point is meromorphic there. -/
theorem ContMDiffAt.mmeromorphicAt (hf : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x) : MMeromorphicAt 𝕜 f x :=
  hf.mmeromorphicNFAt.mmeromorphicAt

/-- An analytic vector-valued map is everywhere meromorphic in normal form. -/
theorem ContMDiff.mmeromorphicNF (hf : ContMDiff 𝓘(𝕜) 𝓘(𝕜, E) ω f) : MMeromorphicNF 𝕜 f :=
  fun x ↦ (hf x).mmeromorphicNFAt

/-- Every analytic map into a normed space is meromorphic. -/
theorem ContMDiff.mmeromorphic (hf : ContMDiff 𝓘(𝕜) 𝓘(𝕜, E) ω f) : MMeromorphic 𝕜 f :=
  hf.mmeromorphicNF.mmeromorphic

/-- For complete targets, absence of a pole gives analyticity as a map of manifolds. -/
theorem MMeromorphicNFAt.contMDiffAt_of_order_nonneg [CompleteSpace E] (hf : MMeromorphicNFAt 𝕜 f x)
    (ho : 0 ≤ mmeromorphicOrderAt 𝕜 f x) : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) ω f x := by
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact (hf.mmeromorphicOrderAt_nonneg_iff_analyticAt.mp ho).contDiffAt

/-- Global analyticity is equivalent to normal form and absence of poles.
Testing every point in a chart avoids any completeness assumption on the target. -/
theorem contMDiff_iff_mmeromorphicNF [IsManifold 𝓘(𝕜) ω M] :
    ContMDiff 𝓘(𝕜) 𝓘(𝕜, E) ω f ↔ MMeromorphicNF 𝕜 f ∧ ∀ x, 0 ≤ mmeromorphicOrderAt 𝕜 f x := by
  refine ⟨fun hf ↦ ⟨hf.mmeromorphicNF,
    fun x ↦ (hf x).analyticAt_comp_chart_symm.meromorphicOrderAt_nonneg⟩, ?_⟩
  rintro ⟨hf, ho⟩ x
  let e := chartAt 𝕜 x
  have ha : AnalyticOnNhd 𝕜 (f ∘ e.symm) e.target := by
    intro z hz
    have hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω e.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hz
    have hfy := (hf (e.symm z)).mmeromorphicOrderAt_nonneg_iff_analyticAt.mp (ho _)
    exact (hfy.comp (x := z) (f := chartAt 𝕜 (e.symm z) ∘ e.symm) hg.analyticAt_chart_comp).congr
      (chart_comp_eventuallyEq_aux f hg.continuousAt)
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact (ha.contDiffOn e.open_target.uniqueDiffOn).contDiffAt
    (e.open_target.mem_nhds (e.map_source (mem_chart_source 𝕜 x)))

end Regularity
