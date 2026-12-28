/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Composition

/-!
# Meromorphic functions on complex curves

Complex differentiability on an open set implies analyticity. Thus complex `C¹` transitions
suffice for meromorphy and normal form to be independent of the chart. The same principle lets
us pull back along holomorphic maps using their existing `MDifferentiable` proofs.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complex `C¹` transitions between charts in the complex line are analytic.
Use this theorem locally when an analytic atlas is needed. -/
theorem Complex.isManifold_analytic : IsManifold 𝓘(ℂ) ω M := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω M ?_
  intro e e' he he'
  have hd : ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source := by
    simpa [ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend] using
      ModelWithCorners.contDiffOn_extendCoordChange (I := 𝓘(ℂ))
        (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas he')
  have ha : AnalyticOnNhd ℂ (e.symm.trans e') (e.symm.trans e').source :=
    (hd.differentiableOn one_ne_zero).analyticOnNhd (e.symm.trans e').open_source
  simpa only [mfld_simps] using ha.contDiffOn_of_completeSpace (n := ω)

/-- A map of complex curves differentiable in a neighbourhood of a point is analytic there. -/
theorem Complex.contMDiffAt_of_eventually_mdifferentiableAt {g : M → N} {x : M}
    (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g x := by
  let e := chartAt ℂ x
  let e' := chartAt ℂ (g x)
  have he : x ∈ e.source := mem_chart_source ℂ x
  have he' : g x ∈ e'.source := mem_chart_source ℂ (g x)
  have hc := hg.self_of_nhds.continuousAt
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.symm.continuousAt (e.map_source he)).tendsto
  refine contMDiffAt_iff.mpr ⟨hc, ?_⟩
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  suffices ha : AnalyticAt ℂ (e' ∘ g ∘ e.symm) (e x) from ha.contDiffAt
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [e.open_target.mem_nhds (e.map_source he), ht.eventually hg,
    (hc.tendsto.comp ht).eventually (e'.open_source.mem_nhds he')] with z hz hgz hz'
  exact ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ))
      (IsManifold.chart_mem_maximalAtlas (g x)) hz').mdifferentiableAt one_ne_zero |>.comp z
      (hgz.comp z ((contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ))
        (IsManifold.chart_mem_maximalAtlas x) hz).mdifferentiableAt one_ne_zero))).differentiableAt

section Charts

variable {f : M → E} {e : OpenPartialHomeomorph M ℂ} {x : M}

private theorem analytic_chart_pair (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hx : x ∈ e.source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (e x) := by
  constructor
  · apply Complex.contMDiffAt_of_eventually_mdifferentiableAt
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (contMDiffAt_of_mem_maximalAtlas he hy).mdifferentiableAt one_ne_zero
  · apply Complex.contMDiffAt_of_eventually_mdifferentiableAt
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact (contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt one_ne_zero

theorem MMeromorphicAt.iff_of_mem_maximalAtlas_one
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M) (hx : x ∈ e.source) :
    MMeromorphicAt ℂ f x ↔ MeromorphicAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (analytic_chart_pair he hx).1 (analytic_chart_pair he hx).2

theorem MMeromorphicNFAt.iff_of_mem_maximalAtlas_one
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M) (hx : x ∈ e.source) :
    MMeromorphicNFAt ℂ f x ↔ MeromorphicNFAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (analytic_chart_pair he hx).1 (analytic_chart_pair he hx).2

end Charts

section Pullback

variable {f : N → E} {g : M → N} {x : M} {s : Set M} {t : Set N}

/-- Holomorphic maps of complex curves are analytic. -/
theorem MDifferentiable.contMDiff_analytic_curve (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g :=
  fun _ ↦ Complex.contMDiffAt_of_eventually_mdifferentiableAt (Eventually.of_forall hg)

theorem MMeromorphicAt.comp_mdifferentiable (hf : MMeromorphicAt ℂ f (g x))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphicAt ℂ (f ∘ g) x :=
  hf.comp_contMDiffAt (hg.contMDiff_analytic_curve x)

theorem MMeromorphicNFAt.comp_mdifferentiable (hf : MMeromorphicNFAt ℂ f (g x))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphicNFAt ℂ (f ∘ g) x :=
  hf.comp_contMDiffAt (hg.contMDiff_analytic_curve x)

theorem MMeromorphic.comp_mdifferentiable (hf : MMeromorphic ℂ f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphic ℂ (f ∘ g) :=
  hf.comp_contMDiff hg.contMDiff_analytic_curve

theorem MMeromorphicNF.comp_mdifferentiable (hf : MMeromorphicNF ℂ f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphicNF ℂ (f ∘ g) :=
  hf.comp_contMDiff hg.contMDiff_analytic_curve

theorem MMeromorphicOn.comp_mdifferentiable (hf : MMeromorphicOn ℂ f t)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hgt : MapsTo g s t) : MMeromorphicOn ℂ (f ∘ g) s :=
  hf.comp_contMDiff hg.contMDiff_analytic_curve hgt

theorem MMeromorphicNFOn.comp_mdifferentiable (hf : MMeromorphicNFOn ℂ f t)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hgt : MapsTo g s t) : MMeromorphicNFOn ℂ (f ∘ g) s :=
  hf.comp_contMDiff hg.contMDiff_analytic_curve hgt

end Pullback

section Regularity

variable {f : M → E}

theorem MMeromorphicNFAt.mdifferentiableAt_of_order_nonneg {x : M}
    (hf : MMeromorphicNFAt ℂ f x) (ho : 0 ≤ mmeromorphicOrderAt ℂ f x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f x := by
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source ℂ x)]
  simp only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ,
    mdifferentiableAt_iff_differentiableAt]
  exact (hf.mmeromorphicOrderAt_nonneg_iff_analyticAt.mp ho).differentiableAt

variable [CompleteSpace E]

/-- Holomorphic maps to a complex Banach space are meromorphic in normal form. -/
theorem MDifferentiable.mmeromorphicNF (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) :
    MMeromorphicNF ℂ f := by
  intro x
  have hd := hf.comp_mdifferentiableOn
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := 1) (x := x)).mdifferentiableOn one_ne_zero)
  exact (hd.differentiableOn.analyticAt (chart_target_mem_nhds ℂ x)).meromorphicNFAt

theorem MDifferentiable.mmeromorphic (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) :
    MMeromorphic ℂ f :=
  hf.mmeromorphicNF.mmeromorphic

/-- A function on a complex curve is holomorphic iff it is in normal form without poles. -/
theorem Complex.mdifferentiable_iff_mmeromorphicNF :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f ↔ MMeromorphicNF ℂ f ∧
      ∀ x, 0 ≤ mmeromorphicOrderAt ℂ f x := by
  constructor
  · intro hf
    refine ⟨hf.mmeromorphicNF, fun x ↦ ?_⟩
    have hd := hf.comp_mdifferentiableOn
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := 1) (x := x)).mdifferentiableOn one_ne_zero)
    exact (hd.differentiableOn.analyticAt (chart_target_mem_nhds ℂ x)).meromorphicOrderAt_nonneg
  · exact fun ⟨hf, ho⟩ x ↦ (hf x).mdifferentiableAt_of_order_nonneg (ho x)

end Regularity
