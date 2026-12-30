/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Composition

import Mathlib.Geometry.Manifold.MFDeriv.Atlas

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

section Holomorphy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]

/-- A map from a complex curve to a complex Banach manifold that is differentiable
near a point is analytic there. -/
theorem Complex.contMDiffAt_of_eventually_mdifferentiableAt {g : M → N} {x : M}
    (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, F) g y) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F) ω g x := by
  let e := chartAt ℂ x
  let e' := chartAt F (g x)
  have he : x ∈ e.source := mem_chart_source ℂ x
  have he' : g x ∈ e'.source := mem_chart_source F (g x)
  have hc := hg.self_of_nhds.continuousAt
  have ht := e.tendsto_symm he
  refine contMDiffAt_iff.mpr ⟨hc, ?_⟩
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  suffices ha : AnalyticAt ℂ (e' ∘ g ∘ e.symm) (e x) from ha.contDiffAt
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [e.open_target.mem_nhds (e.map_source he), ht.eventually hg,
    (hc.tendsto.comp ht).eventually (e'.open_source.mem_nhds he')] with z hz hgz hz'
  have hin := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) hz
  have hout := mdifferentiableAt_atlas (I := 𝓘(ℂ, F)) (chart_mem_atlas F (g x)) hz'
  exact (hout.comp z (hgz.comp z hin)).differentiableAt

/-- Holomorphic maps from a complex curve to a complex Banach manifold are analytic. -/
theorem MDifferentiable.contMDiff_analytic_curve {g : M → N} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, F) g) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, F) ω g :=
  fun _ ↦ Complex.contMDiffAt_of_eventually_mdifferentiableAt (Eventually.of_forall hg)

end Holomorphy

section Charts

variable {f : M → E} {e : OpenPartialHomeomorph M ℂ} {x : M}

private theorem analytic_chart_of_mem_maximalAtlas_one_aux
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hx : x ∈ e.source) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e x :=
  Complex.contMDiffAt_of_eventually_mdifferentiableAt <|
    (e.open_source.eventually_mem hx).mono fun _ hy ↦ mdifferentiableAt_of_mem_maximalAtlas he hy

private theorem analytic_chart_symm_of_mem_maximalAtlas_one_aux {z : ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M) (hz : z ∈ e.target) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm z :=
  Complex.contMDiffAt_of_eventually_mdifferentiableAt <|
    (e.open_target.eventually_mem hz).mono fun _ hy ↦
      mdifferentiableAt_symm_of_mem_maximalAtlas he hy

/-- A chart from the complex `C¹` maximal atlas suffices to test meromorphy at `x`. -/
theorem MMeromorphicAt.iff_of_mem_maximalAtlas_one (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hx : x ∈ e.source) : MMeromorphicAt ℂ f x ↔ MeromorphicAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (analytic_chart_of_mem_maximalAtlas_one_aux he hx)
    (analytic_chart_symm_of_mem_maximalAtlas_one_aux he (e.map_source hx))

/-- A complex `C¹` chart detects meromorphic normal form, including the value at the center. -/
theorem MMeromorphicNFAt.iff_of_mem_maximalAtlas_one (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hx : x ∈ e.source) : MMeromorphicNFAt ℂ f x ↔ MeromorphicNFAt (f ∘ e.symm) (e x) :=
  iff_of_contMDiffAt hx (analytic_chart_of_mem_maximalAtlas_one_aux he hx)
    (analytic_chart_symm_of_mem_maximalAtlas_one_aux he (e.map_source hx))

end Charts

section Pullback

variable {f : N → E} {g : M → N} {x : M} {s : Set M} {t : Set N}

/-- Meromorphy at `g x` pulls back along a map holomorphic in a neighborhood of `x`. -/
theorem MMeromorphicAt.comp_eventually_mdifferentiableAt (hf : MMeromorphicAt ℂ f (g x))
    (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) : MMeromorphicAt ℂ (f ∘ g) x :=
  hf.comp_contMDiffAt (Complex.contMDiffAt_of_eventually_mdifferentiableAt hg)

/-- Normal form at `g x` pulls back along a map holomorphic in a neighborhood of `x`. -/
theorem MMeromorphicNFAt.comp_eventually_mdifferentiableAt (hf : MMeromorphicNFAt ℂ f (g x))
    (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) : MMeromorphicNFAt ℂ (f ∘ g) x :=
  hf.comp_contMDiffAt (Complex.contMDiffAt_of_eventually_mdifferentiableAt hg)

/-- A holomorphic map pulls back meromorphy at `g x` to meromorphy at `x`. -/
theorem MMeromorphicAt.comp_mdifferentiable (hf : MMeromorphicAt ℂ f (g x))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphicAt ℂ (f ∘ g) x :=
  hf.comp_eventually_mdifferentiableAt (Eventually.of_forall hg)

/-- Holomorphic pullback preserves normal form at `x`, even when `g` is ramified there. -/
theorem MMeromorphicNFAt.comp_mdifferentiable (hf : MMeromorphicNFAt ℂ f (g x))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphicNFAt ℂ (f ∘ g) x :=
  hf.comp_eventually_mdifferentiableAt (Eventually.of_forall hg)

/-- Pull back a meromorphic function along a holomorphic map of complex curves. -/
theorem MMeromorphic.comp_mdifferentiable (hf : MMeromorphic ℂ f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphic ℂ (f ∘ g) :=
  hf.comp_contMDiff hg.contMDiff_analytic_curve

/-- A meromorphic function in normal form stays in normal form under holomorphic pullback. -/
theorem MMeromorphicNF.comp_mdifferentiable (hf : MMeromorphicNF ℂ f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MMeromorphicNF ℂ (f ∘ g) :=
  hf.comp_contMDiff hg.contMDiff_analytic_curve

/-- A map holomorphic near the source set pulls back meromorphy on its image. -/
theorem MMeromorphicOn.comp_eventually_mdifferentiableAt (hf : MMeromorphicOn ℂ f t)
    (hg : ∀ᶠ y in 𝓝ˢ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) (hgt : MapsTo g s t) :
    MMeromorphicOn ℂ (f ∘ g) s :=
  fun x hx ↦ (hf (g x) (hgt hx)).comp_eventually_mdifferentiableAt
    (eventually_nhdsSet_iff_forall.mp hg x hx)

/-- Holomorphy near the source set suffices to pull back normal form. -/
theorem MMeromorphicNFOn.comp_eventually_mdifferentiableAt (hf : MMeromorphicNFOn ℂ f t)
    (hg : ∀ᶠ y in 𝓝ˢ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) (hgt : MapsTo g s t) :
    MMeromorphicNFOn ℂ (f ∘ g) s :=
  fun x hx ↦ (hf (g x) (hgt hx)).comp_eventually_mdifferentiableAt
    (eventually_nhdsSet_iff_forall.mp hg x hx)
/-- A holomorphic map carrying `s` into `t` pulls back meromorphy on `t` to `s`. -/
theorem MMeromorphicOn.comp_mdifferentiable (hf : MMeromorphicOn ℂ f t)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hgt : MapsTo g s t) : MMeromorphicOn ℂ (f ∘ g) s :=
  hf.comp_eventually_mdifferentiableAt (Eventually.of_forall hg) hgt

/-- Pull back normal form on `t` along a holomorphic map sending `s` into `t`. -/
theorem MMeromorphicNFOn.comp_mdifferentiable (hf : MMeromorphicNFOn ℂ f t)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hgt : MapsTo g s t) : MMeromorphicNFOn ℂ (f ∘ g) s :=
  hf.comp_eventually_mdifferentiableAt (Eventually.of_forall hg) hgt

end Pullback

section Regularity

variable {f : M → E}

/-- A function in normal form is complex differentiable at a point where it has no pole. -/
theorem MMeromorphicNFAt.mdifferentiableAt_of_order_nonneg {x : M} (hf : MMeromorphicNFAt ℂ f x)
    (ho : 0 ≤ mmeromorphicOrderAt ℂ f x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f x := by
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source ℂ x)]
  simp only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ,
    mdifferentiableAt_iff_differentiableAt]
  exact (hf.mmeromorphicOrderAt_nonneg_iff_analyticAt.mp ho).differentiableAt

variable [CompleteSpace E]

/-- Holomorphic maps to a complex Banach space are meromorphic in normal form. -/
theorem MDifferentiable.mmeromorphicNF (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) : MMeromorphicNF ℂ f :=
  hf.contMDiff_analytic_curve.mmeromorphicNF

/-- A holomorphic map into a complex Banach space is meromorphic. -/
theorem MDifferentiable.mmeromorphic (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) : MMeromorphic ℂ f :=
  hf.mmeromorphicNF.mmeromorphic

/-- A function on a complex curve is holomorphic iff it is in normal form without poles. -/
theorem Complex.mdifferentiable_iff_mmeromorphicNF :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f ↔ MMeromorphicNF ℂ f ∧ ∀ x, 0 ≤ mmeromorphicOrderAt ℂ f x :=
  ⟨fun hf ↦ ⟨hf.mmeromorphicNF,
      fun x ↦ (hf.contMDiff_analytic_curve x).analyticAt_comp_chart_symm.meromorphicOrderAt_nonneg⟩,
    fun ⟨hf, ho⟩ x ↦ (hf x).mdifferentiableAt_of_order_nonneg (ho x)⟩

end Regularity
