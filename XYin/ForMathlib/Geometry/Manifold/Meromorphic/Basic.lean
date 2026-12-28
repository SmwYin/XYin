/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.Notation

/-!
# Meromorphy on spaces modelled on a normed field

Use the preferred chart at each point. No atlas compatibility is needed to define this
predicate. For invariance under changes of analytic coordinates see `Composition`.
The value at the centre is immaterial. `MMeromorphicNFAt` additionally fixes that value.
-/

@[expose] public section

open Filter
open scoped Manifold Topology

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Meromorphy in the preferred coordinate at a point. -/
def MMeromorphicAt (f : M → E) (x : M) : Prop :=
  MeromorphicAt (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x)

/-- Meromorphy in a neighbourhood of every point of a set. -/
def MMeromorphicOn (f : M → E) (s : Set M) : Prop := ∀ x ∈ s, MMeromorphicAt 𝕜 f x

/-- Meromorphy at every point of the space. -/
def MMeromorphic (f : M → E) : Prop := ∀ x, MMeromorphicAt 𝕜 f x

theorem eventuallyEq_comp_chart_symm_iff {α : Type*} {f g : M → α} {x : M} :
    f ∘ (extChartAt 𝓘(𝕜) x).symm =ᶠ[𝓝 (extChartAt 𝓘(𝕜) x x)]
      g ∘ (extChartAt 𝓘(𝕜) x).symm ↔ f =ᶠ[𝓝 x] g :=
  (chartAt 𝕜 x).eventually_nhds' (fun y ↦ f y = g y) (mem_chart_source 𝕜 x)

theorem eventuallyEq_comp_chart_symm_nhdsNE_iff {α : Type*} {f g : M → α} {x : M} :
    f ∘ (extChartAt 𝓘(𝕜) x).symm =ᶠ[𝓝[≠] (extChartAt 𝓘(𝕜) x x)]
      g ∘ (extChartAt 𝓘(𝕜) x).symm ↔ f =ᶠ[𝓝[≠] x] g := by
  let e := chartAt 𝕜 x
  have hx : x ∈ e.source := mem_chart_source 𝕜 x
  change f ∘ e.symm =ᶠ[𝓝[≠] e x] g ∘ e.symm ↔ _
  rw [EventuallyEq, EventuallyEq, eventually_nhdsWithin_iff, eventually_nhdsWithin_iff,
    e.eventually_nhds _ hx]
  apply eventually_congr
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, e.left_inv hy, Set.mem_compl_iff, Set.mem_singleton_iff,
    e.injOn.eq_iff hy hx]

theorem MMeromorphicAt.const (c : E) (x : M) : MMeromorphicAt 𝕜 (fun _ ↦ c) x :=
  MeromorphicAt.const _ _

theorem MMeromorphic.const (c : E) : MMeromorphic 𝕜 (fun _ : M ↦ c) :=
  fun x ↦ MMeromorphicAt.const 𝕜 c x

variable {𝕜} {f g : M → E} {x : M} {s t : Set M}

theorem MMeromorphicAt.congr (hf : MMeromorphicAt 𝕜 f x) (h : f =ᶠ[𝓝[≠] x] g) :
    MMeromorphicAt 𝕜 g x :=
  MeromorphicAt.congr hf ((eventuallyEq_comp_chart_symm_nhdsNE_iff 𝕜).mpr h)

theorem MMeromorphicAt.congr_nhds (hf : MMeromorphicAt 𝕜 f x) (h : f =ᶠ[𝓝 x] g) :
    MMeromorphicAt 𝕜 g x :=
  hf.congr (h.filter_mono nhdsWithin_le_nhds)

theorem MMeromorphic.mmeromorphicAt (hf : MMeromorphic 𝕜 f) (x : M) :
    MMeromorphicAt 𝕜 f x := hf x

theorem MMeromorphic.mmeromorphicOn (hf : MMeromorphic 𝕜 f) (s : Set M) :
    MMeromorphicOn 𝕜 f s := fun x _ ↦ hf x

theorem MMeromorphicOn.mono (hf : MMeromorphicOn 𝕜 f s) (hts : t ⊆ s) :
    MMeromorphicOn 𝕜 f t := fun x hx ↦ hf x (hts hx)

@[simp] theorem mmeromorphicAt_iff_meromorphicAt {f : 𝕜 → E} {x : 𝕜} :
    MMeromorphicAt 𝕜 f x ↔ MeromorphicAt f x := Iff.rfl

@[simp] theorem mmeromorphicOn_iff_meromorphicOn {f : 𝕜 → E} {s : Set 𝕜} :
    MMeromorphicOn 𝕜 f s ↔ MeromorphicOn f s := Iff.rfl

@[simp] theorem mmeromorphic_iff_meromorphic {f : 𝕜 → E} :
    MMeromorphic 𝕜 f ↔ Meromorphic f := Iff.rfl
