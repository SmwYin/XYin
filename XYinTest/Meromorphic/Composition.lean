/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

import XYin.ForMathlib.Geometry.Manifold.Meromorphic.OrderChart
import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic

/-! # Changing the source, including ramified pullback and change of chart -/

open UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  [TopologicalSpace N] [ChartedSpace 𝕜 N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

example {f : N → E} {g : M → N} {x : M} (hf : MMeromorphicNFAt 𝕜 f (g x))
    (hg : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω g x) : MMeromorphicNFAt 𝕜 (f ∘ g) x :=
  hf.comp_contMDiffAt hg

example (f : M → E)
    {x : M} {e : OpenPartialHomeomorph M 𝕜}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M) (hx : x ∈ e.source) :
    mmeromorphicOrderAt 𝕜 f x = meromorphicOrderAt (f ∘ e.symm) (e x) :=
  mmeromorphicOrderAt_eq_of_mem_maximalAtlas f he hx

end

example {f : ℍ → ℂ} (hf : MMeromorphicNF ℂ f) {γ : GL (Fin 2) ℝ} (hγ : 0 < γ.det.val) :
    MMeromorphicNF ℂ (fun τ : ℍ ↦ f (γ • τ)) := hf.comp_smul hγ

example (f : ℍ → ℂ) (τ : ℍ) {γ : GL (Fin 2) ℝ} (hγ : 0 < γ.det.val) :
    mmeromorphicOrderAt ℂ (fun z : ℍ ↦ f (γ • z)) τ = mmeromorphicOrderAt ℂ f (γ • τ) :=
  mmeromorphicOrderAt_comp_smul hγ τ

example {R : ℂ → ℂ} (hR : MMeromorphicNF ℂ R) :
    MMeromorphicNF ℂ (fun z : ℂ ↦ R (z ^ 2)) :=
  hR.comp_mdifferentiable (g := fun z : ℂ ↦ z ^ 2)
    (mdifferentiable_iff_differentiable.mpr (by fun_prop))
