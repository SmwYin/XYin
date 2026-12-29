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

example {f : N → E} {g : M → N} {s : Set M} {t : Set N} (hf : MMeromorphicOn 𝕜 f t)
    (hs : IsOpen s) (hg : ContMDiffOn 𝓘(𝕜) 𝓘(𝕜) ω g s) (hm : Set.MapsTo g s t) :
    MMeromorphicOn 𝕜 (f ∘ g) s :=
  hf.comp_contMDiffAt (fun x hx ↦ (hg x hx).contMDiffAt (hs.mem_nhds hx)) hm

example (f : M → E)
    {x : M} {e : OpenPartialHomeomorph M 𝕜}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜) ω M) (hx : x ∈ e.source) :
    mmeromorphicOrderAt 𝕜 f x = meromorphicOrderAt (f ∘ e.symm) (e x) :=
  mmeromorphicOrderAt_eq_of_mem_maximalAtlas f he hx

end

-- Inversion is holomorphic near a nonzero point despite its singularity at zero.
example {f : ℂ → ℂ} {x : ℂ} (hx : x ≠ 0) (hf : MMeromorphicNFAt ℂ f x⁻¹) :
    MMeromorphicNFAt ℂ (fun z : ℂ ↦ f z⁻¹) x := by
  apply hf.comp_eventually_mdifferentiableAt (g := fun z ↦ z⁻¹)
  filter_upwards [eventually_ne_nhds hx] with z hz
  exact (differentiableAt_inv_iff.mpr hz).mdifferentiableAt

example {f : ℍ → ℂ} (hf : MMeromorphicNF ℂ f) {γ : GL (Fin 2) ℝ} (hγ : 0 < γ.det.val) :
    MMeromorphicNF ℂ (fun τ : ℍ ↦ f (γ • τ)) := hf.comp_smul hγ

example (f : ℍ → ℂ) (τ : ℍ) {γ : GL (Fin 2) ℝ} (hγ : 0 < γ.det.val) :
    mmeromorphicOrderAt ℂ (fun z : ℍ ↦ f (γ • z)) τ = mmeromorphicOrderAt ℂ f (γ • τ) :=
  mmeromorphicOrderAt_comp_smul hγ τ

example {R : ℂ → ℂ} (hR : MMeromorphicNF ℂ R) :
    MMeromorphicNF ℂ (fun z : ℂ ↦ R (z ^ 2)) :=
  hR.comp_mdifferentiable (g := fun z : ℂ ↦ z ^ 2)
    (mdifferentiable_iff_differentiable.mpr (by fun_prop))
