module

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic

/-!
# One-dimensional chart meromorphy on complex manifolds

The examples exercise the predicate on the original functions. They include an
upper-half-plane example with poles.
-/

open Filter Set
open scoped Topology Manifold ContDiff

namespace Meromorphy.ChartExamples

section Arithmetic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {f g h : M → ℂ}

example (hf : MMeromorphic ℂ f) (hg : MMeromorphic ℂ g) (hh : MMeromorphic ℂ h) :
    MMeromorphic ℂ (fun x ↦ (f x + g x) / h x) := (hf.add hg).div hh

example (hf : MMeromorphic ℂ f) :
    MMeromorphic ℂ (fun x ↦ (f x)⁻¹ + (f x) ^ 3) := hf.inv.add (hf.pow 3)

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : M → E}
    (hf : MMeromorphic ℂ f) (hv : MMeromorphic ℂ v) :
    MMeromorphic ℂ (fun x ↦ f x • v x) := hf.smul hv

example {s t : Set M} (hf : MMeromorphicOn ℂ f s) (hg : MMeromorphicOn ℂ g s) (hst : t ⊆ s) :
    MMeromorphicOn ℂ (fun x ↦ (f x + g x)⁻¹) t := ((hf.add hg).inv).mono hst

example (hf : MMeromorphic ℂ f) (hg : MMeromorphic ℂ g) :
    MMeromorphic ℂ ((f + g) / f) := (hf.add hg).div hf

example (hf : MMeromorphicNF ℂ f) : MMeromorphicNF ℂ f⁻¹ := hf.inv

example {x : M} : MMeromorphicAt ℂ f x ↔
    MeromorphicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := Iff.rfl

example {x : M} : MMeromorphicNFAt ℂ f x ↔
    MeromorphicNFAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := Iff.rfl

end Arithmetic

section ChartsAndPullback

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N] {f : N → ℂ} {g : M → N}

example (hf : MMeromorphic ℂ f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    MMeromorphic ℂ (fun x ↦ f (g x)) := hf.comp_mdifferentiable hg

example {h : M → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    MMeromorphic ℂ h := hh.mmeromorphic

example {h : M → ℂ} {x : M} {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M) (hx : x ∈ e.source)
    (hh : MMeromorphicAt ℂ h x) : MeromorphicAt (h ∘ e.symm) (e x) :=
  (MMeromorphicAt.iff_of_mem_maximalAtlas_one he hx).mp hh

example {h : M → ℂ} {x : M} {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M) (hx : x ∈ e.source)
    (hh : MeromorphicAt (h ∘ e.symm) (e x)) : MMeromorphicAt ℂ h x :=
  (MMeromorphicAt.iff_of_mem_maximalAtlas_one he hx).mpr hh

end ChartsAndPullback

example : MMeromorphic ℂ (fun z : ℂ ↦ z⁻¹) := by
  rw [mmeromorphic_iff_meromorphic]
  exact Meromorphic.inv (fun z ↦ MeromorphicAt.id z)

/-- Raw-function pullback allows constant maps, including maps to an assigned pole value.
Such pullback need not respect equivalence classes that forget the assigned value. -/
example {f : ℂ → ℂ} (hf : MMeromorphic ℂ f) (a : ℂ) :
    MMeromorphic ℂ (fun _ : ℂ ↦ f a) := hf.comp_mdifferentiable mdifferentiable_const

example : MMeromorphic ℂ (fun τ : UpperHalfPlane ↦ (τ : ℂ)) :=
  UpperHalfPlane.mdifferentiable_coe.mmeromorphic

/-- This rational expression has a pole inside the upper half plane. -/
example : MMeromorphic ℂ (fun τ : UpperHalfPlane ↦ ((τ : ℂ) ^ 2 + 2) / ((τ : ℂ) - Complex.I)) := by
  have hcoe : MMeromorphic ℂ (fun τ : UpperHalfPlane ↦ (τ : ℂ)) :=
    UpperHalfPlane.mdifferentiable_coe.mmeromorphic
  exact ((hcoe.pow 2).add (.const ℂ 2)).div (hcoe.sub (.const ℂ Complex.I))

#print axioms MMeromorphicAt.iff_of_mem_maximalAtlas_one
#print axioms MMeromorphic.comp_mdifferentiable
#print axioms MDifferentiable.mmeromorphic
#print axioms UpperHalfPlane.mmeromorphic_iff

end Meromorphy.ChartExamples
