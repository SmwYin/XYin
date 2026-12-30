module

public import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Sanity checks comparing a direct upper half-plane interface with the coordinate interface. -/

public section

open UpperHalfPlane
open scoped Manifold Topology

namespace Meromorphy.UpperHalfPlaneExamples

-- The preferred chart of `ℍ` and its inverse are the inclusion and `ofComplex`.
example (τ : ℍ) : (chartAt ℂ τ).symm = ofComplex := rfl
example (τ z : ℍ) : extChartAt 𝓘(ℂ) τ z = (z : ℂ) := extChartAt_apply_eq_coe τ z

-- The normal-form predicate has a coordinate description analogous to `MDiff`.
example (f : ℍ → ℂ) : MDiff f ↔ DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  mdifferentiable_iff
example (f : ℍ → ℂ) : MMeromorphicNF ℂ f ↔ MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet :=
  mmeromorphicNF_iff

-- On the model space `ℂ` the chart is the identity, so nothing new is being defined there.
example (f : ℂ → ℂ) (x : ℂ) : MMeromorphicNFAt ℂ f x ↔ MeromorphicNFAt f x := Iff.rfl

-- Holomorphic functions are precisely normal representatives without poles.
example (f : ℍ → ℂ) (hf : MDiff f) : MMeromorphicNF ℂ f := hf.mmeromorphicNF
example (f : ℍ → ℂ) : MDiff f ↔ MMeromorphicNF ℂ f ∧ ∀ τ, 0 ≤ mmeromorphicOrderAt ℂ f τ :=
  mdifferentiable_iff_mmeromorphicNF

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : ℍ → E) :
    MDiff f ↔ MMeromorphicNF ℂ f ∧ ∀ τ, 0 ≤ mmeromorphicOrderAt ℂ f τ :=
  mdifferentiable_iff_mmeromorphicNF

-- The coordinate condition already has addition and multiplication theorems.
example {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ (g ∘ ofComplex) {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ ((f + g * f) ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  hf.add (hg.mul hf)

-- The direct predicate hides the coordinate conversion from arithmetic clients.
example {f g : ℍ → ℂ} (hf : MMeromorphic ℂ f) (hg : MMeromorphic ℂ g) :
    MMeromorphic ℂ ((f + g * f) / g) := (hf.add (hg.mul hf)).div hg

-- The direct interface also hides the extra coercion/extension used by composition.
example {f : ℍ → ℂ} {h : ℍ → ℍ} (hf : MMeromorphic ℂ f) (hh : MDiff h) :
    MMeromorphic ℂ (f ∘ h) := hf.comp_mdifferentiable hh

/-- A holomorphic function with an interior zero. -/
def shiftedCoordinate (τ : ℍ) : ℂ := (τ : ℂ) - Complex.I

theorem shiftedCoordinate_meromorphic : MMeromorphic ℂ shiftedCoordinate :=
  (mdifferentiable_coe.sub mdifferentiable_const).mmeromorphic

theorem shiftedCoordinate_ne_zero : shiftedCoordinate ≠ 0 := by
  intro h
  have he := congrFun h (⟨⟨0, 2⟩, by norm_num⟩ : ℍ)
  have hi := congrArg Complex.im he
  norm_num [shiftedCoordinate] at hi

/-- Even a holomorphic nonzero function fails the field inverse law pointwise at its zeros. -/
theorem pointwise_mul_inv_fails : shiftedCoordinate * shiftedCoordinate⁻¹ ≠ 1 := by
  intro h
  have he := congrFun h UpperHalfPlane.I
  simp [shiftedCoordinate, UpperHalfPlane.coe_I] at he

-- Closure under inverse therefore must not be confused with having a field instance.
example : MMeromorphic ℂ shiftedCoordinate⁻¹ := shiftedCoordinate_meromorphic.inv

#print axioms pointwise_mul_inv_fails
#print axioms MMeromorphic.comp_mdifferentiable

end Meromorphy.UpperHalfPlaneExamples
