import XYin.PhD.Meromorphic.Charts.Preferred
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import XYin.PhD.Meromorphic.UpperHalfPlane.Basic

/-! # Specializing preferred charts to the upper half-plane -/

open Filter Set
open scoped Topology Manifold ContDiff

namespace MMeromorphicExperiment.Charts

@[simp]
lemma mMeromorphicAt_upperHalfPlane_iff {f : UpperHalfPlane → ℂ} {τ : UpperHalfPlane} :
    MMeromorphicAt f τ ↔ MeromorphicAt (f ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := Iff.rfl

/-- The generic chart predicate specializes exactly to the minimal upper-half-plane version. -/
lemma mMeromorphic_upperHalfPlane_iff {f : UpperHalfPlane → ℂ} :
    MMeromorphic f ↔ MMeromorphicTest.UHP.Meromorphic f := by
  rw [MMeromorphicTest.UHP.iff_forall]
  rfl

end MMeromorphicExperiment.Charts
