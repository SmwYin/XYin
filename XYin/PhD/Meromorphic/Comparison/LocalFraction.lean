import XYin.PhD.Meromorphic.LocalFraction.Basic
import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic

/-!
# Comparing chart meromorphy and local holomorphic fractions

On a one-dimensional complex analytic manifold the local-fraction predicate agrees with
`MMeromorphic ℂ`. The proof uses analytic transition functions. The same comparison for
complex `C¹` manifolds is in `Comparison.RiemannSurface`.
-/

open Filter
open scoped ContDiff Manifold Topology

namespace Meromorphy.Comparison

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) ω M]

/-- Local holomorphic fractions and the chart test agree on analytic Riemann surfaces. -/
theorem localFractionAt_iff_chartsAt {f : M → ℂ} {x : M} :
    LocalFraction.MMeromorphicAt 𝓘(ℂ) f x ↔ MMeromorphicAt ℂ f x := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  constructor
  · intro hf
    have hf' : LocalFraction.MMeromorphicAt 𝓘(ℂ) f (e.symm (e x)) := by
      simpa only [e.left_inv hx] using hf
    have hcoords := hf'.comp_partialHomeomorph (e.map_source hx)
      (contMDiffOn_chart_symm (I := 𝓘(ℂ)))
    exact LocalFraction.mmeromorphicAt_iff_meromorphicAt.mp hcoords
  · intro hf
    have hcoords : LocalFraction.MMeromorphicAt 𝓘(ℂ) (f ∘ e.symm) (e x) :=
      LocalFraction.mmeromorphicAt_iff_meromorphicAt.mpr hf
    have hpull := hcoords.comp_partialHomeomorph hx (contMDiffOn_chart (I := 𝓘(ℂ)))
    apply hpull.congr_nhds
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_def, e.left_inv hy]

theorem localFraction_iff_charts {f : M → ℂ} :
    LocalFraction.MMeromorphic 𝓘(ℂ) f ↔ MMeromorphic ℂ f :=
  forall_congr' fun _ ↦ localFractionAt_iff_chartsAt

theorem localFractionOn_iff_chartsOn {f : M → ℂ} {s : Set M} :
    LocalFraction.MMeromorphicOn 𝓘(ℂ) f s ↔ MMeromorphicOn ℂ f s :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ localFractionAt_iff_chartsAt

end Meromorphy.Comparison

namespace Meromorphy.LocalFraction

open UpperHalfPlane

/-- The upper half-plane comparison in its standard coordinate. -/
theorem mmeromorphicAt_upperHalfPlane_iff {f : ℍ → ℂ} {τ : ℍ} :
    MMeromorphicAt 𝓘(ℂ) f τ ↔ MeromorphicAt (f ∘ ofComplex) (τ : ℂ) :=
  Comparison.localFractionAt_iff_chartsAt.trans UpperHalfPlane.mmeromorphicAt_iff

/-- Local fractions and the one-dimensional chart predicate agree on the upper half-plane. -/
theorem mmeromorphic_upperHalfPlane_iff {f : ℍ → ℂ} :
    MMeromorphic 𝓘(ℂ) f ↔ _root_.MMeromorphic ℂ f :=
  Comparison.localFraction_iff_charts

end Meromorphy.LocalFraction

namespace MMeromorphicTest.LocalFraction
export Meromorphy.LocalFraction (mmeromorphicAt_upperHalfPlane_iff mmeromorphic_upperHalfPlane_iff)
end MMeromorphicTest.LocalFraction

-- Compatibility with the original namespace.
namespace MMeromorphicTest.Comparison
export Meromorphy.Comparison
  (localFractionAt_iff_chartsAt localFractionOn_iff_chartsOn localFraction_iff_charts)
end MMeromorphicTest.Comparison
