import XYin.PhD.Meromorphic.Comparison.LocalFraction

/-!
# Local fractions on one-dimensional complex `C¹` manifolds

The analytic manifold structure supplied by `Complex.isManifold_analytic` allows the
local-fraction comparison and inversion theorems to assume only complex `C¹` transitions.
-/

open Set
open scoped ContDiff Manifold

namespace Meromorphy.RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

export Complex (isManifold_analytic)

/-- Local fractions and chart meromorphy agree under the usual complex `C^1` assumption. -/
theorem localFractionAt_iff_chartsAt {f : M → ℂ} {x : M} :
    LocalFraction.MMeromorphicAt 𝓘(ℂ) f x ↔
      MMeromorphicAt ℂ f x := by
  let := isManifold_analytic (M := M)
  exact Comparison.localFractionAt_iff_chartsAt

theorem localFraction_iff_charts {f : M → ℂ} :
    LocalFraction.MMeromorphic 𝓘(ℂ) f ↔ MMeromorphic ℂ f := by
  let := isManifold_analytic (M := M)
  exact Comparison.localFraction_iff_charts

theorem localFractionOn_iff_chartsOn {f : M → ℂ} {s : Set M} :
    LocalFraction.MMeromorphicOn 𝓘(ℂ) f s ↔
      MMeromorphicOn ℂ f s := by
  let := isManifold_analytic (M := M)
  exact Comparison.localFractionOn_iff_chartsOn

/-- Inversion of local fractions on a complex `C^1` Riemann surface. -/
theorem localFractionAt_inv {f : M → ℂ} {x : M}
    (hf : LocalFraction.MMeromorphicAt 𝓘(ℂ) f x) :
    LocalFraction.MMeromorphicAt 𝓘(ℂ) f⁻¹ x := by
  let := isManifold_analytic (M := M)
  exact hf.inv_manifold

theorem localFraction_inv {f : M → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    LocalFraction.MMeromorphic 𝓘(ℂ) f⁻¹ := fun x ↦ localFractionAt_inv (hf x)

/-- Holomorphic functions satisfy the direct local-fraction predicate on a Riemann surface. -/
theorem localFraction_of_mdifferentiable {f : M → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    LocalFraction.MMeromorphic 𝓘(ℂ) f :=
  localFraction_iff_charts.mpr hf.mmeromorphic

/-- In complex dimension one, raw local-fraction representatives allow every holomorphic
pullback. The source and target need only the usual complex `C^1` manifold assumptions. -/
theorem localFraction_comp_mdifferentiable
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    {f : N → ℂ} {g : M → N} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    LocalFraction.MMeromorphic 𝓘(ℂ) (f ∘ g) :=
  localFraction_iff_charts.mpr
    ((localFraction_iff_charts.mp hf).comp_mdifferentiable hg)

end Meromorphy.RiemannSurface

-- Compatibility with the original namespace.
namespace MMeromorphicTest.RiemannSurface
export Meromorphy.RiemannSurface
  (isManifold_analytic localFractionAt_iff_chartsAt localFractionAt_inv
   localFractionOn_iff_chartsOn localFraction_comp_mdifferentiable localFraction_iff_charts
   localFraction_inv localFraction_of_mdifferentiable)
end MMeromorphicTest.RiemannSurface
