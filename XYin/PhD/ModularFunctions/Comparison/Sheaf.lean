import XYin.PhD.Meromorphic.Comparison.LocalFraction
import XYin.PhD.Meromorphic.Sheaf.ComplexPlane
import XYin.PhD.Meromorphic.Comparison.GermSheaf
import XYin.PhD.ModularFunctions.CuspCoordinates.Basic

/-!
# Cross-checks between the independently defined analytic predicates and field constructions

Every map below takes an analytic proof as input. None defines analytic meromorphy by membership
in a field. The quotient, normal-form, and sheaf constructions are compared globally.
-/

open UpperHalfPlane Set
open scoped Manifold

namespace Meromorphy.ModularSheaf

noncomputable section

/-- The broad local analytic fraction condition proves membership in the ambient field. -/
def fractionToAmbient {f : ℍ → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    CuspCoordinates.Ambient :=
  CuspCoordinates.toAmbient (LocalFraction.mmeromorphic_upperHalfPlane_iff.mp hf)

/-- On the complex line the independent fraction predicate has the local sheaf interpretation. -/
theorem fractionAt_iff_localSheafFraction {f : ℂ → ℂ} {x : ℂ} :
    LocalFraction.MMeromorphicAt 𝓘(ℂ) f x ↔
      Nonempty (SheafLocalBridge.LocalSheafFraction f x) :=
  LocalFraction.mmeromorphicAt_iff_meromorphicAt.trans
    SheafLocalBridge.meromorphicAt_iff_localSheafFraction

/-- A directly proved analytic condition also supplies a global section of the other field. -/
def fractionToGlobalSheaf {f : ℂ → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    SheafLocalBridge.X.meromorphicGlobalSections :=
  SheafLocalBridge.globalSection (LocalFraction.mmeromorphic_iff_meromorphicOn.mp hf)

def fractionToUpperHalfPlaneSheaf {f : ℍ → ℂ}
    (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen) :=
  SheafLocalBridge.upperHalfPlaneSection
    (LocalFraction.mmeromorphic_upperHalfPlane_iff.mp hf)

/-- The modular analytic condition gives an element of the separately constructed sheaf field. -/
def modularToSheaf {ι : Type*} {Γ : Subgroup (GL (Fin 2) ℝ)}
    {c : ι → CuspCoordinates.CuspCoordinate} {f : ℍ → ℂ}
    (hf : CuspCoordinates.IsModularFunction Γ c f) :
    SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen) :=
  SheafLocalBridge.upperHalfPlaneSection hf.meromorphic

/-- The two constructions agree, rather than merely producing unrelated field elements. -/
def upperHalfPlaneComparison : CuspCoordinates.Ambient ≃+*
    SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen) :=
  SheafLocalBridge.toSheafRingEquivOn SheafLocalBridge.upperHalfPlaneOpen

@[simp] theorem upperHalfPlaneComparison_fraction {f : ℍ → ℂ}
    (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    upperHalfPlaneComparison (fractionToAmbient hf) = fractionToUpperHalfPlaneSheaf hf :=
  SheafLocalBridge.toSheafRingEquivOn_toGerm
    (U := SheafLocalBridge.upperHalfPlaneOpen) (f := f ∘ UpperHalfPlane.ofComplex)
    (mmeromorphic_iff.mp (LocalFraction.mmeromorphic_upperHalfPlane_iff.mp hf))

@[simp] theorem upperHalfPlaneComparison_modular {ι : Type*}
    {Γ : Subgroup (GL (Fin 2) ℝ)} {c : ι → CuspCoordinates.CuspCoordinate} {f : ℍ → ℂ}
    (hf : CuspCoordinates.IsModularFunction Γ c f) :
    upperHalfPlaneComparison (CuspCoordinates.toAmbient hf.meromorphic) = modularToSheaf hf :=
  SheafLocalBridge.toSheafRingEquivOn_toGerm
    (U := SheafLocalBridge.upperHalfPlaneOpen) (f := f ∘ UpperHalfPlane.ofComplex)
    (mmeromorphic_iff.mp hf.meromorphic)

/-- The modular subfield can also be realized inside the independently constructed sheaf field. -/
def modularSheafSubfield {ι : Type*} (Γ : Subgroup (GL (Fin 2) ℝ))
    (c : ι → CuspCoordinates.CuspCoordinate) :
    letI : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := SheafOpen.upperHalfPlaneSheafField
    Subfield (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := by
  letI : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
    (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := SheafOpen.upperHalfPlaneSheafField
  exact (CuspCoordinates.modularSubfield Γ c).map upperHalfPlaneComparison.toRingHom

/-- The comparison already embeds the complex-plane classes field into the sheaf field. -/
theorem sheafMap_injective : Function.Injective SheafLocalBridge.toSheafRingHom := by
  letI : Filter.NeBot (Filter.codiscreteWithin (univ : Set ℂ)) :=
    codiscreteWithin_neBot_of_open univ isOpen_univ ⟨0, mem_univ 0⟩
  letI : Field (MeromorphicGerms (univ : Set ℂ)) :=
    meromorphicGermField univ isPreconnected_univ
  letI : Field SheafLocalBridge.X.meromorphicGlobalSections := Sheaf.complexPlaneField
  exact SheafLocalBridge.toSheafRingHom.injective

end

end Meromorphy.ModularSheaf

-- Compatibility with the original namespace.
namespace MMeromorphicTest.IntegrationChecks
export Meromorphy.ModularSheaf
  (fractionAt_iff_localSheafFraction fractionToAmbient fractionToGlobalSheaf
   fractionToUpperHalfPlaneSheaf modularSheafSubfield modularToSheaf sheafMap_injective
   upperHalfPlaneComparison upperHalfPlaneComparison_fraction upperHalfPlaneComparison_modular)
end MMeromorphicTest.IntegrationChecks
