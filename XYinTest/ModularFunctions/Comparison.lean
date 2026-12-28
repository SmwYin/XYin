import XYin.PhD.ModularFunctions.Comparison.Sheaf

/-! # Local fractions, meromorphic sections and the modular subfield -/

open UpperHalfPlane Set
open scoped Manifold

namespace Meromorphy.ModularSheaf.Examples

noncomputable section

example {f : ℍ → ℂ} :
    LocalFraction.MMeromorphic 𝓘(ℂ) f ↔ MMeromorphic ℂ f :=
  LocalFraction.mmeromorphic_upperHalfPlane_iff

example {f g : ℍ → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f)
    (hg : LocalFraction.MMeromorphic 𝓘(ℂ) g) :
    fractionToAmbient (hf.add hg) = fractionToAmbient hf + fractionToAmbient hg :=
  CuspCoordinates.toAmbient_add (LocalFraction.mmeromorphic_upperHalfPlane_iff.mp hf)
    (LocalFraction.mmeromorphic_upperHalfPlane_iff.mp hg)

example {f : ℍ → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    fractionToAmbient hf.inv_manifold = (fractionToAmbient hf)⁻¹ :=
  CuspCoordinates.toAmbient_inv (LocalFraction.mmeromorphic_upperHalfPlane_iff.mp hf)

example {f : ℂ → ℂ} {x : ℂ} (hf : MMeromorphicAt ℂ f x) :
    Nonempty (SheafLocalBridge.LocalSheafFraction f x) :=
  SheafLocalBridge.exists_localSheafFraction hf

example {f : ℂ → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    MeromorphicGerms (univ : Set ℂ) :=
  toGerm (LocalFraction.mmeromorphic_iff_meromorphicOn.mp hf)

example : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
    (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) :=
  SheafOpen.upperHalfPlaneSheafField

example {ι : Type*} (Γ : Subgroup (GL (Fin 2) ℝ)) (c : ι → CuspCoordinates.CuspCoordinate) :
    letI : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := SheafOpen.upperHalfPlaneSheafField
    Field (modularSheafSubfield Γ c) := by
  letI : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
    (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := SheafOpen.upperHalfPlaneSheafField
  infer_instance

example {f : ℍ → ℂ} (hf : LocalFraction.MMeromorphic 𝓘(ℂ) f) :
    letI : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
      (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := SheafOpen.upperHalfPlaneSheafField
    fractionToUpperHalfPlaneSheaf hf ≠ 0 →
      fractionToUpperHalfPlaneSheaf hf * (fractionToUpperHalfPlaneSheaf hf)⁻¹ = 1 := by
  let : Field (SheafLocalBridge.X.meromorphicSheaf.presheaf.obj
    (Opposite.op SheafLocalBridge.upperHalfPlaneOpen)) := SheafOpen.upperHalfPlaneSheafField
  exact mul_inv_cancel₀

#print axioms fractionToAmbient
#print axioms fractionAt_iff_localSheafFraction
#print axioms fractionToGlobalSheaf
#print axioms fractionToUpperHalfPlaneSheaf
#print axioms modularToSheaf
#print axioms upperHalfPlaneComparison
#print axioms modularSheafSubfield
#print axioms sheafMap_injective

end

end Meromorphy.ModularSheaf.Examples
