import XYin.PhD.Meromorphic.Sheaf.Reference.ComplexPlane

/-! # Meromorphic sections on the complex plane -/

open CategoryTheory Opposite AlgebraicGeometry
open TopologicalSpace

namespace Meromorphy.Sheaf

/-- The cited theorem really yields a field structure, not just an informal assertion. -/
noncomputable abbrev complexPlaneField :
    Field MeromorphicFunction.holomorphicLocallyRingedSpace.meromorphicGlobalSections :=
  MeromorphicFunction.isField_meromorphicGlobalSections_holomorphicLocallyRingedSpace.toField

/-- The natural map from holomorphic global sections to meromorphic global sections. -/
noncomputable def holomorphicToMeromorphic :
    MeromorphicFunction.holomorphicLocallyRingedSpace.presheaf.obj (op ⊤) →+*
      MeromorphicFunction.holomorphicLocallyRingedSpace.meromorphicGlobalSections := by
  let X := MeromorphicFunction.holomorphicLocallyRingedSpace
  exact ((X.toRingedSpace.toMeromorphicPresheaf ≫
    toSheafify (Opens.grothendieckTopology X.toTopCat) X.meromorphicPresheaf).app
      (op ⊤)).hom

end Meromorphy.Sheaf

-- Compatibility with the original namespace.
namespace MMeromorphicTest.Sheaf
export Meromorphy.Sheaf
  (complexPlaneField holomorphicToMeromorphic)
end MMeromorphicTest.Sheaf
