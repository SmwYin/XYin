import XYin.PhD.ModularFunctions.CuspCoordinates.SlashInvariant

/-! # Cusp coordinates and invariance under the slash action -/

open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace Meromorphy.CuspCoordinates.Examples

noncomputable section

variable {ι : Type*} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
  {c : ι → CuspCoordinate}

example {f : ℍ → ℂ} (hf : IsModularFunction Γ c f) : SlashInvariantForm Γ 0 :=
  hf.toSlashInvariantForm

example (f : SlashInvariantForm Γ 0) (hf : MMeromorphic ℂ f)
    (hc : ∀ i, MeromorphicAtCusp (c i) f) : ModularFunctionField Γ c :=
  (isModularFunction_of_slashInvariantForm f hf hc).toField Γ c

-- A subgroup of the integer modular group has the required determinant-one instance.
example (Δ : Subgroup SL(2, ℤ)) {f : ℍ → ℂ}
    (hf : IsModularFunction (Δ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) c f) :
    SlashInvariantForm (Δ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 0 :=
  hf.toSlashInvariantForm

#print axioms invariant_iff_slashInvariant
#print axioms IsModularFunction.toSlashInvariantForm

end

end Meromorphy.CuspCoordinates.Examples
