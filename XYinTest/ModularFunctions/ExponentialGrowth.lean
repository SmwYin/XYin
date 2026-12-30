import XYin.ForMathlib.NumberTheory.ModularFunctions.Algebra
import XYin.ForMathlib.NumberTheory.ModularFunctions.Congruence
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.ModularFunction
import XYin.PhD.ModularFunctions.Comparison.CuspQExpansion

/-!
# Checks for the requested modular-function definition

These checks use the production bundle, its independent manifold normal-form predicate,
the requested exponential cusp field, and the subsequently constructed field element.
-/

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

noncomputable section

namespace XYinTest.ModularFunctions.Exponential

variable {Γ : Subgroup (GL (Fin 2) ℝ)}

-- Each transform can use its own positive integral width.
example {f : ℍ → ℂ} {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) (w : SL(2, ℤ) → ℕ+)
    (hp : ∀ γ : SL(2, ℤ), Function.Periodic ((fun τ ↦ f (γ • τ)) ∘ ofComplex) (w γ : ℝ))
    (hm : ∀ γ : SL(2, ℤ), MeromorphicAt (cuspFunction (w γ : ℝ) (fun τ ↦ f (γ • τ))) 0) :
    c.IsOfExponentialGrowthAt f :=
  OnePoint.isOfExponentialGrowthAt_of_forall_sl2
    (fun γ ↦ ⟨w γ, Nat.cast_pos.mpr (w γ).pos, hp γ, hm γ⟩) hc

example (f : ModularFunction Γ) : MMeromorphicNF ℂ (f : ℍ → ℂ) := f.meromorphic'

example (f : ModularFunction Γ) {c : OnePoint ℝ} (hc : IsCusp c Γ) :
    c.IsExpBoundedAt f 0 := f.bdd_at_cusps' hc

-- The two interfaces for Γ₀(N) yield definitionally equal modular functions.
example (N : ℕ+) (f : ModularFunction (CongruenceSubgroup.Gamma0 (N : ℕ))) :
    ModularFunction.ofGamma0CuspData N f f.mmeromorphicNF
        (fun γ ↦ f.slash_action_eq' _ ⟨γ, γ.property, rfl⟩) (f.cuspFunction_gamma0 N) =
      ModularFunction.ofGamma0CuspDataOfComplex N f f.meromorphicNFOn
        (fun γ ↦ f.slash_action_eq' _ ⟨γ, γ.property, rfl⟩) (f.cuspFunction_gamma0 N) := rfl

-- Membership follows from the analytic predicate; it is not the analytic structure field.
example (f : ModularFunction Γ) :
    ∃ a : MeromorphicField, MeromorphicField.toFun a = f :=
  ⟨f.toMeromorphicField, f.toFun_toMeromorphicField⟩

example [Γ.HasDetPlusMinusOne] (f : SlashInvariantForm Γ 0)
    (hf : MMeromorphicNF ℂ (f : ℍ → ℂ)) :
    (∀ c, IsCusp c Γ → c.IsExpBoundedAt f 0) ↔
      ∀ c, IsCusp c Γ → c.IsMeromorphicAt f :=
  SlashInvariantForm.exp_bounded_at_cusps_zero_iff f hf

-- A positive period suffices, even without a least positive period.
example [Γ.HasDetPlusMinusOne] : Field (ModularFunction Γ) :=
  inferInstance

example [Γ.HasDetPlusMinusOne] (f g : ModularFunction Γ) {τ : ℍ} (hg : g τ ≠ 0) :
    (f / g) τ = f τ / g τ :=
  f.div_apply_of_ne_zero g hg

example : Field (ModularFunction 𝒮ℒ) := inferInstance

example : Algebra ℂ (ModularFunction 𝒮ℒ) := inferInstance

/-- The bundled inverse law survives the revised independent analytic definition. -/
theorem levelOne_mul_inv_cancel (f : ModularFunction 𝒮ℒ) (hf : f ≠ 0) :
    f * f⁻¹ = 1 := mul_inv_cancel₀ hf

example (f : ModularFunction 𝒮ℒ) :
    MeromorphicField.toFun f.toMeromorphicField = f := f.toFun_toMeromorphicField

#print axioms OnePoint.isExpBoundedAt_zero_iff_isMeromorphicAt
#print axioms ModularFunction.toFun_toMeromorphicField
#print axioms ModularFunction.toMeromorphicField_injective
#print axioms levelOne_mul_inv_cancel

end XYinTest.ModularFunctions.Exponential
