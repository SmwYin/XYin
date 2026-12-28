/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.ForMathlib.NumberTheory.ModularFunctions.Algebra
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.ModularFunction
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.Properties

/-! # Pointwise expressions and ring operations on modular functions -/

open Filter UpperHalfPlane ModularGroup ModularForm
open scoped Topology MatrixGroups ModularForm

section

variable {Γ : Subgroup (GL (Fin 2) ℝ)} (f g : ModularFunction Γ)

example : MMeromorphic ℂ (fun τ : ℍ ↦ f τ * g τ) := f.mmeromorphic.mul g.mmeromorphic

example : MMeromorphic ℂ (fun τ : ℍ ↦ f τ ^ 2 + f τ * g τ + g τ ^ 2) :=
  ((f.mmeromorphic.pow 2).add (f.mmeromorphic.mul g.mmeromorphic)).add (g.mmeromorphic.pow 2)

example (γ : GL (Fin 2) ℝ) : MMeromorphicNF ℂ (⇑f ∣[(0 : ℤ)] γ) :=
  f.mmeromorphicNF.slash_zero γ

example : ⇑(f + g) = toMMeromorphicNF ℂ (fun τ ↦ f τ + g τ) :=
  f.coe_add_eq_toMMeromorphicNF g

example (τ : ℍ) : (f + g) τ = f τ + g τ ↔ MMeromorphicNFAt ℂ (⇑f + ⇑g) τ :=
  f.add_apply_eq_iff_meromorphicNFAt g τ

variable [Γ.HasDetPlusMinusOne]

example : MMeromorphicNF ℂ ⇑(f ^ 2 + f * g + g ^ 2) :=
  (f ^ 2 + f * g + g ^ 2).mmeromorphicNF

example : ⇑(f * g) = toMMeromorphicNF ℂ (fun τ ↦ f τ * g τ) :=
  f.coe_mul_eq_toMMeromorphicNF g

example (τ : ℍ) : (f * g) τ = f τ * g τ ↔ MMeromorphicNFAt ℂ (⇑f * ⇑g) τ :=
  f.mul_apply_eq_iff_meromorphicNFAt g τ

end

example {R : ℂ → ℂ} (hR : MMeromorphicNF ℂ R) (γ : SL(2, ℤ)) :
    MMeromorphicNF ℂ (fun τ : ℍ ↦ R (j (γ • τ))) :=
  hR.comp_mdifferentiable (j_mdifferentiable.comp (sl2_mdifferentiable γ))

/-- In the field the product is 1, but its pointwise counterpart vanishes at ρ. -/
example : jModularFunction * jModularFunction⁻¹ = 1 ∧
    ¬ MMeromorphicNFAt ℂ (fun τ : ℍ ↦ j τ * (j τ)⁻¹) ρ := by
  have hj : jModularFunction ≠ 0 := by
    intro h
    have hz : j UpperHalfPlane.I = 0 := by
      change jModularFunction UpperHalfPlane.I = 0
      rw [h, ModularFunction.coe_zero]
      rfl
    rw [j_apply_I] at hz
    norm_num at hz
  have hp := mul_inv_cancel₀ hj
  refine ⟨hp, ?_⟩
  have h := jModularFunction.mul_apply_eq_iff_meromorphicNFAt jModularFunction⁻¹ ρ
  rw [hp, ModularFunction.coe_one, ModularFunction.coe_inv, coe_jModularFunction] at h
  exact h.not.mp (by simp [j_apply_rho])
