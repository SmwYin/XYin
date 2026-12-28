/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.ForMathlib.NumberTheory.ModularFunctions.Algebra
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.ModularFunction
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.Properties

/-!
# A pole at a CM point

The normal representative of 1 / (j - 1728) takes the algebraic value zero at i.
The negative order shows why an assertion about a finite special value needs regularity.
-/

open UpperHalfPlane ModularGroup ModularForm
open scoped Manifold MatrixGroups

noncomputable section

namespace SpecialValueExamples

/-- A nonzero modular function vanishing at i. -/
def t : ModularFunction 𝒮ℒ :=
  jModularFunction + algebraMap ℂ (ModularFunction 𝒮ℒ) (-j UpperHalfPlane.I)

lemma coe_t : ⇑t = fun z ↦ j z - j UpperHalfPlane.I := by
  have h : MDiff (fun z : ℍ ↦ j z - j UpperHalfPlane.I) :=
    j_mdifferentiable.sub mdifferentiable_const
  funext z
  have he := jModularFunction.add_apply_eq_iff_meromorphicNFAt
    (algebraMap ℂ (ModularFunction 𝒮ℒ) (-j UpperHalfPlane.I)) z
  simp only [t, coe_jModularFunction, ModularFunction.coe_algebraMap, sub_eq_add_neg] at he ⊢
  exact he.mpr (h.mmeromorphicNF z)

lemma t_ne_zero : t ≠ 0 := by
  intro ht
  have he := congrFun coe_t ρ
  rw [ht, ModularFunction.coe_zero] at he
  norm_num [j_apply_rho, j_apply_I] at he

lemma inv_at_I : (t⁻¹) UpperHalfPlane.I = 0 := by
  simp [ModularFunction.coe_inv, coe_t]

example : IsAlgebraic ℚ ((t⁻¹) UpperHalfPlane.I) := by
  rw [inv_at_I]
  exact isAlgebraic_zero

theorem pole_at_I : mmeromorphicOrderAt ℂ ⇑(t⁻¹) UpperHalfPlane.I < 0 := by
  by_contra! h
  have hi := ((t⁻¹).meromorphicNF UpperHalfPlane.I).mdifferentiableAt_of_order_nonneg h
  have ht : MDiff (⇑t) := by
    rw [coe_t]
    exact j_mdifferentiable.sub mdifferentiable_const
  have hp := (t.mmeromorphic.mul (t⁻¹).mmeromorphic) UpperHalfPlane.I
  have hn := hp.mmeromorphicNFAt_of_continuousAt ((ht _).continuousAt.mul hi.continuousAt)
  have he := (t.mul_apply_eq_iff_meromorphicNFAt t⁻¹ UpperHalfPlane.I).mpr hn
  rw [mul_inv_cancel₀ t_ne_zero, ModularFunction.coe_one, inv_at_I] at he
  simp at he

example {Γ : Subgroup (GL (Fin 2) ℝ)} (f : ModularFunction Γ) (τ : ℍ)
    (h : 0 ≤ mmeromorphicOrderAt ℂ ⇑f τ) : MDiffAt (⇑f) τ :=
  (f.meromorphicNF τ).mdifferentiableAt_of_order_nonneg h

end SpecialValueExamples
