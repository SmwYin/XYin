/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

import XYin.ForMathlib.NumberTheory.ModularForms.SlashActions

/-!
# The modular j-function

This file defines the classical modular invariant `j = E₄ ^ 3 / Δ` and proves its holomorphy,
invariance under `SL₂(ℤ)`, and one-periodicity.

Its regularization, integral coefficients, pole at infinity, and Laurent q-expansion are developed
in `XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.QExpansion`.
-/

open Complex Function MatrixGroups ModularForm ModularFormClass SlashInvariantFormClass
  UpperHalfPlane
open scoped Manifold

@[expose] public noncomputable section

/-- The classical modular invariant `j = E₄ ^ 3 / Δ`. -/
def j : ℍ → ℂ := fun τ ↦ E₄ τ ^ 3 / discriminant τ

/-- The modular invariant is holomorphic on the upper half-plane. -/
lemma j_mdifferentiable : MDiff j :=
  ((ModularFormClass.holo E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

/-- The modular invariant `j` is invariant under the weight-zero slash action of `SL₂(ℤ)`. -/
lemma j_slash_invariant (γ : SL(2, ℤ)) : j ∣[(0 : ℤ)] γ = j := by
  have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  rw [SL_slash, ← sub_self (12 : ℤ)]
  exact div_slash_eq (Γ := 𝒮ℒ) (k := 12) (l := 12) (E₄.pow 3) CuspForm.discriminant hγ

/-- The modular invariant `j` is unchanged by the action of `SL₂(ℤ)`. -/
lemma j_modularGroup_smul (γ : SL(2, ℤ)) (z : ℍ) : j (γ • z) = j z := by
  simpa [SL_slash_apply] using congrFun (j_slash_invariant γ) z

/-- The complex extension of the modular invariant is one-periodic. -/
lemma j_periodic : Periodic (j ∘ UpperHalfPlane.ofComplex) 1 := by
  simpa using UpperHalfPlane.periodic_comp_ofComplex (h := 1) (f := j)
    fun τ ↦ by rw [← modular_T_smul, j_modularGroup_smul]

end
