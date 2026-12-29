/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Slash actions of translations and negated matrices

These identities hold for arbitrary complex-valued functions on the upper half-plane.
They are used for the generators of `Γ(2)` and for changes of cusp representative.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ModularForm

/-- Slashing by an integral translation translates the argument. -/
lemma SL_slash_T_zpow (f : ℍ → ℂ) (k m : ℤ) :
    f ∣[k] (ModularGroup.T ^ m : SL(2, ℤ)) = fun τ ↦ f ((m : ℝ) +ᵥ τ) := by
  funext τ
  rw [SL_slash_apply, modular_T_zpow_smul, ModularGroup.denom_apply]
  simp [ModularGroup.coe_T_zpow]

/-- Negating the representative matrix multiplies the slash transform by `(-1)^k`. -/
lemma SL_slash_neg_matrix (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) :
    f ∣[k] (-γ) = (-1 : ℂ) ^ k • (f ∣[k] γ) := by
  ext τ
  simp only [SL_slash_apply, ModularGroup.SL_neg_smul, Pi.smul_apply, smul_eq_mul]
  have hd : denom (-γ : SL(2, ℤ)) τ = -denom γ τ := by
    simp [denom, add_comm]
  rw [hd, neg_eq_neg_one_mul, mul_zpow]
  have hk : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, ← inv_zpow, inv_neg_one]
  rw [hk]
  ring

end ModularForm
