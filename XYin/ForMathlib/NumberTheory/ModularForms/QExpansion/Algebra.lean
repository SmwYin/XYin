/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Algebra of q-expansions at cusp representatives

The q-expansion of a product of slash-invariant forms of different weights is the product
of their q-expansions, provided their cusp functions are analytic at zero.
For a fixed weight and representative, the q-expansion determines a form whose slash
transform is holomorphic on the upper half-plane and bounded at infinity.
-/

@[expose] public noncomputable section

open UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold

namespace SlashInvariantForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ : ℤ} {γ : SL(2, ℤ)}

/-- Multiplication of forms, with weights added, multiplies their q-expansions. -/
lemma qExpansionAt_mul [Γ.HasDetPlusMinusOne] (f : SlashInvariantForm Γ k₁)
    (g : SlashInvariantForm Γ k₂)
    (hf : AnalyticAt ℂ (cuspFunction (Γ.strictWidthAt γ) (f ∣[k₁] γ)) 0)
    (hg : AnalyticAt ℂ (cuspFunction (Γ.strictWidthAt γ) (g ∣[k₂] γ)) 0) :
    (f.mul g).qExpansionAt γ = f.qExpansionAt γ * g.qExpansionAt γ := by
  simpa only [qExpansionAt, coe_mul, mul_slash_SL2] using qExpansion_mul hf hg

/-- Holomorphy and boundedness of the slash transforms imply multiplicativity. -/
lemma qExpansionAt_mul_of_mdifferentiable [Γ.HasDetPlusMinusOne] (f : SlashInvariantForm Γ k₁)
    (g : SlashInvariantForm Γ k₂)
    (hfhol : MDiff ((f : ℍ → ℂ) ∣[k₁] γ))
    (hfbdd : IsBoundedAtImInfty (f ∣[k₁] γ)) (hghol : MDiff ((g : ℍ → ℂ) ∣[k₂] γ))
    (hgbdd : IsBoundedAtImInfty (g ∣[k₂] γ)) :
    (f.mul g).qExpansionAt γ = f.qExpansionAt γ * g.qExpansionAt γ := by
  rcases lt_or_ge 0 (Γ.strictWidthAt γ) with hh | hh
  · exact f.qExpansionAt_mul g
      (analyticAt_cuspFunction_zero hh (f.periodic_slash_strictWidthAt γ) hfhol hfbdd)
      (analyticAt_cuspFunction_zero hh (g.periodic_slash_strictWidthAt γ) hghol hgbdd)
  exact f.qExpansionAt_mul g (analyticAt_cuspFunction_of_nonpos hh)
    (analyticAt_cuspFunction_of_nonpos hh)

/-- A q-expansion determines a form of a fixed weight when its slash transform is
holomorphic on the upper half-plane and bounded at infinity. -/
lemma qExpansionAt_inj {k : ℤ} (f g : SlashInvariantForm Γ k) (hh : 0 < Γ.strictWidthAt γ)
    (hfhol : MDiff ((f : ℍ → ℂ) ∣[k] γ)) (hfbdd : IsBoundedAtImInfty (f ∣[k] γ))
    (hghol : MDiff ((g : ℍ → ℂ) ∣[k] γ)) (hgbdd : IsBoundedAtImInfty (g ∣[k] γ)) :
    f.qExpansionAt γ = g.qExpansionAt γ ↔ f = g := by
  have hf := analyticAt_cuspFunction_zero hh (f.periodic_slash_strictWidthAt γ) hfhol hfbdd
  have hg := analyticAt_cuspFunction_zero hh (g.periodic_slash_strictWidthAt γ) hghol hgbdd
  rw [← sub_eq_zero, ← f.qExpansionAt_sub g hf hg, ← sub_eq_zero (a := f)]
  have hsub : ((f - g : SlashInvariantForm Γ k) : ℍ → ℂ) ∣[k] γ =
      (f : ℍ → ℂ) ∣[k] γ - (g : ℍ → ℂ) ∣[k] γ := by simp [sub_eq_add_neg]
  apply (f - g).qExpansionAt_eq_zero_iff hh
  · rw [hsub]
    exact hfhol.sub hghol
  · rw [hsub]
    exact hfbdd.sub hgbdd

end SlashInvariantForm
