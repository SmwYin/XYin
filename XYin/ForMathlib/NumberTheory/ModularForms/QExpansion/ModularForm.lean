/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.Algebra
public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.Order

/-!
# Q-expansions of modular forms at cusps

Modular forms have analytic cusp functions in every integral chart. For positive width
this follows from holomorphy and boundedness at the cusp. At zero width the germ is constant.
We use the q-expansion of the underlying slash-invariant form. For cusp forms,
the constant coefficient vanishes at every cusp.
-/

@[expose] public noncomputable section

open UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold Pointwise

namespace ModularFormClass

variable {F : Type*} {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
  [FunLike F ℍ ℂ] [ModularFormClass F Γ k]

/-- The cusp function of a modular form in an integral cusp chart is analytic at zero. -/
lemma analyticAt_cuspFunction_slash_zero (f : F) (γ : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (Γ.strictWidthAt γ) ((f : ℍ → ℂ) ∣[k] γ)) 0 := by
  rcases le_or_gt (Γ.strictWidthAt γ) 0 with hh | hh
  · exact analyticAt_cuspFunction_of_nonpos hh
  apply UpperHalfPlane.analyticAt_cuspFunction_zero hh
    ((f : SlashInvariantForm Γ k).periodic_slash_strictWidthAt γ)
    ((holo f).slash k (γ : GL (Fin 2) ℝ))
  rw [← OnePoint.isBoundedAt_infty_iff, SL_slash, ← OnePoint.IsBoundedAt.smul_iff]
  apply bdd_at_cusps f
  -- Transport the cusp witnessed by the positive period back to the original group.
  have hc := Subgroup.isCusp_of_mem_strictPeriods hh
    (Subgroup.strictWidthInfty_mem_strictPeriods (ConjAct.toConjAct (γ : GL (Fin 2) ℝ)⁻¹ • Γ))
  simpa only [map_inv, smul_inv_smul] using hc.smul (γ : GL (Fin 2) ℝ)

end ModularFormClass

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

variable {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k]

/-- The constant coefficient is the value of the slash transform at infinity. -/
lemma qExpansionAt_coeff_zero (f : F) (γ : SL(2, ℤ)) :
    ((f : SlashInvariantForm Γ k).qExpansionAt γ).coeff 0 = valueAtInfty (f ∣[k] γ) :=
  (f : SlashInvariantForm Γ k).qExpansionAt_coeff_zero (Γ.strictWidthAt_pos γ)
    (ModularFormClass.analyticAt_cuspFunction_slash_zero f γ).continuousAt

/-- At every integral cusp representative, a modular form is the sum of its q-expansion. -/
lemma hasSum_qExpansionAt (f : F) (γ : SL(2, ℤ)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦
      ((f : SlashInvariantForm Γ k).qExpansionAt γ).coeff n •
        Function.Periodic.qParam (Γ.strictWidthAt γ) τ ^ n)
      (((f : ℍ → ℂ) ∣[k] γ) τ) :=
  (f : SlashInvariantForm Γ k).hasSum_qExpansionAt (Γ.strictWidthAt_pos γ)
    ((ModularFormClass.holo f).slash k (γ : GL (Fin 2) ℝ))
    (ModularFormClass.bdd_at_infty_slash f γ) τ

/-- The q-expansion at any cusp representative determines a modular form of a fixed weight. -/
lemma qExpansionAt_inj (f g : F) (γ : SL(2, ℤ)) :
    (f : SlashInvariantForm Γ k).qExpansionAt γ =
      (g : SlashInvariantForm Γ k).qExpansionAt γ ↔ f = g := by
  rw [(f : SlashInvariantForm Γ k).qExpansionAt_inj (g : SlashInvariantForm Γ k)
    (Γ.strictWidthAt_pos γ)
    ((ModularFormClass.holo f).slash k (γ : GL (Fin 2) ℝ))
    (ModularFormClass.bdd_at_infty_slash f γ)
    ((ModularFormClass.holo g).slash k (γ : GL (Fin 2) ℝ))
    (ModularFormClass.bdd_at_infty_slash g γ)]
  exact ⟨fun h ↦ DFunLike.ext f g fun τ ↦ DFunLike.congr_fun h τ,
    congrArg (fun x : F ↦ (x : SlashInvariantForm Γ k))⟩

omit [Γ.IsArithmetic] in
/-- Multiplication of modular forms multiplies their q-expansions at a fixed representative. -/
lemma qExpansionAt_mul [Γ.HasDetPlusMinusOne] {k₁ k₂ : ℤ} (f : ModularForm Γ k₁)
    (g : ModularForm Γ k₂) (γ : SL(2, ℤ)) :
    (f.mul g).toSlashInvariantForm.qExpansionAt γ =
      f.toSlashInvariantForm.qExpansionAt γ * g.toSlashInvariantForm.qExpansionAt γ :=
  f.toSlashInvariantForm.qExpansionAt_mul g.toSlashInvariantForm
    (ModularFormClass.analyticAt_cuspFunction_slash_zero f γ)
    (ModularFormClass.analyticAt_cuspFunction_slash_zero g γ)

end ModularForm

namespace CuspForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

variable {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k]

/-- The q-expansion of a cusp form has zero constant coefficient at every cusp. -/
@[simp]
lemma qExpansionAt_coeff_zero (f : F) (γ : SL(2, ℤ)) :
    ((f : SlashInvariantForm Γ k).qExpansionAt γ).coeff 0 = 0 := by
  rw [(f : SlashInvariantForm Γ k).qExpansionAt_coeff_zero (Γ.strictWidthAt_pos γ)
    (ModularFormClass.analyticAt_cuspFunction_slash_zero f γ).continuousAt]
  exact (CuspFormClass.zero_at_infty_slash f γ).valueAtInfty_eq_zero

/-- A cusp form has positive q-expansion order at every cusp, including infinite order for zero. -/
lemma qExpansionAt_order_pos (f : F) (γ : SL(2, ℤ)) :
    0 < ((f : SlashInvariantForm Γ k).qExpansionAt γ).order :=
  (f : SlashInvariantForm Γ k).qExpansionAt_order_pos_iff.mpr (qExpansionAt_coeff_zero f γ)

end CuspForm
