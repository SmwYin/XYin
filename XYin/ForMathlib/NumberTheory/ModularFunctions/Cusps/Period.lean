/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Positive periods at cusps

At a cusp, a parabolic element gives a nonzero translation after conjugation and
possibly squaring. This yields a positive period even when the group has no least
positive period.
-/

@[expose] public section

open UpperHalfPlane MatrixGroups ModularForm
open scoped Pointwise

namespace SlashInvariantForm

/-- A slash-invariant form has a positive real period in a chart at any cusp. -/
theorem exists_pos_period_at_cusp {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    [Γ.HasDetPlusMinusOne] {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ k]
    (f : F) {c : OnePoint ℝ} (hc : IsCusp c Γ)
    (g : GL (Fin 2) ℝ) (hg : g • OnePoint.infty = c) :
    ∃ h : ℝ, 0 < h ∧ Function.Periodic (((f : ℍ → ℂ) ∣[k] g) ∘ ofComplex) h := by
  let Γ' := ConjAct.toConjAct g⁻¹ • Γ
  have hc' : IsCusp OnePoint.infty Γ' := by
    simpa [Γ', ← hg] using hc.smul g⁻¹
  obtain ⟨γ, hγ, hp, hinf⟩ := hc'
  rw [OnePoint.smul_infty_eq_self_iff] at hinf
  rw [Subgroup.HasDetPlusMinusOne.isParabolic_iff_of_upperTriangular hγ hinf] at hp
  -- A negative unipotent element squares to translation by twice the parameter.
  obtain ⟨x, hx, hxΓ⟩ : ∃ x : ℝ, x ≠ 0 ∧ x ∈ Γ'.strictPeriods := by
    rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, hx, Γ'.mem_strictPeriods_iff.mpr hγ⟩
    · refine ⟨2 • x, by grind, Γ'.mem_strictPeriods_iff.mpr ?_⟩
      simpa only [AddChar.map_nsmul_eq_pow, neg_sq] using Γ'.pow_mem hγ 2
  rcases hx.lt_or_gt with hx | hx
  · exact ⟨-x, neg_pos.mpr hx, SlashInvariantFormClass.periodic_comp_ofComplex (translate f g)
      (Γ'.strictPeriods.neg_mem hxΓ)⟩
  · exact ⟨x, hx, SlashInvariantFormClass.periodic_comp_ofComplex (translate f g) hxΓ⟩

end SlashInvariantForm
