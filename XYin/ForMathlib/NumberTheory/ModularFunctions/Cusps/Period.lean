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

A slash-invariant form for a discrete group with determinants in `{±1}` has a positive real
period in every cusp chart. Mathlib's pointwise subgroup action transports discreteness and
the determinant condition under conjugation. The strict width at infinity of the conjugate
subgroup supplies the period.
-/

@[expose] public section

open UpperHalfPlane MatrixGroups ModularForm
open scoped Pointwise

namespace SlashInvariantForm

/-- A slash-invariant form has a positive real period in a chart at any cusp. -/
theorem exists_pos_period_at_cusp {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [DiscreteTopology Γ]
    [Γ.HasDetPlusMinusOne] (f : SlashInvariantForm Γ k) {c : OnePoint ℝ} (hc : IsCusp c Γ)
    (g : GL (Fin 2) ℝ) (hg : g • OnePoint.infty = c) :
    ∃ h : ℝ, 0 < h ∧ Function.Periodic (((f : ℍ → ℂ) ∣[k] g) ∘ ofComplex) h := by
  let Γ' := ConjAct.toConjAct g⁻¹ • Γ
  have hc' : IsCusp OnePoint.infty Γ' := by
    simpa [Γ', ← hg] using hc.smul g⁻¹
  exact ⟨Γ'.strictWidthInfty, Γ'.strictWidthInfty_pos_iff.mpr hc',
    SlashInvariantFormClass.periodic_comp_ofComplex (translate f g)
      Γ'.strictWidthInfty_mem_strictPeriods⟩

end SlashInvariantForm
