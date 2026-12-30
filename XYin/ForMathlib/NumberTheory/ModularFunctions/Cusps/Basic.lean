/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.GrowthAtCusps
public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.NormalFormGrowth
public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.Period
public import XYin.ForMathlib.NumberTheory.ModularFunctions.NormalFormSlash

import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspFunction

/-!
# Meromorphy at cusps and exponential growth

For canonical meromorphic representatives, a uniform exponential bound is equivalent to
meromorphy in any positive-period q-coordinate. The normal-form hypothesis rules out arbitrary
exceptional values accumulating at a cusp. For slash-invariant forms on groups with
determinants in `{±1}`, the required positive periods follow from the cusp condition.
-/

@[expose] public section

open UpperHalfPlane Function
open scoped MatrixGroups ModularForm

namespace UpperHalfPlane

/-- For a periodic meromorphic function in normal form, the growth bound alone detects
meromorphy at infinity in any positive-period cusp parameter. -/
theorem isOfExponentialGrowth_iff_meromorphicAt_cuspFunction_of_meromorphicNFOn {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) {h : ℝ} (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) :
    IsOfExponentialGrowth f ↔ MeromorphicAt (cuspFunction h f) 0 :=
  ⟨fun hb ↦ (isOfExponentialGrowth_iff_meromorphicAt_cuspFunction hh hper
      (eventually_mdifferentiableAt_of_meromorphicNFOn_of_exponential_bound hf hb)).mp hb,
    isOfExponentialGrowth_of_meromorphicAt_cuspFunction hh hper⟩

/-- The reciprocal of a periodic meromorphic function in normal form with exponential growth has
exponential growth. -/
theorem IsOfExponentialGrowth.inv {f : ℍ → ℂ} (hf : IsOfExponentialGrowth f)
    (hNF : MMeromorphicNF ℂ f) {h : ℝ} (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h) :
    IsOfExponentialGrowth f⁻¹ := by
  rw [isOfExponentialGrowth_iff_meromorphicAt_cuspFunction_of_meromorphicNFOn
    (mmeromorphicNF_iff.mp hNF) hh hper] at hf
  exact isOfExponentialGrowth_of_meromorphicAt_cuspFunction hh (hper.comp Inv.inv)
    (meromorphicAt_cuspFunction_inv hf)

end UpperHalfPlane

namespace OnePoint

/-- A weight-zero function is meromorphic at a cusp if each scaling transform is periodic
with a positive period and its associated cusp function is meromorphic at zero. -/
def IsMeromorphicAt (c : OnePoint ℝ) (f : ℍ → ℂ) : Prop :=
  ∀ g : GL (Fin 2) ℝ, g • ∞ = c →
    ∃ h : ℝ, 0 < h ∧ Periodic ((f ∣[(0 : ℤ)] g) ∘ ofComplex) h ∧
      MeromorphicAt (cuspFunction h (f ∣[(0 : ℤ)] g)) 0

/-- Meromorphy in cusp charts implies exponential growth without a group assumption. -/
theorem IsMeromorphicAt.isOfExponentialGrowthAt {c : OnePoint ℝ} {f : ℍ → ℂ}
    (hf : c.IsMeromorphicAt f) : c.IsOfExponentialGrowthAt f := fun g hg ↦ by
  obtain ⟨h, hh, hper, hmer⟩ := hf g hg
  exact isOfExponentialGrowth_of_meromorphicAt_cuspFunction hh hper hmer

/-- Cusp meromorphy is preserved by pointwise inversion. -/
theorem IsMeromorphicAt.inv {c : OnePoint ℝ} {f : ℍ → ℂ} (hf : c.IsMeromorphicAt f) :
    c.IsMeromorphicAt f⁻¹ := fun g hg ↦ by
  obtain ⟨h, hh, hper, hmer⟩ := hf g hg
  rw [ModularForm.inv_slash_zero]
  exact ⟨h, hh, hper.comp (fun z ↦ (g.det.val ^ 2)⁻¹ • z⁻¹),
    meromorphicAt_cuspFunction_smul _ (meromorphicAt_cuspFunction_inv hmer)⟩

/-- Moving the cusp amounts to slashing the function by the same matrix in weight zero. -/
lemma IsMeromorphicAt.smul_iff {c : OnePoint ℝ} {f : ℍ → ℂ} {g : GL (Fin 2) ℝ} :
    IsMeromorphicAt (g • c) f ↔ IsMeromorphicAt c (f ∣[(0 : ℤ)] g) := by
  rw [IsMeromorphicAt, IsMeromorphicAt, (Equiv.mulLeft g⁻¹).forall_congr_left]
  simp [mul_smul, ← SlashAction.slash_mul]

/-- If each integral transform is periodic and has a meromorphic cusp expansion for some
positive period, the function has exponential growth at every cusp of `SL₂(ℤ)`.
The period may depend on the transformation. -/
theorem isOfExponentialGrowthAt_of_forall_sl2 {f : ℍ → ℂ}
    (hcusp : ∀ γ : SL(2, ℤ), ∃ h : ℝ, 0 < h ∧
      Periodic ((fun τ ↦ f (γ • τ)) ∘ ofComplex) h ∧
      MeromorphicAt (cuspFunction h (fun τ ↦ f (γ • τ))) 0)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : c.IsOfExponentialGrowthAt f :=
  isOfExponentialGrowthAt_of_forall_SL2Z (fun γ ↦ by
    obtain ⟨h, hh, hper, hmero⟩ := hcusp γ
    rw [ModularForm.SL_slash_zero_eq]
    exact isOfExponentialGrowth_of_meromorphicAt_cuspFunction hh hper hmero) hc

/-- The growth criterion agrees with meromorphy in any chosen periodic cusp chart. -/
theorem isOfExponentialGrowthAt_iff_meromorphicAt_cuspFunction {c : OnePoint ℝ} {f : ℍ → ℂ}
    (hf : MMeromorphicNF ℂ f) {g : GL (Fin 2) ℝ} (hg : g • ∞ = c) {h : ℝ} (hh : 0 < h)
    (hper : Periodic ((f ∣[(0 : ℤ)] g) ∘ ofComplex) h) :
    c.IsOfExponentialGrowthAt f ↔ MeromorphicAt (cuspFunction h (f ∣[(0 : ℤ)] g)) 0 :=
  (isOfExponentialGrowthAt_iff hg).trans
    (isOfExponentialGrowth_iff_meromorphicAt_cuspFunction_of_meromorphicNFOn
      (mmeromorphicNF_iff.mp (hf.slash_zero g)) hh hper)

/-- For a canonical slash-invariant meromorphic function, exponential growth and meromorphy
at a cusp are equivalent. The group assumptions ensure positive periods in cusp charts. -/
theorem isOfExponentialGrowthAt_iff_isMeromorphicAt {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetPlusMinusOne] {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ 0]
    (f : F)
    (hf : MMeromorphicNF ℂ (f : ℍ → ℂ)) {c : OnePoint ℝ} (hc : IsCusp c Γ) :
    c.IsOfExponentialGrowthAt f ↔ c.IsMeromorphicAt f := by
  constructor
  · intro hb g hg
    obtain ⟨h, hh, hper⟩ := SlashInvariantForm.exists_pos_period_at_cusp f hc g hg
    exact ⟨h, hh, hper,
      (isOfExponentialGrowthAt_iff_meromorphicAt_cuspFunction hf hg hh hper).mp hb⟩
  · exact IsMeromorphicAt.isOfExponentialGrowthAt

/-- The weight-zero exponential cusp condition is meromorphy in any positive-period
q-coordinate. -/
theorem isExpBoundedAt_zero_iff_meromorphicAt_cuspFunction {c : OnePoint ℝ} {f : ℍ → ℂ}
    (hf : MMeromorphicNF ℂ f) {g : GL (Fin 2) ℝ} (hg : g • ∞ = c) {h : ℝ} (hh : 0 < h)
    (hper : Periodic ((f ∣[(0 : ℤ)] g) ∘ ofComplex) h) :
    c.IsExpBoundedAt f 0 ↔ MeromorphicAt (cuspFunction h (f ∣[(0 : ℤ)] g)) 0 :=
  isOfExponentialGrowthAt_iff_meromorphicAt_cuspFunction hf hg hh hper

/-- For a canonical slash-invariant function on a group with determinants in `{±1}`,
the period-free weight-zero exponential condition equals the usual meromorphic cusp condition. -/
theorem isExpBoundedAt_zero_iff_isMeromorphicAt {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetPlusMinusOne] {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ 0]
    (f : F) (hf : MMeromorphicNF ℂ (f : ℍ → ℂ))
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : c.IsExpBoundedAt f 0 ↔ c.IsMeromorphicAt f :=
  isOfExponentialGrowthAt_iff_isMeromorphicAt f hf hc

/-- The reciprocal of a canonical slash-invariant meromorphic function with exponential growth
at a cusp has exponential growth at that cusp. The group assumptions ensure positive periods in
cusp charts. -/
theorem IsOfExponentialGrowthAt.inv {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetPlusMinusOne] {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ 0]
    (f : F) (hf : MMeromorphicNF ℂ (f : ℍ → ℂ))
    {c : OnePoint ℝ} (hc : IsCusp c Γ) (hgrowth : c.IsOfExponentialGrowthAt f) :
    c.IsOfExponentialGrowthAt (f : ℍ → ℂ)⁻¹ :=
  ((isOfExponentialGrowthAt_iff_isMeromorphicAt f hf hc).mp hgrowth).inv.isOfExponentialGrowthAt

end OnePoint

namespace SlashInvariantForm

/-- The period-free growth condition at all cusps is equivalent to meromorphy at all cusps. -/
theorem exponential_growth_at_cusps_iff {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetPlusMinusOne] {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ 0]
    (f : F) (hf : MMeromorphicNF ℂ (f : ℍ → ℂ)) :
    (∀ c, IsCusp c Γ → c.IsOfExponentialGrowthAt f) ↔ ∀ c, IsCusp c Γ → c.IsMeromorphicAt f :=
  forall_congr' fun _ ↦ forall_congr' fun hc ↦
    OnePoint.isOfExponentialGrowthAt_iff_isMeromorphicAt f hf hc

/-- The modular-function cusp field can equivalently be given by the usual q-coordinate
meromorphy condition. -/
theorem exp_bounded_at_cusps_zero_iff {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetPlusMinusOne] {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ 0]
    (f : F) (hf : MMeromorphicNF ℂ (f : ℍ → ℂ)) :
    (∀ c, IsCusp c Γ → c.IsExpBoundedAt f 0) ↔ ∀ c, IsCusp c Γ → c.IsMeromorphicAt f :=
  exponential_growth_at_cusps_iff f hf

end SlashInvariantForm
