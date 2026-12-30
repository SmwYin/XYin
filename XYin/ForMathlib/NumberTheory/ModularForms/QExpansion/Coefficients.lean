/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import XYin.ForMathlib.RingTheory.PowerSeries.HasCoeffsIn

/-!
# Coefficient conditions on modular forms

For a fixed weight and positive strict period, the q-expansion is a complex linear map.
After restricting scalars to `R`, its inverse image of the series with coefficients in `R`
is the submodule of modular forms with those coefficient restrictions.
-/

@[expose] public section

open UpperHalfPlane

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {h : ℝ}

/-- The q-expansion map for a fixed weight and a positive strict period. -/
noncomputable def qExpansionLinearMap (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ) :
    ModularForm Γ k →ₗ[ℂ] PowerSeries ℂ :=
  { qExpansionAddHom hh hΓ k with map_smul' c f := ModularForm.qExpansion_smul hh hΓ c f }

/-- The linear map takes a modular form to its usual q-expansion. -/
@[simp] lemma qExpansionLinearMap_apply (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ)
    (f : ModularForm Γ k) : qExpansionLinearMap hh hΓ k f = qExpansion h f := rfl

end ModularForm

namespace IntegralPowerSeries

/-- The `R`-module structure on modular forms obtained by restricting the `ℂ`-action along a
scalar tower `R → ℂ`.  Scoped: at `R = ℕ, ℤ, ℝ, ℂ` it would form non-defeq diamonds with the
module instances provided by mathlib. -/
noncomputable scoped instance (R : Type*) [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [Γ.HasDetOne] : Module R (ModularForm Γ k) :=
  FunLike.module

/-- The `R`-submodule of modular forms of weight `k` whose `q`-expansion with period `h` has all
coefficients in `R`. -/
noncomputable def modularFormQExpansionSubmodule (R : Type*) [CommSemiring R] [Algebra R ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k : ℤ) (h : ℝ) (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) : Submodule R (ModularForm Γ k) :=
  have : IsScalarTower R ℂ (ModularForm Γ k) := FunLike.isScalarTower
  (PowerSeries.mapSubalgebra R ℂ).toSubmodule.comap
    ((ModularForm.qExpansionLinearMap hh hΓ k).restrictScalars R)

/-- Membership is the coefficient condition on the q-expansion. -/
@[simp] lemma mem_modularFormQExpansionSubmodule (R : Type*) [CommSemiring R] [Algebra R ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (f : ModularForm Γ k) :
    f ∈ modularFormQExpansionSubmodule R k h hh hΓ ↔
      PowerSeries.HasCoeffsIn R ℂ (qExpansion h f) :=
  Iff.rfl

/-- Taking `q`-expansions commutes with scalar multiplication by elements of `R`, acting through
`algebraMap R ℂ`. -/
lemma qExpansion_smul_algebra (R : Type*) [CommSemiring R] [Algebra R ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [Γ.HasDetOne] {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (r : R) (f : ModularForm Γ k) :
    qExpansion h (r • f) = (algebraMap R ℂ r) • qExpansion h f := by
  simpa only [ModularForm.qExpansionLinearMap_apply, FunLike.coe_smul, algebraMap_smul] using
    map_smul (ModularForm.qExpansionLinearMap hh hΓ k) (algebraMap R ℂ r) f

end IntegralPowerSeries
