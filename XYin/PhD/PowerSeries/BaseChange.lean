/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Basic.Complex.Basic
public import XYin.ForMathlib.RingTheory.PowerSeries.Basic

/-! # Coefficient formulas for base change of formal power series -/

@[expose] public section

/-- The coefficientwise base-change map on formal power series, packaged as an `R`-algebra
homomorphism `R⟦X⟧ →ₐ[R] A⟦X⟧`. -/
def powerSeriesMapAlgHom (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : PowerSeries R →ₐ[R] PowerSeries A :=
  PowerSeries.mapAlgHom (Algebra.ofId R A)

@[simp]
lemma powerSeriesMapAlgHom_apply (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (f : PowerSeries R) : powerSeriesMapAlgHom R A f = f.map (algebraMap R A) :=
  rfl

lemma coeff_powerSeriesMapAlgHom (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (f : PowerSeries R) (n : ℕ) :
    (powerSeriesMapAlgHom R A f).coeff n = algebraMap R A (f.coeff n) := by
  simp

/-- The coefficients of the base change of an integer power series to `ℂ` are the casts of its
coefficients. -/
@[simp]
lemma coeff_mapAlgHom_ofId_int (F : PowerSeries ℤ) (n : ℕ) :
    (PowerSeries.mapAlgHom (Algebra.ofId ℤ ℂ) F).coeff n = (F.coeff n : ℂ) := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- The coefficientwise coercion `R⟦X⟧ → ℂ⟦X⟧` as a ring homomorphism. -/
abbrev coeToComplexPowerSeries.ringHom (R : Type*) [CommRing R] [Algebra R ℂ] :
    PowerSeries R →+* PowerSeries ℂ := (powerSeriesMapAlgHom R ℂ).toRingHom

@[simp]
lemma coeToComplexPowerSeries.ringHom_apply (R : Type*) [CommRing R] [Algebra R ℂ]
    (f : PowerSeries R) : coeToComplexPowerSeries.ringHom R f = f.map (algebraMap R ℂ) :=
  rfl

lemma coeToComplexPowerSeries.coeff_ringHom (R : Type*) [CommRing R] [Algebra R ℂ]
    (f : PowerSeries R) (n : ℕ) :
    (coeToComplexPowerSeries.ringHom R f).coeff n = algebraMap R ℂ (f.coeff n) :=
  coeff_powerSeriesMapAlgHom R ℂ f n

/-- The coefficients of the complexification of an integer power series are the casts of its
coefficients. -/
lemma coeToComplexPowerSeries.coeff_ringHom_int (f : PowerSeries ℤ) (n : ℕ) :
    (coeToComplexPowerSeries.ringHom ℤ f).coeff n = (f.coeff n : ℂ) :=
  coeff_mapAlgHom_ofId_int f n
