/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficientwise criteria for formal power series

Membership in the range of a coefficient map and divisibility by a constant series can both
be checked one coefficient at a time. If `c` divides all coefficients of a series, scaling its
image under `φ` by `b` preserves the range whenever `b * φ c` lies in the range of `φ`. This
applies to fractions in a localisation and to inverses in a division semiring.
-/

public section

namespace MvPowerSeries

variable {σ R A : Type*} [Semiring R] [Semiring A]

/-- A series is in the image of the induced map iff each coefficient is in the image of `φ`. -/
lemma mem_range_map_iff_coeff (φ : R →+* A) (f : MvPowerSeries σ A) :
    f ∈ Set.range (map φ) ↔ ∀ n : σ →₀ ℕ, f.coeff n ∈ Set.range φ := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact ⟨g.coeff n, rfl⟩
  · intro h
    choose g hg using h
    exact ⟨g, funext hg⟩

/-- A constant series divides a power series iff the constant divides each coefficient. -/
lemma C_dvd_iff {c : R} {f : MvPowerSeries σ R} : C c ∣ f ↔ ∀ n : σ →₀ ℕ, c ∣ f.coeff n := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact ⟨g.coeff n, coeff_C_mul n g c⟩
  · intro h
    choose g hg using h
    exact ⟨g, ext fun n ↦ (hg n).trans (coeff_C_mul n g c).symm⟩

/-- A mapped series whose source coefficients are divisible by `c` stays in the image after
scaling by any `b` for which `b * φ c` is in the image of the coefficient map. -/
lemma smul_mem_range_map_of_dvd {φ : R →+* A} {c : R} {g : MvPowerSeries σ R} {b : A}
    (hb : b * φ c ∈ Set.range φ) (hd : ∀ n, c ∣ g.coeff n) :
    b • map φ g ∈ Set.range (map φ) := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨q, rfl⟩ := C_dvd_iff.mpr hd
  refine ⟨C a * q, ?_⟩
  rw [map_mul, map_C, ha, map_mul, mul_assoc, map_mul, map_C, smul_eq_C_mul]

/-- A fraction in a localisation can be applied to a mapped series when its denominator
divides all coefficients of the source series. -/
lemma mk'_smul_mem_range_map_of_dvd {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {M : Submonoid R} [IsLocalization M S] (r : R) (c : M) {g : MvPowerSeries σ R}
    (hd : ∀ n, (c : R) ∣ g.coeff n) :
    IsLocalization.mk' S r c • map (algebraMap R S) g ∈ Set.range (map (algebraMap R S)) :=
  smul_mem_range_map_of_dvd ⟨r, (IsLocalization.mk'_spec S r c).symm⟩ hd

/-- Dividing a mapped series by the image of a common coefficient divisor preserves the
range, including when the divisor maps to zero. -/
lemma inv_smul_mem_range_map_of_dvd {K : Type*} [DivisionSemiring K] {φ : R →+* K}
    {c : R} {g : MvPowerSeries σ R} (hd : ∀ n, c ∣ g.coeff n) :
    (φ c)⁻¹ • map φ g ∈ Set.range (map φ) := by
  refine smul_mem_range_map_of_dvd ?_ hd
  by_cases h : φ c = 0
  · exact ⟨0, by rw [map_zero, h, mul_zero]⟩
  exact ⟨1, by rw [map_one, inv_mul_cancel₀ h]⟩

end MvPowerSeries

namespace PowerSeries

variable {R A : Type*} [Semiring R] [Semiring A]

/-- A series is in the image of the induced map iff each coefficient is in the image of `φ`. -/
lemma mem_range_map_iff_coeff (φ : R →+* A) (f : PowerSeries A) :
    f ∈ Set.range (map φ) ↔ ∀ n : ℕ, f.coeff n ∈ Set.range φ :=
  (MvPowerSeries.mem_range_map_iff_coeff φ f).trans (Finsupp.uniqueEquiv ()).forall_congr_left

/-- A constant series divides a power series iff the constant divides each coefficient. -/
lemma C_dvd_iff {c : R} {f : PowerSeries R} : C c ∣ f ↔ ∀ n : ℕ, c ∣ f.coeff n :=
  (MvPowerSeries.C_dvd_iff (c := c) (f := f)).trans (Finsupp.uniqueEquiv ()).forall_congr_left

end PowerSeries
