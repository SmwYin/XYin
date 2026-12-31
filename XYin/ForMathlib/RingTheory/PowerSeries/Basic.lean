/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import XYin.ForMathlib.Algebra.Group.Hom

import Mathlib.Data.Set.Prod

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
  change f ∈ Set.range (Pi.map fun _ : σ →₀ ℕ ↦ (φ : R → A)) ↔ _
  rw [Set.range_piMap]
  exact ⟨fun h n ↦ h n (Set.mem_univ n), fun h n _ ↦ h n⟩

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
    b • map φ g ∈ Set.range (map φ) :=
  (mem_range_map_iff_coeff φ _).mpr fun n ↦ mul_mem_range_of_dvd hb (hd n)

section Localization

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  {M : Submonoid R} [IsLocalization M S]

/-- A fraction times a mapped series lifts exactly when each coefficient satisfies
the cross-multiplied equality after multiplication by some element of the submonoid.
The extra multiplier allows the localisation map to have a kernel. -/
lemma mk'_smul_mem_range_map_iff (r : R) (c : M) (g : MvPowerSeries σ R) :
    IsLocalization.mk' S r c • map (algebraMap R S) g ∈ Set.range (map (algebraMap R S)) ↔
      ∀ n, ∃ q : R, ∃ t : M, (t : R) * ((c : R) * q) = (t : R) * (r * g.coeff n) := by
  rw [mem_range_map_iff_coeff]
  refine forall_congr' fun n ↦ ?_
  rw [Set.mem_range]
  refine exists_congr fun q ↦ ?_
  rw [← IsLocalization.eq_iff_exists M S, map_mul, map_mul, coeff_smul, coeff_map,
    ← (IsLocalization.map_units S c).mul_right_inj, ← mul_assoc, IsLocalization.mk'_spec']

/-- A fraction preserves the lift if the denominator divides the product of the numerator
with each coefficient. -/
lemma mk'_smul_mem_range_map_of_dvd_mul (r : R) (c : M) {g : MvPowerSeries σ R}
    (hd : ∀ n, (c : R) ∣ r * g.coeff n) :
    IsLocalization.mk' S r c • map (algebraMap R S) g ∈ Set.range (map (algebraMap R S)) := by
  apply (mk'_smul_mem_range_map_iff r c g).mpr
  intro n
  obtain ⟨q, hq⟩ := hd n
  exact ⟨q, 1, by rw [hq]⟩

/-- A fraction in a localisation can be applied to a mapped series when its denominator
divides all coefficients of the source series. -/
lemma mk'_smul_mem_range_map_of_dvd (r : R) (c : M) {g : MvPowerSeries σ R}
    (hd : ∀ n, (c : R) ∣ g.coeff n) :
    IsLocalization.mk' S r c • map (algebraMap R S) g ∈ Set.range (map (algebraMap R S)) :=
  mk'_smul_mem_range_map_of_dvd_mul r c fun n ↦ dvd_mul_of_dvd_right (hd n) r

end Localization

/-- Dividing a mapped series by the image of a common coefficient divisor preserves the
range, including when the divisor maps to zero. -/
lemma inv_smul_mem_range_map_of_dvd {K : Type*} [DivisionSemiring K] {φ : R →+* K}
    {c : R} {g : MvPowerSeries σ R} (hd : ∀ n, c ∣ g.coeff n) :
    (φ c)⁻¹ • map φ g ∈ Set.range (map φ) :=
  (mem_range_map_iff_coeff φ _).mpr fun n ↦ inv_mul_mem_range_of_dvd (φ := φ) (hd n)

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
