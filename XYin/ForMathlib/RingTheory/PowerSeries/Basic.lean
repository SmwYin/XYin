/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficientwise criteria for formal power series

Membership in the range of a coefficient map and divisibility by a constant series can both
be checked one coefficient at a time.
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
