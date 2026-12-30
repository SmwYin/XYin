/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.RingTheory.PowerSeries.Basic

/-!
# Power series with coefficients in a base ring

This file develops the predicate `HasCoeffsIn R A x`: a formal power series `x ∈ A⟦X⟧` arises by
base change from `R⟦X⟧` along `algebraMap R A`. For `R = ℤ`, the predicate says that each
coefficient lies in the image of the integers in the target ring.

## Main definitions

* `HasCoeffsIn`: membership in the range subalgebra of
  `PowerSeries.mapAlgHom (Algebra.ofId R A)`.
* `toHasCoeffsInPowerSeries`: a lift to `R⟦X⟧` of a power series with coefficients in `R`.
* `IntegralPowerSeries.IsIntegralPowerSeries`, `IntegralPowerSeries.toIntegralPowerSeries`:
  power series with coefficients in the image of the integers, and their integer lifts.

## Main results

* `hasCoeffsIn_iff_coeff`: coefficientwise characterization of `HasCoeffsIn`.
* `toHasCoeffsInPowerSeries_eq_of_map_eq` identifies the chosen lift when the coefficient map
  is injective.
* `IntegralPowerSeries.coeff_toIntegralPowerSeries_cast`: the integer lift has the expected
  coefficients.
* `HasCoeffsIn.inv_smul_of_dvd` allows division by a common divisor of the coefficients of a lift.
-/

@[expose] public section

namespace PowerSeries

section BaseChange

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The `R`-subalgebra of `A⟦X⟧` of power series arising by base change from `R⟦X⟧`. -/
noncomputable def mapSubalgebra : Subalgebra R (PowerSeries A) :=
  (PowerSeries.mapAlgHom (Algebra.ofId R A)).range

/-- The power series `x ∈ A⟦X⟧` has all its coefficients in the image of `algebraMap R A`. -/
def HasCoeffsIn (x : PowerSeries A) : Prop := x ∈ mapSubalgebra R A

/-- A power series lies in the base-change subalgebra iff every coefficient lies in the image of
`algebraMap R A`. -/
lemma hasCoeffsIn_iff_coeff (f : PowerSeries A) : HasCoeffsIn R A f ↔
    ∀ n : ℕ, ∃ r : R, PowerSeries.coeff n f = algebraMap R A r := by
  change f ∈ Set.range (PowerSeries.map (algebraMap R A)) ↔ _
  rw [PowerSeries.mem_range_map_iff_coeff]
  simp only [Set.mem_range, eq_comm]

/-- A (noncanonical) lift to `R⟦X⟧` of a power series with coefficients in `R`. -/
noncomputable def toHasCoeffsInPowerSeries {f : PowerSeries A} (hf : HasCoeffsIn R A f) :
    PowerSeries R :=
  Classical.choose hf

/-- Mapping the chosen lift back along `algebraMap R A` recovers the original series. -/
lemma map_toHasCoeffsInPowerSeries {f : PowerSeries A} (hf : HasCoeffsIn R A f) :
    PowerSeries.mapAlgHom (Algebra.ofId R A) (toHasCoeffsInPowerSeries R A hf) = f :=
  Classical.choose_spec hf

/-- The lift `toHasCoeffsInPowerSeries` has the expected coefficients. -/
lemma coeff_toHasCoeffsInPowerSeries {f : PowerSeries A} (hf : HasCoeffsIn R A f) (n : ℕ) :
    algebraMap R A ((toHasCoeffsInPowerSeries R A hf).coeff n) = f.coeff n :=
  congrArg (PowerSeries.coeff n) (map_toHasCoeffsInPowerSeries R A hf)

variable {R A} in
/-- If the coefficient map is injective, any lift of `f` agrees with the chosen lift. -/
lemma toHasCoeffsInPowerSeries_eq_of_map_eq (hinj : Function.Injective (algebraMap R A))
    {f : PowerSeries A} (hf : HasCoeffsIn R A f) {g : PowerSeries R}
    (hg : PowerSeries.map (algebraMap R A) g = f) : toHasCoeffsInPowerSeries R A hf = g :=
  PowerSeries.map_injective (algebraMap R A) hinj
    ((map_toHasCoeffsInPowerSeries R A hf).trans hg.symm)

variable {R A}

/-- The zero series has all its coefficients in the image of `algebraMap R A`. -/
lemma HasCoeffsIn.zero : HasCoeffsIn R A (0 : PowerSeries A) :=
  (mapSubalgebra R A).zero_mem

/-- The constant series `1` comes from `1` in the base ring. -/
lemma HasCoeffsIn.one : HasCoeffsIn R A (1 : PowerSeries A) :=
  (mapSubalgebra R A).one_mem

/-- Power series with coefficients in the image of `algebraMap R A` are closed under addition. -/
lemma HasCoeffsIn.add {x y : PowerSeries A} (hx : HasCoeffsIn R A x) (hy : HasCoeffsIn R A y) :
    HasCoeffsIn R A (x + y) :=
  (mapSubalgebra R A).add_mem hx hy

/-- Convolution preserves membership of coefficients in the image of `algebraMap R A`. -/
lemma HasCoeffsIn.mul {x y : PowerSeries A} (hx : HasCoeffsIn R A x) (hy : HasCoeffsIn R A y) :
    HasCoeffsIn R A (x * y) :=
  (mapSubalgebra R A).mul_mem hx hy

/-- The base-change subalgebra is closed under natural powers, including the zeroth power. -/
lemma HasCoeffsIn.pow {x : PowerSeries A} (hx : HasCoeffsIn R A x) (n : ℕ) :
    HasCoeffsIn R A (x ^ n) :=
  (mapSubalgebra R A).pow_mem hx n

/-- Scalar multiplication by an element of `R` preserves the base-change subalgebra. -/
lemma HasCoeffsIn.smul (r : R) {x : PowerSeries A} (hx : HasCoeffsIn R A x) :
    HasCoeffsIn R A (r • x) :=
  (mapSubalgebra R A).smul_mem hx r

/-- The image of a base scalar in `PowerSeries A` lies in the base-change subalgebra. -/
lemma HasCoeffsIn.of_algebraMap (r : R) : HasCoeffsIn R A (algebraMap R (PowerSeries A) r) :=
  (mapSubalgebra R A).algebraMap_mem r

/-- The constant series `PowerSeries.C (algebraMap R A r)` comes from `PowerSeries.C r`. -/
lemma HasCoeffsIn.C_algebraMap (r : R) : HasCoeffsIn R A (PowerSeries.C (algebraMap R A r)) :=
  ⟨PowerSeries.C r, PowerSeries.map_C (algebraMap R A) r⟩

/-- The formal variable `X` is the image of `X` under the coefficient map. -/
lemma HasCoeffsIn.X : HasCoeffsIn R A (PowerSeries.X : PowerSeries A) :=
  ⟨PowerSeries.X, PowerSeries.map_X (algebraMap R A)⟩

/-- A finite sum lies in the base-change subalgebra if each summand indexed by `s` does. -/
lemma HasCoeffsIn.finset_sum {ι : Type*} {s : Finset ι} {x : ι → PowerSeries A}
    (hx : ∀ i ∈ s, HasCoeffsIn R A (x i)) : HasCoeffsIn R A (∑ i ∈ s, x i) :=
  (mapSubalgebra R A).sum_mem hx

/-- A finite product lies in the base-change subalgebra if each factor indexed by `s` does. -/
lemma HasCoeffsIn.finset_prod {A : Type*} [CommSemiring A] [Algebra R A] {ι : Type*} {s : Finset ι}
    {x : ι → PowerSeries A} (hx : ∀ i ∈ s, HasCoeffsIn R A (x i)) :
    HasCoeffsIn R A (∏ i ∈ s, x i) :=
  (mapSubalgebra R A).prod_mem hx

end BaseChange

/-- If `c` divides every coefficient of a lift `g`, scaling `f` by the inverse of the image of
`c` preserves membership in the base-change subalgebra. If that image is zero, so is the result. -/
lemma HasCoeffsIn.inv_smul_of_dvd {R K : Type*} [CommSemiring R] [DivisionSemiring K]
    [Algebra R K] {c : R} {f : PowerSeries K} {g : PowerSeries R}
    (hg : PowerSeries.map (algebraMap R K) g = f) (hd : ∀ n : ℕ, c ∣ g.coeff n) :
    HasCoeffsIn R K ((algebraMap R K c)⁻¹ • f) := by
  by_cases hc : algebraMap R K c = 0
  · simpa [hc] using HasCoeffsIn.zero (R := R) (A := K)
  subst f
  obtain ⟨q, rfl⟩ := PowerSeries.C_dvd_iff.mpr hd
  rw [map_mul, PowerSeries.map_C, ← PowerSeries.smul_eq_C_mul, inv_smul_smul₀ hc]
  exact ⟨q, rfl⟩

/-- Over a commutative base ring, the base-change subalgebra is closed under negation. -/
lemma HasCoeffsIn.neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x : PowerSeries A}
    (hx : HasCoeffsIn R A x) : HasCoeffsIn R A (-x) :=
  (mapSubalgebra R A).neg_mem hx

/-- Over a commutative base ring, the base-change subalgebra is closed under subtraction. -/
lemma HasCoeffsIn.sub {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x y : PowerSeries A}
    (hx : HasCoeffsIn R A x) (hy : HasCoeffsIn R A y) : HasCoeffsIn R A (x - y) :=
  (mapSubalgebra R A).sub_mem hx hy

end PowerSeries

namespace IntegralPowerSeries

open PowerSeries

variable {A : Type*} [Ring A]

/-- Every coefficient of the power series is the image of an integer. -/
abbrev IsIntegralPowerSeries (x : PowerSeries A) : Prop :=
  HasCoeffsIn ℤ A x

/-- A power series is integral iff every coefficient is the coercion of an integer. -/
lemma isIntegralPowerSeries_iff_coeff (f : PowerSeries A) : IsIntegralPowerSeries f ↔
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n f = z :=
  hasCoeffsIn_iff_coeff ℤ A f

/-- The integer-coefficient lift of an integral power series. -/
noncomputable abbrev toIntegralPowerSeries {f : PowerSeries A} (hf : IsIntegralPowerSeries f) :
    PowerSeries ℤ :=
  toHasCoeffsInPowerSeries ℤ A hf

/-- Mapping the integer lift into `PowerSeries A` recovers the original series. -/
lemma map_toIntegralPowerSeries {f : PowerSeries A} (hf : IsIntegralPowerSeries f) :
    PowerSeries.map (algebraMap ℤ A) (toIntegralPowerSeries hf) = f :=
  map_toHasCoeffsInPowerSeries ℤ A hf

/-- The coefficients of the integer lift, cast back to `A`, are the original coefficients. -/
lemma coeff_toIntegralPowerSeries_cast {f : PowerSeries A} (hf : IsIntegralPowerSeries f) (n : ℕ) :
    ((toIntegralPowerSeries hf).coeff n : A) = f.coeff n :=
  coeff_toHasCoeffsInPowerSeries ℤ A hf n

end IntegralPowerSeries
