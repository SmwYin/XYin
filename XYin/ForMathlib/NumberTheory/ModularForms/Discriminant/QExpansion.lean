/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

public import XYin.ForMathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import XYin.ForMathlib.RingTheory.PowerSeries.HasCoeffsIn

/-!
# Integral q-expansions of the Eisenstein series and the discriminant

This file constructs integral q-expansions of mathlib's level-one Eisenstein series
`ModularForm.E₄`, `ModularForm.E₆` and of the modular discriminant `ModularForm.discriminant`, and
proves the divisibility needed to define the integral Ramanujan tau coefficients.

## Main definitions

* `integralE4`, `integralE6`: integral lifts of the Eisenstein-series q-expansions.
* `integralDelta`: the integral q-expansion of the modular discriminant.
* `ramanujanTau`: the coefficients of `integralDelta`.

## Main results

* `E₄_isIntegralPowerSeries`, `E₆_isIntegralPowerSeries`: integrality of Eisenstein q-expansions.
* `eisenstein_difference_coeff_dvd` proves that each coefficient of the numerator of the
  discriminant is divisible by `1728`.
* `discriminant_isIntegralPowerSeries`: integrality of the discriminant q-expansion.
-/

@[expose] public section

open Complex ModularForm ModularFormClass ArithmeticFunction UpperHalfPlane IntegralPowerSeries
open scoped MatrixGroups

noncomputable section

private lemma E₄_qExpansion_coeff_intCast (n : ℕ) :
    (qExpansion 1 E₄).coeff n = ((if n = 0 then 1 else 240 * (sigma 3 n : ℤ) : ℤ) : ℂ) := by
  simpa using ModularForm.E₄_qExpansion_coeff n

private lemma E₆_qExpansion_coeff_intCast (n : ℕ) :
    (qExpansion 1 E₆).coeff n = ((if n = 0 then 1 else -504 * (sigma 5 n : ℤ) : ℤ) : ℂ) := by
  simpa using ModularForm.E₆_qExpansion_coeff n

/-- The q-expansion of the normalized weight-four Eisenstein series has integral coefficients. -/
lemma E₄_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 E₄) :=
  (isIntegralPowerSeries_iff_coeff _).2 fun n ↦ ⟨_, E₄_qExpansion_coeff_intCast n⟩

/-- The q-expansion of the normalized weight-six Eisenstein series has integral coefficients. -/
lemma E₆_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 E₆) :=
  (isIntegralPowerSeries_iff_coeff _).2 fun n ↦ ⟨_, E₆_qExpansion_coeff_intCast n⟩

/-- The integral q-expansion of the normalized weight-four Eisenstein series. -/
def integralE4 : PowerSeries ℤ := toIntegralPowerSeries E₄_isIntegralPowerSeries

/-- The integral q-expansion of the normalized weight-six Eisenstein series. -/
def integralE6 : PowerSeries ℤ := toIntegralPowerSeries E₆_isIntegralPowerSeries

/-- The coefficients of `integralE4`: `E₄ = 1 + 240 ∑ σ₃(n) qⁿ`. -/
lemma integralE4_coeff (n : ℕ) :
    integralE4.coeff n = if n = 0 then 1 else 240 * (sigma 3 n : ℤ) := by
  exact_mod_cast (coeff_toIntegralPowerSeries_cast _ n).trans (E₄_qExpansion_coeff_intCast n)

/-- The coefficients of `integralE6`: `E₆ = 1 - 504 ∑ σ₅(n) qⁿ`. -/
lemma integralE6_coeff (n : ℕ) :
    integralE6.coeff n = if n = 0 then 1 else -504 * (sigma 5 n : ℤ) := by
  exact_mod_cast (coeff_toIntegralPowerSeries_cast _ n).trans (E₆_qExpansion_coeff_intCast n)

/-- The constant coefficient of `integralE4` is `1`. -/
lemma integralE4_coeff_zero : integralE4.coeff 0 = 1 := by
  rw [integralE4_coeff, ite_eq_left rfl]

/-- The constant coefficient of `integralE6` is `1`. -/
lemma integralE6_coeff_zero : integralE6.coeff 0 = 1 := by
  rw [integralE6_coeff, ite_eq_left rfl]

/-- For positive `n`, the `n`-th coefficient of `integralE4` is `240 * σ₃ n`. -/
lemma integralE4_coeff_of_pos (n : ℕ) (hn : 1 ≤ n) :
    integralE4.coeff n = (240 : ℤ) * sigma 3 n := by
  simp [integralE4_coeff, Nat.one_le_iff_ne_zero.1 hn]

/-- For positive `n`, the `n`-th coefficient of `integralE6` is `-(504 * σ₅ n)`. -/
lemma integralE6_coeff_of_pos (n : ℕ) (hn : 1 ≤ n) :
    integralE6.coeff n = -((504 : ℤ) * sigma 5 n) := by
  simp [integralE6_coeff, Nat.one_le_iff_ne_zero.1 hn]

/-- The q-expansion of any natural power of `E₄` has integral coefficients. -/
lemma E₄_pow_isIntegralPowerSeries (n : ℕ) : IsIntegralPowerSeries (qExpansion 1 (E₄ ^ n)) := by
  rw [← ModularForm.coe_pow, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  exact PowerSeries.HasCoeffsIn.pow E₄_isIntegralPowerSeries n

private lemma twelve_dvd_weighted_sigma_aux (n : ℕ) : 12 ∣ 5 * sigma 3 n + 7 * sigma 5 n := by
  have h (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    generalize (d : ZMod 12) = x
    revert x
    decide
  simpa [sigma_apply, Finset.mul_sum, Finset.sum_add_distrib] using
    Finset.dvd_sum fun d (_ : d ∈ n.divisors) ↦ h d

local notation "e4Bar" => (integralE4 - 1)

local notation "e6Bar" => (integralE6 - 1)

private lemma C_dvd_e4Bar : PowerSeries.C 240 ∣ e4Bar := by
  refine PowerSeries.C_dvd_iff.mpr fun m ↦ ?_
  rw [map_sub, integralE4_coeff, PowerSeries.coeff_one]
  split_ifs <;> simp

private lemma C_dvd_e6Bar : PowerSeries.C 504 ∣ e6Bar := by
  refine PowerSeries.C_dvd_iff.mpr fun m ↦ ?_
  rw [map_sub, integralE6_coeff, PowerSeries.coeff_one]
  split_ifs <;> simp

-- The linear terms need the congruence between σ₃ and σ₅.
private lemma linear_part_coeff_dvd (n : ℕ) :
    (1728 : ℤ) ∣ (PowerSeries.C 3 * e4Bar - PowerSeries.C 2 * e6Bar).coeff n := by
  simp only [map_sub, PowerSeries.coeff_C_mul, integralE4_coeff, integralE6_coeff,
    PowerSeries.coeff_one]
  split_ifs
  · simp
  · obtain ⟨c, hc⟩ := twelve_dvd_weighted_sigma_aux n
    have hc' := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hc'
    exact ⟨c, by linear_combination 144 * hc'⟩

/-- Every coefficient of `integralE4 ^ 3 - integralE6 ^ 2` is divisible by `1728`. -/
lemma eisenstein_difference_coeff_dvd (n : ℕ) :
    1728 ∣ (integralE4 ^ 3 - integralE6 ^ 2).coeff n := by
  -- Writing `E₄ = 1 + e₄` and `E₆ = 1 + e₆`, where `240 ∣ e₄` and `504 ∣ e₆` coefficientwise,
  -- `E₄³ - E₆² = (e₄³ + 3e₄² - e₆²) + (3e₄ - 2e₆)`. The nonlinear terms are divisible by `1728`
  -- individually. The linear part has coefficients `144 (5σ₃(n) + 7σ₅(n))`.
  have hid : integralE4 ^ 3 - integralE6 ^ 2 = e4Bar ^ 3 + PowerSeries.C 3 * e4Bar ^ 2 -
      e6Bar ^ 2 + (PowerSeries.C 3 * e4Bar - PowerSeries.C 2 * e6Bar) := by
    simp only [map_ofNat]
    ring
  rw [hid, map_add]
  refine dvd_add (PowerSeries.C_dvd_iff.mp (dvd_sub (dvd_add ?_ ?_) ?_) n) (linear_part_coeff_dvd n)
  · refine (map_dvd PowerSeries.C (by norm_num : (1728 : ℤ) ∣ 240 ^ 3)).trans ?_
    simpa only [map_pow] using pow_dvd_pow_of_dvd C_dvd_e4Bar 3
  · refine (map_dvd PowerSeries.C (by norm_num : (1728 : ℤ) ∣ 3 * 240 ^ 2)).trans ?_
    rw [map_mul, map_pow]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd C_dvd_e4Bar 2)
  · refine (map_dvd PowerSeries.C (by norm_num : (1728 : ℤ) ∣ 504 ^ 2)).trans ?_
    simpa only [map_pow] using pow_dvd_pow_of_dvd C_dvd_e6Bar 2

/-- Complexifying `integralE4 ^ 3 - integralE6 ^ 2` recovers the q-expansion of the modular
form `E₄ ^ 3 - E₆ ^ 2`. -/
lemma map_integralE4_pow_three_sub_integralE6_pow_two :
    PowerSeries.map (algebraMap ℤ ℂ) (integralE4 ^ 3 - integralE6 ^ 2) =
      qExpansion 1 (E₄ ^ 3 - E₆ ^ 2) := by
  rw [map_sub, map_pow, map_pow, integralE4, integralE6,
    map_toIntegralPowerSeries, map_toIntegralPowerSeries,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₆ 2]
  symm
  simpa only [ModularForm.coe_pow, pow_three, pow_two, ModularForm.coe_mul] using
    ModularForm.qExpansion_sub (hh := one_pos) (hΓ := one_mem_strictPeriods_SL)
      (E₄.mul (E₄.mul E₄)) (E₆.mul E₆)

/-- The identity `Δ = (E₄³ - E₆²) / 1728` at the level of q-expansions. -/
lemma discriminant_qExpansion_eq_smul_eisenstein_difference :
    qExpansion 1 discriminant = (1 / 1728 : ℂ) • qExpansion 1 (E₄ ^ 3 - E₆ ^ 2) := by
  let H : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have hH : ⇑H = ⇑E₄ ^ 3 - ⇑E₆ ^ 2 := by
    simp only [H, FunLike.coe_sub, coe_mcast, coe_pow]
  have hΔ : discriminant = (1 / 1728 : ℂ) • ⇑H := by
    ext z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq z, hH, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul,
      one_div]
    rfl
  rw [hΔ, qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero H one_pos
    one_mem_strictPeriods_SL), hH]

/-- The q-expansion of the modular discriminant has integral coefficients. -/
lemma discriminant_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 discriminant) := by
  rw [discriminant_qExpansion_eq_smul_eisenstein_difference]
  simpa using PowerSeries.HasCoeffsIn.inv_smul_of_dvd
    map_integralE4_pow_three_sub_integralE6_pow_two
    eisenstein_difference_coeff_dvd

/-- The integral q-expansion of the modular discriminant. -/
def integralDelta : PowerSeries ℤ := toIntegralPowerSeries discriminant_isIntegralPowerSeries

/-- The Ramanujan tau coefficients of the integral discriminant q-expansion. -/
def ramanujanTau : ℕ → ℤ := fun n ↦ integralDelta.coeff n

/-- The Ramanujan tau values are the q-expansion coefficients of `Δ`. -/
lemma ramanujanTau_cast (n : ℕ) :
    ((ramanujanTau n : ℤ) : ℂ) = (qExpansion 1 discriminant).coeff n :=
  coeff_toIntegralPowerSeries_cast discriminant_isIntegralPowerSeries n

end
