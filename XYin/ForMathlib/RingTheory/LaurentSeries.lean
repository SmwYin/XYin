/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.RingTheory.LaurentSeries

/-!
# A power series shifted by a monomial
-/

open HahnSeries LaurentSeries

public section

/-- Extending the exponents by an order embedding preserves any coefficient property
that holds for zero, the coefficient outside the range of the embedding. -/
theorem HahnSeries.forall_coeff_embDomain_iff {Γ Δ R : Type*} [PartialOrder Γ] [PartialOrder Δ]
    [Zero R] (e : Γ ↪o Δ) (x : HahnSeries Γ R) {P : R → Prop} (h0 : P 0) :
    (∀ d, P ((embDomain e x).coeff d)) ↔ ∀ i, P (x.coeff i) := by
  constructor
  · intro h i
    simpa only [embDomain_coeff] using h (e i)
  · intro h d
    by_cases hd : d ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hd
      rw [embDomain_coeff]
      exact h i
    · rw [embDomain_of_notMem_range hd]
      exact h0

/-- Multiplying a power series by a Laurent monomial shifts its coefficients by any
integer exponent `a`, with zero coefficients below `a`. -/
theorem HahnSeries.coeff_single_mul_powerSeries {R : Type*} [Semiring R]
    (P : PowerSeries R) (r : R) (a n : ℤ) :
    (HahnSeries.single a r * (P : LaurentSeries R)).coeff n =
      if n < a then 0 else r * P.coeff (n - a).toNat := by
  simp only [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, sub_neg, mul_ite, mul_zero]
  split
  · rfl
  · rw [show (n - a).natAbs = (n - a).toNat by omega]

/-- Mapping coefficients commutes with multiplying a power series by a Laurent monomial. -/
theorem HahnSeries.map_single_mul_powerSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (P : PowerSeries R) (r : R) (a : ℤ) :
    (single a r * (P : LaurentSeries R)).map φ =
      single a (φ r) * (PowerSeries.map φ P : LaurentSeries S) := by
  ext n
  simp only [map_coeff, coeff_single_mul_powerSeries, PowerSeries.coeff_map]
  split <;> simp

variable {R : Type*} [Semiring R] {p : ℕ} {P : PowerSeries R} {L : LaurentSeries R}

/-- Recover both factors in a normalised presentation `L = X⁻ᵖP`. For an ordinary power
series (`p = 0`) the constant coefficient may vanish, even for the zero series. -/
theorem LaurentSeries.recover_of_eq_single_mul_powerSeries
    (e : L = single (-(p : ℤ)) 1 * (P : LaurentSeries R))
    (hc : p ≠ 0 → P.coeff 0 ≠ 0) :
    p = (-L.order).toNat ∧ P = PowerSeries.X ^ L.order.toNat * L.powerSeriesPart := by
  have hp : p = (-L.order).toNat := by
    by_cases h : p = 0
    · have hl : 0 ≤ L.order := by
        by_contra! hn
        have hx : L.coeff L.order = 0 := by
          conv_lhs => lhs; rw [e]
          rw [h, Nat.cast_zero, neg_zero, coeff_single_mul, sub_zero, one_mul,
            PowerSeries.coeff_coe, ite_eq_left hn]
        have hz := coeff_order_eq_zero.mp hx
        simp [hz] at hn
      omega
    · have hx : L.coeff (-(p : ℤ)) ≠ 0 := by
        rw [e]
        simpa [coeff_single_mul, PowerSeries.coeff_coe] using hc h
      have hle := order_le_of_coeff_ne_zero hx
      have hge : -(p : ℤ) ≤ L.order := by
        refine (le_order_iff_forall (ne_zero_of_coeff_ne_zero hx)).mpr ?_
        intro i hi
        rw [e, coeff_single_mul, one_mul, PowerSeries.coeff_coe, ite_eq_left (sub_neg.mpr hi)]
      omega
  refine ⟨hp, ?_⟩
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, map_pow, ofPowerSeries_X, single_pow, nsmul_eq_mul, mul_one, one_pow,
      ofPowerSeries_powerSeriesPart, ← mul_assoc, single_mul_single, one_mul,
      show (L.order.toNat : ℤ) + -L.order = p by omega, e, ← mul_assoc,
      single_mul_single, add_neg_cancel, one_mul, ← C_apply, C_one, one_mul]
