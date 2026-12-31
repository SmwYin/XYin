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

/-- Extending natural exponents to integers fills the negative degrees with zero. -/
theorem HahnSeries.coeff_embDomain_natCast_int {R : Type*} [Zero R]
    (x : HahnSeries ℕ R) (n : ℤ) :
    (embDomain (Nat.castOrderEmbedding (α := ℤ)) x).coeff n =
      if n < 0 then 0 else x.coeff n.toNat := by
  split
  · rename_i hn
    apply embDomain_of_notMem_range
    rintro ⟨m, rfl⟩
    exact (Int.natCast_nonneg m).not_gt hn
  · rename_i hn
    have e : Nat.castOrderEmbedding (α := ℤ) n.toNat = n := Int.toNat_of_nonneg (not_lt.mp hn)
    exact (congrArg (embDomain (Nat.castOrderEmbedding (α := ℤ)) x).coeff e.symm).trans
      embDomain_coeff

/-- After shifting a series with natural exponents by `a`, its coefficient in degree
`n` is zero below `a` and otherwise comes from degree `n - a`. -/
theorem HahnSeries.coeff_single_mul_embDomain_natCast_int {R : Type*}
    [NonUnitalNonAssocSemiring R] (x : HahnSeries ℕ R) (r : R) (a n : ℤ) :
    (single a r * embDomain (Nat.castOrderEmbedding (α := ℤ)) x).coeff n =
      if n < a then 0 else r * x.coeff (n - a).toNat := by
  simp only [coeff_single_mul, coeff_embDomain_natCast_int, sub_neg, mul_ite, mul_zero]

/-- Multiplying a power series by a Laurent monomial shifts its coefficients by any
integer exponent `a`, with zero coefficients below `a`. -/
theorem HahnSeries.coeff_single_mul_powerSeries {R : Type*} [Semiring R]
    (P : PowerSeries R) (r : R) (a n : ℤ) :
    (HahnSeries.single a r * (P : LaurentSeries R)).coeff n =
      if n < a then 0 else r * P.coeff (n - a).toNat :=
  coeff_single_mul_embDomain_natCast_int (toPowerSeries.symm P) r a n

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
          rw [coeff_single_mul_powerSeries, ite_eq_left (by omega)]
        have hz := coeff_order_eq_zero.mp hx
        simp [hz] at hn
      omega
    · have hx : L.coeff (-(p : ℤ)) ≠ 0 := by
        rw [e]
        simpa [coeff_single_mul_powerSeries] using hc h
      have hle := order_le_of_coeff_ne_zero hx
      have hge : -(p : ℤ) ≤ L.order := by
        refine (le_order_iff_forall (ne_zero_of_coeff_ne_zero hx)).mpr ?_
        intro i hi
        rw [e, coeff_single_mul_powerSeries, ite_eq_left hi]
      omega
  refine ⟨hp, ?_⟩
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, map_pow, ofPowerSeries_X, single_pow, nsmul_eq_mul, mul_one, one_pow,
      ofPowerSeries_powerSeriesPart, ← mul_assoc, single_mul_single, one_mul,
      show (L.order.toNat : ℤ) + -L.order = p by omega, e, ← mul_assoc,
      single_mul_single, add_neg_cancel, one_mul, ← C_apply, C_one, one_mul]
