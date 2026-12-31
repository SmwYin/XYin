/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Divisibility.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Set.Image

/-!
# Inverses, integer powers and the range of multiplicative maps
-/

public section

/-- In a left-cancellative monoid with zero, mutual generalised inverses
either both vanish or multiply to one. -/
theorem eq_zero_or_mul_eq_one_of_mul_mul_eq_self {M : Type*} [MonoidWithZero M]
    [IsLeftCancelMulZero M] {x y : M} (hxy : x * y * x = x) (hyx : y * x * y = y) :
    (x = 0 ∧ y = 0) ∨ y * x = 1 := by
  by_cases hx : x = 0
  · exact .inl ⟨hx, by simpa only [hx, mul_zero, zero_mul] using hyx.symm⟩
  · exact .inr ((mul_eq_left₀ hx).mp (by rwa [← mul_assoc]))

/-- A multiplicative map into a group with zero sends mutual generalised inverses
to inverses, even when the source has no inverse operation. -/
theorem map_eq_inv_of_mul_mul_eq_self {A G F : Type*} [Mul A] [GroupWithZero G]
    [FunLike F A G] [MulHomClass F A G] (φ : F) {x y : A}
    (hxy : x * y * x = x) (hyx : y * x * y = y) : φ y = (φ x)⁻¹ := by
  rcases eq_zero_or_mul_eq_one_of_mul_mul_eq_self (x := φ x) (y := φ y)
      (by simpa only [map_mul] using congrArg φ hxy)
      (by simpa only [map_mul] using congrArg φ hyx) with ⟨hx, hy⟩ | h
  · rw [hy, hx, inv_zero]
  · exact (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one h)).mp h

/-- A function preserves all integer powers of a fixed element if it preserves its natural
powers and the inverses of its positive powers. -/
theorem map_zpow_of_map_pow_inv {A B : Type*} [DivInvMonoid A] [DivInvMonoid B]
    (φ : A → B) (x : A) (hp : ∀ n : ℕ, φ (x ^ n) = φ x ^ n)
    (hi : ∀ n : ℕ, φ ((x ^ (n + 1))⁻¹) = (φ (x ^ (n + 1)))⁻¹) :
    ∀ k : ℤ, φ (x ^ k) = φ x ^ k
  | (n : ℕ) => by rw [zpow_natCast, hp, zpow_natCast]
  | Int.negSucc n => by rw [zpow_negSucc, hi, hp, zpow_negSucc]

/-- If multiplying the image of a divisor by `b` stays in the range, so does multiplying
the image of any of its right multiples by `b`. -/
theorem mul_mem_range_of_dvd {R A F : Type*} [Semigroup R] [Semigroup A]
    [FunLike F R A] [MulHomClass F R A] {φ : F} {c x : R} {b : A}
    (hb : b * φ c ∈ Set.range φ) (hd : c ∣ x) : b * φ x ∈ Set.range φ := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨q, rfl⟩ := hd
  exact ⟨a * q, by rw [map_mul, ha, mul_assoc, map_mul]⟩

/-- Left division by the image of a divisor preserves the range, even when the image
of the divisor vanishes. -/
theorem inv_mul_mem_range_of_dvd {R K F : Type*} [Semigroup R] [GroupWithZero K]
    [FunLike F R K] [MulHomClass F R K] {φ : F} {c x : R} (hd : c ∣ x) :
    (φ c)⁻¹ * φ x ∈ Set.range φ := by
  obtain ⟨q, rfl⟩ := hd
  by_cases h : φ c = 0
  · exact ⟨c, by rw [h, inv_zero, zero_mul]⟩
  exact ⟨q, by rw [map_mul, inv_mul_cancel_left₀ h]⟩
