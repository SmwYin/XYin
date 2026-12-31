/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Divisibility.Hom
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Data.Set.Image

/-!
# Integer powers and the range of multiplicative maps
-/

public section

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
