/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.NFIL.NumberField.FieldExamples.CyclotomicEight.RingOfIntegers

/-!
# `ℚ(ζ₈)` Discriminant

Discriminant computations and immediate discriminant consequences.

This file is part of the reorganized `FieldExamples` case-study layout. The core files are
intended to import almost linearly:
`Basic → Galois → Embeddings → RingOfIntegers → Discriminant → PrimeSplitting →
ClassGroup → Units → Euclidean → LocalGlobal`, with a few field-specific special-topic files
kept separate.
-/

/-!
## Discriminant
-/

noncomputable section

open Module
open scoped NumberField nonZeroDivisors

namespace NumberField.CyclotomicEight

/-- The number-field discriminant of `ℚ(ζ₈)` is `256 = 2⁸`. In particular `2` is the only
ramified prime, cf. `ramified_iff_eq_two`. -/
theorem numberField_discr_eq : NumberField.discr K = (256 : ℤ) := by
  have : IsCyclotomicExtension {2 ^ 3} ℚ K := by
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
    infer_instance
  rw [IsCyclotomicExtension.Rat.discr_prime_pow 2 3 K,
    show ((2 : ℕ) ^ 3).totient = 4 from rfl]
  norm_num

/-- The discriminant of the explicit integral basis `1, ζ, ζ², ζ³` is `256`. -/
theorem concreteIntegralBasis_discr :
    Algebra.discr ℤ concreteIntegralBasis = (256 : ℤ) := by
  simpa [numberField_discr_eq] using
    (NumberField.discr_eq_discr (K := K) concreteIntegralBasis)

/-- The discriminant of mathlib's canonical field integral basis is `256`. -/
theorem integralBasis_discr :
    Algebra.discr ℚ (NumberField.integralBasis K) = (256 : ℚ) := by
  have h := NumberField.coe_discr K
  rw [numberField_discr_eq] at h
  simpa using h.symm


end NumberField.CyclotomicEight
