/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.NFIL.NumberField.FieldExamples.CyclotomicEight.Embeddings

/-!
# `ℚ(ζ₈)` CMField

CM-field structure and related statements.

This file is part of the reorganized `FieldExamples` case-study layout. The core files are
intended to import almost linearly:
`Basic → Galois → Embeddings → RingOfIntegers → Discriminant → PrimeSplitting →
ClassGroup → Units → Euclidean → LocalGlobal`, with a few field-specific special-topic files
kept separate.
-/

noncomputable section

open scoped NumberField nonZeroDivisors Real ENNReal

namespace NumberField.CyclotomicEight

theorem isCMField : NumberField.IsCMField K := by
  exact IsCyclotomicExtension.Rat.isCMField K (S := {8}) ⟨8, by simp, by norm_num⟩

theorem cmField_isTotallyComplex : NumberField.IsTotallyComplex K := by
  exact isTotallyComplex

theorem cmField_quadratic_over_maximalRealSubfield :
    Algebra.IsQuadraticExtension (NumberField.maximalRealSubfield K) K := by
  haveI : NumberField.IsCMField K := isCMField
  infer_instance

theorem cmField_unitsRank_eq_maximalRealSubfield :
    NumberField.Units.rank (NumberField.maximalRealSubfield K) =
      NumberField.Units.rank K := by
  haveI : NumberField.IsCMField K := isCMField
  exact NumberField.IsCMField.units_rank_eq_units_rank K

end NumberField.CyclotomicEight
