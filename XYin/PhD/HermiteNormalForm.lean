/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.ForMathlib.LinearAlgebra.Matrix.HermiteNormalForm.Uniqueness
import XYin.PhD.HermiteNormalForm.Basis
import XYin.PhD.HermiteNormalForm.Quotient
import XYin.PhD.HermiteNormalForm.RankTwo
import XYin.PhD.HermiteNormalForm.RowEquivalence

/-!
# Hermite normal forms and integer lattices

This is the entry point for the HNF API.

* `Basic`: the rectangular integer row predicate, decidability, pivot bounds, and RREF bridge.
* `Pivot`: mathlib pivot certificates, rank, triangularity, and determinant formulas.
* `RowEquivalence`: unimodular row operations preserve row span, rank, and absolute determinant.
* `RankTwo`: explicit Bézout operations and triangular reduction for `2 × 2` matrices,
  with `SL₂(ℤ)` transformation certificates for positive determinant.
* `Basis`: row HNF for coordinates of a submodule basis, and the index formula.
* `Content`: the gcd of the entries of a rectangular integer matrix, with invariance lemmas.
* `Quotient`: the rank-two cyclic-quotient criterion, independent of HNF.

ForMathlib supplies existence and uniqueness for integer matrices with finite linearly
ordered rows and columns, including singular and rectangular matrices. The Cox applications
use the rank-two shape and the sign of the determinant.
-/
