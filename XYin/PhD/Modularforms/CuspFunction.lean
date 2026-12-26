/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! # Evaluating cusp functions away from the origin -/

open Complex Filter Function UpperHalfPlane
open scoped Topology

/-- Away from `q = 0` the cusp function is computed pointwise. -/
lemma cuspFunction_apply_of_ne_zero (h : ℝ) (f : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspFunction h f q = f (ofComplex (Periodic.invQParam h q)) :=
  Periodic.cuspFunction_eq_of_nonzero _ _ hq

/-- **Transport lemma**: on a punctured neighbourhood of `0`, the cusp function of `f` is
`f ∘ ofComplex ∘ invQParam h`. -/
lemma cuspFunction_eventuallyEq_comp (h : ℝ) (f : ℍ → ℂ) :
    cuspFunction h f =ᶠ[𝓝[≠] 0] f ∘ ofComplex ∘ Periodic.invQParam h := by
  filter_upwards [self_mem_nhdsWithin] with q hq using cuspFunction_apply_of_ne_zero h f hq
