/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Analysis.Complex.Periodic
public import XYin.ForMathlib.Analysis.Meromorphic.Deriv
public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspFunction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# q-expansions at nonpositive parameters and meromorphic poles

The total definition of `UpperHalfPlane.qExpansion` produces a constant power series in two cases:

* For a nonpositive parameter, the constant is the value of the function at the fallback point
  `UpperHalfPlane.ofComplex 0`.
* When the cusp function has a meromorphic pole at zero, the constant is the fallback value
  chosen by `limUnder`, and every positive coefficient vanishes.

Both results apply to arbitrary functions `f : ℍ → ℂ`. The fallback point and value are
classical choices; they are not identified with `I` or `0`.
-/

public section

open Filter Function
open scoped Topology

namespace UpperHalfPlane

/-- At a nonpositive parameter, the q-expansion of any function is the constant series given by
its value at the fallback point of `ofComplex`. -/
theorem qExpansion_eq_C_of_nonpos {h : ℝ} (hh : h ≤ 0) (f : ℍ → ℂ) :
    qExpansion h f = PowerSeries.C (f (ofComplex 0)) := by
  ext n
  rw [qExpansion_coeff, (cuspFunction_eventuallyEq_const_of_nonpos hh f).iteratedDeriv_eq n]
  cases n <;> simp [iteratedDeriv_const, PowerSeries.coeff_C]

/-- At a pole, the ordinary q-expansion keeps only the assigned value at zero. -/
lemma qExpansion_eq_C_of_pole {h : ℝ} {f : ℍ → ℂ}
    (ho : meromorphicOrderAt (cuspFunction h f) 0 < 0) :
    qExpansion h f = PowerSeries.C (cuspFunction h f 0) := by
  ext n
  cases n with
  | zero => simp [qExpansion_coeff]
  | succ n => simp [qExpansion_coeff, iteratedDeriv_eq_zero_at_pole ho n]

/-- At a pole there is no finite limit, so the value at zero is the fallback classical choice. -/
lemma cuspFunction_zero_eq_choice_of_pole {h : ℝ} {f : ℍ → ℂ}
    (ho : meromorphicOrderAt (cuspFunction h f) 0 < 0) :
    cuspFunction h f 0 = Classical.choice (inferInstance : Nonempty ℂ) := by
  apply Periodic.cuspFunction_zero_eq_choice_of_no_limit (g := f ∘ ofComplex)
  exact fun hc ↦ ho.not_ge ((tendsto_nhds_iff_meromorphicOrderAt_nonneg
    (meromorphicAt_of_meromorphicOrderAt_ne_zero ho.ne)).mp hc)

/-- If the cusp function has a meromorphic pole at zero, the ordinary q-expansion is the
constant series at the fallback value chosen by `limUnder`. Negative meromorphic order already
implies meromorphicity, so no separate `MeromorphicAt` hypothesis is needed. -/
theorem qExpansion_eq_C_of_meromorphicOrderAt_neg {h : ℝ} {f : ℍ → ℂ}
    (ho : meromorphicOrderAt (cuspFunction h f) 0 < 0) :
    qExpansion h f = PowerSeries.C (Classical.choice (inferInstance : Nonempty ℂ)) := by
  rw [qExpansion_eq_C_of_pole ho, cuspFunction_zero_eq_choice_of_pole ho]

end UpperHalfPlane
