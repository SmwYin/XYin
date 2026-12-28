/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Limits at infinity from the cusp function

For a positive period, the q-parameter tends to zero at `i∞`. Continuity of the cusp
function at zero therefore determines the limit of the original periodic function.
-/

public section

open scoped UpperHalfPlane Topology
open Filter

/-- A periodic function whose cusp function is continuous at `0` tends at `i∞` to the value of
its cusp function at `0`. -/
theorem UpperHalfPlane.tendsto_atImInfty_of_continuousAt_cuspFunction {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h)
    (hf : ContinuousAt (cuspFunction h f) 0) :
    Tendsto f atImInfty (𝓝 (cuspFunction h f 0)) := by
  simpa only [Function.comp_def, eq_cuspFunction _ hh.ne' hper] using
    hf.tendsto.comp (qParam_tendsto_atImInfty hh)
