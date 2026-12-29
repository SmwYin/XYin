/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularFunctions.Basic
public import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.QExpansion

/-!
# The modular invariant as a modular function

The classical modular invariant `j` defines a modular function for `SL₂(ℤ)`. Its existing
meromorphic cusp expansion supplies the exponential growth condition at every cusp.
-/

open Function UpperHalfPlane
open scoped Manifold MatrixGroups

@[expose] public noncomputable section

namespace ModularFunction

/-- The modular invariant has period one. -/
theorem j_periodic : Periodic (j ∘ UpperHalfPlane.ofComplex) 1 :=
  _root_.j_periodic

/-- The modular invariant has at most exponential growth at infinity. -/
theorem j_isOfExponentialGrowth : IsOfExponentialGrowth j :=
  isOfExponentialGrowth_of_meromorphicAt_cuspFunction one_pos j_periodic
    j_cuspFunction_meromorphicAt

end ModularFunction

/-- The classical modular invariant, bundled as a level-one modular function. -/
def jModularFunction : ModularFunction 𝒮ℒ :=
  ModularFunction.ofLevelOneHolomorphic j j_mdifferentiable j_slash_invariant
    j_cuspFunction_meromorphicAt

/-- The bundled modular invariant has underlying function `j`. -/
@[simp]
theorem coe_jModularFunction : (jModularFunction : ℍ → ℂ) = j := rfl
