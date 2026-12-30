/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Meromorphic.Basic

/-! # Polynomial evaluation of meromorphic functions -/

@[expose] public section

/-- Evaluating a fixed polynomial along a meromorphic function gives a meromorphic function. -/
@[fun_prop]
theorem MeromorphicAt.polynomial_eval {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] {g : 𝕜 → R} {x : 𝕜} (hg : MeromorphicAt g x) (P : Polynomial R) :
    MeromorphicAt (fun w ↦ P.eval (g w)) x := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.fun_add hQ
  | monomial n a ih =>
    simpa only [Polynomial.eval_mul_X, pow_succ, ← mul_assoc, smul_eq_mul] using ih.fun_smul hg
