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
theorem MeromorphicAt.polynomial_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] {g : 𝕜 → 𝕜}
    {x : 𝕜} (hg : MeromorphicAt g x) (P : Polynomial 𝕜) :
    MeromorphicAt (fun w ↦ P.eval (g w)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.fun_add hQ
  | monomial n a =>
      simpa only [Polynomial.eval_monomial] using (MeromorphicAt.const a x).fun_mul (hg.fun_pow n)
