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

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  {g : 𝕜 → R} {x : 𝕜}

/-- Evaluating a polynomial along a meromorphic function preserves meromorphy if each
coefficient in its support varies meromorphically under the family of homomorphisms `φ`. -/
@[fun_prop]
theorem MeromorphicAt.polynomial_eval₂_of_coeff {A : Type*} [Semiring A] (hg : MeromorphicAt g x)
    {φ : 𝕜 → A →+* R} (P : Polynomial A)
    (hφ : ∀ n ∈ P.support, MeromorphicAt (fun w ↦ φ w (P.coeff n)) x) :
    MeromorphicAt (fun w ↦ P.eval₂ (φ w) (g w)) x := by
  have hpow (n : ℕ) : MeromorphicAt (fun w ↦ g w ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ, smul_eq_mul] using ih.fun_smul hg
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply MeromorphicAt.fun_sum
  intro n hn
  exact (hφ n hn).fun_smul (hpow n)

/-- Evaluating a fixed polynomial along a meromorphic function gives a meromorphic function. -/
@[fun_prop]
theorem MeromorphicAt.polynomial_eval (hg : MeromorphicAt g x) (P : Polynomial R) :
    MeromorphicAt (fun w ↦ P.eval (g w)) x :=
  hg.polynomial_eval₂_of_coeff (φ := fun _ ↦ RingHom.id R) P (fun _ _ ↦ .const _ x)
