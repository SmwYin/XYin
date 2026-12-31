/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Meromorphic.Basic

/-! # Polynomial evaluation of meromorphic functions -/

@[expose] public section

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  {g : 𝕜 → R} {x : 𝕜}

/-- The subalgebra of functions into a normed algebra that are meromorphic at `x`. -/
noncomputable def MeromorphicAt.subalgebra (R : Type*) [NormedRing R] [NormedAlgebra 𝕜 R]
    (x : 𝕜) : Subalgebra 𝕜 (𝕜 → R) where
  carrier := {f | MeromorphicAt f x}
  zero_mem' := MeromorphicAt.const 0 x
  one_mem' := MeromorphicAt.const 1 x
  add_mem' := fun hf hg ↦ MeromorphicAt.add hf hg
  mul_mem' := fun hf hg ↦ MeromorphicAt.smul hf hg
  algebraMap_mem' := fun a ↦ MeromorphicAt.const (algebraMap 𝕜 R a) x

/-- Evaluating a polynomial along a meromorphic function preserves meromorphy if each
coefficient in its support varies meromorphically under the family of homomorphisms `φ`. -/
@[fun_prop]
theorem MeromorphicAt.polynomial_eval₂_of_coeff {A : Type*} [Semiring A] (hg : MeromorphicAt g x)
    {φ : 𝕜 → A →+* R} (P : Polynomial A)
    (hφ : ∀ n ∈ P.support, MeromorphicAt (fun w ↦ φ w (P.coeff n)) x) :
    MeromorphicAt (fun w ↦ P.eval₂ (φ w) (g w)) x := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply MeromorphicAt.fun_sum
  intro n hn
  exact (hφ n hn).fun_smul (MeromorphicAt.subalgebra R x |>.pow_mem (x := g) hg n)

/-- Evaluating a fixed polynomial along a meromorphic function gives a meromorphic function. -/
@[fun_prop]
theorem MeromorphicAt.polynomial_eval (hg : MeromorphicAt g x) (P : Polynomial R) :
    MeromorphicAt (fun w ↦ P.eval (g w)) x :=
  hg.polynomial_eval₂_of_coeff (φ := fun _ ↦ RingHom.id R) P (fun _ _ ↦ .const _ x)
