/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

import XYin.ForMathlib.Analysis.Meromorphic.Basic

/-! # Polynomial evaluation along meromorphic functions -/

variable {𝕜 R A : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [Semiring A] {g : 𝕜 → R} {x : 𝕜} (hg : MeromorphicAt g x)

include hg

example (P : Polynomial R) : MeromorphicAt (fun z ↦ P.eval (g z)) x := by
  fun_prop

-- The varying-coefficient rule also covers a fixed homomorphism.
example (φ : A →+* R) (P : Polynomial A) :
    MeromorphicAt (fun z ↦ P.eval₂ φ (g z)) x := by
  fun_prop

example (φ : 𝕜 → A →+* R) (P : Polynomial A)
    (hφ : ∀ n ∈ P.support, MeromorphicAt (fun z ↦ φ z (P.coeff n)) x) :
    MeromorphicAt (fun z ↦ P.eval₂ (φ z) (g z)) x := by
  fun_prop

-- For function-valued coefficients, only the coefficients in the support need to be meromorphic.
example (P : Polynomial (𝕜 → R)) (hP : ∀ n ∈ P.support, MeromorphicAt (P.coeff n) x) :
    MeromorphicAt (fun z ↦ P.eval₂ (Pi.evalRingHom (fun _ : 𝕜 ↦ R) z) (g z)) x :=
  hg.polynomial_eval₂_of_coeff (φ := fun z ↦ Pi.evalRingHom (fun _ : 𝕜 ↦ R) z) P hP
