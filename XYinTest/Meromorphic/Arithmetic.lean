/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Arithmetic
import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Order

/-! # Scalar, vector and finite arithmetic on one-dimensional charted spaces -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {u v : M → 𝕜} {f : M → E} {x : M}

example (hu : MMeromorphic 𝕜 u) (hv : MMeromorphic 𝕜 v)
    (hf : MMeromorphic 𝕜 f) (p : Polynomial 𝕜) :
    MMeromorphic 𝕜 (fun y ↦ (p.eval (u y) / v y) • f y) :=
  ((hu.polynomial_eval p).div hv).smul hf

example (hu : MMeromorphicAt 𝕜 u x) (hf : MMeromorphicAt 𝕜 f x) :
    mmeromorphicOrderAt 𝕜 (u • f) x =
      mmeromorphicOrderAt 𝕜 u x + mmeromorphicOrderAt 𝕜 f x :=
  mmeromorphicOrderAt_smul hu hf

example {ι : Type*} {t : Finset ι} {F : ι → M → 𝕜}
    (h : ∀ i ∈ t, MMeromorphic 𝕜 (F i)) :
    MMeromorphic 𝕜 ((∑ i ∈ t, F i) / ∏ i ∈ t, F i) :=
  (MMeromorphic.sum h).div (MMeromorphic.prod h)

example (hu : MMeromorphic 𝕜 u) (hv : MMeromorphic 𝕜 v) :
    u * v ∈ MMeromorphic.subring 𝕜 M 𝕜 := hu.mul hv
