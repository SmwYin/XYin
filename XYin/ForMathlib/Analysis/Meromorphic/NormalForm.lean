/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm

/-! # Negation of meromorphic functions in normal form -/

@[expose] public section

section NormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} {U : Set 𝕜}

/-- Negation preserves meromorphic normal form at a point. -/
theorem MeromorphicNFAt.neg (hf : MeromorphicNFAt f x) : MeromorphicNFAt (-f) x := by
  convert hf.smul_analytic (analyticAt_const (v := (-1 : 𝕜))) (by simp) using 1
  funext z
  simp

/-- Negation preserves meromorphic normal form on a set. -/
theorem MeromorphicNFOn.neg (hf : MeromorphicNFOn f U) : MeromorphicNFOn (-f) U :=
  fun _ hz ↦ (hf hz).neg

end NormalForm
