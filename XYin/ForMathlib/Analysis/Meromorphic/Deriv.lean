/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Iterated derivatives at a pole

In characteristic zero each differentiation lowers the meromorphic order at a pole by one.
The order describes the punctured germ, whereas the totalised derivative takes the value zero
at the pole itself.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {x : 𝕜}

/-- If `f` has negative meromorphic order `m` at `x`, its `n`th derivative has order `m - n`. -/
lemma meromorphicOrderAt_iteratedDeriv_of_neg {m : ℤ} (hm : m < 0)
    (ho : meromorphicOrderAt f x = m) (n : ℕ) :
    meromorphicOrderAt (iteratedDeriv n f) x = ↑(m - n : ℤ) := by
  induction n with
  | zero => simpa using ho
  | succ n ih =>
    have hneg : m - (n : ℤ) < 0 := sub_neg.mpr (hm.trans_le (Int.natCast_nonneg n))
    rw [iteratedDeriv_succ, meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hneg.ne) ih,
      Nat.cast_succ, sub_add_eq_sub_sub]

/-- Every positive iterated derivative is totalized to zero at a meromorphic pole. -/
lemma iteratedDeriv_eq_zero_at_pole (ho : meromorphicOrderAt f x < 0) (n : ℕ) :
    iteratedDeriv (n + 1) f x = 0 := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ho.ne_top
  have hmneg : m < 0 := by simpa [← hm] using ho
  have hn : meromorphicOrderAt (iteratedDeriv n f) x < 0 := by
    rw [meromorphicOrderAt_iteratedDeriv_of_neg hmneg hm.symm]
    exact_mod_cast sub_neg.mpr (hmneg.trans_le (Int.natCast_nonneg n))
  rw [iteratedDeriv_succ]
  apply deriv_zero_of_not_differentiableAt
  exact fun hd ↦ hn.not_ge
    ((meromorphicAt_of_meromorphicOrderAt_ne_zero hn.ne).analyticAt
      hd.continuousAt).meromorphicOrderAt_nonneg
