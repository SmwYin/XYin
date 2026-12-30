/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Meromorphic order of iterated derivatives

The order drops by one at each step provided the current order is nonzero in the base field.
In characteristic zero each differentiation lowers the meromorphic order at a pole by one.
The order describes the punctured germ, whereas the totalized derivative takes the value zero
at the pole itself.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {x : 𝕜}

/-- Each differentiation lowers the order if the successive orders are nonzero in the field. -/
lemma meromorphicOrderAt_iteratedDeriv {m : ℤ} (ho : meromorphicOrderAt f x = m)
    (n : ℕ) (hn : ∀ k : ℕ, k < n → ((m - k : ℤ) : 𝕜) ≠ 0) :
    meromorphicOrderAt (iteratedDeriv n f) x = ↑(m - n : ℤ) := by
  induction n with
  | zero => simpa using ho
  | succ n ih =>
    rw [iteratedDeriv_succ, meromorphicOrderAt_deriv_eq_sub_one (hn n n.lt_succ_self)
      (ih fun k hk ↦ hn k (Nat.lt_succ_of_lt hk)), Nat.cast_succ, sub_add_eq_sub_sub]

variable [CharZero 𝕜]

/-- If `f` has negative meromorphic order `m` at `x`, its `n`th derivative has order `m - n`. -/
lemma meromorphicOrderAt_iteratedDeriv_of_neg {m : ℤ} (hm : m < 0)
    (ho : meromorphicOrderAt f x = m) (n : ℕ) :
    meromorphicOrderAt (iteratedDeriv n f) x = ↑(m - n : ℤ) :=
  meromorphicOrderAt_iteratedDeriv ho n fun k _ ↦ Int.cast_ne_zero.mpr (by lia)

/-- Every positive iterated derivative is totalized to zero at a meromorphic pole. -/
lemma iteratedDeriv_eq_zero_at_pole (ho : meromorphicOrderAt f x < 0) (n : ℕ) :
    iteratedDeriv (n + 1) f x = 0 := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ho.ne_top
  have hmneg : m < 0 := by simpa [← hm] using ho
  have hn : meromorphicOrderAt (iteratedDeriv n f) x < 0 := by
    rw [meromorphicOrderAt_iteratedDeriv_of_neg hmneg hm.symm]
    exact_mod_cast (show m - (n : ℤ) < 0 by lia)
  rw [iteratedDeriv_succ]
  exact deriv_zero_of_not_differentiableAt fun hd ↦ hn.not_ge
    ((meromorphicAt_of_meromorphicOrderAt_ne_zero hn.ne).analyticAt
      hd.continuousAt).meromorphicOrderAt_nonneg
