/-
Copyright (c) 2026 Ramin Takloo-Bighash, Samuel Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ramin Takloo-Bighash, Samuel Yin
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.BigOperators

/-!
# Adding multiples of a fixed vector over a semiring

The namespace lets the proposed theorem coexist with the ring theorem in mathlib.
The tests below recover the single-column subtraction and show that cancellativity
is necessary already in dimension two.
-/

@[expose] public section

namespace LinearIndependentCandidate

section Semiring

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {v : ι → M}

open Finsupp in
/-- Adding multiples of a fixed vector to the other members of a family preserves and
reflects linear independence. Only the scalars need cancellative addition. -/
theorem linearIndependent_add_smul_iff [IsCancelAdd R] {c : ι → R} {i : ι} (h₀ : c i = 0) :
    LinearIndependent R (v + (c · • v i)) ↔ LinearIndependent R v := by
  have hlin (x : ι →₀ R) :
      linearCombination R (v + (c · • v i)) x =
        linearCombination R v x + (linearCombination R c x) • v i := by
    simp [linearCombination_apply, Finsupp.sum, smul_add, mul_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
  have heq {x y : ι →₀ R} {a b : R} (h : x + single i a = y + single i b) :
      linearCombination R c x = linearCombination R c y := by
    simpa [h₀] using congrArg (linearCombination R c) h
  constructor
  · intro hv x y hxy
    -- Add the other coefficient vector's contribution at i to each side.
    have e : x + single i (linearCombination R c y) = y + single i (linearCombination R c x) := by
      apply hv
      simp [hlin, h₀, hxy, add_comm, add_left_comm]
    rw [heq e] at e
    exact add_right_cancel e
  · intro hv x y hxy
    have e : x + single i (linearCombination R c x) = y + single i (linearCombination R c y) := by
      apply hv
      simpa [hlin] using hxy
    rw [heq e] at e
    exact add_right_cancel e

end Semiring

-- The new theorem applies to natural scalars and an arbitrary additive commutative monoid.
example {ι M : Type*} [AddCommMonoid M] {v : ι → M} {c : ι → ℕ} {i : ι} (h₀ : c i = 0) :
    LinearIndependent ℕ (v + (c · • v i)) ↔ LinearIndependent ℕ v :=
  linearIndependent_add_smul_iff h₀

-- Recover the operation used in the Wronskian proof over a ring.
example {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V] [DecidableEq ι] {φ : ι → V} {i j : ι}
    (h : i ≠ j) (c : R) :
    LinearIndependent R (Function.update φ j (φ j - c • φ i)) ↔ LinearIndependent R φ := by
  convert linearIndependent_add_smul_iff (v := φ) (c := Pi.single j (-c)) (i := i)
    (by simp [h]) using 2
  simp +contextual [Function.update_eq_iff, sub_eq_add_neg]

section TwoCoordinates

variable (R : Type*) [Semiring R]

/-- The vectors `(1, 0)` and `(z, 1)`, indexed by `true` and `false` respectively. -/
def pair (z : R) (k : Bool) : R × R := if k then (1, 0) else (z, 1)

/-- In a linear combination of the pair, the second coordinate recovers the coefficient at
`false`, while the first records the effect of adding a multiple of that coefficient. -/
lemma pair_sum (z : R) (f : Bool → R) :
    (∑ k, f k • pair R z k) = (f true + f false * z, f false) := by
  simp [pair, Prod.smul_mk, Prod.mk_add_mk]

/-- The standard pair is independent over every semiring. -/
theorem basis_indep : LinearIndependent R (pair R 0) := by
  rw [Fintype.linearIndependent_iffₛ]
  simp only [pair_sum, mul_zero, add_zero, Prod.mk.injEq]
  exact fun _ _ h ↦ Bool.forall_bool.2 h.symm

/-- Adding the first vector to the second preserves independence of the standard pair
exactly when the scalars have cancellative addition. -/
theorem added_indep_iff : LinearIndependent R (pair R 1) ↔ IsCancelAdd R := by
  rw [Fintype.linearIndependent_iffₛ]
  simp only [pair_sum, mul_one, Prod.mk.injEq]
  constructor
  · intro h
    let : IsRightCancelAdd R := ⟨fun z {x y} hxy ↦
      h (fun b ↦ if b then x else z) (fun b ↦ if b then y else z) ⟨hxy, rfl⟩ true⟩
    let := AddCommMagma.IsRightCancelAdd.toIsLeftCancelAdd R
    exact IsCancelAdd.mk
  · rintro h f g ⟨ht, hf⟩
    rw [hf] at ht
    exact Bool.forall_bool.2 ⟨hf, add_right_cancel ht⟩

end TwoCoordinates

end LinearIndependentCandidate
