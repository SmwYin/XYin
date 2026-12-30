/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.ForMathlib.NumberTheory.ModularFunctions.LaurentQExpansion.Convergence

/-!
# Tests for the Laurent q-expansion coefficient API

Reading off Laurent q-expansion coefficients from a known pole order and a known pole-removed
function.
-/

open UpperHalfPlane

section

variable {h : ℝ} {f g : ℍ → ℂ} {M : ℕ} {n : ℤ}

example (hM : poleOrder h f = M) (hn : n ≥ -(M : ℤ)) :
    (laurentqExpansion h f).coeff n = (toQExpansion h f).coeff (Int.toNat (n + M)) :=
  laurentqExpansion.coeff_of_neg_poleOrder_le' hM hn

example (hn : n ≥ -(poleOrder h f : ℤ)) (hpr : poleRemoved h f = g) :
    (laurentqExpansion h f).coeff n = (qExpansion h g).coeff (Int.toNat (n + poleOrder h f)) := by
  rw [laurentqExpansion.coeff_of_neg_poleOrder_le hn, toQExpansion, hpr]

example (h1 : poleOrder h f = 1) (hpr : poleRemoved h f = g) (hn : n ≥ -(1 : ℤ)) :
    (laurentqExpansion h f).coeff n = (qExpansion h g).coeff (Int.toNat (n + 1)) := by
  rw [laurentqExpansion.coeff_of_neg_poleOrder_le' h1 hn, toQExpansion, hpr, Nat.cast_one]

example (hM : poleOrder h f = M) (hn : n < -(M : ℤ)) :
    (laurentqExpansion h f).coeff n = 0 :=
  laurentqExpansion.coeff_eq_zero_of_lt' hM hn

end

section

variable {h : ℝ} {f g : ℍ → ℂ} {c0 c1 c2 : ℂ}

example (h1 : poleOrder h f = 1) (hpr : poleRemoved h f = g)
    (hcoeff0 : (qExpansion h g).coeff 0 = c0) :
    (laurentqExpansion h f).coeff (-1) = c0 := by
  simpa [toQExpansion, hpr, hcoeff0] using laurentqExpansion.coeff_neg_poleOrder_add' h1 0

example (h1 : poleOrder h f = 1) (hpr : poleRemoved h f = g)
    (hcoeff1 : (qExpansion h g).coeff 1 = c1) :
    (laurentqExpansion h f).coeff 0 = c1 := by
  simpa [toQExpansion, hpr, hcoeff1] using laurentqExpansion.coeff_neg_poleOrder_add' h1 1

example (h1 : poleOrder h f = 1) (hpr : poleRemoved h f = g)
    (hcoeff2 : (qExpansion h g).coeff 2 = c2) :
    (laurentqExpansion h f).coeff 1 = c2 := by
  simpa [toQExpansion, hpr, hcoeff2] using laurentqExpansion.coeff_neg_poleOrder_add' h1 2

end

section

variable {h : ℝ} {f : ℍ → ℂ}

-- A pole order alone suffices to identify the first nonzero coefficient and its index.
example (hp : poleOrder h f ≠ 0) : (laurentqExpansion h f).coeff (-(poleOrder h f : ℤ)) ≠ 0 := by
  rw [laurentqExpansion.coeff_neg_poleOrder]
  exact toQExpansion_coeff_zero_ne hp

example (h1 : poleOrder h f = 1) : (laurentqExpansion h f).order = -1 := by
  have hp : poleOrder h f ≠ 0 := by simp [h1]
  simp [laurentqExpansion.order_eq_neg_poleOrder hp, h1]

-- Without meromorphy, the two formal series agree by the default order convention.
example (hf : ¬ MeromorphicAt (cuspFunction h f) 0) :
    laurentqExpansion h f = qExpansion h f := by
  rw [laurentqExpansion.eq_qExpansion_iff]
  exact poleOrder_eq_zero_of_meromorphicOrderAt_nonneg
    (meromorphicOrderAt_of_not_meromorphicAt hf).ge

example (hf : Function.Periodic (f ∘ ofComplex) h) :
    Function.Periodic (poleRemoved h f ∘ ofComplex) h :=
  periodic_comp_ofComplex_qpow_mul hf (poleOrder h f)

example (hh : 0 < h) (hf : Function.Periodic (f ∘ ofComplex) h)
    (hc : ContinuousAt (cuspFunction h f) 0) : IsBoundedAtImInfty f :=
  (tendsto_atImInfty_of_continuousAt_cuspFunction hh hf hc).isBigO_one ℝ

end
