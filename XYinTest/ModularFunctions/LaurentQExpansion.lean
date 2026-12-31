/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.QExpansion

/-! # Laurent expansion as an algebra homomorphism -/

open UpperHalfPlane

-- No positive width or common period is required for the algebra laws.
example (h : ℝ) (f g : cuspMeromorphicSubalgebra h) :
    laurentqExpansion h (↑(f * g + 1) : ℍ → ℂ) =
      laurentqExpansion h f * laurentqExpansion h g + 1 := by
  rw [← laurentqExpansionAlgHom_apply, map_add, map_mul, map_one,
    laurentqExpansionAlgHom_apply, laurentqExpansionAlgHom_apply]

-- The expansion of a reciprocal depends only on the germ at the cusp.
example (h : ℝ) (f : ℍ → ℂ) (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (h₀ : cuspFunction h f 0 = 1) : qExpansion h f⁻¹ = (qExpansion h f)⁻¹ :=
  qExpansion_inv hf (by rw [h₀]; exact one_ne_zero)

-- The two sides of an arbitrary signed shift agree at the boundary exponent.
example {R : Type*} [Semiring R] (P : PowerSeries R) (r : R) (a : ℤ) :
    (HahnSeries.single a r * (P : LaurentSeries R)).coeff a = r * P.coeff 0 := by
  simp [HahnSeries.coeff_single_mul_powerSeries]

-- A negative shift multiplies the sum by q.
example {a : ℕ → ℂ} {q b : ℂ} (hq : q ≠ 0) (hs : HasSum (fun n ↦ a n * q ^ n) b) :
    HasSum (fun n ↦ a n * q ^ ((n : ℤ) + 1)) (q * b) := by
  simpa only [sub_neg_eq_add] using hs.mul_zpow_sub hq (-1) (b := q * b)
    (by rw [zpow_neg_one, inv_mul_cancel_left₀ hq])

-- Evaluate an integral polynomial in j before or after taking Laurent expansions.
example (P : Polynomial ℤ) :
    laurentqExpansion 1 (fun τ ↦ P.eval₂ (Int.castRingHom ℂ) (j τ)) =
      P.eval₂ (Int.castRingHom (LaurentSeries ℂ)) (laurentqExpansion 1 j) := by
  rw [laurentqExpansion_polynomial_eval₂ _ j_cuspFunction_meromorphicAt]
  congr 1

-- Integer coefficients persist at a wider cusp, including negative exponents.
example (n : ℤ) : ∃ a : ℤ, (a : ℂ) = (laurentqExpansion 3 j).coeff n := by
  simpa using j_laurentQExpansion_coeff_mem_of_width (m := 3) (by decide)
    (Int.castRingHom ℂ).range n

-- Laurent inversion is also valid for a zero germ and for a pole.
example (h : ℝ) :
    laurentqExpansion h ((0 : ℍ → ℂ)⁻¹) = 0 := by
  rw [laurentqExpansion_inv (f := 0) (meromorphicAt_cuspFunction_const h 0)]
  simp

example : laurentqExpansion 1 (j / j) = 1 := by
  rw [laurentqExpansion_div j_cuspFunction_meromorphicAt j_cuspFunction_meromorphicAt,
    div_self (laurentqExpansion.ne_zero (by simp [j_poleOrder]))]

example : laurentqExpansion 1 (fun τ ↦ Function.Periodic.qParam 1 τ ^ (-3 : ℤ)) =
    HahnSeries.single (-3) 1 :=
  laurentqExpansion_qParam_zpow one_pos _

-- A zero of positive order contributes a power of X in the recovered power series.
example {R : Type*} [Semiring R] (P : PowerSeries R) :
    P = PowerSeries.X ^ (P : LaurentSeries R).order.toNat *
      LaurentSeries.powerSeriesPart (P : LaurentSeries R) :=
  (LaurentSeries.recover_of_eq_single_mul_powerSeries (p := 0) (P := P)
    (L := (P : LaurentSeries R)) (by simp) (by simp)).2

-- The integral lift exists even over the semiring of natural numbers for E₄.
example : qExpansion 1 ModularForm.E₄ ∈ Set.range (PowerSeries.map (Nat.castRingHom ℂ)) :=
  (EisensteinSeries.E_qExpansion_mem_range_map_iff (show 3 ≤ 4 by decide) ⟨2, rfl⟩
    (Nat.castRingHom ℂ)).mpr ⟨240, by simp [ModularForm.E₄_qExpansion_coeff_one]⟩
