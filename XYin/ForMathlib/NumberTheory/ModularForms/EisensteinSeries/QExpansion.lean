/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# q-expansions of the normalized level-one Eisenstein series

For a semiring homomorphism `φ : R →+* ℂ`, the q-expansion of a normalised Eisenstein
series of weight at least three lifts to `R⟦X⟧` exactly when its linear coefficient lies in
the range of `φ`. Odd weights give the zero series. If `φ` is injective, the lift of the
linear coefficient determines the lift of any single coefficient.
-/

public section

open ModularForm UpperHalfPlane ArithmeticFunction
open scoped ArithmeticFunction.sigma MatrixGroups

namespace EisensteinSeries

variable {R : Type*} [Semiring R] {k : ℕ}

/-- A preimage of the linear coefficient gives an explicit preimage in every degree.
The constant coefficient is one in even weight and zero in odd weight. -/
lemma map_coeff_of_map_eq_E_qExpansion_coeff_one {hk : 3 ≤ k} {φ : R →+* ℂ} {c : R}
    (hc : φ c = (qExpansion 1 (E hk)).coeff 1) (n : ℕ) :
    φ (if n = 0 then (if Even k then 1 else 0) else c * (σ (k - 1) n : R)) =
      (qExpansion 1 (E hk)).coeff n := by
  rcases Nat.even_or_odd k with he | ho
  · simp [apply_ite φ, hc, E_qExpansion_coeff hk he, he]
  · have h : E hk = 0 := ModularForm.eq_zero_of_neg_one_mem
      (show (-1 : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨-1, by ext; simp⟩) (by exact_mod_cast ho) _
    simp [apply_ite φ, hc, h, qExpansion_zero, Nat.not_even_iff_odd.mpr ho]

/-- A level-one Eisenstein series lifts through a coefficient map exactly when its linear
coefficient lifts. -/
lemma E_qExpansion_mem_range_map_iff (hk : 3 ≤ k) (φ : R →+* ℂ) :
    qExpansion 1 (E hk) ∈ Set.range (PowerSeries.map φ) ↔
      (qExpansion 1 (E hk)).coeff 1 ∈ Set.range φ := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.coeff 1, congrArg (PowerSeries.coeff 1) hp⟩
  · rintro ⟨c, hc⟩
    refine ⟨PowerSeries.mk fun n ↦
      if n = 0 then (if Even k then 1 else 0) else c * (σ (k - 1) n : R), ?_⟩
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact map_coeff_of_map_eq_E_qExpansion_coeff_one hc n

/-- For an injective coefficient map, the images in degrees one and `n` suffice to
determine the coefficient in degree `n`. -/
lemma eq_of_map_eq_E_qExpansion_coeff {φ : R →+* ℂ} (hi : Function.Injective φ)
    {hk : 3 ≤ k} {c x : R} (hc : φ c = (qExpansion 1 (E hk)).coeff 1)
    {n : ℕ} (hx : φ x = (qExpansion 1 (E hk)).coeff n) :
    x = if n = 0 then (if Even k then 1 else 0) else c * (σ (k - 1) n : R) :=
  hi (hx.trans (map_coeff_of_map_eq_E_qExpansion_coeff_one hc n).symm)

/-- If the coefficient map is injective, a lift of the linear coefficient determines all
coefficients of a lift of the Eisenstein series. -/
lemma coeff_of_map_eq_E_qExpansion {φ : R →+* ℂ} (hi : Function.Injective φ)
    {hk : 3 ≤ k} (he : Even k) {p : PowerSeries R}
    (hp : PowerSeries.map φ p = qExpansion 1 (E hk)) {c : R}
    (hc : φ c = (qExpansion 1 (E hk)).coeff 1) (n : ℕ) :
    p.coeff n = if n = 0 then 1 else c * (σ (k - 1) n : R) := by
  simpa only [ite_eq_left he] using
    eq_of_map_eq_E_qExpansion_coeff hi hc (x := p.coeff n) (congrArg (PowerSeries.coeff n) hp)

end EisensteinSeries
