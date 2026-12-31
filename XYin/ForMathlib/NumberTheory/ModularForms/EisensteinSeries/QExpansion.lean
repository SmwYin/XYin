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
the range of `φ`. Odd weights give the zero series. At even weights, if `φ` is injective,
the lift of the linear coefficient determines all other coefficients.
-/

public section

open ModularForm UpperHalfPlane ArithmeticFunction
open scoped ArithmeticFunction.sigma MatrixGroups

namespace EisensteinSeries

variable {R : Type*} [Semiring R] {k : ℕ}

private lemma map_mk_eq_E_qExpansion {hk : 3 ≤ k} (he : Even k) {φ : R →+* ℂ} {c : R}
    (hc : φ c = (qExpansion 1 (E hk)).coeff 1) :
    PowerSeries.map φ (PowerSeries.mk fun n ↦ if n = 0 then 1 else c * (σ (k - 1) n : R)) =
      qExpansion 1 (E hk) := by
  ext n
  simp [apply_ite φ, hc, E_qExpansion_coeff hk he]

/-- A level-one Eisenstein series lifts through a coefficient map exactly when its linear
coefficient lifts. -/
lemma E_qExpansion_mem_range_map_iff (hk : 3 ≤ k) (φ : R →+* ℂ) :
    qExpansion 1 (E hk) ∈ Set.range (PowerSeries.map φ) ↔
      (qExpansion 1 (E hk)).coeff 1 ∈ Set.range φ := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.coeff 1, congrArg (PowerSeries.coeff 1) hp⟩
  · rintro ⟨c, hc⟩
    rcases Nat.even_or_odd k with he | ho
    · exact ⟨_, map_mk_eq_E_qExpansion he hc⟩
    · have h : E hk = 0 := ModularForm.eq_zero_of_neg_one_mem
        (show (-1 : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨-1, by ext; simp⟩) (by exact_mod_cast ho) _
      exact ⟨0, by simp [h, qExpansion_zero]⟩

/-- If the coefficient map is injective, a lift of the linear coefficient determines all
coefficients of a lift of the Eisenstein series. -/
lemma coeff_of_map_eq_E_qExpansion {φ : R →+* ℂ} (hi : Function.Injective φ)
    {hk : 3 ≤ k} (he : Even k) {p : PowerSeries R}
    (hp : PowerSeries.map φ p = qExpansion 1 (E hk)) {c : R}
    (hc : φ c = (qExpansion 1 (E hk)).coeff 1) (n : ℕ) :
    p.coeff n = if n = 0 then 1 else c * (σ (k - 1) n : R) := by
  rw [PowerSeries.map_injective φ hi (hp.trans (map_mk_eq_E_qExpansion he hc).symm),
    PowerSeries.coeff_mk]

end EisensteinSeries
