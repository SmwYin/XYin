/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.FractionRing
import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.Coefficients
import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspFunction

/-! # Coefficient maps and fixed-weight q-expansions -/

open IntegralPowerSeries UpperHalfPlane

-- The values below a fixed height are arbitrary, and the target needs no topology.
open Filter Topology in
example {α : Type*} (G : ℂ → α) (f : ℍ → α) (l : Filter α) (Y : ℝ) :
    Tendsto G (𝓝[≠] 0) l ↔
      Tendsto (fun τ : ℍ ↦ if Y ≤ τ.im then G (Function.Periodic.qParam 1 τ) else f τ)
        atImInfty l := by
  apply tendsto_iff_of_eventuallyEq_comp_qParam one_pos
  exact (atImInfty_mem _).mpr ⟨Y, fun τ hτ ↦ ite_eq_left hτ⟩

-- The divisibility argument behind coefficient lifting needs no addition or unit in R.
example {R K : Type*} [Semigroup R] [GroupWithZero K] (φ : R →ₙ* K) (d x : R) :
    (φ d)⁻¹ * φ (d * x) ∈ Set.range φ :=
  inv_mul_mem_range_of_dvd (φ := φ) ⟨x, rfl⟩

-- The numerator in 2/2 supplies the missing factor of two in the constant coefficient.
example :
    let g := (1 : MvPowerSeries Unit ℤ)
    let c : nonZeroDivisors ℤ := ⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩
    (¬ ∀ n, (c : ℤ) ∣ g.coeff n) ∧
      IsLocalization.mk' ℚ (2 : ℤ) c • MvPowerSeries.map (algebraMap ℤ ℚ) g ∈
        Set.range (MvPowerSeries.map (algebraMap ℤ ℚ)) := by
  intro g c
  constructor
  · intro h
    have h₀ : (2 : ℤ) ∣ 1 := by simpa [g, c] using h 0
    norm_num at h₀
  · exact MvPowerSeries.mk'_smul_mem_range_map_of_dvd_mul 2 c fun _ ↦ dvd_mul_right _ _

-- Inverting the idempotent (1, 0) kills the second coordinate. Here even the product
-- divisibility test fails, but a second multiplication by the idempotent suffices.
example :
    let g := (1 : MvPowerSeries Unit (ℤ × ℤ))
    let M := Submonoid.powers ((1, 0) : ℤ × ℤ)
    let c : M := ⟨(1, 0), Submonoid.mem_powers _⟩
    let φ := algebraMap (ℤ × ℤ) (Localization M)
    (¬ ∀ n, (c : ℤ × ℤ) ∣ g.coeff n) ∧
      IsLocalization.mk' (Localization M) 1 c • MvPowerSeries.map φ g ∈
        Set.range (MvPowerSeries.map φ) := by
  intro g M c φ
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h 0
    simpa [g, c] using congrArg Prod.snd hq
  · apply (MvPowerSeries.mk'_smul_mem_range_map_iff 1 c g).mpr
    intro n
    refine ⟨g.coeff n, c, ?_⟩
    rw [one_mul, ← mul_assoc, show (c : ℤ × ℤ) * c = c by simp [c]]

-- Every series modulo two lifts, although reduction modulo two is not injective.
example : Function.Surjective (PowerSeries.map (Int.castRingHom (ZMod 2))) :=
  fun f ↦ (PowerSeries.mem_range_map_iff_coeff _ f).mpr fun n ↦
    ZMod.intCast_surjective (f.coeff n)

-- A lift still maps back correctly in positive characteristic.
example (f : PowerSeries (ZMod 2)) :
    ∃ g : PowerSeries ℤ, PowerSeries.map (algebraMap ℤ (ZMod 2)) g = f := by
  have hf : IsIntegralPowerSeries f :=
    (isIntegralPowerSeries_iff_coeff f).mpr fun n ↦ by
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective (f.coeff n)
      exact ⟨z, hz.symm⟩
  exact ⟨toIntegralPowerSeries hf, map_toIntegralPowerSeries hf⟩

example {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {x y : PowerSeries A}
    (hx : PowerSeries.HasCoeffsIn R A x) (hy : PowerSeries.HasCoeffsIn R A y) :
    PowerSeries.HasCoeffsIn R A ((x * y) ^ 3) :=
  (hx.mul hy).pow 3

-- The constant divisor may be zero.
example {R : Type*} [Semiring R] (f : PowerSeries R) :
    PowerSeries.C (0 : R) ∣ f ↔ ∀ n, f.coeff n = 0 := by
  rw [PowerSeries.C_dvd_iff]
  simp only [zero_dvd_iff]

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ}
  (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)

include hh hΓ in
example (f g : ModularForm Γ k) (c : ℂ) :
    qExpansion h (c • f + g) = c • qExpansion h f + qExpansion h g := by
  let L := ModularForm.qExpansionLinearMap hh hΓ k
  change L (c • f + g) = c • L f + L g
  rw [map_add, map_smul]

-- Coefficients can be restricted to a semiring.
example (f : ModularForm Γ k) :
    f ∈ modularFormQExpansionSubmodule ℕ k h hh hΓ ↔
      ∀ n : ℕ, ∃ a : ℕ, (qExpansion h f).coeff n = a := by
  rw [mem_modularFormQExpansionSubmodule, PowerSeries.hasCoeffsIn_iff_coeff]
  simp
