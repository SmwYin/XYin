/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.QExpansion

/-!
# Zeros and special values of the modular invariant

This file relates the zeros of `j` and `j - 1728` to the Eisenstein series, proves the
special values `j(i) = 1728` and `j(ρ) = 0`, and describes its simple pole at infinity.
-/

open Complex Filter Function ModularForm UpperHalfPlane ModularGroup
  SlashInvariantForm
open scoped MatrixGroups Topology

public noncomputable section

/-- The zeros of `j` are exactly the zeros of the weight-four Eisenstein series. -/
lemma j_eq_zero_iff (τ : ℍ) : j τ = 0 ↔ E₄ τ = 0 := by
  simp [j, discriminant_ne_zero]

/-- Subtracting `1728` from `j` gives the quotient `E₆² / Δ`. -/
lemma j_sub_1728_eq (τ : ℍ) : j τ - 1728 = E₆ τ ^ 2 / discriminant τ := by
  rw [j, eq_div_iff (discriminant_ne_zero τ), sub_mul, div_mul_cancel₀ _ (discriminant_ne_zero τ),
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-- The points where `j = 1728` are exactly the zeros of the weight-six Eisenstein series. -/
lemma j_eq_1728_iff (τ : ℍ) : j τ = 1728 ↔ E₆ τ = 0 := by
  rw [← sub_eq_zero, j_sub_1728_eq]
  simp [discriminant_ne_zero]

/-- A nontrivial automorphy factor at a fixed point forces vanishing there. -/
lemma SlashInvariantFormClass.apply_eq_zero_of_smul_eq_of_denom_zpow_ne_one
    {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ}
    [SlashInvariantFormClass F Γ k] (f : F) {γ : GL (Fin 2) ℝ} (hγ : γ ∈ Γ)
    {z : ℍ} (hz : γ • z = z) (hd : denom γ z ^ k ≠ 1) : f z = 0 := by
  have h := slash_action_eqn'' f hγ z
  rw [hz] at h
  by_contra hn
  exact hd (mul_right_cancel₀ hn (by simpa using h.symm))

/-- A level-one slash-invariant form of weight 6 vanishes at `I`. -/
lemma SlashInvariantFormClass.apply_I_eq_zero_of_weight_6 {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F 𝒮ℒ 6] (f : F) : f UpperHalfPlane.I = 0 := by
  apply SlashInvariantFormClass.apply_eq_zero_of_smul_eq_of_denom_zpow_ne_one f
    (Γ := 𝒮ℒ) (γ := (S : SL(2, ℤ))) ⟨S, rfl⟩ (stabilizer_I.mpr (by simp))
  rw [denom_S]
  norm_num

/-- The weight-six Eisenstein series vanishes at the elliptic point `i`. -/
lemma E₆_apply_I : E₆ UpperHalfPlane.I = 0 :=
  SlashInvariantFormClass.apply_I_eq_zero_of_weight_6 E₆

/-- The classical modular invariant takes the value `1728` at `i`. -/
lemma j_apply_I : j UpperHalfPlane.I = 1728 :=
  (j_eq_1728_iff UpperHalfPlane.I).2 E₆_apply_I

/-- A level-one slash-invariant form of weight 4 vanishes at `ρ`. -/
lemma SlashInvariantFormClass.apply_rho_eq_zero_of_weight_4 {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F 𝒮ℒ 4] (f : F) : f ρ = 0 := by
  apply SlashInvariantFormClass.apply_eq_zero_of_smul_eq_of_denom_zpow_ne_one f
    (Γ := 𝒮ℒ) (γ := (S * T : SL(2, ℤ))) ⟨S * T, rfl⟩ (stabilizer_ρ.mpr (by simp))
  have hden : denom (S * T : SL(2, ℤ)) (ρ : ℂ) = (ρ : ℂ) + 1 := by
    norm_num [denom, Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.map_apply]
  rw [hden, zpow_ofNat]
  have hpower : ((ρ : ℂ) + 1) ^ 4 = (ρ : ℂ) ^ 2 := by
    linear_combination ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq
  rw [hpower]
  intro hscalar
  rcases sq_eq_one_iff.mp hscalar with he | he
  · exact ρ.ne_intCast 1 (by simpa using he)
  · exact ρ.ne_intCast (-1) (by simpa using he)

/-- The weight-four Eisenstein series vanishes at the cubic elliptic point `ρ`. -/
lemma E₄_apply_rho : E₄ ρ = 0 :=
  SlashInvariantFormClass.apply_rho_eq_zero_of_weight_4 E₄

/-- The classical modular invariant vanishes at `ρ = (-1 + i√3) / 2`. -/
lemma j_apply_rho : j ρ = 0 := (j_eq_zero_iff ρ).2 E₄_apply_rho

/-- The modular invariant takes the value `1728` on the modular orbit of `i`. -/
lemma j_apply_smul_I (γ : SL(2, ℤ)) : j (γ • UpperHalfPlane.I) = 1728 := by
  rw [j_modularGroup_smul, j_apply_I]

/-- The modular invariant vanishes on the modular orbit of `ρ`. -/
lemma j_apply_smul_rho (γ : SL(2, ℤ)) : j (γ • ρ) = 0 := by
  rw [j_modularGroup_smul, j_apply_rho]

/-- The modular invariant is complex analytic at every point of the upper half-plane. -/
lemma j_analyticAt (τ : ℍ) : AnalyticAt ℂ (j ∘ ofComplex) (τ : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp j_mdifferentiable).analyticOnNhd
    isOpen_upperHalfPlaneSet _ τ.im_pos

/-- The modular invariant has no poles inside the upper half-plane. -/
lemma j_meromorphicOrderAt_nonneg (τ : ℍ) : 0 ≤ meromorphicOrderAt (j ∘ ofComplex) (τ : ℂ) :=
  (j_analyticAt τ).meromorphicOrderAt_nonneg

/-- The signed meromorphic order of `j` at the cusp is `-1`. -/
lemma j_cuspFunction_order : meromorphicOrderAt (cuspFunction 1 j) 0 = (-1 : WithTop ℤ) := by
  simpa using (poleOrder_eq_iff one_ne_zero).mp j_poleOrder

/-- The cusp function of `j` has negative order at zero. -/
lemma j_cuspFunction_order_neg : meromorphicOrderAt (cuspFunction 1 j) 0 < 0 := by
  rw [j_cuspFunction_order]
  exact WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)

/-- The cusp function of `j` tends to infinity at its simple pole. -/
lemma j_cuspFunction_tendsto_cobounded :
    Tendsto (cuspFunction 1 j) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg j_cuspFunction_order_neg

/-- The modular invariant tends to infinity as the imaginary part tends to infinity. -/
lemma j_tendsto_cobounded_atImInfty : Tendsto j atImInfty (Bornology.cobounded ℂ) :=
  (j_cuspFunction_tendsto_cobounded.comp
    ((Periodic.qParam_tendsto (h := 1) one_pos).comp tendsto_coe_atImInfty)).congr
      fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero j_periodic

/-- The absolute value of `j` tends to infinity at the cusp. -/
lemma tendsto_norm_j_atImInfty : Tendsto (fun τ : ℍ ↦ ‖j τ‖) atImInfty atTop :=
  tendsto_norm_atTop_iff_cobounded.mpr j_tendsto_cobounded_atImInfty
