/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspRepresentatives
public import XYin.ForMathlib.NumberTheory.ModularForms.SlashActions

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Changing a cusp representative

Changing a representative by a matrix in the level group leaves its q-expansion unchanged.
Right multiplication by a power of `T` rescales the q-coordinate, and negating the matrix
multiplies the expansion by `(-1)^k`. The coefficient formulas require only
continuity of the original cusp function at zero.
-/

@[expose] public noncomputable section

open UpperHalfPlane ModularForm Function
open scoped MatrixGroups Manifold Pointwise

namespace Function.Periodic

/-- The q-parameter takes sums to products. -/
lemma qParam_add (h : ℝ) (z w : ℂ) : qParam h (z + w) = qParam h z * qParam h w := by
  simp [qParam, mul_add, add_div, Complex.exp_add]

/-- An integral translation changes an integral-width q-coordinate by a root of unity. -/
lemma isOfFinOrder_qParam_natCast_int (N : ℕ) (m : ℤ) :
    IsOfFinOrder (qParam (N : ℝ) (m : ℂ)) := by
  by_cases hN : N = 0
  · simp [hN, qParam]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N, Nat.pos_of_ne_zero hN, ?_⟩
  rw [qParam, ← Complex.exp_nat_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  push_cast
  rw [mul_div_cancel₀ _ hNc]
  simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m

end Function.Periodic

/-- Precomposing by scalar multiplication rescales the iterated derivative, even when a
derivative takes its default value. -/
lemma iteratedDeriv_comp_mul_left {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : 𝕜 → E) (n : ℕ) (x : 𝕜) :
    iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n • iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ,
      ← Pi.smul_def, deriv_const_smul_field, deriv_comp_mul_left, pow_succ, mul_smul]

namespace UpperHalfPlane

/-- Boundedness at infinity is preserved by any integral translation. -/
lemma IsBoundedAtImInfty.slash_T_zpow {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (k m : ℤ) :
    IsBoundedAtImInfty (f ∣[k] (ModularGroup.T ^ m : SL(2, ℤ))) := by
  apply hf.slash k
  change Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m) 1 0 = 0
  rw [ModularGroup.mapGL_T_zpow]
  rfl

/-- In the local cusp coordinate, a real translation rescales the input by a phase. -/
lemma cuspFunction_translate_eventuallyEq {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : ContinuousAt (cuspFunction h f) 0) (m : ℝ) :
    cuspFunction h (fun τ ↦ f (m +ᵥ τ)) =ᶠ[nhds 0]
      fun q ↦ cuspFunction h f (Periodic.qParam h m * q) := by
  -- Identify the translated cusp function off zero, then use continuity to fill the puncture.
  have he := cuspFunction_comp_eventuallyEq_of_qParam hh hh.ne' hfper
    (T := fun τ ↦ m +ᵥ τ) (φ := fun q ↦ Periodic.qParam h m * q)
    (fun τ ↦ by rw [coe_vadd, Periodic.qParam_add])
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE he (cuspFunction_apply_zero_eq he ?_)
  exact (show ContinuousAt (cuspFunction h f) (Periodic.qParam h m * 0) by simpa using hf).comp
    (continuousAt_const.mul continuousAt_id)

/-- Integral translation multiplies the `n`th q-expansion coefficient by the `n`th power
of the corresponding q-coordinate. -/
lemma qExpansion_slash_T_zpow_coeff {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : ContinuousAt (cuspFunction h f) 0) (k m : ℤ)
    (n : ℕ) :
    (qExpansion h (f ∣[k] (ModularGroup.T ^ m : SL(2, ℤ)))).coeff n =
      (qExpansion h f).coeff n * Periodic.qParam h m ^ n := by
  -- The nth derivative of the rescaled germ acquires the nth power of the phase.
  rw [SL_slash_T_zpow, qExpansion_coeff, qExpansion_coeff,
    (cuspFunction_translate_eventuallyEq hh hfper hf m).iteratedDeriv_eq n,
    iteratedDeriv_comp_mul_left, mul_zero, smul_eq_mul, Complex.ofReal_intCast]
  ring

end UpperHalfPlane

namespace SlashInvariantForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
  (f : SlashInvariantForm Γ k) {γ : SL(2, ℤ)}

/-- The coefficient formula for changing the representative from `γ` to `γ * T^m`. -/
lemma qExpansionAt_mul_T_zpow_coeff (hh : 0 < Γ.strictWidthAt γ)
    (hf : ContinuousAt (cuspFunction (Γ.strictWidthAt γ) (f ∣[k] γ)) 0) (m : ℤ) (n : ℕ) :
    (f.qExpansionAt (γ * ModularGroup.T ^ m)).coeff n =
      Periodic.qParam (Γ.strictWidthAt γ) m ^ n * (f.qExpansionAt γ).coeff n := by
  simpa only [qExpansionAt, Subgroup.strictWidthAt_mul_T_zpow,
    SlashAction.slash_mul, mul_comm] using
    qExpansion_slash_T_zpow_coeff hh (f.periodic_slash_strictWidthAt γ) hf k m n

/-- Changing the representative by `T^m` rescales the power series variable. -/
lemma qExpansionAt_mul_T_zpow (hh : 0 < Γ.strictWidthAt γ)
    (hf : ContinuousAt (cuspFunction (Γ.strictWidthAt γ) (f ∣[k] γ)) 0) (m : ℤ) :
    f.qExpansionAt (γ * ModularGroup.T ^ m) =
      PowerSeries.rescale (Periodic.qParam (Γ.strictWidthAt γ) m) (f.qExpansionAt γ) := by
  ext n
  rw [PowerSeries.coeff_rescale, f.qExpansionAt_mul_T_zpow_coeff hh hf]

/-- Negating the representative matrix multiplies its q-expansion by the weight sign. -/
lemma qExpansionAt_neg_matrix
    (hf : ContinuousAt (cuspFunction (Γ.strictWidthAt γ) ((f : ℍ → ℂ) ∣[k] γ)) 0) :
    f.qExpansionAt (-γ) = (-1 : ℂ) ^ k • f.qExpansionAt γ := by
  rw [qExpansionAt, Γ.strictWidthAt_neg, SL_slash_neg_matrix]
  exact qExpansion_smul_of_continuousAt hf _

/-- The coefficient formula for a signed integral translation of the representative. -/
lemma qExpansionAt_neg_mul_T_zpow_coeff (hh : 0 < Γ.strictWidthAt γ)
    (hf : ContinuousAt (cuspFunction (Γ.strictWidthAt γ) (f ∣[k] γ)) 0) (m : ℤ) (n : ℕ) :
    (f.qExpansionAt (-(γ * ModularGroup.T ^ m))).coeff n =
      (-1 : ℂ) ^ k * Periodic.qParam (Γ.strictWidthAt γ) m ^ n *
        (f.qExpansionAt γ).coeff n := by
  have ht : ContinuousAt
      (cuspFunction (Γ.strictWidthAt (γ * ModularGroup.T ^ m))
        (f ∣[k] (γ * ModularGroup.T ^ m))) 0 := by
    rw [Subgroup.strictWidthAt_mul_T_zpow, SlashAction.slash_mul, SL_slash_T_zpow]
    apply ContinuousAt.congr _ (cuspFunction_translate_eventuallyEq hh
      (f.periodic_slash_strictWidthAt γ) hf m).symm
    exact (show ContinuousAt (cuspFunction _ (f ∣[k] γ))
      (Periodic.qParam (Γ.strictWidthAt γ) (m : ℝ) * 0) by simpa using hf).comp
      (continuousAt_const.mul continuousAt_id)
  rw [f.qExpansionAt_neg_matrix ht,
    PowerSeries.coeff_smul, smul_eq_mul,
    f.qExpansionAt_mul_T_zpow_coeff hh hf, mul_assoc]

section IntegralSubgroup

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
  (f : SlashInvariantForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) {γ γ' : SL(2, ℤ)}

/-- Representatives of the same cusp orbit have coefficients related by a weight sign
and powers of a single root of unity. The phase is explicitly `exp (2π i m / h)`. -/
lemma exists_qExpansionAt_coeff_eq_of_cuspOrbit_eq
    (h : cosetToCuspOrbit (Γ : Subgroup (GL (Fin 2) ℝ)) ⟦γ'⁻¹⟧ =
      cosetToCuspOrbit (Γ : Subgroup (GL (Fin 2) ℝ)) ⟦γ⁻¹⟧)
    (hf : ContinuousAt
      (cuspFunction ((Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt γ) (f ∣[k] γ)) 0) :
    ∃ (ε : ℂ) (m : ℤ), (ε = 1 ∨ ε = -1) ∧
      IsOfFinOrder (Periodic.qParam ((Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt γ) m) ∧
      ∀ n : ℕ, (f.qExpansionAt γ').coeff n =
        ε ^ k * Periodic.qParam ((Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt γ) m ^ n *
          (f.qExpansionAt γ).coeff n := by
  obtain ⟨δ, hδ, m, hm⟩ := ModularGroup.exists_eq_mul_T_zpow_of_cuspOrbit_eq Γ h
  have hδ' : (δ : GL (Fin 2) ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) := ⟨δ, hδ, rfl⟩
  have hh := (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt_pos γ
  obtain ⟨N, _, hwidth⟩ := Γ.exists_pos_natCast_strictWidthAt γ
  have hphase : IsOfFinOrder
      (Periodic.qParam ((Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt γ) m) := by
    rw [← hwidth]
    exact Periodic.isOfFinOrder_qParam_natCast_int N m
  rcases hm with rfl | rfl
  · refine ⟨1, m, Or.inl rfl, hphase, ?_⟩
    intro n
    rw [mul_assoc, f.qExpansionAt_mul_left _ δ hδ']
    simpa using f.qExpansionAt_mul_T_zpow_coeff hh hf m n
  · refine ⟨-1, m, Or.inr rfl, hphase, ?_⟩
    intro n
    rw [mul_assoc, ← mul_neg, f.qExpansionAt_mul_left _ δ hδ']
    exact f.qExpansionAt_neg_mul_T_zpow_coeff hh hf m n

/-- Changing the representative within a cusp orbit preserves each coefficient's norm. -/
lemma qExpansionAt_coeff_norm_eq_of_cuspOrbit_eq
    (h : cosetToCuspOrbit (Γ : Subgroup (GL (Fin 2) ℝ)) ⟦γ'⁻¹⟧ =
      cosetToCuspOrbit (Γ : Subgroup (GL (Fin 2) ℝ)) ⟦γ⁻¹⟧)
    (hf : ContinuousAt
      (cuspFunction ((Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt γ) (f ∣[k] γ)) 0)
    (n : ℕ) :
    ‖(f.qExpansionAt γ').coeff n‖ = ‖(f.qExpansionAt γ).coeff n‖ := by
  obtain ⟨ε, m, hε, -, hcoeff⟩ :=
    f.exists_qExpansionAt_coeff_eq_of_cuspOrbit_eq h hf
  rw [hcoeff n, norm_mul, norm_mul, norm_zpow, norm_pow]
  rcases hε with rfl | rfl <;> simp [Periodic.norm_qParam]

/-- The vanishing of a coefficient is independent of the representative of its cusp orbit. -/
lemma qExpansionAt_coeff_eq_zero_iff_of_cuspOrbit_eq
    (h : cosetToCuspOrbit (Γ : Subgroup (GL (Fin 2) ℝ)) ⟦γ'⁻¹⟧ =
      cosetToCuspOrbit (Γ : Subgroup (GL (Fin 2) ℝ)) ⟦γ⁻¹⟧)
    (hf : ContinuousAt
      (cuspFunction ((Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthAt γ) (f ∣[k] γ)) 0)
    (n : ℕ) :
    (f.qExpansionAt γ').coeff n = 0 ↔ (f.qExpansionAt γ).coeff n = 0 := by
  rw [← norm_eq_zero, f.qExpansionAt_coeff_norm_eq_of_cuspOrbit_eq h hf,
    norm_eq_zero]

end IntegralSubgroup

end SlashInvariantForm
