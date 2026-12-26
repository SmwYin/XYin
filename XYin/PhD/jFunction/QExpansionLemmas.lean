/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.QExpansion

/-! # Powers of modular forms and limits at infinity -/

open Complex Filter ModularForm ModularFormClass UpperHalfPlane MatrixGroups PowerSeries
  SlashInvariantFormClass Real Function IntegralPowerSeries
open scoped Manifold Topology

/-- The q-expansion of a power of a modular form is the power of its q-expansion. -/
lemma ModularForm.qExpansion_coe_pow {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
    {k : ℤ} {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (f : ModularForm Γ k) (n : ℕ) :
    qExpansion h (⇑f ^ n) = qExpansion h f ^ n := by
  simpa using f.qExpansion_pow hh hΓ n

/-- The q-expansion of `E₄ ^ 3` is the cube of the q-expansion of `E₄`. -/
lemma E₄_pow_three_qExpansion : qExpansion 1 (E₄ ^ 3) = qExpansion 1 E₄ ^ 3 :=
  ModularForm.qExpansion_coe_pow one_pos one_mem_strictPeriods_SL E₄ 3

/-- The q-expansion of `E₆ ^ 2` is the square of the q-expansion of `E₆`. -/
lemma E₆_pow_two_qExpansion : qExpansion 1 (E₆ ^ 2) = qExpansion 1 E₆ ^ 2 :=
  ModularForm.qExpansion_coe_pow one_pos one_mem_strictPeriods_SL E₆ 2

/-- A function with a limit at `i∞` is bounded at `i∞`. -/
lemma isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {a : ℂ} (hf : Tendsto f atImInfty (𝓝 a)) :
    IsBoundedAtImInfty f := by
  simpa [IsBoundedAtImInfty, BoundedAtFilter, Pi.one_def] using hf.isBigO_one ℝ

/-- The function `deltaOverQ` tends to `1` at infinity. -/
lemma deltaOverQ_tendsto_atImInfty : Tendsto deltaOverQ atImInfty (𝓝 (1 : ℂ)) := by
  unfold deltaOverQ
  simpa only [eta_q_eq_cexp] using tendsto_atImInfty_tprod_one_sub_eta_q_pow
