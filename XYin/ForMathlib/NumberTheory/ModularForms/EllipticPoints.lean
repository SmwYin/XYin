/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Values and orders at elliptic points

Invariance under a single slash operator forces vanishing at its fixed points when the
automorphy factor is nontrivial. For a meromorphic germ of finite order, comparison of
the leading Laurent coefficients also gives a congruence on the order, including at poles.
-/

open Filter ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology

public section

namespace ModularForm

variable {k : ℤ} {f : ℍ → ℂ} {γ : GL (Fin 2) ℝ} {z : ℍ}

private lemma apply_smul_of_slash_eq (hγ : γ.det = 1) (hf : f ∣[k] γ = f) (w : ℍ) :
    f (γ • w) = denom γ w ^ k * f w := by
  rw [mul_comm]
  simpa [slash_def, σ, mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ (denom_ne_zero _ _)), hγ]
    using congrFun hf w

/-- A nontrivial automorphy factor at a fixed point forces vanishing there. -/
lemma apply_eq_zero_of_smul_eq_of_denom_zpow_ne_one (hγ : γ.det = 1) (hf : f ∣[k] γ = f)
    (hz : γ • z = z) (hd : denom γ z ^ k ≠ 1) : f z = 0 := by
  apply eq_zero_of_mul_eq_self_left hd
  rw [← apply_smul_of_slash_eq hγ hf, hz]

open Polynomial in
private lemma isPrimitiveRoot_denom_ST : IsPrimitiveRoot (denom (S * T : SL(2, ℤ)) ρ) 6 := by
  have hden : denom (S * T : SL(2, ℤ)) (ρ : ℂ) = (ρ : ℂ) + 1 := by
    norm_num [denom, Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.map_apply]
  rw [hden, ← isRoot_cyclotomic_iff, cyclotomic_six, IsRoot.def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
  linear_combination ρ_sq

/-- Invariance under `S` forces vanishing at `i` when the weight is not divisible by four. -/
lemma apply_I_eq_zero_of_slash_S (hf : f ∣[k] S = f) (hk : ¬ 4 ∣ k) :
    f UpperHalfPlane.I = 0 := by
  apply apply_eq_zero_of_smul_eq_of_denom_zpow_ne_one (γ := (S : SL(2, ℤ))) (by simp)
    hf (stabilizer_I.mpr (by simp))
  rw [denom_S, coe_I, ne_eq, Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd]
  exact hk

/-- Invariance under `ST` forces vanishing at `ρ` when the weight is not divisible by six. -/
lemma apply_rho_eq_zero_of_slash_ST (hf : f ∣[k] (S * T : SL(2, ℤ)) = f) (hk : ¬ 6 ∣ k) :
    f ρ = 0 := by
  apply apply_eq_zero_of_smul_eq_of_denom_zpow_ne_one (γ := (S * T : SL(2, ℤ))) (by simp)
    hf (stabilizer_ρ.mpr (by simp))
  rw [ne_eq, isPrimitiveRoot_denom_ST.zpow_eq_one_iff_dvd]
  exact hk

private lemma deriv_zpow_order_of_comp_eq_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g F u : 𝕜 → 𝕜} {x : 𝕜} (hg : AnalyticAt 𝕜 g x) (hn : deriv g x ≠ 0) (hx : g x = x)
    (hF : MeromorphicAt F x) (ho : meromorphicOrderAt F x ≠ ⊤)
    (hu : AnalyticAt 𝕜 u x) (hu₀ : u x ≠ 0) (he : F ∘ g =ᶠ[𝓝[≠] x] u * F) :
    deriv g x ^ (meromorphicOrderAt F x).untop₀ = u x := by
  have ht : meromorphicTrailingCoeffAt (g · - g x) x = deriv g x := by
    obtain ⟨_, hp⟩ := hg
    have ha : AnalyticAt 𝕜 (dslope g x) x := ⟨_, hp.has_fpower_series_dslope_fslope⟩
    rw [← dslope_same] at hn ⊢
    apply ha.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := 1) hn
    exact Eventually.of_forall fun y ↦ by simp only [zpow_one, sub_smul_dslope]
  have hnc : ¬ EventuallyConst g (𝓝 x) := by
    intro hc
    obtain ⟨c, h⟩ := hc.eventuallyEq_const
    exact hn (h.deriv_eq.trans (deriv_const _ _))
  have hF' : MeromorphicAt F (g x) := hx.symm ▸ hF
  have h := meromorphicTrailingCoeffAt_congr_nhdsNE he
  rw [hF'.meromorphicTrailingCoeffAt_comp hg hnc, ht, hx, smul_eq_mul,
    hu.meromorphicAt.meromorphicTrailingCoeffAt_mul hF,
    hu.meromorphicTrailingCoeffAt_of_ne_zero hu₀] at h
  exact mul_right_cancel₀ (hF.meromorphicTrailingCoeffAt_ne_zero ho) h

/-- At a fixed point of a determinant-one matrix, raising `cz + d` to the weight plus twice
the signed meromorphic order gives one. -/
lemma denom_zpow_weight_add_two_mul_order_eq_one (hγ : γ.det = 1) (hf : f ∣[k] γ = f)
    (hz : γ • z = z) (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    denom γ z ^ (k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀) = 1 := by
  have hd : γ.val.det = 1 := congrArg (fun u : ℝˣ ↦ u.val) hγ
  have hp : 0 < γ.val.det := hd.symm ▸ one_pos
  have h₀ := denom_ne_zero γ z
  have hu : AnalyticAt ℂ (fun w ↦ denom γ w ^ k) (z : ℂ) := by
    apply AnalyticAt.zpow _ h₀
    unfold denom
    fun_prop
  have ht := deriv_zpow_order_of_comp_eq_mul (z.analyticAt_smul hp) (z.deriv_smul_ne_zero hp)
    (by simp [hz]) hm ho hu (zpow_ne_zero _ h₀) (by
      refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
      rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
      exact Eventually.of_forall fun w ↦ by simp [apply_smul_of_slash_eq hγ hf])
  rw [deriv_smul hp, hd, Complex.ofReal_one, one_div, inv_zpow] at ht
  rw [zpow_add₀ h₀, zpow_mul, zpow_ofNat, ← ht, inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero 2 h₀))]

/-- At `i`, invariance under `S` constrains the order modulo two, including at a pole. -/
lemma four_dvd_weight_add_two_mul_order_I (hf : f ∣[k] S = f)
    (hm : MeromorphicAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ) ≠ ⊤) :
    4 ∣ k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ)).untop₀ := by
  have h := denom_zpow_weight_add_two_mul_order_eq_one (γ := (S : SL(2, ℤ))) (by simp)
    hf (stabilizer_I.mpr (by simp)) hm ho
  rw [denom_S, coe_I] at h
  exact (Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd _).mp h

/-- At `ρ`, invariance under `ST` constrains the order modulo three, including at a pole. -/
lemma six_dvd_weight_add_two_mul_order_rho (hf : f ∣[k] (S * T : SL(2, ℤ)) = f)
    (hm : MeromorphicAt (f ∘ ofComplex) (ρ : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (ρ : ℂ) ≠ ⊤) :
    6 ∣ k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (ρ : ℂ)).untop₀ := by
  exact (isPrimitiveRoot_denom_ST.zpow_eq_one_iff_dvd _).mp
    (denom_zpow_weight_add_two_mul_order_eq_one (γ := (S * T : SL(2, ℤ))) (by simp)
      hf (stabilizer_ρ.mpr (by simp)) hm ho)

end ModularForm
