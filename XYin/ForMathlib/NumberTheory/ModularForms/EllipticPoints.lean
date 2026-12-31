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
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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

private lemma apply_smul_of_slash_eq (hγ : γ.det = 1) {w : ℍ} (hf : (f ∣[k] γ) w = f w) :
    f (γ • w) = denom γ w ^ k * f w := by
  rw [mul_comm]
  simpa [slash_def, σ, mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ (denom_ne_zero _ _)), hγ]
    using hf

private lemma isPrimitiveRoot_denom_S :
    IsPrimitiveRoot (denom (S : SL(2, ℤ)) UpperHalfPlane.I) 4 := by
  rw [denom_S, coe_I]
  exact Complex.isPrimitiveRoot_I

open Polynomial in
private lemma isPrimitiveRoot_denom_ST : IsPrimitiveRoot (denom (S * T : SL(2, ℤ)) ρ) 6 := by
  have hden : denom (S * T : SL(2, ℤ)) (ρ : ℂ) = (ρ : ℂ) + 1 := by
    norm_num [denom, Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.map_apply]
  rw [hden, ← isRoot_cyclotomic_iff, cyclotomic_six, IsRoot.def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
  linear_combination ρ_sq

/-- At a fixed point where the denominator is a primitive `d`th root of unity, equality
with the slash transform at that point forces vanishing unless `d` divides the weight. -/
lemma apply_eq_zero_of_isPrimitiveRoot_denom {d : ℕ} (hγ : γ.det = 1)
    (hz : γ • z = z) (hr : IsPrimitiveRoot (denom γ z) d)
    (hf : (f ∣[k] γ) z = f z) (hk : ¬ (d : ℤ) ∣ k) : f z = 0 :=
  eq_zero_of_mul_eq_self_left (mt (hr.zpow_eq_one_iff_dvd k).mp hk)
    ((apply_smul_of_slash_eq hγ hf).symm.trans (congrArg f hz))

/-- Invariance under `S` forces vanishing at `i` when the weight is not divisible by four. -/
lemma apply_I_eq_zero_of_slash_S (hf : f ∣[k] S = f) (hk : ¬ 4 ∣ k) :
    f UpperHalfPlane.I = 0 :=
  apply_eq_zero_of_isPrimitiveRoot_denom (γ := (S : SL(2, ℤ))) (by simp)
    (stabilizer_I.mpr (by simp)) isPrimitiveRoot_denom_S (congrFun hf _) hk

/-- Invariance under `ST` forces vanishing at `ρ` when the weight is not divisible by six. -/
lemma apply_rho_eq_zero_of_slash_ST (hf : f ∣[k] (S * T : SL(2, ℤ)) = f) (hk : ¬ 6 ∣ k) :
    f ρ = 0 :=
  apply_eq_zero_of_isPrimitiveRoot_denom (γ := (S * T : SL(2, ℤ))) (by simp)
    (stabilizer_ρ.mpr (by simp)) isPrimitiveRoot_denom_ST (congrFun hf _) hk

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

/-- For a positive determinant and a nonzero constant multiplier, compare the leading
Laurent coefficients at a fixed point. Only the transformation law on a punctured
neighbourhood matters, so the formula also applies to poles. -/
lemma factor_zpow_order_of_eventually_transform {c : ℂ} (hc : c ≠ 0)
    (hp : 0 < γ.val.det)
    (hf : ∀ᶠ w in 𝓝[≠] z, f (γ • w) = c * denom γ w ^ k * f w)
    (hz : γ • z = z) (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    c * denom γ z ^ (k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀) =
      (γ.val.det : ℂ) ^ (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀ := by
  have h₀ := denom_ne_zero γ z
  have hu : AnalyticAt ℂ (fun w ↦ c * denom γ w ^ k) (z : ℂ) := by
    refine analyticAt_const.mul (AnalyticAt.zpow ?_ h₀)
    unfold denom
    fun_prop
  have ht := deriv_zpow_order_of_comp_eq_mul (z.analyticAt_smul hp) (z.deriv_smul_ne_zero hp)
    (by simp [hz]) hm ho hu (mul_ne_zero hc (zpow_ne_zero _ h₀)) (by
      rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq _ z, eventuallyEq_map]
      have he : UpperHalfPlane.coe ⁻¹' {(z : ℂ)} = {z} := by
        ext w
        exact isOpenEmbedding_coe.injective.eq_iff
      rw [Set.preimage_compl, he]
      filter_upwards [hf] with w hw
      simpa using hw)
  rw [deriv_smul hp, div_zpow, div_eq_iff (zpow_ne_zero _ (pow_ne_zero 2 h₀))] at ht
  rw [zpow_add₀ h₀, zpow_mul, zpow_ofNat, ← mul_assoc, ← ht]

/-- Local slash invariance off the fixed point gives a relation between the weight and
the signed order for a determinant-one matrix. -/
lemma denom_zpow_weight_add_two_mul_order_eq_one_of_eventuallyEq (hγ : γ.det = 1)
    (hf : (f ∣[k] γ) =ᶠ[𝓝[≠] z] f)
    (hz : γ • z = z) (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    denom γ z ^ (k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀) = 1 := by
  have hd : γ.val.det = 1 := congrArg (fun u : ℝˣ ↦ u.val) hγ
  have hp : 0 < γ.val.det := hd.symm ▸ one_pos
  have h : ∀ᶠ w in 𝓝[≠] z, f (γ • w) = 1 * denom γ w ^ k * f w := by
    filter_upwards [hf] with w hw
    simpa using apply_smul_of_slash_eq hγ hw
  simpa [hd] using factor_zpow_order_of_eventually_transform one_ne_zero hp h hz hm ho

/-- At a fixed point of a determinant-one matrix, raising `cz + d` to the weight plus twice
the signed meromorphic order gives one. -/
lemma denom_zpow_weight_add_two_mul_order_eq_one (hγ : γ.det = 1) (hf : f ∣[k] γ = f)
    (hz : γ • z = z) (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    denom γ z ^ (k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀) = 1 :=
  denom_zpow_weight_add_two_mul_order_eq_one_of_eventuallyEq hγ (.of_eq hf) hz hm ho

/-- The multiplicative order of the automorphy factor divides the weight plus twice
the signed order. If the factor has infinite order, the sum must be zero. -/
lemma orderOf_denom_dvd_weight_add_two_mul_order (hγ : γ.det = 1) (hz : γ • z = z)
    (hf : (f ∣[k] γ) =ᶠ[𝓝[≠] z] f)
    (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    (orderOf (denom γ z) : ℤ) ∣ k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀ :=
  ((IsPrimitiveRoot.orderOf (denom γ z)).zpow_eq_one_iff_dvd _).mp
    (denom_zpow_weight_add_two_mul_order_eq_one_of_eventuallyEq hγ hf hz hm ho)

/-- A primitive root certificate makes the divisibility constraint explicit. -/
lemma dvd_weight_add_two_mul_order_of_isPrimitiveRoot {d : ℕ} (hγ : γ.det = 1)
    (hz : γ • z = z) (hr : IsPrimitiveRoot (denom γ z) d)
    (hf : (f ∣[k] γ) =ᶠ[𝓝[≠] z] f)
    (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    (d : ℤ) ∣ k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀ := by
  rw [hr.eq_orderOf]
  exact orderOf_denom_dvd_weight_add_two_mul_order hγ hz hf hm ho

/-- At `i`, invariance under `S` constrains the order modulo two, including at a pole. -/
lemma four_dvd_weight_add_two_mul_order_I (hf : f ∣[k] S = f)
    (hm : MeromorphicAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ) ≠ ⊤) :
    4 ∣ k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ)).untop₀ :=
  dvd_weight_add_two_mul_order_of_isPrimitiveRoot (γ := (S : SL(2, ℤ))) (by simp)
    (stabilizer_I.mpr (by simp)) isPrimitiveRoot_denom_S (.of_eq hf) hm ho

/-- At `ρ`, invariance under `ST` constrains the order modulo three, including at a pole. -/
lemma six_dvd_weight_add_two_mul_order_rho (hf : f ∣[k] (S * T : SL(2, ℤ)) = f)
    (hm : MeromorphicAt (f ∘ ofComplex) (ρ : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (ρ : ℂ) ≠ ⊤) :
    6 ∣ k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (ρ : ℂ)).untop₀ :=
  dvd_weight_add_two_mul_order_of_isPrimitiveRoot (γ := (S * T : SL(2, ℤ))) (by simp)
    (stabilizer_ρ.mpr (by simp)) isPrimitiveRoot_denom_ST (.of_eq hf) hm ho

end ModularForm
