/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspFunction
public import XYin.ForMathlib.NumberTheory.ModularFunctions.LaurentQExpansion.Algebra

/-!
# Convergence and uniqueness of Laurent q-expansions

For a periodic holomorphic function meromorphic at the cusp, its formal Laurent q-expansion
converges throughout the punctured unit disc and reconstructs the function on the upper half-plane.
The coefficients are uniquely determined by this reconstruction and a lower support bound.
-/

open Complex Function LaurentSeries ModularForm Set UpperHalfPlane
open scoped Manifold

public noncomputable section

local notation "𝕢" => Periodic.qParam

/-- A sum over integers supported above `-N` may be reindexed by `n - N`. -/
lemma hasSum_int_iff_natCast_sub_of_eq_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {a : ℤ → α} {s : α} (N : ℕ) (ha : ∀ j < -(N : ℤ), a j = 0) :
    HasSum a s ↔ HasSum (fun n : ℕ ↦ a ((n : ℤ) - N)) s := by
  symm
  refine (sub_left_injective.comp Int.ofNat_injective).hasSum_iff fun j hj ↦ ha j ?_
  by_contra! h
  exact hj ⟨(j + N).toNat, by lia⟩

/-- Multiplication by a nonnegative power of the q-parameter preserves periodicity. -/
lemma periodic_comp_ofComplex_qpow_mul {h : ℝ} {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) h) (N : ℕ) :
    Periodic ((fun τ : ℍ ↦ 𝕢 h τ ^ N * f τ) ∘ ofComplex) h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [ofReal_zero]
    exact periodic_with_period_zero _
  refine (UpperHalfPlane.periodic_comp_ofComplex (f := fun τ ↦ 𝕢 h τ ^ N) ?_).mul hfper
  intro τ
  rw [coe_vadd, add_comm, Periodic.qParam, Periodic.qParam, mul_add, add_div,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh), Complex.exp_periodic]

/-- The pole-removed function is bounded at infinity. -/
lemma isBoundedAtImInfty_poleRemoved {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) h) (hfmero : MeromorphicAt (cuspFunction h f) 0) :
    IsBoundedAtImInfty (poleRemoved h f) :=
  (tendsto_atImInfty_of_continuousAt_cuspFunction hh
    (periodic_comp_ofComplex_qpow_mul hfper (poleOrder h f))
    (analyticAt_cuspFunction_poleRemoved hfmero).continuousAt).isBigO_one ℝ

/-- The q-expansion of the pole-removed function converges on the unit disc. -/
lemma hasSum_toQExpansion_of_norm_lt {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (toQExpansion h f).coeff n * q ^ n) (cuspFunction h (poleRemoved h f) q) :=
  UpperHalfPlane.hasSum_qExpansion_of_norm_lt (f := poleRemoved h f) hh
    (periodic_comp_ofComplex_qpow_mul hfper (poleOrder h f))
    (((Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow _).mul hfhol)
    (isBoundedAtImInfty_poleRemoved hh hfper hfmero) hq

/-- The Laurent q-expansion converges on the punctured unit disc, starting at its pole bound. -/
lemma hasSum_laurentqExpansion_natCast_sub_of_norm_lt {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (laurentqExpansion h f).coeff ((n : ℤ) - poleOrder h f) *
      q ^ ((n : ℤ) - poleOrder h f)) (cuspFunction h f q) := by
  have hs := (hasSum_toQExpansion_of_norm_lt hh hfper hfhol hfmero hq).div_const
    (q ^ poleOrder h f)
  rw [cuspFunction_poleRemoved_eq h f hq0 hq, mul_div_cancel_left₀ _ (pow_ne_zero _ hq0)] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, sub_eq_neg_add,
    laurentqExpansion.coeff_neg_poleOrder_add, mul_div_assoc]

/-- The Laurent q-expansion converges on the punctured unit disc as a sum over all integers. -/
lemma hasSum_laurentqExpansion_of_norm_lt {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (laurentqExpansion h f).coeff n * q ^ n) (cuspFunction h f q) := by
  refine (hasSum_int_iff_natCast_sub_of_eq_zero (poleOrder h f) ?_).mpr
    (hasSum_laurentqExpansion_natCast_sub_of_norm_lt hh hfper hfhol hfmero hq0 hq)
  intro n hn
  rw [laurentqExpansion.coeff_eq_zero_of_lt hn, zero_mul]

/-- The Laurent q-expansion reconstructs the function at every point of the upper half-plane. -/
lemma hasSum_laurentqExpansion_natCast_sub {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfmero : MeromorphicAt (cuspFunction h f) 0) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (laurentqExpansion h f).coeff ((n : ℤ) - poleOrder h f) *
      𝕢 h τ ^ ((n : ℤ) - poleOrder h f)) (f τ) := by
  simpa only [eq_cuspFunction τ hh.ne' hfper] using
    hasSum_laurentqExpansion_natCast_sub_of_norm_lt hh hfper hfhol hfmero
      (Periodic.qParam_ne_zero τ) (Periodic.norm_qParam_lt_one hh τ.im_pos)

/-- The Laurent expansion reconstructs the function by summing over every integer exponent. -/
lemma hasSum_laurentqExpansion {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) h)
    (hfhol : MDiff f) (hfmero : MeromorphicAt (cuspFunction h f) 0) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (laurentqExpansion h f).coeff n * 𝕢 h τ ^ n) (f τ) := by
  simpa only [eq_cuspFunction τ hh.ne' hfper] using
    hasSum_laurentqExpansion_of_norm_lt hh hfper hfhol hfmero
      (Periodic.qParam_ne_zero τ) (Periodic.norm_qParam_lt_one hh τ.im_pos)

/-- A sufficient pole-clearing exponent identifies Laurent coefficients with Taylor coefficients. -/
lemma laurentqExpansion_coeff_natCast_sub_of_poleOrder_le {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {N : ℕ} (hN : poleOrder h f ≤ N) (n : ℕ) :
    (laurentqExpansion h f).coeff ((n : ℤ) - N) =
      (qExpansion h (fun τ : ℍ ↦ 𝕢 h τ ^ N * f τ)).coeff n := by
  simp [laurentqExpansion_eq_shiftedLaurent hh hfmero hN, shiftedLaurent,
    HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]

/-- A lower-bounded Laurent expansion reconstructing a function has its canonical coefficients.

Only meromorphy at the cusp is required: the convergent reconstruction is supplied as a hypothesis.
-/
lemma laurentqExpansion_coeff_unique {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {c : ℤ → ℂ} {N : ℕ} (hc : ∀ j < -(N : ℤ), c j = 0)
    (hsum : ∀ τ : ℍ, HasSum (fun j : ℤ ↦ c j * 𝕢 h τ ^ j) (f τ)) (j : ℤ) :
    c j = (laurentqExpansion h f).coeff j := by
  -- Clear both lower bounds and shift the given index `j` into the Taylor range.
  let M := N + poleOrder h f + (-j).toNat
  have hM : poleOrder h f ≤ M := by lia
  let n := (j + M).toNat
  rw [show j = (n : ℤ) - M by lia, laurentqExpansion_coeff_natCast_sub_of_poleOrder_le hh hfmero hM]
  let : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, injective_id⟩
  refine UpperHalfPlane.qExpansion_coeff_unique (fun τ : ℍ ↦ 𝕢 h τ ^ M * f τ)
    (c := fun m ↦ c ((m : ℤ) - M)) hh
    (analyticAt_cuspFunction_qpow_of_poleOrder_le hh hfmero hM) (fun τ ↦ ?_) n
  refine (((hasSum_int_iff_natCast_sub_of_eq_zero M ?_).mp (hsum τ)).mul_left
    (𝕢 h τ ^ M)).congr_fun fun k ↦ ?_
  · intro k hk
    rw [hc k (by lia), zero_mul]
  · simp [zpow_sub₀ (Periodic.qParam_ne_zero τ), mul_left_comm (𝕢 h τ ^ M),
      mul_div_cancel₀ _ (pow_ne_zero _ (Periodic.qParam_ne_zero τ))]

/-- A formal Laurent series reconstructing a cusp-meromorphic function is its q-expansion. -/
lemma laurentqExpansion_eq_of_hasSum {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {L : LaurentSeries ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun j : ℤ ↦ L.coeff j * 𝕢 h τ ^ j) (f τ)) :
    laurentqExpansion h f = L := by
  refine HahnSeries.ext <| funext fun j ↦ ?_
  refine (laurentqExpansion_coeff_unique hh hfmero (N := L.order.natAbs) ?_ hsum j).symm
  intro k hk
  rw [Int.natCast_natAbs] at hk
  exact HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_le (neg_abs_le _))
