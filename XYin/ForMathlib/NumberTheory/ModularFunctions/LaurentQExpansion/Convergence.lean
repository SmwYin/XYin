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

open Complex Filter Function LaurentSeries ModularForm Set UpperHalfPlane
open scoped Manifold Topology

public noncomputable section

local notation "𝕢" => Periodic.qParam

/-- A sum over integers supported above `-N` may be reindexed by `n - N`. -/
lemma hasSum_int_iff_natCast_sub_of_eq_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {a : ℤ → α} {s : α} (N : ℤ) (ha : ∀ j < -N, a j = 0) :
    HasSum a s ↔ HasSum (fun n : ℕ ↦ a ((n : ℤ) - N)) s := by
  symm
  refine (sub_left_injective.comp Int.ofNat_injective).hasSum_iff fun j hj ↦ ha j ?_
  by_contra! h
  exact hj ⟨(j + N).toNat, by lia⟩

/-- Dividing a convergent power series by a nonzero monomial shifts all its exponents.
The factorisation of the sum is needed only at the evaluation point. -/
lemma HasSum.mul_zpow_sub {𝕜 : Type*} [NormedField 𝕜] {a : ℕ → 𝕜} {q s b : 𝕜}
    (hs : HasSum (fun n ↦ a n * q ^ n) s) (hq : q ≠ 0) (k : ℤ) (hb : s = q ^ k * b) :
    HasSum (fun n ↦ a n * q ^ ((n : ℤ) - k)) b := by
  have hd := hs.div_const (q ^ k)
  rw [hb, mul_div_cancel_left₀ _ (zpow_ne_zero _ hq)] at hd
  exact hd.congr_fun fun n ↦ by rw [zpow_sub₀ hq, zpow_natCast, mul_div_assoc]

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
  have hs := hasSum_toQExpansion_of_norm_lt hh hfper hfhol hfmero hq
  refine (hs.mul_zpow_sub hq0 (poleOrder h f) (b := cuspFunction h f q) ?_).congr_fun ?_
  · rw [zpow_natCast, cuspFunction_poleRemoved_eq h f hq0 hq]
  · intro n
    rw [sub_eq_neg_add, laurentqExpansion.coeff_neg_poleOrder_add]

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

/-- For any integer starting exponent `r`, subtract the first `m` terms and divide by
`q^(m + r)` to recover the next coefficient as the limit at infinity. -/
lemma UpperHalfPlane.tendsto_atImInfty_of_hasSum_laurentqExpansion {h : ℝ} (hh : 0 < h)
    {f : ℍ → ℂ} {c : ℕ → ℂ} {r : ℤ}
    (hs : ∀ z : ℍ, HasSum (fun n : ℕ ↦ c n * 𝕢 h z ^ ((n : ℤ) + r)) (f z)) (m : ℕ) :
    Tendsto (fun z : ℍ ↦ (f z - ∑ n ∈ Finset.range m, c n * 𝕢 h z ^ ((n : ℤ) + r)) /
      𝕢 h z ^ ((m : ℤ) + r)) atImInfty (𝓝 (c m)) := by
  refine tendsto_atImInfty_of_hasSum_qExpansion (c := fun n ↦ c (m + n)) hh fun z ↦ ?_
  refine (((hasSum_nat_add_iff' m).mpr (hs z)).div_const _).congr_fun fun n ↦ ?_
  rw [Nat.add_comm m n, Nat.cast_add, add_assoc, zpow_add₀ (Periodic.qParam_ne_zero _),
    zpow_natCast, ← mul_assoc, mul_div_cancel_right₀ _ (zpow_ne_zero _ (Periodic.qParam_ne_zero _))]
  rfl

/-- A sufficient pole-clearing exponent identifies Laurent coefficients with Taylor coefficients. -/
lemma laurentqExpansion_coeff_natCast_sub_of_poleOrder_le {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfmero : MeromorphicAt (cuspFunction h f) 0) {N : ℕ} (hN : poleOrder h f ≤ N) (n : ℕ) :
    (laurentqExpansion h f).coeff ((n : ℤ) - N) =
      (qExpansion h (fun τ : ℍ ↦ 𝕢 h τ ^ N * f τ)).coeff n := by
  simp [laurentqExpansion_eq_shiftedLaurent hh hfmero hN, shiftedLaurent,
    HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]

/-- A convergent expansion in nonnegative powers makes the cusp germ analytic at zero. -/
lemma UpperHalfPlane.analyticAt_cuspFunction_of_hasSum_qExpansion {h : ℝ} (hh : 0 < h)
    {f : ℍ → ℂ} {c : ℕ → ℂ} (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n • 𝕢 h τ ^ n) (f τ)) :
    AnalyticAt ℂ (cuspFunction h f) 0 := by
  refine ⟨FormalMultilinearSeries.ofScalars ℂ c, hasFPowerSeriesAt_iff.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars]
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [cuspFunction_apply_zero_of_tendsto hh (tendsto_atImInfty_of_hasSum_qExpansion hh hf)]
    simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
  have hi := Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hq) hq0
  rw [cuspFunction_apply_of_ne_zero _ _ hq0, ofComplex_apply_of_im_pos hi]
  simpa [Periodic.qParam_right_inv hh.ne' hq0, mul_comm] using hf ⟨Periodic.invQParam h q, hi⟩

/-- A lower-bounded Laurent expansion reconstructing a function has its canonical coefficients. -/
lemma laurentqExpansion_coeff_unique {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    {c : ℤ → ℂ} {N : ℕ} (hc : ∀ j < -(N : ℤ), c j = 0)
    (hsum : ∀ τ : ℍ, HasSum (fun j : ℤ ↦ c j * 𝕢 h τ ^ j) (f τ)) (j : ℤ) :
    c j = (laurentqExpansion h f).coeff j := by
  -- Each shift clearing the lower bound gives a convergent ordinary expansion.
  have hs (M : ℕ) (hM : N ≤ M) (τ : ℍ) :
      HasSum (fun n : ℕ ↦ c ((n : ℤ) - M) • 𝕢 h τ ^ n) (𝕢 h τ ^ M * f τ) := by
    refine (((hasSum_int_iff_natCast_sub_of_eq_zero M ?_).mp (hsum τ)).mul_left
      (𝕢 h τ ^ M)).congr_fun fun k ↦ ?_
    · intro k hk
      rw [hc k (by lia), zero_mul]
    · simp [zpow_sub₀ (Periodic.qParam_ne_zero τ), mul_left_comm (𝕢 h τ ^ M),
        mul_div_cancel₀ _ (pow_ne_zero _ (Periodic.qParam_ne_zero τ))]
  have hfmero := meromorphicAt_cuspFunction_of_regularization (f := f) (N := N) rfl
    (analyticAt_cuspFunction_of_hasSum_qExpansion hh (hs N le_rfl)).meromorphicAt
  -- Clear both lower bounds and shift the given index `j` into the Taylor range.
  let M := N + poleOrder h f + (-j).toNat
  have hM : poleOrder h f ≤ M := by lia
  let n := (j + M).toNat
  rw [show j = (n : ℤ) - M by lia, laurentqExpansion_coeff_natCast_sub_of_poleOrder_le hh hfmero hM]
  let : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, injective_id⟩
  exact UpperHalfPlane.qExpansion_coeff_unique (fun τ : ℍ ↦ 𝕢 h τ ^ M * f τ)
    (c := fun m ↦ c ((m : ℤ) - M)) hh
    (analyticAt_cuspFunction_qpow_of_poleOrder_le hfmero hM) (hs M (by lia)) n

/-- A formal Laurent series reconstructing a function is its q-expansion. -/
lemma laurentqExpansion_eq_of_hasSum {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    {L : LaurentSeries ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun j : ℤ ↦ L.coeff j * 𝕢 h τ ^ j) (f τ)) :
    laurentqExpansion h f = L := by
  refine HahnSeries.ext <| funext fun j ↦ ?_
  refine (laurentqExpansion_coeff_unique hh (N := L.order.natAbs) ?_ hsum j).symm
  intro k hk
  rw [Int.natCast_natAbs] at hk
  exact HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_le (neg_abs_le _))
