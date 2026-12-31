/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import XYin.ForMathlib.Analysis.Complex.LaurentCoeff
public import XYin.ForMathlib.RingTheory.LaurentSeries
public import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspFunction

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Laurent q-expansions at the cusp

Mathlib's `UpperHalfPlane.qExpansion` handles functions whose cusp function is analytic at
`q = 0`. This file extends the theory to functions that are merely *meromorphic* at the cusp:
multiplying by `q ^ poleOrder` removes the pole, and the Taylor series of the pole-removed
function is reassembled into a Laurent series.

## Main definitions

* `UpperHalfPlane.poleOrder`: the order of the pole of `cuspFunction h f` at `q = 0`.
* `UpperHalfPlane.poleRemoved`: the pole-cancelled function `𝕢 h τ ^ poleOrder h f * f τ`.
* `UpperHalfPlane.toQExpansion`: the q-expansion of the pole-removed function.
* `UpperHalfPlane.laurentqExpansion`: the Laurent q-expansion of `f` at the cusp.

## Main results

* `analyticAt_cuspFunction_poleRemoved`: multiplying by `q ^ poleOrder` removes the pole.
* `poleOrder_eq_of_regularization`: an analytic regularization by `q ^ N` with nonzero value
  at the cusp certifies pole order `N`, without a separate meromorphy assumption.
* `meromorphicAt_cuspFunction_of_nat_mul`: meromorphy at the cusp descends from a natural
  multiple of the period back to the period itself.
* `laurentqExpansion_coeff_eq_circleIntegral`: every Laurent coefficient is given by the
  Cauchy contour-integral formula.
-/

open ModularForm Complex Function Matrix.SpecialLinearGroup Metric
  ModularFormClass SlashInvariantFormClass Real Set Filter LaurentSeries
open UpperHalfPlane hiding I
open scoped Topology

local notation "𝕢" => Periodic.qParam

@[expose] public noncomputable section

variable {h : ℝ}

/-! ### Changing the period by a natural factor -/

/-- The monomial `q ↦ c * q ^ r` (with `c ≠ 0`) vanishes to order exactly `r` at `0`. -/
lemma analyticOrderAt_const_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (r : ℕ) : analyticOrderAt (fun q : 𝕜 ↦ c * q ^ r) 0 = r := by
  change analyticOrderAt ((fun _ : 𝕜 ↦ c) * id ^ r) 0 = r
  rw [analyticOrderAt_mul analyticAt_const (analyticAt_id.pow r),
    analyticAt_const.analyticOrderAt_eq_zero.2 hc, analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id, zero_add, nsmul_one]

/-- Precomposing with the monomial `q ↦ c * q ^ r` (with `c ≠ 0`, `r ≠ 0`) multiplies the
meromorphic order at `0` by `r`. -/
lemma meromorphicOrderAt_comp_const_mul_pow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : 𝕜 → E} (hF : MeromorphicAt F 0) {c : 𝕜}
    (hc : c ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    meromorphicOrderAt (F ∘ fun q ↦ c * q ^ r) 0 = meromorphicOrderAt F 0 * r := by
  have h0 : c * (0 : 𝕜) ^ r = 0 := by simp [hr]
  have hord : analyticOrderAt (fun q : 𝕜 ↦ c * q ^ r - c * 0 ^ r) 0 = r := by
    simpa [h0] using analyticOrderAt_const_mul_pow hc r
  have hnc : ¬ EventuallyConst (fun q : 𝕜 ↦ c * q ^ r) (𝓝 0) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top, hord]
    exact ENat.natCast_ne_top r
  rw [MeromorphicAt.meromorphicOrderAt_comp (g := fun q ↦ c * q ^ r) (x := 0)
    (by simpa only [h0] using hF) (by fun_prop) hnc, hord, h0, ENat.map_natCast]
  norm_cast

/-- Away from `0`, the cusp function for the period `m * h` is the cusp function for the period
`h` composed with `q ↦ q ^ m`. -/
lemma cuspFunction_nat_mul_eq_cuspFunction_pow {h : ℝ} {m : ℕ} {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) {q : ℂ} (hq : q ≠ 0) :
    cuspFunction ((m : ℝ) * h) f q = cuspFunction h f (q ^ m) := by
  have hqpow := pow_ne_zero m hq
  rw [cuspFunction_apply_of_ne_zero _ _ hq, cuspFunction_apply_of_ne_zero _ _ hqpow]
  have hexp :
      Complex.exp (Complex.log (q ^ m)) = Complex.exp ((m : ℂ) * Complex.log q) := by
    rw [Complex.exp_log hqpow, Complex.exp_nat_mul, Complex.exp_log hq]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hinv :
      Periodic.invQParam h (q ^ m) =
        Periodic.invQParam ((m : ℝ) * h) q + n * h := by
    rw [Periodic.invQParam, Periodic.invQParam, hn]
    field_simp [two_pi_I_ne_zero]
    push_cast
    ring
  simpa [Function.comp_def, hinv] using
    (hfper.int_mul n (Periodic.invQParam ((m : ℝ) * h) q)).symm

/-- On a punctured neighborhood of `0`, enlarging the period by `m` composes the cusp function
with `q ↦ q ^ m`. -/
lemma cuspFunction_nat_mul_eventuallyEq {h : ℝ} {m : ℕ} {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    cuspFunction ((m : ℝ) * h) f =ᶠ[𝓝[≠] 0] cuspFunction h f ∘ fun q ↦ q ^ m :=
  eventually_mem_nhdsWithin.mono fun _ hq ↦ cuspFunction_nat_mul_eq_cuspFunction_pow hfper hq

/-- A natural multiple of a cusp width preserves meromorphy, including width zero. -/
lemma meromorphicAt_cuspFunction_nat_mul {h : ℝ} {m : ℕ} {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) (0 : ℂ))
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    MeromorphicAt (cuspFunction ((m : ℝ) * h) f) (0 : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using (analyticAt_cuspFunction_of_nonpos (f := f) (le_refl (0 : ℝ))).meromorphicAt
  have hmero0 : MeromorphicAt (cuspFunction h f) ((fun q : ℂ ↦ q ^ m) 0) := by
    simpa [hm] using hmero
  exact (hmero0.comp_analyticAt (g := fun q : ℂ ↦ q ^ m) (analyticAt_id.pow m)).congr
    (cuspFunction_nat_mul_eventuallyEq hfper).symm

private lemma eventually_differentiableAt_pow_mul_of_meromorphicAt_comp_pow_aux
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedSpace ℂ E] {g : ℂ → E} {m : ℕ}
    (hm : m ≠ 0) (h : MeromorphicAt (g ∘ fun q : ℂ ↦ q ^ m) 0) (n : ℕ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun z ↦ z ^ n • g z) z := by
  let : NeZero m := ⟨hm⟩
  have hmap : map (fun q : ℂ ↦ q ^ m) (𝓝 0) = 𝓝 0 := by
    simpa [hm] using (Complex.isOpenQuotientMap_pow m).map_nhds_eq 0
  rw [eventually_nhdsWithin_iff, ← hmap, eventually_map]
  filter_upwards [eventually_nhdsWithin_iff.mp h.eventually_analyticAt] with q hq hqm
  have hq0 : q ≠ 0 := fun hq0 ↦ hqm (by simp [hq0, hm])
  have hderiv : deriv (fun z : ℂ ↦ z ^ m) q ≠ 0 := by
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hq0)
  refine ((analyticAt_id.pow n).smul ?_).differentiableAt
  exact (analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_id.pow m) hderiv).mp (hq hq0)

/-- Meromorphicity descends along a nonconstant complex power map. -/
lemma meromorphicAt_of_comp_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : ℂ → E} {m : ℕ} (hm : m ≠ 0)
    (h : MeromorphicAt (g ∘ fun q : ℂ ↦ q ^ m) 0) : MeromorphicAt g 0 := by
  let : NeZero m := ⟨hm⟩
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  let G : ℂ → E := fun z ↦ z ^ n • g z
  -- After pullback, the extra power of q clears the remaining pole.
  have hGcomp : AnalyticAt ℂ (G ∘ fun q : ℂ ↦ q ^ m) 0 := by
    have hmn : m * n = (m - 1) * n + n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one hm]
    convert (analyticAt_id.pow ((m - 1) * n)).smul hn using 1
    funext q
    simp only [G, Function.comp_apply, sub_zero]
    rw [← pow_mul, hmn, pow_add, mul_smul]
    rfl
  -- Descend continuity through the open power map, then remove the singularity.
  have hGcontinuous : ContinuousAt G 0 := by
    simpa [hm] using
      (Complex.isOpenQuotientMap_pow m).continuousAt_comp_iff.mp hGcomp.continuousAt
  simpa [G] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_differentiableAt_pow_mul_of_meromorphicAt_comp_pow_aux hm ⟨n, hn⟩ n) hGcontinuous

/-- If a periodic function is meromorphic in a natural multiple of its cusp parameter, then it
is already meromorphic in the original cusp parameter. -/
lemma meromorphicAt_cuspFunction_of_nat_mul {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction ((m : ℝ) * h) f) (0 : ℂ))
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    MeromorphicAt (cuspFunction h f) (0 : ℂ) :=
  meromorphicAt_of_comp_pow hm (hmero.congr (cuspFunction_nat_mul_eventuallyEq hfper))

/-! ### The pole order -/

/-- The pole order of `f` at the cusp: `-ord₀ (cuspFunction h f)` when the meromorphic order
at `q = 0` is negative, and `0` otherwise (including the junk cases). -/
def UpperHalfPlane.poleOrder (h : ℝ) (f : ℍ → ℂ) : ℕ :=
  Int.toNat (-(meromorphicOrderAt (cuspFunction h f) 0).untopD 0)

/-- Expand the pole order as the positive part of the negated meromorphic order. -/
lemma poleOrder_eq_toNat_neg_meromorphicOrderAt (h : ℝ) (f : ℍ → ℂ) :
    poleOrder h f = Int.toNat (-(meromorphicOrderAt (cuspFunction h f) 0).untopD 0) :=
  rfl

/-- A meromorphic order of `-r` at the cusp reads off as pole order `r` (valid for `r = 0`
as well). -/
lemma poleOrder_eq_of_meromorphicOrderAt_eq {h : ℝ} {f : ℍ → ℂ} {r : ℕ}
    (hord : meromorphicOrderAt (cuspFunction h f) 0 = ((-(r : ℤ) : ℤ) : WithTop ℤ)) :
    poleOrder h f = r := by
  rw [poleOrder_eq_toNat_neg_meromorphicOrderAt, hord, WithTop.untopD_coe, neg_neg,
    Int.toNat_natCast]

/-- The pole order vanishes when the meromorphic order at the cusp is nonnegative (in
particular when it is `⊤`). -/
lemma poleOrder_eq_zero_of_meromorphicOrderAt_nonneg {h : ℝ} {f : ℍ → ℂ}
    (hord : 0 ≤ meromorphicOrderAt (cuspFunction h f) 0) : poleOrder h f = 0 := by
  rw [poleOrder_eq_toNat_neg_meromorphicOrderAt, Int.toNat_eq_zero, neg_nonpos]
  cases h : meromorphicOrderAt (cuspFunction h f) 0 with
  | top => simp
  | coe k => simpa [h] using hord

/-- For `r ≠ 0`, the pole order is `r` exactly when the meromorphic order at the cusp is
`-r`. -/
lemma poleOrder_eq_iff {h : ℝ} {f : ℍ → ℂ} {r : ℕ} (hr : r ≠ 0) : poleOrder h f = r ↔
      meromorphicOrderAt (cuspFunction h f) 0 = ((-(r : ℤ) : ℤ) : WithTop ℤ) := by
  rw [poleOrder_eq_toNat_neg_meromorphicOrderAt]
  cases meromorphicOrderAt (cuspFunction h f) 0 with
  | top => exact iff_of_false (by simpa using hr.symm) WithTop.top_ne_coe
  | coe k =>
      simp only [WithTop.untopD_coe, WithTop.coe_eq_coe]
      omega

/-- The pole order is less than `0 < m` exactly when the meromorphic order at the cusp is
greater than `-m`. -/
lemma poleOrder_lt_iff {h : ℝ} {f : ℍ → ℂ} {m : ℕ} (hm : 0 < m) : poleOrder h f < m ↔
      ((-(m : ℤ) : ℤ) : WithTop ℤ) < meromorphicOrderAt (cuspFunction h f) 0 := by
  rw [poleOrder_eq_toNat_neg_meromorphicOrderAt]
  cases meromorphicOrderAt (cuspFunction h f) 0 with
  | top => exact iff_of_true (by simpa using hm) (WithTop.coe_lt_top _)
  | coe k =>
      simp only [WithTop.untopD_coe, WithTop.coe_lt_coe]
      omega

/-- A function whose cusp function is analytic at `0` has no pole at the cusp. -/
lemma poleOrder_eq_zero_of_analyticAt {h : ℝ} {f : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    poleOrder h f = 0 :=
  poleOrder_eq_zero_of_meromorphicOrderAt_nonneg hf.meromorphicOrderAt_nonneg

/-- Every constant has pole order zero, including the zero function. -/
@[simp] lemma poleOrder_const (h : ℝ) (a : ℂ) : poleOrder h (fun _ : ℍ ↦ a) = 0 :=
  poleOrder_eq_zero_of_analyticAt (analyticAt_cuspFunction_const h a)

/-- The zero function has pole order zero. -/
@[simp] lemma poleOrder_zero (h : ℝ) : poleOrder h (0 : ℍ → ℂ) = 0 :=
  poleOrder_const h 0

/-- The constant one has pole order zero. -/
@[simp] lemma poleOrder_one (h : ℝ) : poleOrder h (1 : ℍ → ℂ) = 0 :=
  poleOrder_const h 1

/-- Negation does not change the pole order. -/
lemma poleOrder_neg (h : ℝ) (f : ℍ → ℂ) : poleOrder h (fun τ ↦ -f τ) = poleOrder h f := by
  rw [poleOrder_eq_toNat_neg_meromorphicOrderAt, poleOrder_eq_toNat_neg_meromorphicOrderAt,
    meromorphicOrderAt_congr (cuspFunction_comp_eventuallyEq h (-·) f)]
  exact congrArg (fun o : WithTop ℤ ↦ (-o.untopD 0).toNat) meromorphicOrderAt_neg.symm

/-- Enlarging the period by `m ≠ 0` multiplies the meromorphic order at the cusp by `m`. -/
lemma meromorphicOrderAt_cuspFunction_nat_mul {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    meromorphicOrderAt (cuspFunction ((m : ℝ) * h) f) (0 : ℂ) =
      meromorphicOrderAt (cuspFunction h f) (0 : ℂ) * m := by
  by_cases hmero : MeromorphicAt (cuspFunction h f) 0
  · rw [meromorphicOrderAt_congr (cuspFunction_nat_mul_eventuallyEq hfper)]
    simpa using meromorphicOrderAt_comp_const_mul_pow hmero one_ne_zero hm
  rw [meromorphicOrderAt_of_not_meromorphicAt hmero, zero_mul]
  exact meromorphicOrderAt_of_not_meromorphicAt fun h' ↦
    hmero (meromorphicAt_cuspFunction_of_nat_mul hm h' hfper)

/-- Scaling the period by `m` multiplies the pole order by `m`. -/
lemma poleOrder_nat_mul {h : ℝ} {m : ℕ} {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    poleOrder ((m : ℝ) * h) f = m * poleOrder h f := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using poleOrder_eq_zero_of_analyticAt (analyticAt_cuspFunction_of_nonpos
      (f := f) (le_refl (0 : ℝ)))
  rw [poleOrder_eq_toNat_neg_meromorphicOrderAt, poleOrder_eq_toNat_neg_meromorphicOrderAt,
    meromorphicOrderAt_cuspFunction_nat_mul hm hfper, WithTop.untopD_zero_mul,
    ← WithTop.coe_natCast, WithTop.untopD_coe, ← neg_mul]
  by_cases ho : 0 ≤ -(meromorphicOrderAt (cuspFunction h f) 0).untopD 0
  · rw [Int.toNat_mul ho (Int.natCast_nonneg _), Int.toNat_natCast, Nat.mul_comm]
  · rw [Int.toNat_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ho)
      (Int.natCast_nonneg _)), Int.toNat_eq_zero.mpr (le_of_not_ge ho), mul_zero]

/-! ### Removing the pole -/

/-- If `f` is meromorphic at the cusp, multiplying it by `𝕢 h τ ^ poleOrder h f` cancels
any pole and makes the cusp function analytic at `q = 0`. -/
def UpperHalfPlane.poleRemoved (h : ℝ) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ (𝕢 h τ) ^ (poleOrder h f) * f τ

/-- The q-expansion after pole removal. Its constant term is the Laurent coefficient at
index `-poleOrder h f`, which can vanish when the cusp function is analytic at zero. -/
def UpperHalfPlane.toQExpansion (h : ℝ) (f : ℍ → ℂ) : PowerSeries ℂ :=
  qExpansion h (poleRemoved h f)

/-- The Laurent q-expansion of `f` at the cusp: `q ^ (-poleOrder h f)` times the power series
of the pole-removed function, realized in `LaurentSeries ℂ`. -/
def UpperHalfPlane.laurentqExpansion (h : ℝ) (f : ℍ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (-(poleOrder h f : ℤ)) 1 * (HahnSeries.ofPowerSeries ℤ ℂ)
    (toQExpansion h f)

/-- Evaluating the regularized function multiplies the value by the pole-cancelling power. -/
@[simp] lemma poleRemoved_apply (h : ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    poleRemoved h f τ = 𝕢 h τ ^ poleOrder h f * f τ :=
  rfl

/-- Without a pole there is nothing to remove. -/
lemma poleRemoved_of_poleOrder_eq_zero {h : ℝ} {f : ℍ → ℂ} (h0 : poleOrder h f = 0) :
    poleRemoved h f = f := by
  funext τ
  simp [h0]

/-- Without a pole, `toQExpansion` is the ordinary q-expansion. -/
lemma toQExpansion_of_poleOrder_eq_zero {h : ℝ} {f : ℍ → ℂ} (h0 : poleOrder h f = 0) :
    toQExpansion h f = qExpansion h f := by
  rw [UpperHalfPlane.toQExpansion, poleRemoved_of_poleOrder_eq_zero h0]

/-- Removing the pole of a constant leaves its constant power series unchanged. -/
@[simp] lemma toQExpansion_const (h : ℝ) (a : ℂ) :
    toQExpansion h (fun _ : ℍ ↦ a) = PowerSeries.C a := by
  rw [toQExpansion_of_poleOrder_eq_zero (poleOrder_const h a), qExpansion_const]

/-- An explicit regularization expresses the original cusp function as a negative power of
`q` times the regularized cusp function, on a punctured neighborhood of zero. -/
lemma cuspFunction_eventuallyEq_zpow_mul_of_regularization {h : ℝ} (hh : 0 < h) {f g : ℍ → ℂ}
    {N : ℕ} (hg : g = fun τ : ℍ ↦ (𝕢 h τ) ^ N * f τ) : cuspFunction h f =ᶠ[𝓝[≠] 0]
      fun q ↦ q ^ (-(N : ℤ)) * cuspFunction h g q := by
  subst g
  filter_upwards [cuspFunction_qpow_mul_eventuallyEq hh f N, self_mem_nhdsWithin]
    with q hqg (hq : q ≠ 0)
  rw [hqg, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N hq)]

/-- A meromorphic regularization by `q ^ N` makes the original cusp function meromorphic.
The regularized value may vanish. -/
lemma meromorphicAt_cuspFunction_of_regularization {h : ℝ} {f g : ℍ → ℂ} {N : ℕ}
    (hg : g = fun τ : ℍ ↦ (𝕢 h τ) ^ N * f τ) (hgmer : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h f) 0 :=
  (lt_or_ge 0 h).elim
    (fun hh ↦ (((MeromorphicAt.id (0 : ℂ)).zpow (-(N : ℤ))).mul hgmer).congr
      (cuspFunction_eventuallyEq_zpow_mul_of_regularization hh hg).symm)
    (fun hh ↦ (analyticAt_cuspFunction_of_nonpos hh).meromorphicAt)

/-- If multiplication by `q ^ N` gives an analytic cusp function with nonzero value at zero,
then the original cusp function has signed meromorphic order `-N`. -/
lemma meromorphicOrderAt_cuspFunction_eq_neg_of_regularization {h : ℝ} (hh : 0 < h) {f g : ℍ → ℂ}
    {N : ℕ} (hg : g = fun τ : ℍ ↦ (𝕢 h τ) ^ N * f τ) (hgan : AnalyticAt ℂ (cuspFunction h g) 0)
    (hg0 : cuspFunction h g 0 ≠ 0) :
    meromorphicOrderAt (cuspFunction h f) 0 = ((-(N : ℤ) : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_congr
    (cuspFunction_eventuallyEq_zpow_mul_of_regularization hh hg)]
  change meromorphicOrderAt (id ^ (-(N : ℤ)) * cuspFunction h g) 0 = _
  rw [mul_comm, meromorphicOrderAt_mul_of_ne_zero hgan hg0,
    meromorphicOrderAt_zpow (MeromorphicAt.id (0 : ℂ)), meromorphicOrderAt_id]
  simp

/-- An analytic regularization by `q ^ N` whose value at zero is nonzero certifies that the
original function has pole order exactly `N`, including `N = 0`. -/
lemma poleOrder_eq_of_regularization {h : ℝ} (hh : 0 < h) {f g : ℍ → ℂ} {N : ℕ}
    (hg : g = fun τ : ℍ ↦ (𝕢 h τ) ^ N * f τ) (hgan : AnalyticAt ℂ (cuspFunction h g) 0)
    (hg0 : cuspFunction h g 0 ≠ 0) : poleOrder h f = N :=
  poleOrder_eq_of_meromorphicOrderAt_eq
    (meromorphicOrderAt_cuspFunction_eq_neg_of_regularization hh hg hgan hg0)

/-- On the punctured unit disc, the cusp function of the pole-removed function is
`q ^ poleOrder h f` times the cusp function of `f`. -/
lemma cuspFunction_poleRemoved_eq (h : ℝ) (f : ℍ → ℂ) {q : ℂ} (hq0 : q ≠ 0) (hqnorm : ‖q‖ < 1) :
    cuspFunction h (poleRemoved h f) q = q ^ poleOrder h f * cuspFunction h f q := by
  rcases lt_or_ge 0 h with hh | hh
  · exact cuspFunction_qpow_mul_eq hh f hq0 hqnorm
  · have hpole : poleOrder h f = 0 :=
      poleOrder_eq_zero_of_analyticAt (analyticAt_cuspFunction_of_nonpos hh)
    simp [poleRemoved_of_poleOrder_eq_zero hpole, hpole]

/-- On a punctured neighborhood of `0`, the cusp function of the pole-removed function is
`q ^ poleOrder h f` times the cusp function of `f`. -/
lemma cuspFunction_poleRemoved_eventuallyEq (h : ℝ) (f : ℍ → ℂ) :
    cuspFunction h (poleRemoved h f) =ᶠ[𝓝[≠] 0] fun q ↦ q ^ poleOrder h f * cuspFunction h f q :=
  eventually_ne_zero_and_norm_lt_one.mono fun _ hq ↦ cuspFunction_poleRemoved_eq h f hq.1 hq.2

private lemma meromorphicOrderAt_cuspFunction_poleRemoved {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    meromorphicOrderAt (cuspFunction h (poleRemoved h f)) 0 =
      poleOrder h f + meromorphicOrderAt (cuspFunction h f) 0 := by
  rw [meromorphicOrderAt_congr (cuspFunction_poleRemoved_eventuallyEq h f)]
  change meromorphicOrderAt (id ^ poleOrder h f * cuspFunction h f) 0 = _
  rw [meromorphicOrderAt_mul ((MeromorphicAt.id 0).pow _) hf,
    meromorphicOrderAt_pow (MeromorphicAt.id 0), meromorphicOrderAt_id, mul_one]

/-- Multiplying by `𝕢 h τ ^ poleOrder h f` removes the pole: the cusp function of the
pole-removed function is analytic at `0`. -/
lemma analyticAt_cuspFunction_poleRemoved {h : ℝ} {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) (0 : ℂ)) :
    AnalyticAt ℂ (cuspFunction h (poleRemoved h f)) 0 := by
  have hm := (((MeromorphicAt.id 0).pow _).mul hmero).congr
    (cuspFunction_poleRemoved_eventuallyEq h f).symm
  suffices 0 ≤ meromorphicOrderAt (cuspFunction h (poleRemoved h f)) 0 by
    obtain ⟨g, hg, heq⟩ := hm.meromorphicOrderAt_nonneg_iff.mp this
    exact analyticAt_cuspFunction_of_eventuallyEq hg heq
  rw [meromorphicOrderAt_cuspFunction_poleRemoved hmero, poleOrder_eq_toNat_neg_meromorphicOrderAt]
  cases meromorphicOrderAt (cuspFunction h f) 0 with
  | top => simp
  | coe k =>
      simp only [WithTop.untopD_coe, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_nonneg]
      omega

/-- A cusp-meromorphic function is analytic at the cusp iff its pole order vanishes. -/
lemma analyticAt_cuspFunction_iff_poleOrder_eq_zero {h : ℝ} {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) (0 : ℂ)) :
    AnalyticAt ℂ (cuspFunction h f) 0 ↔ poleOrder h f = 0 :=
  ⟨poleOrder_eq_zero_of_analyticAt, fun h0 ↦
    poleRemoved_of_poleOrder_eq_zero h0 ▸ analyticAt_cuspFunction_poleRemoved hmero⟩

/-! ### Coefficients of the Laurent q-expansion -/

/-- A lift of the regular part gives a lift of the entire Laurent expansion after shifting
by the negative pole order. -/
theorem laurentqExpansion.map_of_toQExpansion {R : Type*} [Semiring R] (φ : R →+* ℂ)
    {P : PowerSeries R} {h : ℝ} {f : ℍ → ℂ} (hp : PowerSeries.map φ P = toQExpansion h f) :
    (HahnSeries.single (-(poleOrder h f : ℤ)) 1 * (P : LaurentSeries R)).map φ =
      laurentqExpansion h f := by
  rw [HahnSeries.map_single_mul_powerSeries, map_one, hp]
  rfl

/-- Every Laurent coefficient, as an `if`: zero below `-poleOrder h f`, a coefficient of
`toQExpansion h f` from there on. -/
lemma laurentqExpansion.coeff_of_qExpansion (h : ℝ) (f : ℍ → ℂ) (n : ℤ) :
    (laurentqExpansion h f).coeff n = if n < -(poleOrder h f : ℤ) then 0
      else (toQExpansion h f).coeff (Int.toNat (n + poleOrder h f)) := by
  rw [laurentqExpansion, HahnSeries.coeff_single_mul_powerSeries, sub_neg_eq_add, one_mul]

/-- The Laurent q-expansion vanishes below `-poleOrder h f`. -/
lemma laurentqExpansion.coeff_eq_zero_of_lt {h : ℝ} {f : ℍ → ℂ} {n : ℤ}
    (hn : n < -(poleOrder h f : ℤ)) : (laurentqExpansion h f).coeff n = 0 := by
  rw [laurentqExpansion.coeff_of_qExpansion, ite_eq_left hn]

/-- The coefficient at `-poleOrder h f + n` is the `n`-th coefficient of `toQExpansion h f`. -/
@[simp] lemma laurentqExpansion.coeff_neg_poleOrder_add (h : ℝ) (f : ℍ → ℂ) (n : ℕ) :
    (laurentqExpansion h f).coeff (-(poleOrder h f : ℤ) + n) = (toQExpansion h f).coeff n := by
  simp [laurentqExpansion.coeff_of_qExpansion]

/-- From `-poleOrder h f` on, the Laurent coefficients are those of `toQExpansion h f`. -/
lemma laurentqExpansion.coeff_of_neg_poleOrder_le {h : ℝ} {f : ℍ → ℂ} {n : ℤ}
    (hn : -(poleOrder h f : ℤ) ≤ n) :
    (laurentqExpansion h f).coeff n = (toQExpansion h f).coeff (Int.toNat (n + poleOrder h f)) := by
  rw [laurentqExpansion.coeff_of_qExpansion, ite_eq_right hn.not_gt]

/-- `laurentqExpansion.coeff_eq_zero_of_lt` with the pole order given by an equation. -/
lemma laurentqExpansion.coeff_eq_zero_of_lt' {h : ℝ} {f : ℍ → ℂ} {M : ℕ} {n : ℤ}
    (hM : poleOrder h f = M) (hn : n < -(M : ℤ)) : (laurentqExpansion h f).coeff n = 0 := by
  subst hM
  exact laurentqExpansion.coeff_eq_zero_of_lt hn

/-- `laurentqExpansion.coeff_neg_poleOrder_add` with the pole order given by an equation. -/
lemma laurentqExpansion.coeff_neg_poleOrder_add' {h : ℝ} {f : ℍ → ℂ} {M : ℕ}
    (hM : poleOrder h f = M) (n : ℕ) :
    (laurentqExpansion h f).coeff (-(M : ℤ) + n) = (toQExpansion h f).coeff n := by
  subst hM
  exact laurentqExpansion.coeff_neg_poleOrder_add h f n

/-- `laurentqExpansion.coeff_of_neg_poleOrder_le` with the pole order given by an equation. -/
lemma laurentqExpansion.coeff_of_neg_poleOrder_le' {h : ℝ} {f : ℍ → ℂ} {M : ℕ} {n : ℤ}
    (hM : poleOrder h f = M) (hn : -(M : ℤ) ≤ n) :
    (laurentqExpansion h f).coeff n = (toQExpansion h f).coeff (Int.toNat (n + M)) := by
  subst hM
  exact laurentqExpansion.coeff_of_neg_poleOrder_le hn

/-- The Laurent coefficient at `-poleOrder h f` is the constant term of `toQExpansion h f`. -/
@[simp] lemma laurentqExpansion.coeff_neg_poleOrder (h : ℝ) (f : ℍ → ℂ) :
    (laurentqExpansion h f).coeff (-(poleOrder h f : ℤ)) = (toQExpansion h f).coeff 0 := by
  simpa using laurentqExpansion.coeff_neg_poleOrder_add h f 0

/-- The constant Laurent coefficient. -/
lemma laurentqExpansion.coeff_zero (h : ℝ) (f : ℍ → ℂ) :
    (laurentqExpansion h f).coeff 0 = (toQExpansion h f).coeff (poleOrder h f) := by
  simpa using laurentqExpansion.coeff_neg_poleOrder_add h f (poleOrder h f)

/-- Without a pole, the Laurent q-expansion is the ordinary q-expansion. -/
lemma laurentqExpansion.eq_qExpansion_of_poleOrder_eq_zero {h : ℝ} {f : ℍ → ℂ}
    (h0 : poleOrder h f = 0) : laurentqExpansion h f = qExpansion h f := by
  simp [laurentqExpansion, toQExpansion_of_poleOrder_eq_zero h0, h0]

/-- If the cusp function is analytic at `0`, the Laurent q-expansion is the ordinary
q-expansion. -/
lemma laurentqExpansion.eq_qExpansion_of_analyticAt {h : ℝ} {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) : laurentqExpansion h f = qExpansion h f :=
  laurentqExpansion.eq_qExpansion_of_poleOrder_eq_zero (poleOrder_eq_zero_of_analyticAt hf)

/-- A genuine pole of order `poleOrder h f` is a meromorphic order `-poleOrder h f`. -/
lemma meromorphicOrderAt_cuspFunction_eq_neg_poleOrder {h : ℝ} {f : ℍ → ℂ}
    (h0 : poleOrder h f ≠ 0) : meromorphicOrderAt (cuspFunction h f) 0 = -(poleOrder h f : ℤ) :=
  (poleOrder_eq_iff h0).1 rfl

/-- A nonzero pole order certifies meromorphy, since the order defaults to zero for a
nonmeromorphic cusp function. -/
lemma meromorphicAt_cuspFunction_of_poleOrder_ne_zero {h : ℝ} {f : ℍ → ℂ}
    (h0 : poleOrder h f ≠ 0) : MeromorphicAt (cuspFunction h f) 0 := by
  apply meromorphicAt_of_meromorphicOrderAt_ne_zero
  rw [meromorphicOrderAt_cuspFunction_eq_neg_poleOrder h0]
  simpa using h0

/-- The constant coefficient of a q-expansion recovers the leading coefficient of `F`
if the cusp function differs from `q ^ (-n) * F q` by a term tending to zero. -/
theorem qExpansion_coeff_zero_of_order_of_tendsto_sub {g : ℍ → ℂ} {F : ℂ → ℂ} {n : ℤ}
    (hm : MeromorphicAt F 0) (ho : meromorphicOrderAt F 0 = n)
    (he : Tendsto (fun q ↦ cuspFunction h g q - q ^ (-n) * F q) (𝓝[≠] 0) (𝓝 0)) :
    (qExpansion h g).coeff 0 = meromorphicTrailingCoeffAt F 0 ∧
      (qExpansion h g).coeff 0 ≠ 0 := by
  have ht : Tendsto (fun q ↦ q ^ (-n) * F q) (𝓝[≠] 0) (𝓝 (meromorphicTrailingCoeffAt F 0)) := by
    simpa [ho, Pi.smul_def, smul_eq_mul] using! hm.tendsto_nhds_meromorphicTrailingCoeffAt
  have hg : Tendsto (cuspFunction h g) (𝓝[≠] 0) (𝓝 (meromorphicTrailingCoeffAt F 0)) := by
    simpa only [sub_add_cancel, zero_add] using he.add ht
  have heq : cuspFunction h g 0 = meromorphicTrailingCoeffAt F 0 :=
    (Periodic.cuspFunction_zero_eq_limUnder_nhds_ne h (g ∘ ofComplex)).trans hg.limUnder_eq
  have hc : (qExpansion h g).coeff 0 = meromorphicTrailingCoeffAt F 0 := by
    simpa [qExpansion_coeff] using heq
  exact ⟨hc, hc ▸ hm.meromorphicTrailingCoeffAt_ne_zero (by simp [ho])⟩

/-- Read the leading coefficient by cancelling the signed order, even at a zero. -/
theorem qExpansion_coeff_zero_of_order {f g : ℍ → ℂ} (hh : 0 < h) {n : ℤ}
    (hf : MeromorphicAt (cuspFunction h f) 0)
    (hn : meromorphicOrderAt (cuspFunction h f) 0 = n)
    (he : g =ᶠ[atImInfty] fun τ ↦ (𝕢 h τ) ^ (-n) * f τ) :
    (qExpansion h g).coeff 0 = meromorphicTrailingCoeffAt (cuspFunction h f) 0 ∧
      (qExpansion h g).coeff 0 ≠ 0 := by
  apply qExpansion_coeff_zero_of_order_of_tendsto_sub hf hn
  apply tendsto_const_nhds.congr'
  exact (cuspFunction_eventuallyEq_of_qParam hh (g := f) (Φ := fun q z ↦ q ^ (-n) * z) he).mono
    fun _ hq ↦ (sub_eq_zero.mpr hq).symm

/-- At a genuine pole, the leading coefficient of the Laurent q-expansion does not vanish. -/
lemma toQExpansion_coeff_zero_ne {h : ℝ} {f : ℍ → ℂ} (h0 : poleOrder h f ≠ 0) :
    (toQExpansion h f).coeff 0 ≠ 0 := by
  have hm := meromorphicAt_cuspFunction_of_poleOrder_ne_zero h0
  have ho := meromorphicOrderAt_cuspFunction_eq_neg_poleOrder h0
  refine (qExpansion_coeff_zero_of_order_of_tendsto_sub (h := h) (g := poleRemoved h f)
    (n := -(poleOrder h f : ℤ)) hm (by simpa using ho) ?_).2
  apply tendsto_const_nhds.congr'
  filter_upwards [cuspFunction_poleRemoved_eventuallyEq h f] with q hq
  simp [hq]

/-- At a genuine pole, `toQExpansion h f` is nonzero. -/
lemma toQExpansion_ne_zero {h : ℝ} {f : ℍ → ℂ} (h0 : poleOrder h f ≠ 0) :
    toQExpansion h f ≠ 0 := fun hq ↦ by
  simpa [hq] using toQExpansion_coeff_zero_ne h0

/-- At a genuine pole, the Laurent q-expansion is nonzero. -/
lemma laurentqExpansion.ne_zero {h : ℝ} {f : ℍ → ℂ} (h0 : poleOrder h f ≠ 0) :
    laurentqExpansion h f ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero <| by
    rw [laurentqExpansion.coeff_neg_poleOrder]
    exact toQExpansion_coeff_zero_ne h0

/-- The negative and positive parts of the Laurent order recover the pole order and
the missing initial zeros of the power series, including in the holomorphic case. -/
lemma laurentqExpansion.recover (h : ℝ) (f : ℍ → ℂ) :
    poleOrder h f = (-(laurentqExpansion h f).order).toNat ∧
    toQExpansion h f = PowerSeries.X ^ (laurentqExpansion h f).order.toNat *
      (laurentqExpansion h f).powerSeriesPart :=
  LaurentSeries.recover_of_eq_single_mul_powerSeries rfl toQExpansion_coeff_zero_ne

/-- A genuine pole of order `r` gives a Laurent q-expansion of order `-r`. -/
lemma laurentqExpansion.order_eq_neg_poleOrder {h : ℝ} {f : ℍ → ℂ} (h0 : poleOrder h f ≠ 0) :
    (laurentqExpansion h f).order = -(poleOrder h f : ℤ) := by
  have := (laurentqExpansion.recover h f).1
  omega

/-- The formal Laurent and ordinary q-expansions agree exactly when `poleOrder h f = 0`.
This equality alone does not imply analyticity, since `poleOrder` also defaults to zero
for a nonmeromorphic cusp function. -/
lemma laurentqExpansion.eq_qExpansion_iff {h : ℝ} {f : ℍ → ℂ} :
    laurentqExpansion h f = qExpansion h f ↔ poleOrder h f = 0 := by
  refine ⟨fun heq ↦ by_contra fun h0 ↦ toQExpansion_coeff_zero_ne h0 ?_,
    laurentqExpansion.eq_qExpansion_of_poleOrder_eq_zero⟩
  rw [← laurentqExpansion.coeff_neg_poleOrder, heq, PowerSeries.coeff_coe, ite_eq_left (by omega)]

/-! ### The Cauchy integral formula for the Laurent coefficients -/

/-- Every Laurent coefficient is given by Cauchy's formula on all sufficiently small circles. -/
lemma eventually_laurentqExpansion_coeff_eq_circleIntegral {h : ℝ} {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) 0) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ n : ℤ, (laurentqExpansion h f).coeff n =
      (2 * π * I)⁻¹ * ∮ z in C(0, R), cuspFunction h f z / z ^ (n + 1) := by
  have he := (analyticAt_cuspFunction_poleRemoved hmero).eventually_laurentCoeff_eq_circleIntegral
    (f := cuspFunction h f) (m := poleOrder h f)
    (by simpa only [sub_zero, zpow_natCast, smul_eq_mul] using
      cuspFunction_poleRemoved_eventuallyEq h f)
  simpa only [laurentqExpansion.coeff_of_qExpansion, toQExpansion, qExpansion_coeff,
    show ∀ a b : ℤ, a + b < 0 ↔ a < -b by omega, sub_zero, smul_eq_mul, one_div_mul_eq_div] using he

/-- Cauchy integral formula for the Laurent q-expansion: on a suitable circle every
integer-indexed coefficient is the standard contour integral of the cusp function. -/
lemma laurentqExpansion_coeff_eq_circleIntegral {h : ℝ} {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) (0 : ℂ)) : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ n : ℤ,
      (laurentqExpansion h f).coeff n =
      ((2 * π * I)⁻¹ * ∮ z in C(0, R), cuspFunction h f z / z ^ (n + 1)) := by
  have hr : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ R < 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨R, ⟨hRpos, hRlt1⟩, heq⟩ :=
    (hr.and (eventually_laurentqExpansion_coeff_eq_circleIntegral hmero)).exists
  exact ⟨R, hRpos, hRlt1, heq⟩
