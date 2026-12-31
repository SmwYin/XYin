/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Shifting integer exponents in infinite sums

For a group acting by continuous additive maps, a uniform shift in the exponents
of a fixed group element can be transferred from the summands to the sum.
-/

public section

/-- Shifting arbitrary integer weights by `-k` amounts to acting on the sum by `q ^ (-k)`. -/
theorem hasSum_zpow_sub_smul_iff {ι G M : Type*} [Group G] [AddCommMonoid M]
    [TopologicalSpace M] [DistribMulAction G M] [ContinuousConstSMul G M]
    {a : ι → M} {q : G} {b : M} {L : SummationFilter ι} (w : ι → ℤ) (k : ℤ) :
    HasSum (fun i ↦ q ^ (w i - k) • a i) b L ↔
      HasSum (fun i ↦ q ^ w i • a i) (q ^ k • b) L := by
  constructor
  · intro hs
    refine (hs.const_smul (q ^ k)).congr_fun fun i ↦ ?_
    rw [← mul_smul, ← zpow_add, add_sub_cancel]
  · intro hs
    have hd := hs.const_smul (q ^ k)⁻¹
    rw [inv_smul_smul] at hd
    refine hd.congr_fun fun i ↦ ?_
    rw [← mul_smul, ← zpow_neg, ← zpow_add, neg_add_eq_sub]

/-- Dividing a convergent power series by a nonzero monomial shifts all its exponents.
The factorisation of the sum is needed only at the evaluation point. -/
lemma HasSum.mul_zpow_sub {𝕜 : Type*} [Semifield 𝕜] [TopologicalSpace 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] {a : ℕ → 𝕜} {q s b : 𝕜} {L : SummationFilter ℕ}
    (hs : HasSum (fun n ↦ a n * q ^ n) s L) (hq : q ≠ 0) (k : ℤ) (hb : s = q ^ k * b) :
    HasSum (fun n ↦ a n * q ^ ((n : ℤ) - k)) b L := by
  subst s
  have e := hasSum_zpow_sub_smul_iff (q := Units.mk0 q hq) (a := a) (b := b)
    (L := L) (fun n : ℕ ↦ (n : ℤ)) k
  simp only [Units.smul_def, smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    zpow_natCast, mul_comm _ (a _)] at e
  exact e.mpr hs
