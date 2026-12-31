/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Laurent coefficients from a local regularisation

A single sufficiently small circle computes every coefficient, even when the power used to
remove the pole exceeds its order. No value of the original function at the centre is used.
-/

open Complex Real Metric Filter
open scoped Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f g : ℂ → E} {c : ℂ} {R : ℝ}

/-- Normalised Cauchy formula for a Taylor coefficient. -/
theorem DiffContOnCl.inv_factorial_smul_iteratedDeriv_eq_circleIntegral
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R)) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f c =
      (2 * π * I)⁻¹ • ∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) • f z := by
  rw [hf.circleIntegral_one_div_sub_center_pow_smul hR n, div_eq_mul_inv,
    mul_smul, inv_smul_smul₀ two_pi_I_ne_zero]

/-- If multiplying by an integral power gives an analytic germ, its Taylor coefficients
shifted by that power give the Laurent coefficients on every sufficiently small circle. -/
theorem AnalyticAt.eventually_laurentCoeff_eq_circleIntegral {m : ℤ}
    (hg : AnalyticAt ℂ g c) (heq : g =ᶠ[𝓝[≠] c] fun z ↦ (z - c) ^ m • f z) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ n : ℤ,
      (if n + m < 0 then 0 else
        ((n + m).toNat.factorial : ℂ)⁻¹ • iteratedDeriv (n + m).toNat g c) =
      (2 * π * I)⁻¹ • ∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) • f z := by
  obtain ⟨r, hr, hdr⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨s, hs, hes⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp heq)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hs)] with R ⟨hp, hR⟩ n
  have hd := hdr.analyticOn.differentiableOn.mono
    (closedBall_subset_ball (lt_min_iff.mp hR).1)
  have shift : (∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) • f z) =
      ∮ z in C(c, R), (1 / (z - c) ^ (n + m + 1)) • g z := by
    refine circleIntegral.integral_congr hp.le fun z hz ↦ ?_
    have hzR := mem_sphere.mp hz
    have hn : z ≠ c := dist_pos.mp (hzR.trans_gt hp)
    rw [show g z = (z - c) ^ m • f z from hes (hzR.trans_lt (lt_min_iff.mp hR).2) hn,
      smul_smul, show n + m + 1 = m + (n + 1) by omega,
      zpow_add₀ (sub_ne_zero.mpr hn) m (n + 1), one_div, one_div, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (sub_ne_zero.mpr hn)), mul_one]
  rw [shift]
  split_ifs with hn
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -(n + m + 1) :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have hz : DifferentiableOn ℂ (fun z ↦ (z - c) ^ k • g z) (closedBall c R) :=
      ((differentiableOn_id.sub_const c).pow k).smul hd
    simp_rw [one_div, ← zpow_neg, ← hk, zpow_natCast,
      DiffContOnCl.circleIntegral_eq_zero hp.le (hz.diffContOnCl_ball Set.Subset.rfl), smul_zero]
  · have hk : ((n + m).toNat : ℤ) = n + m := Int.toNat_of_nonneg (by omega)
    rw [← hk, Int.toNat_natCast, ← Nat.cast_one (R := ℤ), ← Nat.cast_add]
    simp_rw [zpow_natCast]
    exact (hd.diffContOnCl_ball Set.Subset.rfl).inv_factorial_smul_iteratedDeriv_eq_circleIntegral
      hp _
