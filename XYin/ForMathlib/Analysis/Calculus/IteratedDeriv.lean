/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sayeb Salam, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local uniqueness and derivatives of centred powers

For analytic functions on a set with unique differentials, the diagonal evaluations
of the iterated derivatives at one point determine the germ within that set.
The product rule for a centred monomial needs only finite differentiability.
-/

public section

open Filter Topology Set
open scoped ContDiff

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section Uniqueness

variable [CharZero 𝕜]

/-- Within a set with unique differentials, agreeing on the diagonal of each iterated
derivative at a point is enough to identify two analytic germs. -/
theorem AnalyticOn.eventuallyEq_of_iteratedFDerivWithin_diag {s : Set E} {x : E} {f g : E → F}
    (hf : AnalyticOn 𝕜 f s) (hg : AnalyticOn 𝕜 g s) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDerivWithin 𝕜 n f s x (fun _ ↦ v) = iteratedFDerivWithin 𝕜 n g s x (fun _ ↦ v)) :
    f =ᶠ[𝓝[s] x] g := by
  obtain ⟨p, r, hp⟩ := hf x hx
  obtain ⟨q, t, hq⟩ := hg x hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds x hp.r_pos),
    mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds x hq.r_pos)] with y hy hyr hyt
  apply (hp.hasSum_sub (y := y) ⟨mem_insert_of_mem _ hy, hyr⟩).unique
  convert hq.hasSum_sub (y := y) ⟨mem_insert_of_mem _ hy, hyt⟩ using 1
  funext n
  apply smul_right_injective F (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : 𝕜) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul, hp.iteratedFDerivWithin_eq_sum hf hs hx,
    hq.iteratedFDerivWithin_eq_sum hg hs hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] using h n (y - x)

/-- Two locally analytic functions coincide near a point if all their iterated derivatives
agree there on the diagonal. The target need not be complete. -/
theorem ContDiffAt.eventuallyEq_of_iteratedFDeriv_diag {x : E} {f g : E → F}
    (hf : ContDiffAt 𝕜 ω f x) (hg : ContDiffAt 𝕜 ω g x)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDeriv 𝕜 n f x (fun _ ↦ v) = iteratedFDeriv 𝕜 n g x (fun _ ↦ v)) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨s, hfg, hs, hx⟩ := mem_nhds_iff.mp ((hf.eventually (by simp)).and
    (hg.eventually (by simp)))
  have hf' : AnalyticOn 𝕜 f s := fun _ hy ↦ (hfg hy).1.analyticAt.analyticWithinAt
  have hg' : AnalyticOn 𝕜 g s := fun _ hy ↦ (hfg hy).2.analyticAt.analyticWithinAt
  rw [← nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)]
  refine hf'.eventuallyEq_of_iteratedFDerivWithin_diag hg' hs.uniqueDiffOn hx fun n v ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen n hs hx, iteratedFDerivWithin_of_isOpen n hs hx, h]

/-- Two functions analytic at `x` whose iterated derivatives at `x` all agree coincide on a
neighborhood of `x`. -/
theorem AnalyticAt.eventuallyEq_of_iteratedDeriv_eq [CompleteSpace F] {f g : 𝕜 → F} {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (h : ∀ n, iteratedDeriv n f x = iteratedDeriv n g x) : f =ᶠ[𝓝 x] g :=
  hf.contDiffAt.eventuallyEq_of_iteratedFDeriv_diag hg.contDiffAt fun n _ ↦ by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h n]

end Uniqueness

/-- In the Leibniz rule for `(z - x)^m • g z` at `x` within `s`, only the term differentiating
the centred power exactly `m` times can contribute. -/
theorem iteratedDerivWithin_sub_pow_smul {s : Set 𝕜} {x : 𝕜} {n m : ℕ} {g : 𝕜 → E}
    (hx : x ∈ s) (hs : UniqueDiffOn 𝕜 s) (hg : ContDiffWithinAt 𝕜 n g s x) :
    iteratedDerivWithin n (fun z ↦ (z - x) ^ m • g z) s x =
      (n.descFactorial m : 𝕜) • iteratedDerivWithin (n - m) g s x := by
  have hp (i : ℕ) : iteratedDerivWithin i (fun z ↦ (z - x) ^ m) s x =
      ((if i = m then m.factorial else 0 : ℕ) : 𝕜) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs (by fun_prop) hx,
      iteratedDeriv_comp_sub_const i (· ^ m) x]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
  refine (iteratedDerivWithin_smul (f := fun z ↦ (z - x) ^ m) hx hs (by fun_prop) hg).trans ?_
  rw [Finset.sum_eq_single m]
  · rw [hp, ite_eq_left rfl, ← Nat.cast_smul_eq_nsmul 𝕜, ← mul_smul, ← Nat.cast_mul,
      mul_comm (n.choose m), Nat.descFactorial_eq_factorial_mul_choose]
  · intro i _ hi
    simp [hp, hi]
  · intro hm
    rw [Finset.mem_range] at hm
    simp [Nat.choose_eq_zero_of_lt (show n < m by lia)]

/-- The derivative of order `n` of `(z - x)^m • g z` at the centre. For `n < m` the
descending factorial is zero. -/
theorem iteratedDeriv_sub_pow_smul {x : 𝕜} {n m : ℕ} {g : 𝕜 → E}
    (hg : ContDiffAt 𝕜 n g x) :
    iteratedDeriv n (fun z ↦ (z - x) ^ m • g z) x =
      (n.descFactorial m : 𝕜) • iteratedDeriv (n - m) g x := by
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_sub_pow_smul (m := m) (Set.mem_univ x) uniqueDiffOn_univ hg.contDiffWithinAt
