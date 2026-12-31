/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sayeb Salam, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import XYin.ForMathlib.Analysis.Calculus.IteratedDeriv
public import XYin.ForMathlib.Analysis.Meromorphic.IsolatedZeros
public import XYin.ForMathlib.Analysis.ODE.Quadratic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Uniqueness theorem for complex lattices

A period lattice is determined by its invariants `g₂` and `g₃`.

## Proof outline

1. In `℘[L] z = ℘[L - 0] z + 1/z²`, the regular part `℘[L - 0]` has zero constant
   term and Taylor coefficient `(n+1) * G (n+2)` in each positive degree `n`.
2. The equation `℘'² = 4℘³ - g₂℘ - g₃` gives `℘'' = 6℘² - g₂/2` near the pole.
   Remove the principal part and use the resulting recurrence in every degree.
   The forcing term contributes `-g₂` in degree two. Only at degree four does the
   coefficient on the left vanish, and there `g₃` supplies the missing value.
3. Equal invariants therefore give `℘[L₁] = ℘[L₂]` near zero. The identity theorem
   for their meromorphic difference on `ℂ` gives equality on every punctured germ.
4. The lattice is the polar set of its `℘` function (pole of order 2 at lattice
   points, analytic elsewhere), so the lattices agree.

## Main results

* `PeriodPair.lattice_eq_of_g₂_eq_of_g₃_eq`: the uniqueness theorem.
-/

public section

open Filter Topology

namespace PeriodPair

variable (L : PeriodPair)

/-! ### The second-derivative differential equation `℘'' = 6℘² - g₂/2` -/

/-- The second derivative equation holds everywhere off the lattice, including
the zeros of `℘'`. -/
theorem hasDerivAt_derivWeierstrassP (x : ℂ) (hx : x ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x ^ 2 - L.g₂ / 2) x := by
  have hp := L.analyticOnNhd_derivWeierstrassP x hx
  have hq : ContinuousAt (fun z ↦ 6 * ℘[L] z ^ 2 - L.g₂ / 2) x :=
    (continuousAt_const.mul ((L.analyticOnNhd_weierstrassP x hx).continuousAt.pow 2)).sub
      continuousAt_const
  -- Cancel ℘' near x and use continuity to allow ℘'(x) = 0.
  have hne : ∀ᶠ z in 𝓝[≠] x, ℘'[L] z ≠ 0 := by
    rw [← L.deriv_weierstrassP]
    apply L.meromorphic_weierstrassP.meromorphicOn.eventually_deriv_ne_zero_of_order
      (U := Set.univ) (x := 0) (n := -2)
    · simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    · norm_num
    · simpa using L.order_weierstrassP 0 (zero_mem _)
  suffices deriv ℘'[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 by
    exact this ▸ hp.differentiableAt.hasDerivAt
  refine tendsto_nhds_unique_of_eventuallyEq
    (hp.deriv.continuousAt.continuousWithinAt (s := {x}ᶜ))
    hq.continuousWithinAt ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hx), hne]
    with z hz hz'
  have hev : (fun w ↦ ℘'[L] w ^ 2) =ᶠ[𝓝 z]
      fun w ↦ 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact L.derivWeierstrassP_sq w hw
  have hP : HasDerivAt ℘[L] (℘'[L] z) z := by
    simpa using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt.fun_pow 2
  have h2 := (((hP.fun_pow 3).const_mul (4 : ℂ)).fun_sub (hP.const_mul L.g₂)).sub_const L.g₃
  apply mul_left_cancel₀ (a := 2 * ℘'[L] z) (by simpa using hz')
  have hder := hev.deriv_eq
  rw [h1.deriv, h2.deriv] at hder
  push_cast at hder
  linear_combination hder

/-! ### The coefficient recursion -/

/-- All orders of the recurrence for the regular part of `℘`. At `n = 4` the factor
`n(n-1) - 12` vanishes, so `g₃` supplies the fourth derivative. -/
lemma iteratedDeriv_weierstrassPExcept_recurrence (n : ℕ) :
    ((n : ℂ) * ((n : ℂ) - 1) - 12) * iteratedDeriv n ℘[L - (0 : ℂ)] 0 =
      6 * ((n : ℂ) * ((n : ℂ) - 1)) * (∑ k ∈ Finset.range (n - 1),
        ((n - 2).choose k : ℂ) * iteratedDeriv k ℘[L - (0 : ℂ)] 0 *
          iteratedDeriv (n - 2 - k) ℘[L - (0 : ℂ)] 0) - (if n = 2 then L.g₂ else 0) := by
  have hf := L.analyticAt_weierstrassPExcept 0
  have h := sq_mul_deriv_deriv_of_quadratic_ode (f := ℘[L - (0 : ℂ)])
    (c := fun _ ↦ L.g₂ / 2) (by simp)
    ((hf.eventually_analyticAt.mono fun _ hz ↦ hz.differentiableAt).filter_mono nhdsWithin_le_nhds)
  have heq : (fun w ↦ ℘[L - (0 : ℂ)] w + 1 / w ^ 2) = ℘[L] := by
    simpa using funext (L.weierstrassPExcept_add 0)
  have hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice :=
    nhdsNE_le_codiscrete 0 (compl_mem_codiscrete_iff.mpr
      ⟨L.isClosed_lattice, ⟨inferInstanceAs (DiscreteTopology L.lattice)⟩⟩)
  have hreg := h (by
    rw [heq, L.deriv_weierstrassP]
    filter_upwards [hL] with z hz
    simpa only [← heq] using L.hasDerivAt_derivWeierstrassP z hz)
  simpa [mul_ite] using iteratedDeriv_of_regularized_quadratic_ode
    (a := L.g₂ / 2) (b := 0) (n := n) hf.contDiffAt hf.deriv.deriv.contDiffAt (by simpa using hreg)

/-! ### The invariants determine all coefficients -/

/-- Equal invariants `g₂`, `g₃` force all Taylor coefficients of `℘[L - 0]` at `0` to agree. -/
lemma iteratedDeriv_eq_of_invariants {L₁ L₂ : PeriodPair} (hg₂ : L₁.g₂ = L₂.g₂)
    (hg₃ : L₁.g₃ = L₂.g₃) (n : ℕ) :
    iteratedDeriv n ℘[L₁ - (0 : ℂ)] 0 = iteratedDeriv n ℘[L₂ - (0 : ℂ)] 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 4
    · have hG6 : L₁.G 6 = L₂.G 6 := mul_left_cancel₀ (a := (140 : ℂ)) (by norm_num) hg₃
      simp [hn, iteratedDeriv_weierstrassPExcept_self, hG6]
    · have hcoef : ((n : ℂ) * ((n : ℂ) - 1) - 12) ≠ 0 := by
        have hZ : (n : ℤ) * (n - 1) - 12 ≠ 0 := by
          rw [show (n : ℤ) * (n - 1) - 12 = (n - 4) * (n + 3) by ring]
          exact mul_ne_zero (by lia) (by lia)
        exact_mod_cast hZ
      apply mul_left_cancel₀ hcoef
      rw [L₁.iteratedDeriv_weierstrassPExcept_recurrence n,
        L₂.iteratedDeriv_weierstrassPExcept_recurrence n, hg₂]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ih k (by lia), ih (n - 2 - k) (by lia)]

/-! ### From equal coefficients to equal `℘`, and to equal lattices -/

/-- Equal Taylor coefficients of `℘[L - 0]` at `0` give equal `℘` functions near `0`. -/
lemma weierstrassP_eventuallyEq {L₁ L₂ : PeriodPair}
    (h : ∀ n, iteratedDeriv n ℘[L₁ - (0 : ℂ)] 0 = iteratedDeriv n ℘[L₂ - (0 : ℂ)] 0) :
    ℘[L₁] =ᶠ[𝓝 (0 : ℂ)] ℘[L₂] := by
  filter_upwards [(L₁.analyticAt_weierstrassPExcept 0).eventuallyEq_of_iteratedDeriv_eq
    (L₂.analyticAt_weierstrassPExcept 0) h] with z hz
  rw [← L₁.weierstrassPExcept_add 0 z, ← L₂.weierstrassPExcept_add 0 z]
  simp only [Submodule.coe_zero, hz]

/-- Agreement of two `℘` functions near zero implies agreement on a punctured
neighborhood of each point. -/
lemma weierstrassP_eventuallyEq_nhdsNE {L₁ L₂ : PeriodPair}
    (hev : ℘[L₁] =ᶠ[𝓝 (0 : ℂ)] ℘[L₂]) (z : ℂ) :
    ℘[L₁] =ᶠ[𝓝[≠] z] ℘[L₂] :=
  (L₁.meromorphic_weierstrassP.sub L₂.meromorphic_weierstrassP).meromorphicOn
    |>.eventuallyEq_nhdsNE_of_frequently_eq (U := Set.univ) (x := 0)
      (by simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ])
      (hev.filter_mono nhdsWithin_le_nhds).frequently

/-- The poles of the Weierstrass function are precisely the lattice points. -/
theorem meromorphicOrderAt_weierstrassP_neg_iff (x : ℂ) :
    meromorphicOrderAt ℘[L] x < 0 ↔ x ∈ L.lattice := by
  constructor
  · intro h
    by_contra hx
    exact h.not_ge (L.analyticOnNhd_weierstrassP x hx).meromorphicOrderAt_nonneg
  · intro h
    rw [L.order_weierstrassP x h]
    decide

/-! ### The uniqueness theorem -/

/-- **Uniqueness theorem for complex lattices**: a period lattice is determined by
its invariants `g₂` and `g₃`. -/
theorem lattice_eq_of_g₂_eq_of_g₃_eq {L₁ L₂ : PeriodPair} (hg₂ : L₁.g₂ = L₂.g₂)
    (hg₃ : L₁.g₃ = L₂.g₃) : L₁.lattice = L₂.lattice := by
  have h := weierstrassP_eventuallyEq_nhdsNE
    (weierstrassP_eventuallyEq (iteratedDeriv_eq_of_invariants hg₂ hg₃))
  ext z
  rw [← L₁.meromorphicOrderAt_weierstrassP_neg_iff, ← L₂.meromorphicOrderAt_weierstrassP_neg_iff,
    meromorphicOrderAt_congr (h z)]

end PeriodPair
