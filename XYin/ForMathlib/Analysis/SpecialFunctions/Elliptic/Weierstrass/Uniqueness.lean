/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sayeb Salam, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniqueness theorem for complex lattices

A period lattice is determined by its invariants `g₂` and `g₃`.

## Proof outline

1. In `℘[L] z = ℘[L - 0] z + 1/z²`, the regular part `℘[L - 0]` has zero constant
   term and Taylor coefficient `(n+1) * G (n+2)` in each positive degree `n`.
2. The equation `℘'² = 4℘³ - g₂℘ - g₃` gives `℘'' = 6℘² - g₂/2` near the pole.
   The resulting recurrence determines each coefficient of degree at least five from
   the earlier ones. The invariants supply the initial even coefficients in degrees two
   and four, and the odd coefficients vanish.
3. Equal invariants therefore give `℘[L₁] = ℘[L₂]` near zero. The identity theorem
   for their meromorphic difference on `ℂ` gives equality on every punctured germ.
4. The lattice is the polar set of its `℘` function (pole of order 2 at lattice
   points, analytic elsewhere), so the lattices agree.

## Main results

* `PeriodPair.lattice_eq_of_g₂_eq_of_g₃_eq`: the uniqueness theorem.
* `iteratedDeriv_sq_mul`: the Leibniz rule for `z ↦ z ^ 2 * g z` at `0`.
* `AnalyticAt.eventuallyEq_of_iteratedDeriv_eq`: analytic functions with the same iterated
  derivatives at a point agree near that point.
-/

@[expose] public section

open Filter Topology
open scoped Nat

/-- Two functions analytic at `x` whose iterated derivatives at `x` all agree coincide on a
neighborhood of `x`. -/
theorem AnalyticAt.eventuallyEq_of_iteratedDeriv_eq {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] {f g : 𝕜 → F} {x : 𝕜} (hf : AnalyticAt 𝕜 f x)
    (hg : AnalyticAt 𝕜 g x) (h : ∀ n, iteratedDeriv n f x = iteratedDeriv n g x) : f =ᶠ[𝓝 x] g := by
  apply eventuallyEq_iff_sub.mpr
  apply analyticOrderAt_eq_top.mp
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hg)]
  intro k _
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, h, sub_self]

/-- In the Leibniz rule for `z^m g(z)` at zero, only the term differentiating `z^m`
exactly `m` times can contribute. The derivative vanishes for `n < m`. -/
theorem iteratedDeriv_pow_mul_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (g : 𝕜 → 𝕜) {n m : ℕ}
    (hg : ContDiffAt 𝕜 n g 0) : iteratedDeriv n (fun z ↦ z ^ m * g z) 0 =
      (n.descFactorial m : 𝕜) * iteratedDeriv (n - m) g 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg, Finset.sum_eq_single m
    (fun i _ hi ↦ by
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi, Nat.cast_zero, mul_zero, zero_mul])
    (fun hm ↦ by
      rw [Finset.mem_range] at hm
      rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, zero_mul, zero_mul]),
    iteratedDeriv_fun_pow_zero, ite_eq_left rfl, ← Nat.cast_mul, mul_comm (n.choose m),
    ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Only the second derivative of `z²` contributes to the Leibniz rule for `z² g(z)` at zero. -/
lemma iteratedDeriv_sq_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] (g : 𝕜 → 𝕜) {n : ℕ}
    (hg : ContDiffAt 𝕜 n g 0) : iteratedDeriv n (fun z ↦ z ^ 2 * g z) 0 =
      (n : 𝕜) * ((n : 𝕜) - 1) * iteratedDeriv (n - 2) g 0 := by
  rw [iteratedDeriv_pow_mul_zero g hg, Nat.cast_descFactorial_two]

/-- Frequent equality near one point of a preconnected set gives equality of punctured
germs at every point of the set. -/
theorem MeromorphicOn.eventuallyEq_nhdsNE_of_frequently_eq
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : 𝕜 → E} {U : Set 𝕜} {x y : 𝕜} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U) (h : ∃ᶠ z in 𝓝[≠] x, f z = g z) :
    f =ᶠ[𝓝[≠] y] g := by
  have hm := hf.sub hg
  apply eventuallyEq_iff_sub.mpr
  apply meromorphicOrderAt_eq_top_iff.mp
  apply hm.meromorphicOrderAt_eq_top_of_isPreconnected hU hx hy
  apply meromorphicOrderAt_eq_top_iff.mpr
  exact (hm x hx).frequently_zero_iff_eventuallyEq_zero.mp
    (h.mono fun _ hz ↦ sub_eq_zero.mpr hz)

namespace PeriodPair

noncomputable section

/-- Changing the ordered basis of a lattice preserves `g₂`. -/
theorem g₂_congr {L M : PeriodPair} (h : L.lattice = M.lattice) : L.g₂ = M.g₂ := by
  unfold g₂ G
  rw [h]

/-- Changing the ordered basis of a lattice preserves `g₃`. -/
theorem g₃_congr {L M : PeriodPair} (h : L.lattice = M.lattice) : L.g₃ = M.g₃ := by
  unfold g₃ G
  rw [h]

attribute [local fun_prop] AnalyticAt.contDiffAt

variable (L : PeriodPair)

/-! ### The Laurent expansion of `℘` at `0` -/

/-- Every point has a punctured neighborhood disjoint from the lattice. -/
lemma eventually_notMem_lattice (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∉ L.lattice := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x),
    self_mem_nhdsWithin] with z hz (hz0 : z ≠ x) hzL
  exact hz ⟨hzL, hz0⟩

/-- The decomposition into regular and polar parts holds globally, since at zero both
sides take the default value zero. -/
lemma weierstrassP_eq (z : ℂ) : ℘[L] z = ℘[L - (0 : ℂ)] z + 1 / z ^ 2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm

/-- The pole part of `℘'` at `0`, globally. -/
lemma derivWeierstrassPExcept_zero_eq (z : ℂ) : ℘'[L - (0 : ℂ)] z = ℘'[L] z + 2 / z ^ 3 := by
  simpa using L.derivWeierstrassPExcept_def 0 z

/-- The positive-order derivatives of the regular part of `℘` at zero are factorial
multiples of Eisenstein series. -/
lemma iteratedDeriv_weierstrassPExcept_zero (n : ℕ) : iteratedDeriv n ℘[L - (0 : ℂ)] 0 =
      if n = 0 then 0 else ((n + 1)! : ℂ) * L.G (n + 2) := by
  simpa using L.iteratedDeriv_weierstrassPExcept_self 0 (n := n)

/-! ### The second-derivative differential equation `℘'' = 6℘² - g₂/2` -/

/-- Every point has a punctured neighborhood where `℘'` is nonzero. -/
lemma eventually_derivWeierstrassP_ne_zero (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, ℘'[L] z ≠ 0 := by
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (L.meromorphic_derivWeierstrassP x)).mp
  apply L.meromorphic_derivWeierstrassP.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
  have h : meromorphicOrderAt ℘[L] 0 = ↑(-2 : ℤ) := by
    simpa using L.order_weierstrassP 0 (zero_mem _)
  rw [← L.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (by norm_num) h]
  exact WithTop.coe_ne_top

/-- The second-derivative differential equation, in a punctured neighborhood of any point. -/
lemma eventually_deriv_derivWeierstrassP (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  filter_upwards [L.eventually_notMem_lattice x, L.eventually_derivWeierstrassP_ne_zero x]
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

/-- The regular part `f = ℘[L - 0]` satisfies
`z² f''(z) = 6 z² f(z)² + 12 f(z) - (g₂/2) z²` near zero. -/
lemma sq_mul_deriv_derivWeierstrassPExcept_eventuallyEq :
    (fun z : ℂ ↦ z ^ 2 * deriv ℘'[L - (0 : ℂ)] z) =ᶠ[𝓝 (0 : ℂ)]
    fun z ↦ 6 * (z ^ 2 * (℘[L - (0 : ℂ)] z * ℘[L - (0 : ℂ)] z)) +
      12 * ℘[L - (0 : ℂ)] z - L.g₂ / 2 * z ^ 2 := by
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp)
  filter_upwards [L.eventually_notMem_lattice 0, self_mem_nhdsWithin,
    L.eventually_deriv_derivWeierstrassP 0] with z hzL (hz0 : z ≠ 0) hD
  have hz3 : HasDerivAt (fun w : ℂ ↦ 2 / w ^ 3) (-6 / z ^ 4) z := by
    convert (hasDerivAt_const z (2 : ℂ)).div (hasDerivAt_pow 3 z) (pow_ne_zero 3 hz0) using 1
    norm_num
    field_simp
    ring
  have hd := (L.analyticOnNhd_derivWeierstrassP z hzL).differentiableAt.hasDerivAt
  rw [funext L.derivWeierstrassPExcept_zero_eq, (hd.fun_add hz3).deriv, hD, L.weierstrassP_eq z]
  field_simp
  ring

/-! ### The coefficient recursion -/

/-- The recurrence holds for `3 ≤ n` and determines all derivatives of order at least five.
At `n = 4` the factor `n(n-1) - 12` vanishes, so `g₃` supplies the fourth derivative. -/
lemma iteratedDeriv_weierstrassPExcept_recurrence {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℂ) * ((n : ℂ) - 1) - 12) * iteratedDeriv n ℘[L - (0 : ℂ)] 0 =
      6 * ((n : ℂ) * ((n : ℂ) - 1)) * ∑ k ∈ Finset.range (n - 1),
        ((n - 2).choose k : ℂ) * iteratedDeriv k ℘[L - (0 : ℂ)] 0 *
          iteratedDeriv (n - 2 - k) ℘[L - (0 : ℂ)] 0 := by
  have hfa : AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 := L.analyticAt_weierstrassPExcept 0
  -- Differentiate the left-hand side of the regularized differential equation.
  have hL : iteratedDeriv n (fun z : ℂ ↦ z ^ 2 * deriv ℘'[L - (0 : ℂ)] z) 0 =
      (n : ℂ) * ((n : ℂ) - 1) * iteratedDeriv n ℘[L - (0 : ℂ)] 0 := by
    rw [iteratedDeriv_sq_mul _ (L.analyticAt_derivWeierstrassPExcept 0).deriv.contDiffAt]
    congr 1
    have hd : deriv ℘[L - (0 : ℂ)] =ᶠ[𝓝 0] ℘'[L - (0 : ℂ)] := by
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
      exact L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz
    rw [← iteratedDeriv_succ', ← hd.iteratedDeriv_eq, ← iteratedDeriv_succ',
      show n - 2 + 1 + 1 = n by lia]
  -- the `n`-th derivative of the right-hand side, piece by piece
  have key := L.sq_mul_deriv_derivWeierstrassPExcept_eventuallyEq.iteratedDeriv_eq n
  rw [hL, iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_right (by lia),
    iteratedDeriv_sq_mul (fun z ↦ ℘[L - (0 : ℂ)] z * ℘[L - (0 : ℂ)] z)
      (by fun_prop),
    iteratedDeriv_fun_mul hfa.contDiffAt hfa.contDiffAt,
    show n - 2 + 1 = n - 1 by lia] at key
  linear_combination key

/-! ### The invariants determine all coefficients -/

/-- Equal invariants `g₂`, `g₃` force all Taylor coefficients of `℘[L - 0]` at `0` to agree. -/
lemma iteratedDeriv_eq_of_invariants {L₁ L₂ : PeriodPair} (hg₂ : L₁.g₂ = L₂.g₂)
    (hg₃ : L₁.g₃ = L₂.g₃) (n : ℕ) :
    iteratedDeriv n ℘[L₁ - (0 : ℂ)] 0 = iteratedDeriv n ℘[L₂ - (0 : ℂ)] 0 := by
  have hG4 : L₁.G 4 = L₂.G 4 := mul_left_cancel₀ (a := (60 : ℂ)) (by norm_num) hg₂
  have hG6 : L₁.G 6 = L₂.G 6 := mul_left_cancel₀ (a := (140 : ℂ)) (by norm_num) hg₃
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 5 with hn | hn
    · interval_cases n <;>
        simp [iteratedDeriv_weierstrassPExcept_zero, hG4, hG6,
          L₁.G_eq_zero_of_odd 3 (by decide), L₂.G_eq_zero_of_odd 3 (by decide),
          L₁.G_eq_zero_of_odd 5 (by decide), L₂.G_eq_zero_of_odd 5 (by decide)]
    · have hcoef : ((n : ℂ) * ((n : ℂ) - 1) - 12) ≠ 0 := by
        have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
        exact_mod_cast (by nlinarith : (0 : ℤ) < n * (n - 1) - 12).ne'
      apply mul_left_cancel₀ hcoef
      rw [L₁.iteratedDeriv_weierstrassPExcept_recurrence (n := n) (by lia),
        L₂.iteratedDeriv_weierstrassPExcept_recurrence (n := n) (by lia)]
      congr 1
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
  rw [L₁.weierstrassP_eq z, L₂.weierstrassP_eq z, hz]

/-- Agreement of two `℘` functions near zero implies agreement on a punctured
neighborhood of each point. -/
lemma weierstrassP_eventuallyEq_nhdsNE {L₁ L₂ : PeriodPair}
    (hev : ℘[L₁] =ᶠ[𝓝 (0 : ℂ)] ℘[L₂]) (z : ℂ) :
    ℘[L₁] =ᶠ[𝓝[≠] z] ℘[L₂] :=
  L₁.meromorphic_weierstrassP.meromorphicOn.eventuallyEq_nhdsNE_of_frequently_eq
    L₂.meromorphic_weierstrassP.meromorphicOn isPreconnected_univ (Set.mem_univ 0)
    (Set.mem_univ z) (hev.filter_mono nhdsWithin_le_nhds).frequently

/-- Equality of the punctured germs preserves poles and hence gives a lattice inclusion. -/
lemma lattice_le_of_eventuallyEq_nhdsNE {L₁ L₂ : PeriodPair}
    (h : ∀ z : ℂ, ℘[L₁] =ᶠ[𝓝[≠] z] ℘[L₂]) :
    L₁.lattice ≤ L₂.lattice := by
  intro x hx
  by_contra hx₂
  have h₂ := (L₂.analyticOnNhd_weierstrassP x hx₂).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr (h x), L₁.order_weierstrassP x hx] at h₂
  exact absurd h₂ (by decide)

/-! ### The uniqueness theorem -/

/-- **Uniqueness theorem for complex lattices**: a period lattice is determined by
its invariants `g₂` and `g₃`. -/
theorem lattice_eq_of_g₂_eq_of_g₃_eq {L₁ L₂ : PeriodPair} (hg₂ : L₁.g₂ = L₂.g₂)
    (hg₃ : L₁.g₃ = L₂.g₃) : L₁.lattice = L₂.lattice := by
  have h := weierstrassP_eventuallyEq_nhdsNE
    (weierstrassP_eventuallyEq (iteratedDeriv_eq_of_invariants hg₂ hg₃))
  exact le_antisymm (lattice_le_of_eventuallyEq_nhdsNE h)
    (lattice_le_of_eventuallyEq_nhdsNE fun z ↦ (h z).symm)

end

end PeriodPair
