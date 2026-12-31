/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sayeb Salam, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.LinearCombination
import XYin.ForMathlib.Analysis.Calculus.IteratedDeriv

/-!
# A quadratic differential equation at a double pole

Write `u(z) = f(z) + 1 / z²`. If `u'' = 6u² - c` holds away from zero and `f(0) = 0`,
then multiplying by `z²` gives an equation for `f` valid also at the centre.
For affine `c`, this determines every derivative at zero whose coefficient `n(n-1) - 12`
is invertible. The Weierstrass equation has constant `c`.
-/

public section

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜}

/-- Remove the principal part at an arbitrary double pole `a`. The condition `12 * f a = 0`
is exactly the equation at the centre after clearing denominators. -/
theorem sq_mul_deriv_deriv_of_quadratic_ode_at {c : 𝕜 → 𝕜} {a : 𝕜} (h0 : 12 * f a = 0)
    (hf : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt 𝕜 f z)
    (h : ∀ᶠ z in 𝓝[≠] a, HasDerivAt (deriv (fun w ↦ f w + 1 / (w - a) ^ 2))
      (6 * (f z + 1 / (z - a) ^ 2) ^ 2 - c z) z) :
    (fun z ↦ (z - a) ^ 2 * deriv (deriv f) z) =ᶠ[𝓝 a]
      fun z ↦ 6 * ((z - a) ^ 2 * (f z * f z)) + 12 * f z - c z * (z - a) ^ 2 := by
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp [h0])
  filter_upwards [self_mem_nhdsWithin, h,
    (eventually_nhdsWithin_iff.mp hf).eventually_nhds.filter_mono nhdsWithin_le_nhds]
    with z (hz : z ≠ a) hd he
  have hd' : HasDerivAt (fun w ↦ deriv f w - 2 / (w - a) ^ 3)
      (6 * (f z + 1 / (z - a) ^ 2) ^ 2 - c z) z := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz, he] with w hw hdw
    have hp : HasDerivAt (fun t : 𝕜 ↦ 1 / (t - a) ^ 2) (-2 / (w - a) ^ 3) w := by
      have hw' := sub_ne_zero.mpr hw
      convert (hasDerivAt_const w (1 : 𝕜)).div
        (((hasDerivAt_id' w).sub_const a).fun_pow 2) (pow_ne_zero 2 hw') using 1
      norm_num
      field_simp
    rw [((hdw hw).hasDerivAt.fun_add hp).deriv, neg_div, sub_eq_add_neg]
  have hz' := sub_ne_zero.mpr hz
  have hp : HasDerivAt (fun w : 𝕜 ↦ 2 / (w - a) ^ 3) (-6 / (z - a) ^ 4) z := by
    convert (hasDerivAt_const z (2 : 𝕜)).div
      (((hasDerivAt_id' z).sub_const a).fun_pow 3) (pow_ne_zero 3 hz') using 1
    norm_num
    field_simp
    ring
  have eq := (hd'.fun_add hp).deriv
  simp only [sub_add_cancel] at eq
  rw [eq]
  field_simp
  ring

/-- Remove the principal part of a solution of `u'' = 6u² - c` at a double pole. -/
theorem sq_mul_deriv_deriv_of_quadratic_ode {c : 𝕜 → 𝕜} (h0 : f 0 = 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), DifferentiableAt 𝕜 f z)
    (h : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), HasDerivAt (deriv (fun w ↦ f w + 1 / w ^ 2))
      (6 * (f z + 1 / z ^ 2) ^ 2 - c z) z) :
    (fun z ↦ z ^ 2 * deriv (deriv f) z) =ᶠ[𝓝 (0 : 𝕜)]
      fun z ↦ 6 * (z ^ 2 * (f z * f z)) + 12 * f z - c z * z ^ 2 := by
  simpa only [sub_zero] using sq_mul_deriv_deriv_of_quadratic_ode_at
    (a := 0) (f := f) (c := c) (by simp [h0]) hf (by simpa only [sub_zero] using h)

/-- At any centre, a regularised quadratic differential equation gives a recurrence in which
the forcing term contributes its derivative of order `n`. The equation itself expresses the
forcing term locally in terms of `f` and its second derivative. -/
theorem iteratedDeriv_of_regularized_quadratic_ode_at {A B x : 𝕜} {d : 𝕜 → 𝕜} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f x) (hd : ContDiffAt 𝕜 n (deriv (deriv f)) x)
    (h : (fun z ↦ (z - x) ^ 2 * deriv (deriv f) z) =ᶠ[𝓝 x]
      fun z ↦ A * ((z - x) ^ 2 * (f z * f z)) + B * f z - d z) :
    ((n : 𝕜) * ((n : 𝕜) - 1) - B) * iteratedDeriv n f x =
      A * ((n : 𝕜) * ((n : 𝕜) - 1)) * (∑ k ∈ Finset.range (n - 1),
        ((n - 2).choose k : 𝕜) * iteratedDeriv k f x * iteratedDeriv (n - 2 - k) f x)
        - iteratedDeriv n d x := by
  have hsq (g : 𝕜 → 𝕜) (hg : ContDiffAt 𝕜 n g x) :
      iteratedDeriv n (fun z ↦ (z - x) ^ 2 * g z) x =
        (n : 𝕜) * ((n : 𝕜) - 1) * iteratedDeriv (n - 2) g x := by
    simpa only [smul_eq_mul, Nat.cast_descFactorial_two] using
      iteratedDeriv_sub_pow_smul (m := 2) (n := n) (hg.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
  have he : d =ᶠ[𝓝 x] fun z ↦ A * ((z - x) ^ 2 * (f z * f z)) + B * f z -
      (z - x) ^ 2 * deriv (deriv f) z := by
    filter_upwards [h] with z hz
    rw [hz, sub_sub_cancel]
  have key := he.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    hsq (fun z ↦ f z * f z) (by fun_prop), hsq _ hd] at key
  rcases lt_or_ge n 2 with hn | hn
  · rcases (show n = 0 ∨ n = 1 by lia) with rfl | rfl <;> simpa using key.symm
  · have hf' : ContDiffAt 𝕜 (↑(n - 2 : ℕ)) f x :=
      hf.of_le (Nat.cast_le.mpr (Nat.sub_le n 2))
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', show n - 2 + 1 + 1 = n by lia,
      iteratedDeriv_fun_mul hf' hf', show n - 2 + 1 = n - 1 by lia] at key
    linear_combination key

/-- The coefficient recurrence for the regular part when the forcing term is affine.
The constant term contributes only in degree two and the linear term only in degree three. -/
theorem iteratedDeriv_of_regularized_quadratic_ode {a b : 𝕜} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f 0) (hd : ContDiffAt 𝕜 n (deriv (deriv f)) 0)
    (h : (fun z : 𝕜 ↦ z ^ 2 * deriv (deriv f) z) =ᶠ[𝓝 0]
      fun z ↦ 6 * (z ^ 2 * (f z * f z)) + 12 * f z - (a + b * z) * z ^ 2) :
    ((n : 𝕜) * ((n : 𝕜) - 1) - 12) * iteratedDeriv n f 0 =
      6 * ((n : 𝕜) * ((n : 𝕜) - 1)) * (∑ k ∈ Finset.range (n - 1),
        ((n - 2).choose k : 𝕜) * iteratedDeriv k f 0 * iteratedDeriv (n - 2 - k) f 0)
        - a * (if n = 2 then (2 : 𝕜) else 0) - b * (if n = 3 then (6 : 𝕜) else 0) := by
  have key := iteratedDeriv_of_regularized_quadratic_ode_at (A := 6) (B := 12)
    (d := fun z ↦ a * z ^ 2 + b * z ^ 3) hf hd (by
      have he (z : 𝕜) : (a + b * z) * z ^ 2 = a * z ^ 2 + b * z ^ 3 := by ring
      simpa only [sub_zero, he] using h)
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero,
    ← sub_sub] at key
  norm_num [Nat.factorial] at key
  simpa only [mul_ite, mul_zero] using key
