/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.SqrtDeriv

import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.Degenerate
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.Properties
import XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.CuspFunction

/-!
# Values of q-expansions outside their analytic hypotheses

The definition of `qExpansion` is total. At a nonpositive period its coefficients come from
the fallback point of `UpperHalfPlane.ofComplex`, rather than from the cusp at infinity.
At a meromorphic pole, all positive iterated derivatives are totalized to zero, so the ordinary
q-expansion retains only the fallback constant chosen by `limUnder`.

At period `1 / 2`, the cusp function of `Δ` is its genuine cusp function composed with the
principal square root. It tends to zero but is not differentiable on the nearby nonpositive
real axis. The resulting ordinary q-expansion is the zero series.

The four examples are `qExpansion_zero_discriminant`, `qExpansion_neg_one_discriminant`,
`qExpansion_half_discriminant`, and `qExpansion_one_j`.

The fallback point in `ℍ` and the fallback value in `ℂ` are classical choices; neither is
identified with an inhabited default such as `I` or `0`.
-/

open Complex Filter Function ModularForm UpperHalfPlane
open scoped Topology

noncomputable section

/-- The zero-period q-expansion of `Δ` is the fallback constant series. -/
theorem qExpansion_zero_discriminant :
    qExpansion 0 discriminant = PowerSeries.C (discriminant (ofComplex 0)) :=
  qExpansion_eq_C_of_nonpos le_rfl _

/-- The negative-one-period q-expansion of `Δ` is the same fallback constant series. -/
theorem qExpansion_neg_one_discriminant :
    qExpansion (-1) discriminant = PowerSeries.C (discriminant (ofComplex 0)) :=
  qExpansion_eq_C_of_nonpos (neg_nonpos.mpr zero_le_one) _

/-- The ordinary q-expansion of `j` is constant, despite its genuine Laurent leading term. -/
theorem qExpansion_one_j_eq_C_cuspFunction : qExpansion 1 j = PowerSeries.C (cuspFunction 1 j 0) :=
  qExpansion_eq_C_of_pole j_cuspFunction_order_neg

/-- The ordinary width-one q-expansion of `j` is the arbitrary fallback constant series. -/
theorem qExpansion_one_j :
    qExpansion 1 j = PowerSeries.C (Classical.choice (inferInstance : Nonempty ℂ)) :=
  qExpansion_eq_C_of_meromorphicOrderAt_neg j_cuspFunction_order_neg

open Set

private lemma re_sqrt_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- The principal complex square root is not differentiable on the nonpositive real axis. -/
lemma not_differentiableAt_sqrt_ofReal {x : ℝ} (hx : x ≤ 0) :
    ¬ DifferentiableAt ℂ Complex.sqrt (x : ℂ) := by
  intro h
  have hre : (Complex.sqrt (x : ℂ)).re = 0 := by
    rw [Complex.re_sqrt_ofReal, Real.sqrt_eq_zero_of_nonpos hx]
  have hmin : IsLocalMin (fun t : ℝ ↦ (Complex.sqrt ((x : ℂ) + (t : ℂ) * Complex.I)).re) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, hre] using
      re_sqrt_nonneg ((x : ℂ) + (t : ℂ) * Complex.I)
  have hd := h.hasDerivAt.comp_of_eq 0
    (((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).const_add (x : ℂ)) (by simp)
  have him : (deriv Complex.sqrt (x : ℂ)).im = 0 := by
    have hzero := hmin.hasDerivAt_eq_zero (by simpa using hd.real_of_complex)
    simpa using hzero
  have hid : HasDerivAt (fun z : ℂ ↦ z)
      (2 * Complex.sqrt (x : ℂ) * deriv Complex.sqrt (x : ℂ)) (x : ℂ) := by
    simpa [Complex.sqrt] using h.hasDerivAt.fun_pow 2
  have := congrArg Complex.re (hid.unique (hasDerivAt_id (x : ℂ)))
  simp [mul_re, hre, him] at this

/-- The half-period cusp function is the genuine discriminant cusp function at `sqrt q`. -/
lemma cusp_discriminant_half_eq_sqrt {q : ℂ} (hq : ‖q‖ < 1) :
    cuspFunction (1 / 2 : ℝ) ModularForm.discriminant q =
      cuspFunction 1 ModularForm.discriminant (Complex.sqrt q) := by
  by_cases hq0 : q = 0
  · subst q
    simp only [Complex.sqrt_zero,
      ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero
        (by norm_num : (0 : ℝ) < 1 / 2),
      ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero zero_lt_one]
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) hq hq0
  let τ : ℍ := ⟨Function.Periodic.invQParam (1 / 2 : ℝ) q, him⟩
  have hqτ : Function.Periodic.qParam 1 τ = Complex.sqrt q := by
    rw [sqrt_eq_exp hq0]
    apply congrArg Complex.exp
    dsimp [Function.Periodic.qParam, τ, Function.Periodic.invQParam]
    push_cast
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
  rw [cuspFunction_apply_of_ne_zero _ _ hq0, ofComplex_apply_of_im_pos him, ← hqτ]
  exact (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ
    one_mem_strictPeriods_SL one_ne_zero).symm

/-- The genuine cusp function of the discriminant is analytic at zero. -/
lemma analyticAt_discriminant_cusp_one : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

/-- The first coefficient of the genuine discriminant expansion is one. -/
lemma deriv_discriminant_cusp_one : deriv (cuspFunction 1 ModularForm.discriminant) 0 = 1 := by
  simpa [qExpansion_coeff] using ModularForm.discriminant_qExpansion_coeff_one

/-- The square-root identity also holds as an ordinary germ, including the value at zero. -/
lemma cusp_discriminant_half_eventuallyEq_sqrt :
    cuspFunction (1 / 2 : ℝ) ModularForm.discriminant =ᶠ[𝓝 0]
      fun q ↦ cuspFunction 1 ModularForm.discriminant (Complex.sqrt q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq using
    cusp_discriminant_half_eq_sqrt (by simpa using hq)

/-- An analytic outer function with nonzero derivative cannot hide a failure of differentiability
of the inner function near zero. Only continuity of the inner function at zero is needed. -/
lemma eventually_differentiableAt_of_analytic_comp {A g F : ℂ → ℂ} (hA : AnalyticAt ℂ A 0)
    (hA' : deriv A 0 ≠ 0) (hg : ContinuousAt g 0) (hg0 : g 0 = 0) (hF : F =ᶠ[𝓝 0] fun q ↦ A (g q)) :
    ∀ᶠ q in 𝓝 0, DifferentiableAt ℂ F q → DifferentiableAt ℂ g q := by
  let B := hA.hasStrictDerivAt.localInverse A (deriv A 0) 0 hA'
  have hB : AnalyticAt ℂ B (A 0) := hA.analyticAt_localInverse hA'
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg.tendsto
  have hBg : (fun q ↦ B (F q)) =ᶠ[𝓝 0] g := by
    filter_upwards [hF, hgt.eventually (hA.hasStrictDerivAt.eventually_left_inverse hA')]
      with q hFq hBq
    simpa only [hFq, B, Function.comp_def] using hBq
  filter_upwards [hBg.eventually_nhds,
    (hA.continuousAt.tendsto.comp hgt).eventually hB.eventually_analyticAt, hF]
    with q hBgq hBq hFq hFd
  rw [comp_apply, ← hFq] at hBq
  exact (hBq.differentiableAt.comp q hFd).congr_of_eventuallyEq (EventuallyEq.symm hBgq)

/-- Vanishing on a real interval forces the totalized complex derivative to vanish there. -/
lemma deriv_eq_zero_of_eqOn_real_Ioc {f : ℂ → ℂ} {a b x : ℝ} (hf : ∀ y ∈ Ioc a b, f (y : ℂ) = 0)
    (hx : x ∈ Ioc a b) : deriv f (x : ℂ) = 0 := by
  apply deriv_zero_of_frequently_const (c := (0 : ℂ))
  have ht : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[<] x) (𝓝[≠] (x : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hy ↦
      Complex.ofReal_injective.ne (ne_of_lt hy)
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hx.1)] with y hy hya
  exact hf y ⟨hya, le_trans (le_of_lt hy) hx.2⟩

/-- Vanishing on a real interval propagates to every totalized complex derivative. -/
lemma iteratedDeriv_eq_zero_of_eqOn_real_Ioc {f : ℂ → ℂ} {a b : ℝ}
    (hf : ∀ y ∈ Ioc a b, f (y : ℂ) = 0) (n : ℕ) : ∀ x ∈ Ioc a b, iteratedDeriv n f (x : ℂ) = 0 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact fun x hx ↦ deriv_eq_zero_of_eqOn_real_Ioc ih hx

/-- The half-period q-expansion of `Δ` is zero: its cusp function tends to zero, and its
nondifferentiability on the nearby nonpositive real axis kills every positive coefficient. -/
theorem qExpansion_half_discriminant : qExpansion (1 / 2 : ℝ) ModularForm.discriminant = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp <|
    eventually_differentiableAt_of_analytic_comp analyticAt_discriminant_cusp_one
      (by simp [deriv_discriminant_cusp_one]) (Complex.continuousAt_sqrt (Or.inl le_rfl))
      Complex.sqrt_zero cusp_discriminant_half_eventuallyEq_sqrt
  have hderiv : ∀ x ∈ Ioc (-ε) 0,
      deriv (cuspFunction (1 / 2 : ℝ) ModularForm.discriminant) (x : ℂ) = 0 := by
    intro x hx
    apply deriv_zero_of_not_differentiableAt
    intro hd
    apply not_differentiableAt_sqrt_ofReal hx.2
    apply hball ?_ hd
    simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos hx.2]
    simpa using neg_lt_neg hx.1
  ext n
  rw [qExpansion_coeff, map_zero]
  cases n with
  | zero =>
      simpa using ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero
        (by norm_num : (0 : ℝ) < 1 / 2)
  | succ n =>
      rw [iteratedDeriv_succ']
      have hz := iteratedDeriv_eq_zero_of_eqOn_real_Ioc hderiv n 0 ⟨neg_neg_of_pos hε, le_rfl⟩
      simp at hz
      simp [hz]
