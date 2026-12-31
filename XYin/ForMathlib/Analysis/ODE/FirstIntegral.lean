/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differentiating a first integral

An identity `(f')² = g ∘ f` determines the second derivative wherever points with
nonzero first derivative accumulate.
-/

public section

open Filter Topology

/-- Differentiate a first integral across a possibly critical point. The first derivative
need only be nonzero arbitrarily close to the point. -/
theorem ContDiffAt.two_mul_deriv_deriv_of_sq_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 1 g (f x))
    (hne : ∃ᶠ z in 𝓝 x, deriv f z ≠ 0)
    (h : (fun z ↦ deriv f z ^ 2) =ᶠ[𝓝 x] g ∘ f) :
    2 * deriv (deriv f) x = deriv g (f x) := by
  have hdf : ContDiffAt 𝕜 1 (deriv f) x := hf.derivWithin (by norm_num)
  have hdd := (hdf.derivWithin (m := 0) (by simp)).continuousAt
  have hdg := (hg.derivWithin (m := 0) (by simp)).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq (continuousAt_const.mul hdd)
    (hdg.comp hf.continuousAt) (hne.mp ?_)
  filter_upwards [h.eventually_nhds, hf.eventually (by simp), hdf.eventually (by simp),
    hf.continuousAt.eventually (hg.eventually (by simp))] with z he hzf hzd hzg hz
  have h₁ := hzd.differentiableAt_one.hasDerivAt.fun_pow 2
  have h₂ := hzg.differentiableAt_one.hasDerivAt.comp z
    (hzf.differentiableAt (by norm_num)).hasDerivAt
  have hd := Filter.EventuallyEq.deriv_eq he
  rw [h₁.deriv, h₂.deriv] at hd
  apply mul_right_cancel₀ hz
  simpa [mul_right_comm] using hd
