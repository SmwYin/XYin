/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Meromorphic.NormalForm

public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.GrowthAtInfinity

/-!
# Exponential growth excludes poles near infinity

A meromorphic function in normal form is analytic wherever it is locally bounded. In particular,
an exponential bound on an upper half-plane excludes poles sufficiently high in the half-plane.
-/

@[expose] public section

open Filter Asymptotics

open scoped Topology UpperHalfPlane Manifold

/-- A locally bounded meromorphic function in normal form is analytic. -/
lemma MeromorphicNFAt.analyticAt_of_eventually_norm_le {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicNFAt f x) (hbound : ∃ C : ℝ, ∀ᶠ z in 𝓝 x, ‖f z‖ ≤ C) : AnalyticAt ℂ f x := by
  apply hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  by_contra horder
  obtain ⟨C, hC⟩ := hbound
  have ht := tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge horder))
  obtain ⟨z, hz, hz'⟩ := ((hC.filter_mono nhdsWithin_le_nhds).and (ht.eventually_gt_atTop C)).exists
  exact hz.not_gt hz'

namespace UpperHalfPlane

/-- A function holomorphic near infinity is analytic near infinity. -/
theorem eventually_analyticAt_of_eventually_mdifferentiableAt {f : ℍ → ℂ}
    (h : ∀ᶠ τ in atImInfty, MDiffAt f τ) :
    ∀ᶠ τ : ℍ in atImInfty, AnalyticAt ℂ (f ∘ ofComplex) τ := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 h
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop A)] with τ (hτ : A < (τ : ℂ).im)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hτ,
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz hz'
  exact mdifferentiableAt_iff.mp (hA ⟨z, hz'⟩ hz.le)

/-- A meromorphic function in normal form with exponential growth is analytic sufficiently high
in the upper half-plane. -/
lemma eventually_analyticAt_of_meromorphicNFOn_of_isOfExponentialGrowth {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) (hbound : IsOfExponentialGrowth f) :
    ∀ᶠ τ : ℍ in atImInfty, AnalyticAt ℂ (f ∘ ofComplex) τ := by
  obtain ⟨ρ, hρ, hb⟩ := isOfExponentialGrowth_iff_isBigO.1 hbound
  obtain ⟨c, hc0, hc⟩ := hb.exists_pos
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hc.bound
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop A)] with τ (hτ : A < (τ : ℂ).im)
  refine (hf τ.im_pos).analyticAt_of_eventually_norm_le ⟨c * Real.exp (ρ * (τ.im + 1)), ?_⟩
  filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hτ,
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos,
    Complex.continuous_im.continuousAt.eventually_lt continuousAt_const (lt_add_one τ.im)]
    with z hzA hz hz1
  have hbz : ‖f ⟨z, hz⟩‖ ≤ c * Real.exp (ρ * z.im) := by
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      using! hA ⟨z, hz⟩ hzA.le
  rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  refine hbz.trans ?_
  gcongr

/-- An exponential bound excludes poles near infinity for a meromorphic function in normal form. -/
lemma eventually_mdifferentiableAt_of_meromorphicNFOn_of_exponential_bound {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) (hbound : IsOfExponentialGrowth f) :
    ∀ᶠ τ in atImInfty, MDiffAt f τ :=
  (eventually_analyticAt_of_meromorphicNFOn_of_isOfExponentialGrowth hf hbound).mono
    fun _ h ↦ mdifferentiableAt_iff.2 h.differentiableAt

end UpperHalfPlane
