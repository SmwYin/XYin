/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import XYin.ForMathlib.Analysis.Meromorphic.NormalForm
public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.GrowthAtInfinity

/-!
# Exponential growth excludes poles near infinity

A meromorphic function in normal form is analytic wherever it is locally bounded. In particular,
an exponential bound on an upper half-plane excludes poles sufficiently high in the half-plane.
-/

@[expose] public section

open Filter Asymptotics

open scoped Topology UpperHalfPlane Manifold

namespace UpperHalfPlane

/-- A function holomorphic near infinity is analytic near infinity. -/
theorem eventually_analyticAt_of_eventually_mdifferentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℍ → E}
    (h : ∀ᶠ τ in atImInfty, MDiffAt f τ) :
    ∀ᶠ τ : ℍ in atImInfty, AnalyticAt ℂ (f ∘ ofComplex) τ := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 h
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop A)] with τ (hτ : A < (τ : ℂ).im)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hτ,
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz hz'
  have hd : MDiffAt f (ofComplex z) := by
    rw [ofComplex_apply_of_im_pos hz']
    exact hA ⟨z, hz'⟩ hz.le
  exact mdifferentiableAt_iff_differentiableAt.mp (hd.comp z (mdifferentiableAt_ofComplex hz'))

/-- A meromorphic function in normal form with exponential growth is analytic sufficiently high
in the upper half-plane. -/
lemma eventually_analyticAt_of_meromorphicNFOn_of_isOfExponentialGrowth {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) (hbound : IsOfExponentialGrowth f) :
    ∀ᶠ τ : ℍ in atImInfty, AnalyticAt ℂ (f ∘ ofComplex) τ := by
  obtain ⟨ρ, -, hb⟩ := isOfExponentialGrowth_iff_isBigO.1 hbound
  obtain ⟨c, hc⟩ := hb.bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hc
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop A)] with τ (hτ : A < (τ : ℂ).im)
  apply (hf τ.im_pos).analyticAt_of_eventually_norm_le_continuousAt
    (g := fun z ↦ c * ‖Real.exp (ρ * z.im)‖) (by fun_prop)
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hτ,
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hzA hz
  rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  exact hA ⟨z, hz⟩ hzA.le

/-- An exponential bound excludes poles near infinity for a meromorphic function in normal form. -/
lemma eventually_mdifferentiableAt_of_meromorphicNFOn_of_exponential_bound {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) (hbound : IsOfExponentialGrowth f) :
    ∀ᶠ τ in atImInfty, MDiffAt f τ :=
  (eventually_analyticAt_of_meromorphicNFOn_of_isOfExponentialGrowth hf hbound).mono
    fun _ h ↦ mdifferentiableAt_iff.2 h.differentiableAt

end UpperHalfPlane
