/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Meromorphic functions in normal form

On a set without isolated points, agreement away from a discrete set determines every
value of a normal representative. A local bound on a punctured neighbourhood rules out a
pole. Thus a continuous upper bound on the norm survives passage to normal form.
-/

public section

open Filter Set
open scoped Topology

section NormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} {U : Set 𝕜}

/-- Negation preserves meromorphic normal form at a point. -/
theorem MeromorphicNFAt.neg (hf : MeromorphicNFAt f x) : MeromorphicNFAt (-f) x := by
  simpa using hf.smul_const (s := (-1 : 𝕜))

/-- Negation preserves meromorphic normal form on a set. -/
theorem MeromorphicNFOn.neg (hf : MeromorphicNFOn f U) : MeromorphicNFOn (-f) U :=
  fun _ hz ↦ (hf hz).neg

/-- On a set without isolated points, codiscrete agreement of normal representatives
implies pointwise agreement. -/
theorem MeromorphicNFOn.eqOn_of_eventuallyEq_codiscreteWithin {g : 𝕜 → E}
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U) (hU : Preperfect U)
    (he : f =ᶠ[codiscreteWithin U] g) : EqOn f g U := by
  intro x hx
  have hn := (hf hx).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
    (hg hx).meromorphicAt hx hU he
  exact (((hf hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hx)).mp hn).eq_of_nhds

/-- A meromorphic function in normal form that is bounded on a punctured neighbourhood
is analytic at the centre. -/
theorem MeromorphicNFAt.analyticAt_of_eventually_norm_le (hf : MeromorphicNFAt f x) {C : ℝ}
    (hbound : ∀ᶠ z in 𝓝[≠] x, ‖f z‖ ≤ C) : AnalyticAt 𝕜 f x := by
  apply hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  by_contra! hneg
  have ht := tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)
  obtain ⟨z, hz, hz'⟩ := (hbound.and (ht.eventually_gt_atTop C)).exists
  exact hz.not_gt hz'

variable {g : 𝕜 → ℝ}

/-- A continuous upper bound on the norm also excludes a pole at the centre. -/
theorem MeromorphicNFAt.analyticAt_of_eventually_norm_le_continuousAt
    (hf : MeromorphicNFAt f x) (hg : ContinuousAt g x)
    (hbound : ∀ᶠ z in 𝓝[≠] x, ‖f z‖ ≤ g z) : AnalyticAt 𝕜 f x := by
  apply hf.analyticAt_of_eventually_norm_le (C := g x + 1)
  have h := hg.eventually_lt continuousAt_const (lt_add_one (g x))
  filter_upwards [hbound, h.filter_mono nhdsWithin_le_nhds] with z hz hz'
  exact hz.trans hz'.le

/-- A normal representative bounded in norm by a continuous function on an open set
is analytic there. -/
theorem MeromorphicNFOn.analyticOnNhd_of_norm_le (hf : MeromorphicNFOn f U) (hU : IsOpen U)
    (hg : ContinuousOn g U) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) : AnalyticOnNhd 𝕜 f U := by
  intro x hx
  apply (hf hx).analyticAt_of_eventually_norm_le_continuousAt
    ((hg x hx).continuousAt (hU.mem_nhds hx))
  exact eventually_nhdsWithin_of_eventually_nhds ((hU.eventually_mem hx).mono hbound)

private theorem MeromorphicOn.eventually_norm_toMeromorphicNFOn_le (hf : MeromorphicOn f U)
    (hx : U ∈ 𝓝 x) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) :
    ∀ᶠ z in 𝓝[≠] x, ‖toMeromorphicNFOn f U z‖ ≤ g z := by
  filter_upwards [hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_of_mem_nhds hx),
    eventually_nhdsWithin_of_eventually_nhds hx] with z hz hzU
  rw [hz]
  exact hbound z hzU

/-- Normalisation fills in removable singularities under a continuous norm bound. -/
theorem MeromorphicOn.analyticOnNhd_toMeromorphicNFOn_of_norm_le (hf : MeromorphicOn f U)
    (hU : IsOpen U) (hg : ContinuousOn g U) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) :
    AnalyticOnNhd 𝕜 (toMeromorphicNFOn f U) U := by
  intro x hx
  exact (meromorphicNFOn_toMeromorphicNFOn f U hx).analyticAt_of_eventually_norm_le_continuousAt
    ((hg x hx).continuousAt (hU.mem_nhds hx))
    (hf.eventually_norm_toMeromorphicNFOn_le (hU.mem_nhds hx) hbound)

/-- Normalisation preserves a continuous norm bound, including at removable singularities. -/
theorem MeromorphicOn.norm_toMeromorphicNFOn_le_of_norm_le (hf : MeromorphicOn f U)
    (hU : IsOpen U) (hg : ContinuousOn g U) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) :
    ∀ z ∈ U, ‖toMeromorphicNFOn f U z‖ ≤ g z := by
  intro x hx
  have ha := hf.analyticOnNhd_toMeromorphicNFOn_of_norm_le hU hg hbound x hx
  exact le_of_tendsto_of_tendsto (b := 𝓝[≠] x)
    (ha.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (((hg x hx).continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)
    (hf.eventually_norm_toMeromorphicNFOn_le (hU.mem_nhds hx) hbound)

end NormalForm
