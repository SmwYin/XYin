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
value of a normal representative. A local bound on a punctured neighborhood rules out a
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
  have := accPt_principal_iff_nhdsWithin.mp (hU x hx)
  apply EventuallyEq.eq_of_nhds
  apply ((hf hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hx)).mp
  apply ((hf hx).meromorphicAt.frequently_eq_iff_eventuallyEq (hg hx).meromorphicAt).mp
  exact (he.filter_mono (nhdsWithin_le_codiscreteWithin hx)).frequently.filter_mono
    (nhdsWithin_mono x (sdiff_subset_compl U {x}))

/-- A meromorphic function has nonnegative order at `x` exactly when its norm is bounded
along a filter approaching `x` that frequently avoids `x`. The value at `x` is arbitrary. -/
theorem MeromorphicAt.meromorphicOrderAt_nonneg_iff_isBoundedUnder_norm
    (hf : MeromorphicAt f x) {l : Filter 𝕜} (hl : l ≤ 𝓝 x) (hne : ∃ᶠ z in l, z ≠ x) :
    0 ≤ meromorphicOrderAt f x ↔ l.IsBoundedUnder (· ≤ ·) (fun z ↦ ‖f z‖) := by
  constructor
  · intro ho
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
    apply IsBoundedUnder.mono hl
    rw [← nhdsNE_sup_pure x, IsBoundedUnder, map_sup, map_pure]
    exact isBounded_sup hc.norm.isBoundedUnder_le ⟨‖f x‖, by simp⟩
  · intro hb
    have := frequently_iff_neBot.mp hne
    have h : l ⊓ principal {z | z ≠ x} ≤ 𝓝[≠] x := inf_le_inf_right _ hl
    exact le_of_not_gt fun ho ↦ not_isBoundedUnder_of_tendsto_atTop
      ((tendsto_norm_atTop_iff_cobounded.mpr
        (tendsto_cobounded_of_meromorphicOrderAt_neg ho)).mono_left h) (hb.mono inf_le_left)

/-- A normal representative is analytic at `x` exactly when its norm is bounded along
a filter that approaches `x` and frequently avoids it. -/
theorem MeromorphicNFAt.analyticAt_iff_isBoundedUnder_norm_of_frequently_ne
    (hf : MeromorphicNFAt f x) {l : Filter 𝕜} (hl : l ≤ 𝓝 x) (hne : ∃ᶠ z in l, z ≠ x) :
    AnalyticAt 𝕜 f x ↔ l.IsBoundedUnder (· ≤ ·) (fun z ↦ ‖f z‖) :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.symm.trans
    (hf.meromorphicAt.meromorphicOrderAt_nonneg_iff_isBoundedUnder_norm hl hne)

/-- A normal representative is analytic at `x` exactly when its norm is bounded along
a given nontrivial filter approaching `x` through the punctured neighborhood. -/
theorem MeromorphicNFAt.analyticAt_iff_isBoundedUnder_norm (hf : MeromorphicNFAt f x)
    {l : Filter 𝕜} [l.NeBot] (hl : l ≤ 𝓝[≠] x) :
    AnalyticAt 𝕜 f x ↔ l.IsBoundedUnder (· ≤ ·) (fun z ↦ ‖f z‖) :=
  hf.analyticAt_iff_isBoundedUnder_norm_of_frequently_ne (hl.trans nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.filter_mono hl).frequently

variable {g : 𝕜 → ℝ}

/-- A convergent bound along points approaching the center excludes a pole. -/
theorem MeromorphicNFAt.analyticAt_of_frequently_norm_le_of_tendsto (hf : MeromorphicNFAt f x)
    {l : Filter 𝕜} {c : ℝ} (hl : l ≤ 𝓝[≠] x) (hg : Tendsto g l (𝓝 c))
    (hbound : ∃ᶠ z in l, ‖f z‖ ≤ g z) : AnalyticAt 𝕜 f x := by
  have := frequently_iff_neBot.mp hbound
  apply (hf.analyticAt_iff_isBoundedUnder_norm
    (l := l ⊓ principal {z | ‖f z‖ ≤ g z}) (inf_le_left.trans hl)).mpr
  exact (hg.isBoundedUnder_le.mono inf_le_left).mono_le
    (eventually_inf_principal.mpr (.of_forall fun _ hz ↦ hz))

/-- A normal representative is analytic at `x` if its norm is bounded along points
arbitrarily close to `x` in the punctured neighborhood. -/
theorem MeromorphicNFAt.analyticAt_of_frequently_norm_le (hf : MeromorphicNFAt f x) {C : ℝ}
    (hbound : ∃ᶠ z in 𝓝[≠] x, ‖f z‖ ≤ C) : AnalyticAt 𝕜 f x :=
  hf.analyticAt_of_frequently_norm_le_of_tendsto le_rfl tendsto_const_nhds hbound

/-- A meromorphic function in normal form that is bounded on a punctured neighborhood
is analytic at the center. -/
theorem MeromorphicNFAt.analyticAt_of_eventually_norm_le (hf : MeromorphicNFAt f x) {C : ℝ}
    (hbound : ∀ᶠ z in 𝓝[≠] x, ‖f z‖ ≤ C) : AnalyticAt 𝕜 f x :=
  (hf.analyticAt_iff_isBoundedUnder_norm le_rfl).mpr (isBoundedUnder_of_eventually_le hbound)

/-- A continuous upper bound on the norm also excludes a pole at the center. -/
theorem MeromorphicNFAt.analyticAt_of_eventually_norm_le_continuousAt
    (hf : MeromorphicNFAt f x) (hg : ContinuousAt g x)
    (hbound : ∀ᶠ z in 𝓝[≠] x, ‖f z‖ ≤ g z) : AnalyticAt 𝕜 f x :=
  hf.analyticAt_of_frequently_norm_le_of_tendsto le_rfl
    (hg.tendsto.mono_left nhdsWithin_le_nhds) hbound.frequently

/-- On sets without isolated points, even a codiscrete continuous bound excludes poles. -/
theorem MeromorphicNFOn.analyticOnNhd_of_eventually_norm_le (hf : MeromorphicNFOn f U)
    (hU : Preperfect U) (hg : ContinuousOn g U) (hbound : ∀ᶠ z in codiscreteWithin U, ‖f z‖ ≤ g z) :
    AnalyticOnNhd 𝕜 f U := by
  intro x hx
  have := accPt_principal_iff_nhdsWithin.mp (hU x hx)
  exact (hf hx).analyticAt_of_frequently_norm_le_of_tendsto
    (nhdsWithin_mono x (sdiff_subset_compl U {x})) ((hg x hx).mono sdiff_subset).tendsto
    (hbound.filter_mono (nhdsWithin_le_codiscreteWithin hx)).frequently

private theorem MeromorphicOn.eventually_norm_toMeromorphicNFOn_le_aux (hf : MeromorphicOn f U)
    (hbound : ∀ᶠ z in codiscreteWithin U, ‖f z‖ ≤ g z) :
    ∀ᶠ z in codiscreteWithin U, ‖toMeromorphicNFOn f U z‖ ≤ g z := by
  filter_upwards [toMeromorphicNFOn_eqOn_codiscrete hf, hbound] with z hz hb
  rwa [← hz]

/-- Normalization fills in removable singularities under a codiscrete continuous bound. -/
theorem MeromorphicOn.analyticOnNhd_toMeromorphicNFOn_of_eventually_norm_le (hf : MeromorphicOn f U)
    (hU : Preperfect U) (hg : ContinuousOn g U) (hbound : ∀ᶠ z in codiscreteWithin U, ‖f z‖ ≤ g z) :
    AnalyticOnNhd 𝕜 (toMeromorphicNFOn f U) U :=
  (meromorphicNFOn_toMeromorphicNFOn f U).analyticOnNhd_of_eventually_norm_le hU hg
    (hf.eventually_norm_toMeromorphicNFOn_le_aux hbound)

/-- Normalization extends a codiscrete bound by a continuous function to all of the set. -/
theorem MeromorphicOn.norm_toMeromorphicNFOn_le_of_eventually_norm_le (hf : MeromorphicOn f U)
    (hU : Preperfect U) (hg : ContinuousOn g U) (hbound : ∀ᶠ z in codiscreteWithin U, ‖f z‖ ≤ g z) :
    ∀ z ∈ U, ‖toMeromorphicNFOn f U z‖ ≤ g z := by
  intro x hx
  have := accPt_principal_iff_nhdsWithin.mp (hU x hx)
  have ha := hf.analyticOnNhd_toMeromorphicNFOn_of_eventually_norm_le hU hg hbound x hx
  exact le_of_tendsto_of_tendsto (b := 𝓝[U \ {x}] x)
    (ha.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg x hx).mono sdiff_subset).tendsto
    ((hf.eventually_norm_toMeromorphicNFOn_le_aux hbound).filter_mono
      (nhdsWithin_le_codiscreteWithin hx))

/-- A continuous norm bound on a set without isolated points excludes poles. -/
theorem MeromorphicNFOn.analyticOnNhd_of_norm_le (hf : MeromorphicNFOn f U) (hU : Preperfect U)
    (hg : ContinuousOn g U) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) : AnalyticOnNhd 𝕜 f U :=
  hf.analyticOnNhd_of_eventually_norm_le hU hg
    ((eventually_mem_set.mpr (self_mem_codiscreteWithin U)).mono fun z hz ↦ hbound z hz)

theorem MeromorphicOn.analyticOnNhd_toMeromorphicNFOn_of_norm_le (hf : MeromorphicOn f U)
    (hU : Preperfect U) (hg : ContinuousOn g U) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) :
    AnalyticOnNhd 𝕜 (toMeromorphicNFOn f U) U :=
  hf.analyticOnNhd_toMeromorphicNFOn_of_eventually_norm_le hU hg
    ((eventually_mem_set.mpr (self_mem_codiscreteWithin U)).mono fun z hz ↦ hbound z hz)

theorem MeromorphicOn.norm_toMeromorphicNFOn_le_of_norm_le (hf : MeromorphicOn f U)
    (hU : Preperfect U) (hg : ContinuousOn g U) (hbound : ∀ z ∈ U, ‖f z‖ ≤ g z) :
    ∀ z ∈ U, ‖toMeromorphicNFOn f U z‖ ≤ g z :=
  hf.norm_toMeromorphicNFOn_le_of_eventually_norm_le hU hg
    ((eventually_mem_set.mpr (self_mem_codiscreteWithin U)).mono fun z hz ↦ hbound z hz)

end NormalForm
