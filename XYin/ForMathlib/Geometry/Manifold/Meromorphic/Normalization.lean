/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.NormalForm

/-!
# Normalising meromorphic maps in one-variable charts

At each point the punctured germ determines exactly one value in normal form. For a map
meromorphic everywhere, these local choices give a global map in normal form. The exceptional
points are discrete because a meromorphic map is continuous in a punctured neighbourhood of
each point. Thus the construction works in the preferred charts without any assumptions on
transition maps or completeness of the target.
-/

@[expose] public section

open Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : M → E} {x : M}

/-- A meromorphic map is continuous at all sufficiently close points other than the centre. -/
theorem MMeromorphicAt.eventually_continuousAt (hf : MMeromorphicAt 𝕜 f x) :
    ∀ᶠ y in 𝓝[≠] x, ContinuousAt f y := by
  let e := chartAt 𝕜 x
  have hx : x ∈ e.source := mem_chart_source 𝕜 x
  have hc : ∀ᶠ z in 𝓝[≠] e x, ContinuousAt (f ∘ e.symm) z :=
    MeromorphicAt.eventually_continuousAt hf
  rw [eventually_nhdsWithin_iff] at hc ⊢
  filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually hc] with y hy hcy hne
  exact (e.symm.continuousAt_iff_continuousAt_comp_right hy).mpr (hcy (e.injOn.ne hy hx hne))

/-- At a point of continuity, a meromorphic map already has normal form. -/
theorem MMeromorphicAt.mmeromorphicNFAt_of_continuousAt (hf : MMeromorphicAt 𝕜 f x)
    (hc : ContinuousAt f x) : MMeromorphicNFAt 𝕜 f x :=
  (MeromorphicAt.analyticAt hf
    (((chartAt 𝕜 x).symm.continuousAt_iff_continuousAt_comp_right
      (mem_chart_source 𝕜 x)).mp hc)).meromorphicNFAt

variable (𝕜) in
/-- Normalise the value of a map at each point in its preferred chart.
At a point where the map fails to be meromorphic the default value is zero. -/
noncomputable def toMMeromorphicNF (f : M → E) (x : M) : E :=
  let e := extChartAt 𝓘(𝕜) x
  toMeromorphicNFAt (f ∘ e.symm) (e x) (e x)

/-- Among maps with the same punctured germ, normal form prescribes the value at the centre. -/
theorem MMeromorphicAt.mmeromorphicNFAt_iff_of_eventuallyEq (hf : MMeromorphicAt 𝕜 f x)
    (hgf : g =ᶠ[𝓝[≠] x] f) :
    MMeromorphicNFAt 𝕜 g x ↔ g x = toMMeromorphicNF 𝕜 f x := by
  let e := chartAt 𝕜 x
  let F := f ∘ e.symm
  have h : MeromorphicAt F (e x) := hf
  have he : g ∘ e.symm =ᶠ[𝓝[≠] e x] toMeromorphicNFAt F (e x) :=
    ((eventuallyEq_comp_chart_symm_nhdsNE_iff 𝕜).mpr hgf).trans h.eq_nhdsNE_toMeromorphicNFAt
  have hx : (g ∘ e.symm) (e x) = g x := congrArg g (e.left_inv (mem_chart_source 𝕜 x))
  change MeromorphicNFAt (g ∘ e.symm) (e x) ↔ g x = toMeromorphicNFAt F (e x) (e x)
  constructor
  · intro hg
    exact hx.symm.trans ((hg.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      meromorphicNFAt_toMeromorphicNFAt).mp he).eq_of_nhds
  · intro hval
    exact (meromorphicNFAt_congr
      (eventuallyEq_nhds_of_eventuallyEq_nhdsNE he (hx.trans hval))).mpr
        meromorphicNFAt_toMeromorphicNFAt

variable (𝕜) in
/-- A map is meromorphic at a point iff exactly one value there gives normal form. -/
theorem mmeromorphicAt_iff_existsUnique_update [DecidableEq M] (f : M → E) (x : M) :
    MMeromorphicAt 𝕜 f x ↔ ∃! c : E, MMeromorphicNFAt 𝕜 (Function.update f x c) x := by
  have hu (c : E) : Function.update f x c =ᶠ[𝓝[≠] x] f :=
    eventually_nhdsWithin_of_forall fun y hy ↦ Function.update_of_ne (show y ≠ x from hy) _ _
  constructor
  · intro hf
    have h (c : E) : MMeromorphicNFAt 𝕜 (Function.update f x c) x ↔ c = toMMeromorphicNF 𝕜 f x :=
      (hf.mmeromorphicNFAt_iff_of_eventuallyEq (hu c)).trans (by rw [Function.update_self])
    exact ⟨_, (h _).mpr rfl, fun c ↦ (h c).mp⟩
  · rintro ⟨c, hc, -⟩
    exact hc.mmeromorphicAt.congr (hu c)

/-- Normalisation preserves values at points already in normal form. -/
theorem MMeromorphicNFAt.toMMeromorphicNF_apply (hf : MMeromorphicNFAt 𝕜 f x) :
    toMMeromorphicNF 𝕜 f x = f x :=
  ((hf.mmeromorphicAt.mmeromorphicNFAt_iff_of_eventuallyEq .rfl).mp hf).symm

/-- Normalisation fixes a map in normal form. -/
theorem MMeromorphicNF.toMMeromorphicNF_eq_self (hf : MMeromorphicNF 𝕜 f) :
    toMMeromorphicNF 𝕜 f = f :=
  funext fun x ↦ (hf x).toMMeromorphicNF_apply

/-- A representative with the same punctured germ agrees at the centre exactly when
it too is in normal form. -/
theorem MMeromorphicNFAt.apply_eq_iff_mmeromorphicNFAt (hf : MMeromorphicNFAt 𝕜 f x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x ↔ MMeromorphicNFAt 𝕜 g x :=
  ⟨fun hx ↦ hf.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE h hx),
    fun hg ↦ ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds⟩

/-- A meromorphic map has normal form away from a closed discrete subset. -/
theorem MMeromorphic.eventually_mmeromorphicNFAt (hf : MMeromorphic 𝕜 f) :
    ∀ᶠ x in codiscrete M, MMeromorphicNFAt 𝕜 f x := by
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro x
  filter_upwards [(hf x).eventually_continuousAt] with y hy
  exact (hf y).mmeromorphicNFAt_of_continuousAt hy

/-- A meromorphic map and its normalisation have the same punctured germ at every point. -/
theorem MMeromorphic.eventuallyEq_toMMeromorphicNF (hf : MMeromorphic 𝕜 f) :
    f =ᶠ[codiscrete M] toMMeromorphicNF 𝕜 f :=
  hf.eventually_mmeromorphicNFAt.mono fun _ hx ↦ hx.toMMeromorphicNF_apply.symm

/-- Pointwise normalisation of a meromorphic map gives a map in normal form everywhere. -/
theorem MMeromorphic.mmeromorphicNF_toMMeromorphicNF (hf : MMeromorphic 𝕜 f) :
    MMeromorphicNF 𝕜 (toMMeromorphicNF 𝕜 f) :=
  fun x ↦ ((hf x).mmeromorphicNFAt_iff_of_eventuallyEq
    (hf.eventuallyEq_toMMeromorphicNF.symm.filter_mono (nhdsNE_le_codiscrete x))).mpr rfl

/-- Normal form uniquely determines a representative of each codiscrete germ. -/
theorem MMeromorphicNF.eq_of_eventuallyEq (hf : MMeromorphicNF 𝕜 f) (hg : MMeromorphicNF 𝕜 g)
    (hfg : f =ᶠ[codiscrete M] g) : f = g :=
  funext fun x ↦ (((hf x).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg x)).mp
    (hfg.filter_mono (nhdsNE_le_codiscrete x))).eq_of_nhds

/-- Applying normalisation twice to a meromorphic map gives the first normalisation. -/
theorem MMeromorphic.toMMeromorphicNF_idem (hf : MMeromorphic 𝕜 f) :
    toMMeromorphicNF 𝕜 (toMMeromorphicNF 𝕜 f) = toMMeromorphicNF 𝕜 f :=
  hf.mmeromorphicNF_toMMeromorphicNF.toMMeromorphicNF_eq_self

/-- Normalisation preserves the meromorphic order at every point. -/
theorem MMeromorphic.mmeromorphicOrderAt_toMMeromorphicNF (hf : MMeromorphic 𝕜 f) (x : M) :
    mmeromorphicOrderAt 𝕜 (toMMeromorphicNF 𝕜 f) x = mmeromorphicOrderAt 𝕜 f x :=
  mmeromorphicOrderAt_congr (hf.eventuallyEq_toMMeromorphicNF.symm.filter_mono
    (nhdsNE_le_codiscrete x))

variable (𝕜) in
/-- A map is meromorphic iff it has a unique representative in normal form. -/
theorem mmeromorphic_iff_existsUnique_mmeromorphicNF (f : M → E) :
    MMeromorphic 𝕜 f ↔ ∃! g : M → E, MMeromorphicNF 𝕜 g ∧ f =ᶠ[codiscrete M] g := by
  constructor
  · intro hf
    refine ⟨toMMeromorphicNF 𝕜 f,
      ⟨hf.mmeromorphicNF_toMMeromorphicNF, hf.eventuallyEq_toMMeromorphicNF⟩, ?_⟩
    rintro g ⟨hg, hfg⟩
    exact hg.eq_of_eventuallyEq hf.mmeromorphicNF_toMMeromorphicNF
      (hfg.symm.trans hf.eventuallyEq_toMMeromorphicNF)
  · rintro ⟨g, ⟨hg, he⟩, -⟩ x
    exact (hg x).mmeromorphicAt.congr (he.symm.filter_mono (nhdsNE_le_codiscrete x))
