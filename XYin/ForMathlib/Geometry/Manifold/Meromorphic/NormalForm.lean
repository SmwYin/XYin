/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Analysis.Meromorphic.NormalForm
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Order

/-!
# Meromorphic functions in normal form in one local coordinate

At a removable singularity we take the analytic extension and at a pole we take zero.
In particular the value at the centre is determined by the punctured germ.
-/

@[expose] public section

open Filter
open scoped Manifold Topology

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Meromorphic normal form in the preferred chart at a point. -/
def MMeromorphicNFAt (f : M → E) (x : M) : Prop :=
  MeromorphicNFAt (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x)

/-- Normal form in a neighbourhood of every point of a set. -/
def MMeromorphicNFOn (f : M → E) (s : Set M) : Prop := ∀ x ∈ s, MMeromorphicNFAt 𝕜 f x

/-- Normal form at every point. -/
def MMeromorphicNF (f : M → E) : Prop := ∀ x, MMeromorphicNFAt 𝕜 f x

theorem MMeromorphicNFAt.const (c : E) (x : M) : MMeromorphicNFAt 𝕜 (fun _ ↦ c) x :=
  (analyticAt_const (v := c)).meromorphicNFAt

theorem MMeromorphicNF.const (c : E) : MMeromorphicNF 𝕜 (fun _ : M ↦ c) :=
  fun x ↦ MMeromorphicNFAt.const 𝕜 c x

variable {𝕜} {f g : M → E} {x : M} {s t : Set M}

@[simp] theorem mmeromorphicNFAt_iff_meromorphicNFAt {f : 𝕜 → E} {x : 𝕜} :
    MMeromorphicNFAt 𝕜 f x ↔ MeromorphicNFAt f x := Iff.rfl

@[simp] theorem mmeromorphicNFOn_iff_meromorphicNFOn {f : 𝕜 → E} {s : Set 𝕜} :
    MMeromorphicNFOn 𝕜 f s ↔ MeromorphicNFOn f s := Iff.rfl

theorem mmeromorphicNF_iff_meromorphicNFOn_univ {f : 𝕜 → E} :
    MMeromorphicNF 𝕜 f ↔ MeromorphicNFOn f Set.univ :=
  ⟨fun h _ _ ↦ h _, fun h x ↦ h (Set.mem_univ x)⟩

theorem MMeromorphicNFAt.mmeromorphicAt (hf : MMeromorphicNFAt 𝕜 f x) :
    MMeromorphicAt 𝕜 f x := MeromorphicNFAt.meromorphicAt hf

theorem MMeromorphicNF.mmeromorphic (hf : MMeromorphicNF 𝕜 f) :
    MMeromorphic 𝕜 f := fun x ↦ (hf x).mmeromorphicAt

theorem MMeromorphicNFOn.mmeromorphicOn (hf : MMeromorphicNFOn 𝕜 f s) :
    MMeromorphicOn 𝕜 f s := fun x hx ↦ (hf x hx).mmeromorphicAt

theorem MMeromorphicNF.mmeromorphicNFAt (hf : MMeromorphicNF 𝕜 f) (x : M) :
    MMeromorphicNFAt 𝕜 f x := hf x

theorem MMeromorphicNF.mmeromorphicNFOn (hf : MMeromorphicNF 𝕜 f) (s : Set M) :
    MMeromorphicNFOn 𝕜 f s := fun x _ ↦ hf x

theorem MMeromorphicNFOn.mono (hf : MMeromorphicNFOn 𝕜 f s) (hts : t ⊆ s) :
    MMeromorphicNFOn 𝕜 f t := fun x hx ↦ hf x (hts hx)

theorem MMeromorphicNFAt.congr (hf : MMeromorphicNFAt 𝕜 f x) (h : f =ᶠ[𝓝 x] g) :
    MMeromorphicNFAt 𝕜 g x :=
  (meromorphicNFAt_congr ((eventuallyEq_comp_chart_symm_iff 𝕜).mpr h)).mp hf

theorem MMeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hf : MMeromorphicNFAt 𝕜 f x) (hg : MMeromorphicNFAt 𝕜 g x) :
    f =ᶠ[𝓝[≠] x] g ↔ f =ᶠ[𝓝 x] g := by
  rw [← eventuallyEq_comp_chart_symm_nhdsNE_iff 𝕜, ← eventuallyEq_comp_chart_symm_iff 𝕜]
  exact MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hf hg

theorem mmeromorphicNFAt_iff_analyticAt_or :
    MMeromorphicNFAt 𝕜 f x ↔
      AnalyticAt 𝕜 (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x) ∨
        (MMeromorphicAt 𝕜 f x ∧ mmeromorphicOrderAt 𝕜 f x < 0 ∧ f x = 0) := by
  rw [MMeromorphicNFAt, meromorphicNFAt_iff_analyticAt_or, Function.comp_apply, extChartAt_to_inv]
  rfl

theorem MMeromorphicNFAt.mmeromorphicOrderAt_nonneg_iff_analyticAt
    (hf : MMeromorphicNFAt 𝕜 f x) :
    0 ≤ mmeromorphicOrderAt 𝕜 f x ↔
      AnalyticAt 𝕜 (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x) :=
  MeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt hf

theorem MMeromorphicNFAt.neg (hf : MMeromorphicNFAt 𝕜 f x) :
    MMeromorphicNFAt 𝕜 (-f) x := MeromorphicNFAt.neg hf

theorem MMeromorphicNF.neg (hf : MMeromorphicNF 𝕜 f) :
    MMeromorphicNF 𝕜 (-f) := fun x ↦ (hf x).neg

theorem MMeromorphicNFAt.const_smul (hf : MMeromorphicNFAt 𝕜 f x) (c : 𝕜) :
    MMeromorphicNFAt 𝕜 (c • f) x := MeromorphicNFAt.smul_const (s := c) hf

theorem MMeromorphicNF.const_smul (hf : MMeromorphicNF 𝕜 f) (c : 𝕜) :
    MMeromorphicNF 𝕜 (c • f) := fun x ↦ (hf x).const_smul c

variable {u : M → 𝕜}

theorem MMeromorphicNFAt.inv (hu : MMeromorphicNFAt 𝕜 u x) :
    MMeromorphicNFAt 𝕜 u⁻¹ x := MeromorphicNFAt.inv hu

theorem MMeromorphicNF.inv (hu : MMeromorphicNF 𝕜 u) :
    MMeromorphicNF 𝕜 u⁻¹ := fun x ↦ (hu x).inv

theorem MMeromorphicNFAt.zpow (hu : MMeromorphicNFAt 𝕜 u x) (n : ℤ) :
    MMeromorphicNFAt 𝕜 (u ^ n) x := MeromorphicNFAt.zpow (n := n) hu

theorem MMeromorphicNF.zpow (hu : MMeromorphicNF 𝕜 u) (n : ℤ) :
    MMeromorphicNF 𝕜 (u ^ n) := fun x ↦ (hu x).zpow n

theorem MMeromorphicNFAt.pow (hu : MMeromorphicNFAt 𝕜 u x) (n : ℕ) :
    MMeromorphicNFAt 𝕜 (u ^ n) x := by simpa only [zpow_natCast] using hu.zpow (n : ℤ)

theorem MMeromorphicNF.pow (hu : MMeromorphicNF 𝕜 u) (n : ℕ) :
    MMeromorphicNF 𝕜 (u ^ n) := fun x ↦ (hu x).pow n
