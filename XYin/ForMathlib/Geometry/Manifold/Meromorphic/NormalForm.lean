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

/-- A constant map is analytic in every chart and has its prescribed value at the center. -/
theorem MMeromorphicNFAt.const (c : E) (x : M) : MMeromorphicNFAt 𝕜 (fun _ ↦ c) x :=
  (analyticAt_const (v := c)).meromorphicNFAt

/-- Constant maps are in normal form on the entire space. -/
theorem MMeromorphicNF.const (c : E) : MMeromorphicNF 𝕜 (fun _ : M ↦ c) :=
  MMeromorphicNFAt.const 𝕜 c

variable {𝕜} {f g : M → E} {x : M} {s t : Set M}

/-- On the base field the preferred chart gives the usual one-variable normal form. -/
@[simp] theorem mmeromorphicNFAt_iff_meromorphicNFAt {f : 𝕜 → E} {x : 𝕜} :
    MMeromorphicNFAt 𝕜 f x ↔ MeromorphicNFAt f x := Iff.rfl

/-- On a subset of the field the chart condition agrees with `MeromorphicNFOn`. -/
@[simp] theorem mmeromorphicNFOn_iff_meromorphicNFOn {f : 𝕜 → E} {s : Set 𝕜} :
    MMeromorphicNFOn 𝕜 f s ↔ MeromorphicNFOn f s := Iff.rfl

/-- Global normal form on the base field amounts to normal form on the universal set. -/
theorem mmeromorphicNF_iff_meromorphicNFOn_univ {f : 𝕜 → E} :
    MMeromorphicNF 𝕜 f ↔ MeromorphicNFOn f Set.univ :=
  ⟨fun h _ _ ↦ h _, fun h x ↦ h (Set.mem_univ x)⟩

/-- Forget the condition on the value at the center of the chart. -/
theorem MMeromorphicNFAt.mmeromorphicAt (hf : MMeromorphicNFAt 𝕜 f x) : MMeromorphicAt 𝕜 f x :=
  MeromorphicNFAt.meromorphicAt hf

/-- A map in normal form is meromorphic everywhere, so pointwise arithmetic applies. -/
theorem MMeromorphicNF.mmeromorphic (hf : MMeromorphicNF 𝕜 f) : MMeromorphic 𝕜 f :=
  fun x ↦ (hf x).mmeromorphicAt

/-- Forget the prescribed values on `s` while retaining meromorphy there. -/
theorem MMeromorphicNFOn.mmeromorphicOn (hf : MMeromorphicNFOn 𝕜 f s) : MMeromorphicOn 𝕜 f s :=
  fun x hx ↦ (hf x hx).mmeromorphicAt

/-- Specialize global normal form to the preferred chart at `x`. -/
theorem MMeromorphicNF.mmeromorphicNFAt (hf : MMeromorphicNF 𝕜 f) (x : M) :
    MMeromorphicNFAt 𝕜 f x := hf x

/-- Global normal form restricts to every set without an openness assumption. -/
theorem MMeromorphicNF.mmeromorphicNFOn (hf : MMeromorphicNF 𝕜 f) (s : Set M) :
    MMeromorphicNFOn 𝕜 f s := fun x _ ↦ hf x

/-- A map in normal form on `s` stays in normal form on any subset `t`. -/
theorem MMeromorphicNFOn.mono (hf : MMeromorphicNFOn 𝕜 f s) (hts : t ⊆ s) :
    MMeromorphicNFOn 𝕜 f t := fun x hx ↦ hf x (hts hx)

/-- Normal form is preserved by equality on a neighborhood including the center. -/
theorem MMeromorphicNFAt.congr (hf : MMeromorphicNFAt 𝕜 f x) (h : f =ᶠ[𝓝 x] g) :
    MMeromorphicNFAt 𝕜 g x :=
  (meromorphicNFAt_congr ((eventuallyEq_comp_chart_symm_iff 𝕜).mpr h)).mp hf

/-- For two maps in normal form, punctured agreement forces agreement at the center too. -/
theorem MMeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hf : MMeromorphicNFAt 𝕜 f x)
    (hg : MMeromorphicNFAt 𝕜 g x) : f =ᶠ[𝓝[≠] x] g ↔ f =ᶠ[𝓝 x] g := by
  rw [← eventuallyEq_comp_chart_symm_nhdsNE_iff 𝕜, ← eventuallyEq_comp_chart_symm_iff 𝕜]
  exact MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hf hg

/-- A map in normal form is analytic in the preferred chart or has a pole with assigned value
zero. In particular, the value zero alone does not distinguish a zero from a pole. -/
theorem mmeromorphicNFAt_iff_analyticAt_or : MMeromorphicNFAt 𝕜 f x ↔
    AnalyticAt 𝕜 (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x) ∨
      (MMeromorphicAt 𝕜 f x ∧ mmeromorphicOrderAt 𝕜 f x < 0 ∧ f x = 0) := by
  rw [MMeromorphicNFAt, meromorphicNFAt_iff_analyticAt_or, Function.comp_apply, extChartAt_to_inv]
  rfl

/-- For a map in normal form, a nonnegative order rules out a pole and gives analyticity. -/
theorem MMeromorphicNFAt.mmeromorphicOrderAt_nonneg_iff_analyticAt (hf : MMeromorphicNFAt 𝕜 f x) :
    0 ≤ mmeromorphicOrderAt 𝕜 f x ↔
      AnalyticAt 𝕜 (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x) :=
  MeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt hf

/-- A nonzero value of the normal representative excludes a pole. -/
theorem MMeromorphicNFAt.mmeromorphicOrderAt_nonneg_of_ne_zero (hf : MMeromorphicNFAt 𝕜 f x)
    (hx : f x ≠ 0) : 0 ≤ mmeromorphicOrderAt 𝕜 f x :=
  hf.mmeromorphicOrderAt_nonneg_iff_analyticAt.mpr
    ((mmeromorphicNFAt_iff_analyticAt_or.mp hf).resolve_right fun hp ↦ hx hp.2.2)

/-- Negation preserves the prescribed value at a removable singularity or pole. -/
theorem MMeromorphicNFAt.neg (hf : MMeromorphicNFAt 𝕜 f x) : MMeromorphicNFAt 𝕜 (-f) x :=
  MeromorphicNFAt.neg hf

/-- Negation preserves normal form on any set. -/
theorem MMeromorphicNFOn.neg (hf : MMeromorphicNFOn 𝕜 f s) : MMeromorphicNFOn 𝕜 (-f) s :=
  fun x hx ↦ (hf x hx).neg

/-- The pointwise negative of a map in normal form is again in normal form. -/
theorem MMeromorphicNF.neg (hf : MMeromorphicNF 𝕜 f) : MMeromorphicNF 𝕜 (-f) := fun x ↦ (hf x).neg

/-- Multiplication by a constant scalar preserves normal form at `x`, even for scalar zero. -/
theorem MMeromorphicNFAt.const_smul (hf : MMeromorphicNFAt 𝕜 f x) (c : 𝕜) :
    MMeromorphicNFAt 𝕜 (c • f) x := MeromorphicNFAt.smul_const (s := c) hf

/-- Multiplication by a constant scalar preserves normal form on a set. -/
theorem MMeromorphicNFOn.const_smul (hf : MMeromorphicNFOn 𝕜 f s) (c : 𝕜) :
    MMeromorphicNFOn 𝕜 (c • f) s := fun x hx ↦ (hf x hx).const_smul c

/-- A constant scalar multiple needs no further normalization. -/
theorem MMeromorphicNF.const_smul (hf : MMeromorphicNF 𝕜 f) (c : 𝕜) : MMeromorphicNF 𝕜 (c • f) :=
  fun x ↦ (hf x).const_smul c

variable {u : M → 𝕜}

/-- The reciprocal has the correct value at `x` even when `u` has a zero or a pole there. -/
theorem MMeromorphicNFAt.inv (hu : MMeromorphicNFAt 𝕜 u x) : MMeromorphicNFAt 𝕜 u⁻¹ x :=
  MeromorphicNFAt.inv hu

/-- A reciprocal stays in normal form on the same set, including at zeros and poles. -/
theorem MMeromorphicNFOn.inv (hu : MMeromorphicNFOn 𝕜 u s) : MMeromorphicNFOn 𝕜 u⁻¹ s :=
  fun x hx ↦ (hu x hx).inv

/-- Pointwise inversion preserves global normal form with the convention `0⁻¹ = 0`. -/
theorem MMeromorphicNF.inv (hu : MMeromorphicNF 𝕜 u) : MMeromorphicNF 𝕜 u⁻¹ := fun x ↦ (hu x).inv

/-- An integer power preserves normal form at `x`, including for negative exponents. -/
theorem MMeromorphicNFAt.zpow (hu : MMeromorphicNFAt 𝕜 u x) (n : ℤ) :
    MMeromorphicNFAt 𝕜 (u ^ n) x := MeromorphicNFAt.zpow (n := n) hu

/-- Integer powers preserve normal form on a set. -/
theorem MMeromorphicNFOn.zpow (hu : MMeromorphicNFOn 𝕜 u s) (n : ℤ) :
    MMeromorphicNFOn 𝕜 (u ^ n) s := fun x hx ↦ (hu x hx).zpow n

/-- Pointwise integer powers of a scalar function in normal form stay in normal form. -/
theorem MMeromorphicNF.zpow (hu : MMeromorphicNF 𝕜 u) (n : ℤ) : MMeromorphicNF 𝕜 (u ^ n) :=
  fun x ↦ (hu x).zpow n

/-- Use the natural power directly when the exponent is a natural number. -/
theorem MMeromorphicNFAt.pow (hu : MMeromorphicNFAt 𝕜 u x) (n : ℕ) :
    MMeromorphicNFAt 𝕜 (u ^ n) x := by simpa only [zpow_natCast] using hu.zpow (n : ℤ)

/-- Natural powers preserve normal form on a set. -/
theorem MMeromorphicNFOn.pow (hu : MMeromorphicNFOn 𝕜 u s) (n : ℕ) :
    MMeromorphicNFOn 𝕜 (u ^ n) s := fun x hx ↦ (hu x hx).pow n

/-- All pointwise natural powers preserve global normal form. -/
theorem MMeromorphicNF.pow (hu : MMeromorphicNF 𝕜 u) (n : ℕ) : MMeromorphicNF 𝕜 (u ^ n) :=
  fun x ↦ (hu x).pow n
