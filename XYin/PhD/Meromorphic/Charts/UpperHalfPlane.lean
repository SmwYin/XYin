/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import XYin.PhD.Meromorphic.Charts.Basic

/-!
# Chart meromorphy on the upper half-plane

On `ℍ`, the inverse preferred chart is `UpperHalfPlane.ofComplex`. Thus the chart predicates
recover the existing one-variable predicates on `upperHalfPlaneSet`. These definitions concern
complex dimension one; local analytic fractions are a separate extension to higher dimensions.
-/

open UpperHalfPlane Filter
open scoped Manifold Topology

namespace UpperHalfPlane

/-- The preferred chart of `ℍ` is the inclusion into `ℂ`. -/
theorem chartAt_eq (τ : ℍ) : chartAt ℂ τ = isOpenEmbedding_coe.toOpenPartialHomeomorph _ := rfl

/-- The inverse of the preferred chart of `ℍ` is `ofComplex`. -/
theorem chartAt_symm_eq_ofComplex (τ : ℍ) : (chartAt ℂ τ).symm = ofComplex := rfl

theorem extChartAt_symm_eq_ofComplex (τ : ℍ) : ⇑(extChartAt 𝓘(ℂ) τ).symm = ofComplex := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, chartAt_symm_eq_ofComplex,
    Function.comp_id]

theorem extChartAt_apply_eq_coe (τ : ℍ) : extChartAt 𝓘(ℂ) τ τ = (τ : ℂ) := by
  rw [extChartAt_coe]
  rfl

variable {f : ℍ → ℂ} {τ : ℍ}

theorem mmeromorphicAt_iff : MMeromorphicAt f τ ↔ MeromorphicAt (f ∘ ofComplex) τ := by
  rw [MMeromorphicAt, extChartAt_symm_eq_ofComplex, extChartAt_apply_eq_coe]

theorem mmeromorphicNFAt_iff : MMeromorphicNFAt f τ ↔ MeromorphicNFAt (f ∘ ofComplex) τ := by
  rw [MMeromorphicNFAt, extChartAt_symm_eq_ofComplex, extChartAt_apply_eq_coe]

theorem mmeromorphicOrderAt_eq :
    mmeromorphicOrderAt f τ = meromorphicOrderAt (f ∘ ofComplex) τ := by
  rw [mmeromorphicOrderAt, extChartAt_symm_eq_ofComplex, extChartAt_apply_eq_coe]

/-- The analogue of `mdifferentiable_iff` for meromorphy in normal form. -/
theorem mmeromorphicNF_iff :
    MMeromorphicNF f ↔ MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet :=
  ⟨fun h z hz ↦ mmeromorphicNFAt_iff.1 (h ⟨z, hz⟩),
    fun h τ ↦ mmeromorphicNFAt_iff.2 (h τ.im_pos)⟩

theorem mmeromorphic_iff : MMeromorphic f ↔ MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet :=
  ⟨fun h z hz ↦ mmeromorphicAt_iff.1 (h ⟨z, hz⟩),
    fun h τ ↦ mmeromorphicAt_iff.2 (h τ τ.im_pos)⟩

/-- On a subset of `ℍ`, the chart predicate agrees with meromorphy on its image in `ℂ`. -/
theorem mmeromorphicOn_iff {s : Set ℍ} :
    MMeromorphicOn f s ↔ MeromorphicOn (f ∘ ofComplex) ((↑) '' s) := by
  constructor
  · rintro h z ⟨τ, hτ, rfl⟩
    exact mmeromorphicAt_iff.mp (h τ hτ)
  · intro h τ hτ
    exact mmeromorphicAt_iff.mpr (h τ ⟨τ, hτ, rfl⟩)

/-- Normal form on a subset of `ℍ` agrees with normal form on its image in `ℂ`. -/
theorem mmeromorphicNFOn_iff {s : Set ℍ} :
    MMeromorphicNFOn f s ↔ MeromorphicNFOn (f ∘ ofComplex) ((↑) '' s) := by
  constructor
  · rintro h z ⟨τ, hτ, rfl⟩
    exact mmeromorphicNFAt_iff.mp (h τ hτ)
  · intro h τ hτ
    exact mmeromorphicNFAt_iff.mpr (h ⟨τ, hτ, rfl⟩)

/-- Holomorphic functions on `ℍ` are meromorphic in normal form. -/
theorem _root_.MDifferentiable.mmeromorphicNF (hf : MDiff f) : MMeromorphicNF f := by
  rw [mmeromorphicNF_iff]
  intro z hz
  exact ((mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet z hz).meromorphicNFAt

/-- A function on `ℍ` is holomorphic iff it is meromorphic in normal form without poles. -/
theorem mdifferentiable_iff_mmeromorphicNF :
    MDiff f ↔ MMeromorphicNF f ∧ ∀ τ : ℍ, 0 ≤ mmeromorphicOrderAt f τ := by
  refine ⟨fun hf ↦ ⟨hf.mmeromorphicNF, fun τ ↦ ?_⟩, fun ⟨hNF, hord⟩ τ ↦ ?_⟩
  · rw [mmeromorphicOrderAt_eq,
      (mmeromorphicNFAt_iff.1 (hf.mmeromorphicNF τ)).meromorphicOrderAt_nonneg_iff_analyticAt]
    exact (mdifferentiable_iff.1 hf).analyticOnNhd isOpen_upperHalfPlaneSet τ τ.im_pos
  · rw [mdifferentiableAt_iff]
    refine ((mmeromorphicNFAt_iff.1 (hNF τ)).meromorphicOrderAt_nonneg_iff_analyticAt.1
      ?_).differentiableAt
    rw [← mmeromorphicOrderAt_eq]
    exact hord τ

end UpperHalfPlane
