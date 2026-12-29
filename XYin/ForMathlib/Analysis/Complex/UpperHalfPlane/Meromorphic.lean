/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Arithmetic
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Complex
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Normalization

/-!
# Meromorphy on the upper half-plane

The inverse chart of the upper half-plane is `UpperHalfPlane.ofComplex`. Meromorphy and
normal form on the original function therefore recover the corresponding one-variable
conditions. Positive-determinant Möbius transformations preserve both predicates and order.
-/

@[expose] public section

open Filter
open scoped Manifold Topology MatrixGroups

namespace UpperHalfPlane

/-- The preferred chart of `ℍ` is the inclusion into `ℂ`. -/
theorem chartAt_eq (τ : ℍ) : chartAt ℂ τ = isOpenEmbedding_coe.toOpenPartialHomeomorph _ := rfl

/-- The inverse of the preferred chart of `ℍ` is `ofComplex`. -/
theorem chartAt_symm_eq_ofComplex (τ : ℍ) : (chartAt ℂ τ).symm = ofComplex := rfl

/-- The extended chart uses the same inverse `ofComplex` as the preferred chart. -/
theorem extChartAt_symm_eq_ofComplex (τ : ℍ) : ⇑(extChartAt 𝓘(ℂ) τ).symm = ofComplex := rfl

/-- The extended chart sends its center to the underlying complex number. -/
theorem extChartAt_apply_eq_coe (τ : ℍ) : extChartAt 𝓘(ℂ) τ τ = (τ : ℂ) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℍ → E} {τ : ℍ}

/-- Meromorphy at `τ` can be tested in the ordinary complex coordinate. -/
theorem mmeromorphicAt_iff : MMeromorphicAt ℂ f τ ↔ MeromorphicAt (f ∘ ofComplex) (τ : ℂ) :=
  Iff.rfl

/-- The complex coordinate also preserves the prescribed normal-form value at `τ`. -/
theorem mmeromorphicNFAt_iff : MMeromorphicNFAt ℂ f τ ↔ MeromorphicNFAt (f ∘ ofComplex) (τ : ℂ) :=
  Iff.rfl

/-- Compute the order on `ℍ` using the complex coordinate centered at `τ`. -/
theorem mmeromorphicOrderAt_eq :
    mmeromorphicOrderAt ℂ f τ = meromorphicOrderAt (f ∘ ofComplex) (τ : ℂ) := rfl

/-- The analogue of `mdifferentiable_iff` for meromorphy in normal form. -/
theorem mmeromorphicNF_iff :
    MMeromorphicNF ℂ f ↔ MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet :=
  ⟨fun h z hz ↦ mmeromorphicNFAt_iff.1 (h ⟨z, hz⟩),
    fun h τ ↦ mmeromorphicNFAt_iff.2 (h τ.im_pos)⟩

/-- Global meromorphy on `ℍ` tests the extension only at points of positive imaginary part. -/
theorem mmeromorphic_iff : MMeromorphic ℂ f ↔ MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet :=
  ⟨fun h z hz ↦ mmeromorphicAt_iff.1 (h ⟨z, hz⟩),
    fun h τ ↦ mmeromorphicAt_iff.2 (h τ τ.im_pos)⟩

/-- On a subset of `ℍ`, the chart predicate agrees with meromorphy on its image in `ℂ`. -/
theorem mmeromorphicOn_iff {s : Set ℍ} :
    MMeromorphicOn ℂ f s ↔ MeromorphicOn (f ∘ ofComplex) ((↑) '' s) := by
  rw [MeromorphicOn, Set.forall_mem_image]
  rfl

/-- Normal form on a subset of `ℍ` agrees with normal form on its image in `ℂ`. -/
theorem mmeromorphicNFOn_iff {s : Set ℍ} :
    MMeromorphicNFOn ℂ f s ↔ MeromorphicNFOn (f ∘ ofComplex) ((↑) '' s) := by
  rw [MeromorphicNFOn, Set.forall_mem_image]
  rfl

/-- The two ways to normalise a meromorphic map agree on the upper half-plane. -/
theorem toMMeromorphicNF_apply (hf : MMeromorphic ℂ f) (τ : ℍ) :
    toMMeromorphicNF ℂ f τ = toMeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet τ :=
  (toMeromorphicNFOn_eq_toMeromorphicNFAt (mmeromorphic_iff.mp hf) τ.im_pos).symm

/-- A complex function on `ℍ` is holomorphic iff it is meromorphic in normal form without poles. -/
theorem mdifferentiable_iff_mmeromorphicNF {f : ℍ → ℂ} :
    MDiff f ↔ MMeromorphicNF ℂ f ∧ ∀ τ : ℍ, 0 ≤ mmeromorphicOrderAt ℂ f τ :=
  Complex.mdifferentiable_iff_mmeromorphicNF

/-- A holomorphic function on `ℍ` has normal form in the upper half-plane coordinate. -/
theorem _root_.MDifferentiable.meromorphicNFOn_comp_ofComplex {f : ℍ → ℂ} (hf : MDiff f) :
    MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet :=
  mmeromorphicNF_iff.mp hf.mmeromorphicNF

/-- Punctured neighbourhoods in `ℍ` correspond to punctured neighbourhoods in `ℂ`. -/
theorem eventually_nhdsNE_comp_ofComplex_iff {p : ℍ → Prop} {τ : ℍ} :
    (∀ᶠ z in 𝓝[≠] (τ : ℂ), p (ofComplex z)) ↔ ∀ᶠ w in 𝓝[≠] τ, p w := by
  have h := isOpenEmbedding_coe.map_nhdsWithin_preimage_eq {(τ : ℂ)}ᶜ τ
  rw [Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ isOpenEmbedding_coe.injective, Set.image_singleton] at h
  rw [← h, eventually_map]
  simp

/-- The codiscrete filters on the two models of the upper half-plane correspond. -/
theorem eventually_codiscreteWithin_comp_ofComplex_iff {p : ℍ → Prop} :
    (∀ᶠ z in codiscreteWithin upperHalfPlaneSet, p (ofComplex z)) ↔ ∀ᶠ τ in codiscrete ℍ, p τ := by
  rw [eventually_codiscreteWithin_iff_forall_eventually_nhdsNE,
    eventually_codiscrete_iff_forall_eventually_nhdsNE]
  constructor
  · intro h τ
    exact eventually_nhdsNE_comp_ofComplex_iff.mp
      (((isOpen_upperHalfPlaneSet.eventually_mem τ.im_pos).filter_mono nhdsWithin_le_nhds).mp
        (h τ τ.im_pos))
  · intro h z hz
    exact (eventually_nhdsNE_comp_ofComplex_iff.mpr (h ⟨z, hz⟩)).mono fun _ hw _ ↦ hw

/-- Two maps in normal form with the same punctured germ agree at the centre. -/
theorem apply_eq_of_eventuallyEq_nhdsNE (hf : MeromorphicNFAt (f ∘ ofComplex) τ)
    (hg : MeromorphicNFAt (g ∘ ofComplex) τ) (h : ∀ᶠ w in 𝓝[≠] τ, f w = g w) : f τ = g τ :=
  (((mmeromorphicNFAt_iff.mpr hf).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (mmeromorphicNFAt_iff.mpr hg)).mp h).eq_of_nhds

/-- Two maps in normal form agreeing off a discrete set agree everywhere. -/
theorem eq_of_meromorphicNFOn_of_eventuallyEq
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet)
    (hg : MeromorphicNFOn (g ∘ ofComplex) upperHalfPlaneSet) (h : f =ᶠ[codiscrete ℍ] g) : f = g :=
  (mmeromorphicNF_iff.mpr hf).eq_of_eventuallyEq (mmeromorphicNF_iff.mpr hg) h

variable {γ : GL (Fin 2) ℝ}

/-- A positive-determinant Möbius transformation preserves meromorphy. -/
theorem _root_.MMeromorphic.comp_smul (hf : MMeromorphic ℂ f) (hγ : 0 < γ.det.val) :
    MMeromorphic ℂ (fun τ : ℍ ↦ f (γ • τ)) :=
  hf.comp_mdifferentiable (mdifferentiable_smul hγ)

/-- A positive-determinant Möbius transformation preserves meromorphic normal form. -/
theorem _root_.MMeromorphicNF.comp_smul (hf : MMeromorphicNF ℂ f) (hγ : 0 < γ.det.val) :
    MMeromorphicNF ℂ (fun τ : ℍ ↦ f (γ • τ)) :=
  hf.comp_mdifferentiable (mdifferentiable_smul hγ)

/-- A positive-determinant Möbius transformation preserves the meromorphic order. -/
theorem mmeromorphicOrderAt_comp_smul (hγ : 0 < γ.det.val) (τ : ℍ) :
    mmeromorphicOrderAt ℂ (fun z : ℍ ↦ f (γ • z)) τ = mmeromorphicOrderAt ℂ f (γ • τ) := by
  let G z : ℂ := ↑(γ • ofComplex z)
  have he : (fun z : ℍ ↦ f (γ • z)) ∘ ofComplex = (f ∘ ofComplex) ∘ G := by
    funext z
    simp [G]
  rw [mmeromorphicOrderAt_eq, mmeromorphicOrderAt_eq, he,
    meromorphicOrderAt_comp_of_deriv_ne_zero (τ.analyticAt_smul hγ) (τ.deriv_smul_ne_zero hγ)]
  simp

end UpperHalfPlane
