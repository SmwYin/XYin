/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import XYin.PhD.Meromorphic.Germ.Divisor
import XYin.PhD.Meromorphic.Germ.NormalForm

/-!
# Canonical representatives on the upper half-plane
-/

open Filter Set Topology

open scoped Manifold

namespace UpperHalfPlane

instance instFactIsPreconnectedUpperHalfPlaneSet : Fact (IsPreconnected upperHalfPlaneSet) :=
  ⟨(convex_halfSpace_im_gt 0).isPreconnected⟩

instance instFactNontrivialUpperHalfPlaneSet : Fact upperHalfPlaneSet.Nontrivial := by
  refine ⟨Complex.I, by simp, 2 * Complex.I, by simp, ?_⟩
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- Punctured neighborhoods in `ℍ` correspond to punctured neighborhoods in `ℂ` under
`ofComplex`. -/
theorem eventually_nhdsNE_comp_ofComplex_iff {p : ℍ → Prop} {τ : ℍ} :
    (∀ᶠ z in 𝓝[≠] (τ : ℂ), p (ofComplex z)) ↔ ∀ᶠ w in 𝓝[≠] τ, p w := by
  have h := isOpenEmbedding_coe.map_nhdsWithin_preimage_eq {(τ : ℂ)}ᶜ τ
  rw [show ((↑) : ℍ → ℂ) ⁻¹' {(τ : ℂ)}ᶜ = {τ}ᶜ by ext; simp] at h
  rw [← h, eventually_map]
  simp only [ofComplex_apply]

/-- The filter `codiscreteWithin upperHalfPlaneSet` on `ℂ` corresponds to the filter
`codiscrete ℍ` under `ofComplex`. -/
theorem eventually_codiscreteWithin_comp_ofComplex_iff {p : ℍ → Prop} :
    (∀ᶠ z in codiscreteWithin upperHalfPlaneSet, p (ofComplex z)) ↔
      ∀ᶠ τ in codiscrete ℍ, p τ := by
  rw [eventually_codiscreteWithin_iff_forall_eventually_nhdsNE isOpen_upperHalfPlaneSet,
    Filter.eventually_codiscrete_iff_forall_eventually_nhdsNE]
  refine ⟨fun h τ ↦ eventually_nhdsNE_comp_ofComplex_iff.1 (h τ τ.im_pos), fun h z hz ↦ ?_⟩
  simpa using eventually_nhdsNE_comp_ofComplex_iff.2 (h ⟨z, hz⟩)

/-- Two functions on `ℍ` in meromorphic normal form which agree on a punctured neighborhood of a
point agree at that point. -/
theorem apply_eq_of_eventuallyEq_nhdsNE {f g : ℍ → ℂ} {τ : ℍ}
    (hf : MeromorphicNFAt (f ∘ ofComplex) τ) (hg : MeromorphicNFAt (g ∘ ofComplex) τ)
    (h : ∀ᶠ w in 𝓝[≠] τ, f w = g w) : f τ = g τ := by
  have h' : f ∘ ofComplex =ᶠ[𝓝[≠] (τ : ℂ)] g ∘ ofComplex :=
    eventually_nhdsNE_comp_ofComplex_iff.2 h
  simpa using ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).1 h').eq_of_nhds

/-- A holomorphic function on `ℍ` has meromorphic normal form. -/
theorem _root_.MDifferentiable.meromorphicNFOn_comp_ofComplex {f : ℍ → ℂ} (hf : MDiff f) :
    MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet :=
  ((mdifferentiable_iff.1 hf).analyticOnNhd isOpen_upperHalfPlaneSet).meromorphicNFOn

/-- The field of meromorphic functions on the upper half-plane, modulo agreement away from
discrete sets. Its representatives use the canonical meromorphic normal form. -/
noncomputable abbrev MeromorphicField := MeromorphicOn.germRing ℂ upperHalfPlaneSet

namespace MeromorphicField

open MeromorphicOn MeromorphicOn.GermRing

/-- The canonical normal-form representative of a meromorphic field element on `ℍ`. -/
noncomputable def toFun (a : MeromorphicField) : ℍ → ℂ := fun τ ↦ toNF a τ

/-- The canonical representative has meromorphic normal form on the upper half-plane. -/
theorem meromorphicNFOn_toFun (a : MeromorphicField) :
    MeromorphicNFOn (toFun a ∘ ofComplex) upperHalfPlaneSet := by
  intro z hz
  apply (meromorphicNFAt_congr ?_).1 (meromorphicNFOn_toNF a hz)
  filter_upwards [eventuallyEq_coe_comp_ofComplex hz] with w hw
  exact congrArg (toNF a) hw.symm

/-- A meromorphic function on `ℍ` determines its codiscrete germ. Values at isolated points
need not be preserved by the canonical representative unless the input has normal form. -/
noncomputable def ofMeromorphic (f : ℍ → ℂ)
    (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet) : MeromorphicField :=
  toGermRingHom ⟨f ∘ ofComplex, hf⟩

/-- A normal-form function is the canonical representative of its codiscrete germ. -/
@[simp]
theorem toFun_ofMeromorphic {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) :
    toFun (ofMeromorphic f hf.meromorphicOn) = f := by
  funext τ
  have h := eqOn_toNF_of_meromorphicNFOn isOpen_upperHalfPlaneSet
    (a := ofMeromorphic f hf.meromorphicOn) hf rfl τ.im_pos
  simpa [toFun] using h.symm

/-- Canonical representatives distinguish elements of the meromorphic field. -/
theorem toFun_injective : Function.Injective toFun := by
  intro a b hab
  apply Subtype.ext
  rw [← coe_toNF a, ← coe_toNF b, Germ.coe_eq]
  filter_upwards [self_mem_codiscreteWithin upperHalfPlaneSet] with z hz
  exact congrFun hab ⟨z, hz⟩

/-- A map into the meromorphic field is injective if its canonical representatives are given
by an injective map. -/
theorem injective_of_toFun_eq {α : Type*} {F : α → MeromorphicField} {f : α → ℍ → ℂ}
    (hf : Function.Injective f) (hF : ∀ a, toFun (F a) = f a) : Function.Injective F :=
  fun a b h ↦ hf (by rw [← hF, ← hF, h])

/-- A function on `ℍ` has meromorphic normal form exactly when it is the canonical
representative of an element of the meromorphic field. -/
theorem meromorphicNFOn_iff_exists (f : ℍ → ℂ) :
    MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet ↔
      ∃ a : MeromorphicField, toFun a = f := by
  constructor
  · intro hf
    exact ⟨ofMeromorphic f hf.meromorphicOn, toFun_ofMeromorphic hf⟩
  · rintro ⟨a, rfl⟩
    exact meromorphicNFOn_toFun a

/-- A holomorphic function on `ℍ` defines a canonical element of the meromorphic field. -/
noncomputable def ofHolomorphic (f : ℍ → ℂ) (hf : MDiff f) : MeromorphicField :=
  ofMeromorphic f hf.meromorphicNFOn_comp_ofComplex.meromorphicOn

/-- The canonical representative of a holomorphic function is the original function. -/
@[simp]
theorem toFun_ofHolomorphic (f : ℍ → ℂ) (hf : MDiff f) :
    toFun (ofHolomorphic f hf) = f :=
  toFun_ofMeromorphic hf.meromorphicNFOn_comp_ofComplex

/-!
### `ofMeromorphic` and the field operations

`ofMeromorphic` is compatible with the pointwise operations on functions, and two functions
define the same element iff they agree away from a discrete subset of `ℍ`.
-/

section ofMeromorphic

variable {f g : ℍ → ℂ}

/-- The germ underlying `ofMeromorphic f hf` is the germ of `f ∘ ofComplex`. -/
theorem coe_ofMeromorphic (f : ℍ → ℂ) (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet) :
    ((ofMeromorphic f hf : MeromorphicField) : Germ (codiscreteWithin upperHalfPlaneSet) ℂ) =
      ((f ∘ ofComplex : ℂ → ℂ) : Germ (codiscreteWithin upperHalfPlaneSet) ℂ) :=
  rfl

/-- Two meromorphic functions define the same element of the meromorphic field iff they agree
away from a discrete subset of `ℍ`. -/
theorem ofMeromorphic_eq_iff (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet)
    (hg : MeromorphicOn (g ∘ ofComplex) upperHalfPlaneSet) :
    ofMeromorphic f hf = ofMeromorphic g hg ↔ f =ᶠ[codiscrete ℍ] g := by
  rw [Subtype.ext_iff, coe_ofMeromorphic, coe_ofMeromorphic, Germ.coe_eq]
  exact eventually_codiscreteWithin_comp_ofComplex_iff (p := fun τ ↦ f τ = g τ)

/-- Meromorphic functions which agree away from a discrete subset of `ℍ` define the same
element of the meromorphic field. -/
theorem ofMeromorphic_eq_of_eventuallyEq (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet)
    (hg : MeromorphicOn (g ∘ ofComplex) upperHalfPlaneSet) (h : f =ᶠ[codiscrete ℍ] g) :
    ofMeromorphic f hf = ofMeromorphic g hg :=
  (ofMeromorphic_eq_iff hf hg).2 h

/-- Every element of the meromorphic field is defined by its canonical representative. -/
@[simp]
theorem ofMeromorphic_toFun (a : MeromorphicField) :
    ofMeromorphic (toFun a) (meromorphicNFOn_toFun a).meromorphicOn = a := by
  apply Subtype.ext
  rw [coe_ofMeromorphic, ← coe_toNF a, Germ.coe_eq]
  filter_upwards [self_mem_codiscreteWithin upperHalfPlaneSet] with z hz
  simp [toFun, ofComplex_apply_of_im_pos hz]

/-- The canonical representative of `ofMeromorphic f hf` agrees with `f` away from a discrete
subset of `ℍ`. -/
theorem toFun_eventuallyEq (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet) :
    toFun (ofMeromorphic f hf) =ᶠ[codiscrete ℍ] f :=
  (ofMeromorphic_eq_iff _ hf).1 (ofMeromorphic_toFun _)

/-- Two elements of the meromorphic field are equal iff their canonical representatives agree
away from a discrete subset of `ℍ`. -/
theorem eq_iff_toFun_eventuallyEq {a b : MeromorphicField} :
    a = b ↔ toFun a =ᶠ[codiscrete ℍ] toFun b := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_toFun b]
  exact ofMeromorphic_eq_iff _ _

/-- Two functions on `ℍ` in meromorphic normal form which agree away from a discrete subset of
`ℍ` are equal. -/
theorem _root_.UpperHalfPlane.eq_of_meromorphicNFOn_of_eventuallyEq
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet)
    (hg : MeromorphicNFOn (g ∘ ofComplex) upperHalfPlaneSet) (h : f =ᶠ[codiscrete ℍ] g) :
    f = g := by
  rw [← toFun_ofMeromorphic hf, ← toFun_ofMeromorphic hg, (ofMeromorphic_eq_iff _ _).2 h]

theorem ofMeromorphic_zero : ofMeromorphic 0 (MeromorphicOn.const 0) = 0 :=
  rfl

theorem ofMeromorphic_one : ofMeromorphic 1 (MeromorphicOn.const 1) = 1 :=
  rfl

theorem ofMeromorphic_const (c : ℂ) :
    ofMeromorphic (fun _ ↦ c) (MeromorphicOn.const c) = algebraMap ℂ MeromorphicField c :=
  rfl

variable (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet)
  (hg : MeromorphicOn (g ∘ ofComplex) upperHalfPlaneSet)
include hf hg

theorem ofMeromorphic_add :
    ofMeromorphic (f + g) (hf.add hg) = ofMeromorphic f hf + ofMeromorphic g hg :=
  rfl

theorem ofMeromorphic_sub :
    ofMeromorphic (f - g) (hf.sub hg) = ofMeromorphic f hf - ofMeromorphic g hg :=
  rfl

theorem ofMeromorphic_mul :
    ofMeromorphic (f * g) (hf.mul hg) = ofMeromorphic f hf * ofMeromorphic g hg :=
  rfl

theorem ofMeromorphic_div :
    ofMeromorphic (f / g) (hf.div hg) = ofMeromorphic f hf / ofMeromorphic g hg :=
  rfl

omit hg in
theorem ofMeromorphic_neg : ofMeromorphic (-f) hf.neg = -ofMeromorphic f hf :=
  rfl

omit hg in
theorem ofMeromorphic_inv : ofMeromorphic f⁻¹ hf.inv = (ofMeromorphic f hf)⁻¹ :=
  rfl

end ofMeromorphic

/-!
### Canonical representatives of field operations

Canonical representatives are compatible with negation, inversion and constants. For the other
field operations they agree with the pointwise operation away from a discrete subset of `ℍ`, but
not necessarily at poles.
-/

@[simp]
theorem toFun_zero : toFun (0 : MeromorphicField) = 0 :=
  toFun_ofMeromorphic (f := 0) (analyticOnNhd_const (v := (0 : ℂ))).meromorphicNFOn

@[simp]
theorem toFun_one : toFun (1 : MeromorphicField) = 1 :=
  toFun_ofMeromorphic (f := 1) (analyticOnNhd_const (v := (1 : ℂ))).meromorphicNFOn

/-- The canonical representative of a constant is the constant function. -/
@[simp]
theorem toFun_algebraMap_complex (c : ℂ) :
    toFun (algebraMap ℂ MeromorphicField c) = fun _ ↦ c :=
  toFun_ofMeromorphic (f := fun _ ↦ c) (analyticOnNhd_const (v := c)).meromorphicNFOn

@[simp]
theorem toFun_neg (a : MeromorphicField) : toFun (-a) = -toFun a := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_neg]
  exact toFun_ofMeromorphic (f := -toFun a) (meromorphicNFOn_toFun a).neg

theorem toFun_add_eventuallyEq (a b : MeromorphicField) :
    toFun (a + b) =ᶠ[codiscrete ℍ] toFun a + toFun b := by
  have ha := (meromorphicNFOn_toFun a).meromorphicOn
  have hb := (meromorphicNFOn_toFun b).meromorphicOn
  have h := toFun_eventuallyEq (f := toFun a + toFun b) (ha.add hb)
  rwa [ofMeromorphic_add ha hb, ofMeromorphic_toFun, ofMeromorphic_toFun] at h

theorem toFun_sub_eventuallyEq (a b : MeromorphicField) :
    toFun (a - b) =ᶠ[codiscrete ℍ] toFun a - toFun b := by
  have ha := (meromorphicNFOn_toFun a).meromorphicOn
  have hb := (meromorphicNFOn_toFun b).meromorphicOn
  have h := toFun_eventuallyEq (f := toFun a - toFun b) (ha.sub hb)
  rwa [ofMeromorphic_sub ha hb, ofMeromorphic_toFun, ofMeromorphic_toFun] at h

theorem toFun_mul_eventuallyEq (a b : MeromorphicField) :
    toFun (a * b) =ᶠ[codiscrete ℍ] toFun a * toFun b := by
  have ha := (meromorphicNFOn_toFun a).meromorphicOn
  have hb := (meromorphicNFOn_toFun b).meromorphicOn
  have h := toFun_eventuallyEq (f := toFun a * toFun b) (ha.mul hb)
  rwa [ofMeromorphic_mul ha hb, ofMeromorphic_toFun, ofMeromorphic_toFun] at h

theorem toFun_div_eventuallyEq (a b : MeromorphicField) :
    toFun (a / b) =ᶠ[codiscrete ℍ] toFun a / toFun b := by
  have ha := (meromorphicNFOn_toFun a).meromorphicOn
  have hb := (meromorphicNFOn_toFun b).meromorphicOn
  have h := toFun_eventuallyEq (f := toFun a / toFun b) (ha.div hb)
  rwa [ofMeromorphic_div ha hb, ofMeromorphic_toFun, ofMeromorphic_toFun] at h

@[simp]
theorem toFun_inv (a : MeromorphicField) : toFun a⁻¹ = (toFun a)⁻¹ := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_inv]
  exact toFun_ofMeromorphic (f := (toFun a)⁻¹) (meromorphicNFOn_inv.2 (meromorphicNFOn_toFun a))

end MeromorphicField

end UpperHalfPlane
