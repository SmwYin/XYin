/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic
public import XYin.ForMathlib.Analysis.Meromorphic.Germ.NormalForm

/-!
# Canonical representatives on the upper half-plane

The maps `MeromorphicField.ofMeromorphic` and `MeromorphicField.toFun` pass between
meromorphic functions on `ℍ` and their germs. The round trip through the germ returns
the original function at every point where it is already in normal form.
-/

@[expose] public section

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
  exact (meromorphicNFAt_congr ((eventuallyEq_coe_comp_ofComplex hz).fun_comp
    (toNF a))).mpr (meromorphicNFOn_toNF a hz)

/-- The canonical representative satisfies the manifold normal-form predicate. -/
theorem mmeromorphicNF_toFun (a : MeromorphicField) : MMeromorphicNF ℂ (toFun a) :=
  mmeromorphicNF_iff.mpr (meromorphicNFOn_toFun a)

/-- A meromorphic function on `ℍ` determines its codiscrete germ. Values at isolated points
need not be preserved by the canonical representative unless the input has normal form. -/
noncomputable def ofMeromorphic (f : ℍ → ℂ) (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet) :
    MeromorphicField :=
  toGermRingHom ⟨f ∘ ofComplex, hf⟩

/-- A normal-form function is the canonical representative of its codiscrete germ. -/
@[simp]
theorem toFun_ofMeromorphic {f : ℍ → ℂ} (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) :
    toFun (ofMeromorphic f hf.meromorphicOn) = f := by
  funext τ
  simpa [toFun] using
    (eqOn_toNF_of_meromorphicNFOn isOpen_upperHalfPlaneSet.preperfect
      (a := ofMeromorphic f hf.meromorphicOn) hf rfl τ.im_pos).symm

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
    MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet ↔ ∃ a : MeromorphicField, toFun a = f := by
  refine ⟨fun hf ↦ ⟨ofMeromorphic f hf.meromorphicOn, toFun_ofMeromorphic hf⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact meromorphicNFOn_toFun a

/-- A holomorphic function on `ℍ` defines a canonical element of the meromorphic field. -/
noncomputable def ofHolomorphic (f : ℍ → ℂ) (hf : MDiff f) : MeromorphicField :=
  ofMeromorphic f hf.meromorphicNFOn_comp_ofComplex.meromorphicOn

/-- The canonical representative of a holomorphic function is the original function. -/
@[simp]
theorem toFun_ofHolomorphic (f : ℍ → ℂ) (hf : MDiff f) : toFun (ofHolomorphic f hf) = f :=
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
    ofMeromorphic (toFun a) (meromorphicNFOn_toFun a).meromorphicOn = a :=
  toFun_injective (toFun_ofMeromorphic (meromorphicNFOn_toFun a))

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

/-- The zero function represents the additive identity. -/
theorem ofMeromorphic_zero : ofMeromorphic 0 (MeromorphicOn.const 0) = 0 := rfl

/-- The constant function `1` represents the multiplicative identity. -/
theorem ofMeromorphic_one : ofMeromorphic 1 (MeromorphicOn.const 1) = 1 := rfl

/-- Taking the germ of a constant realizes the scalar embedding. -/
theorem ofMeromorphic_const (c : ℂ) :
    ofMeromorphic (fun _ ↦ c) (MeromorphicOn.const c) = algebraMap ℂ MeromorphicField c :=
  rfl

variable (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet)
  (hg : MeromorphicOn (g ∘ ofComplex) upperHalfPlaneSet)
include hf hg

/-- A pointwise sum represents the sum of the germs, including when poles cancel. -/
theorem ofMeromorphic_add :
    ofMeromorphic (f + g) (hf.add hg) = ofMeromorphic f hf + ofMeromorphic g hg :=
  rfl

/-- The germ of a difference is the difference of the germs. -/
theorem ofMeromorphic_sub :
    ofMeromorphic (f - g) (hf.sub hg) = ofMeromorphic f hf - ofMeromorphic g hg :=
  rfl

/-- A pointwise product represents the product of the germs even at a common zero and pole. -/
theorem ofMeromorphic_mul :
    ofMeromorphic (f * g) (hf.mul hg) = ofMeromorphic f hf * ofMeromorphic g hg :=
  rfl

/-- Pointwise division represents field division with the convention `0⁻¹ = 0`. -/
theorem ofMeromorphic_div :
    ofMeromorphic (f / g) (hf.div hg) = ofMeromorphic f hf / ofMeromorphic g hg :=
  rfl

omit hg in
/-- The negative function represents the additive inverse germ. -/
theorem ofMeromorphic_neg : ofMeromorphic (-f) hf.neg = -ofMeromorphic f hf := rfl

omit hg in
/-- The pointwise reciprocal represents the inverse germ, including for the zero germ. -/
theorem ofMeromorphic_inv : ofMeromorphic f⁻¹ hf.inv = (ofMeromorphic f hf)⁻¹ := rfl

end ofMeromorphic

/-!
### Canonical representatives of field operations

Canonical representatives are compatible with negation, inversion and constants. For the other
field operations they agree with the pointwise operation away from a discrete subset of `ℍ`, but
not necessarily at poles.
-/

/-- The zero germ has the identically zero canonical representative. -/
@[simp]
theorem toFun_zero : toFun (0 : MeromorphicField) = 0 :=
  toFun_ofMeromorphic (f := 0) (analyticOnNhd_const (v := (0 : ℂ))).meromorphicNFOn

/-- The unit germ has the constant representative `1` at every point. -/
@[simp]
theorem toFun_one : toFun (1 : MeromorphicField) = 1 :=
  toFun_ofMeromorphic (f := 1) (analyticOnNhd_const (v := (1 : ℂ))).meromorphicNFOn

/-- The canonical representative of a constant is the constant function. -/
@[simp]
theorem toFun_algebraMap_complex (c : ℂ) : toFun (algebraMap ℂ MeromorphicField c) = fun _ ↦ c :=
  toFun_ofMeromorphic (f := fun _ ↦ c) (analyticOnNhd_const (v := c)).meromorphicNFOn

/-- Negation preserves the canonical value even at a pole. -/
@[simp]
theorem toFun_neg (a : MeromorphicField) : toFun (-a) = -toFun a := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_neg]
  exact toFun_ofMeromorphic (f := -toFun a) (meromorphicNFOn_toFun a).neg

/-- The canonical sum agrees with the pointwise sum away from a discrete subset of `ℍ`. -/
theorem toFun_add_eventuallyEq (a b : MeromorphicField) :
    toFun (a + b) =ᶠ[codiscrete ℍ] toFun a + toFun b := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_toFun b, ← ofMeromorphic_add]
  exact toFun_eventuallyEq _

/-- Subtract canonical representatives pointwise up to a codiscrete equality. -/
theorem toFun_sub_eventuallyEq (a b : MeromorphicField) :
    toFun (a - b) =ᶠ[codiscrete ℍ] toFun a - toFun b := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_toFun b, ← ofMeromorphic_sub]
  exact toFun_eventuallyEq _

/-- A zero can cancel a pole, so pointwise multiplication gives codiscrete agreement. -/
theorem toFun_mul_eventuallyEq (a b : MeromorphicField) :
    toFun (a * b) =ᶠ[codiscrete ℍ] toFun a * toFun b := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_toFun b, ← ofMeromorphic_mul]
  exact toFun_eventuallyEq _

/-- Canonical quotients agree with pointwise division off a discrete exceptional set. -/
theorem toFun_div_eventuallyEq (a b : MeromorphicField) :
    toFun (a / b) =ᶠ[codiscrete ℍ] toFun a / toFun b := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_toFun b, ← ofMeromorphic_div]
  exact toFun_eventuallyEq _

/-- Pointwise inversion preserves the normal-form convention at both zeros and poles. -/
@[simp]
theorem toFun_inv (a : MeromorphicField) : toFun a⁻¹ = (toFun a)⁻¹ := by
  conv_lhs => rw [← ofMeromorphic_toFun a, ← ofMeromorphic_inv]
  exact toFun_ofMeromorphic (f := (toFun a)⁻¹) (meromorphicNFOn_inv.mpr (meromorphicNFOn_toFun a))

end MeromorphicField

end UpperHalfPlane
