/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

public import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.MeromorphicField
public import XYin.ForMathlib.NumberTheory.ModularFunctions.NormalFormSlash

/-!
# Holomorphic functions and the modular group action on meromorphic functions

Holomorphic functions on the upper half-plane form a subring of the pointwise function ring
and embed in the field of meromorphic germs. Precomposition by `SL₂(ℤ)` descends to an
automorphism of this field because its action preserves punctured neighborhoods.

## Main definitions and results

* `UpperHalfPlane.HolomorphicFunction`: holomorphic functions on `ℍ`, a `ℂ`-algebra and a domain.
* `UpperHalfPlane.MeromorphicField.holomorphicToMeromorphic`: the embedding into the meromorphic
  field.
* `UpperHalfPlane.MeromorphicField.precomp δ`: precomposition by `δ ∈ SL₂(ℤ)`, a ring
  automorphism of the meromorphic field, with `toFun_precomp`, `precomp_one` and `precomp_mul`.
-/

public section

open Function MatrixGroups
open scoped Manifold

noncomputable section

namespace UpperHalfPlane

/-- The subring of holomorphic functions on the upper half-plane. -/
@[expose]
def holomorphicFunctions : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := fun hf hg ↦ hf.add hg
  neg_mem' := fun hf ↦ hf.neg
  mul_mem' := fun hf hg ↦ hf.mul hg

/-- A holomorphic function on the upper half-plane. -/
abbrev HolomorphicFunction := holomorphicFunctions

/-- Holomorphic functions are determined by their values. -/
@[ext]
theorem HolomorphicFunction.ext {f g : HolomorphicFunction} (h : ∀ τ, f.1 τ = g.1 τ) : f = g :=
  Subtype.ext (funext h)

/-- The embedding of constants into the holomorphic functions. -/
@[expose]
def HolomorphicFunction.constRingHom : ℂ →+* HolomorphicFunction where
  toFun z := ⟨fun _ ↦ z, mdifferentiable_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Holomorphic functions form a `ℂ`-algebra, with constants acting by multiplication. -/
instance : Algebra ℂ HolomorphicFunction := HolomorphicFunction.constRingHom.toAlgebra

/-- The algebra map from `ℂ` sends a scalar to the constant function. -/
@[simp]
theorem HolomorphicFunction.coe_algebraMap (c : ℂ) :
    ((algebraMap ℂ HolomorphicFunction c : HolomorphicFunction) : ℍ → ℂ) = fun _ ↦ c :=
  rfl

namespace MeromorphicField

/-- Holomorphic functions embed in the field of meromorphic germs. -/
@[expose]
def holomorphicToMeromorphic : HolomorphicFunction →+* MeromorphicField where
  toFun f := MeromorphicField.ofHolomorphic f f.property
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The canonical representative of a holomorphic germ is its original function. -/
@[simp]
theorem toFun_holomorphicToMeromorphic (f : HolomorphicFunction) :
    MeromorphicField.toFun (holomorphicToMeromorphic f) = f :=
  MeromorphicField.toFun_ofHolomorphic f f.property

/-- A holomorphic function is determined by its meromorphic germ. -/
theorem holomorphicToMeromorphic_injective : Function.Injective holomorphicToMeromorphic :=
  injective_of_toFun_eq Subtype.val_injective toFun_holomorphicToMeromorphic

instance : Algebra HolomorphicFunction MeromorphicField := holomorphicToMeromorphic.toAlgebra

/-- The embedding of holomorphic functions preserves their values everywhere. -/
@[simp]
theorem toFun_algebraMap (f : HolomorphicFunction) :
    toFun (algebraMap HolomorphicFunction MeromorphicField f) = f :=
  toFun_holomorphicToMeromorphic f

/-- The embedding of a holomorphic function is the element defined by the function. -/
theorem algebraMap_eq_ofMeromorphic (f : HolomorphicFunction) :
    algebraMap HolomorphicFunction MeromorphicField f =
      ofMeromorphic f.1 f.2.meromorphicNFOn_comp_ofComplex.meromorphicOn :=
  rfl

instance : IsScalarTower ℂ HolomorphicFunction MeromorphicField :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Holomorphic functions on the connected upper half-plane form a domain. -/
instance : IsDomain HolomorphicFunction :=
  holomorphicToMeromorphic_injective.isDomain holomorphicToMeromorphic

/-- Precomposition by an integral matrix preserves meromorphy on the upper half-plane. -/
theorem meromorphicOn_comp_sl2_smul {f : ℍ → ℂ}
    (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet) (delta : SL(2, ℤ)) :
    MeromorphicOn ((fun τ ↦ f (delta • τ)) ∘ ofComplex) upperHalfPlaneSet :=
  mmeromorphic_iff.mp ((mmeromorphic_iff.mpr hf).comp_mdifferentiable (sl2_mdifferentiable delta))

private theorem eventuallyEq_comp_smul {f g : ℍ → ℂ} (δ : SL(2, ℤ))
    (h : f =ᶠ[Filter.codiscrete ℍ] g) :
    (fun τ : ℍ ↦ f (δ • τ)) =ᶠ[Filter.codiscrete ℍ] fun τ ↦ g (δ • τ) := by
  simpa only [← ModularForm.SL_slash, ModularForm.SL_slash_zero_eq] using
    slash_eventuallyEq_codiscrete 0 (δ : GL (Fin 2) ℝ) h

private def precompHom (δ : SL(2, ℤ)) : MeromorphicField →+* MeromorphicField where
  toFun a := ofMeromorphic (fun τ ↦ toFun a (δ • τ))
    (meromorphicOn_comp_sl2_smul (meromorphicNFOn_toFun a).meromorphicOn δ)
  map_one' := (ofMeromorphic_eq_iff _ (g := 1) (MeromorphicOn.const 1)).mpr (by
    simp only [toFun_one, Pi.one_apply]
    exact Filter.EventuallyEq.rfl)
  map_mul' a b := by
    rw [← ofMeromorphic_mul]
    exact (ofMeromorphic_eq_iff _ _).mpr (eventuallyEq_comp_smul δ (toFun_mul_eventuallyEq a b))
  map_zero' := (ofMeromorphic_eq_iff _ (g := 0) (MeromorphicOn.const 0)).mpr (by
    simp only [toFun_zero, Pi.zero_apply]
    exact Filter.EventuallyEq.rfl)
  map_add' a b := by
    rw [← ofMeromorphic_add]
    exact (ofMeromorphic_eq_iff _ _).mpr (eventuallyEq_comp_smul δ (toFun_add_eventuallyEq a b))

private theorem toFun_precompHom (δ : SL(2, ℤ)) (a : MeromorphicField) :
    toFun (precompHom δ a) = fun τ ↦ toFun a (δ • τ) :=
  toFun_ofMeromorphic (mmeromorphicNF_iff.mp
    ((mmeromorphicNF_toFun a).comp_mdifferentiable (sl2_mdifferentiable δ)))

private theorem precompHom_inv (δ : SL(2, ℤ)) (a : MeromorphicField) :
    precompHom δ⁻¹ (precompHom δ a) = a :=
  toFun_injective (by simp [toFun_precompHom])

/-- Precomposition of meromorphic germs by an element of `SL₂(ℤ)`. -/
def precomp (delta : SL(2, ℤ)) : MeromorphicField ≃+* MeromorphicField where
  __ := precompHom delta
  invFun := precompHom delta⁻¹
  left_inv := precompHom_inv delta
  right_inv a := by simpa using precompHom_inv delta⁻¹ a

/-- Precomposition of the element defined by a meromorphic function is defined by the
precomposed function. -/
theorem precomp_ofMeromorphic (delta : SL(2, ℤ)) {f : ℍ → ℂ}
    (hf : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet) :
    precomp delta (ofMeromorphic f hf) =
      ofMeromorphic (fun τ ↦ f (delta • τ)) (meromorphicOn_comp_sl2_smul hf delta) :=
  (ofMeromorphic_eq_iff _ _).mpr (eventuallyEq_comp_smul delta (toFun_eventuallyEq hf))

/-- Canonical representatives of precomposed elements are precomposed canonical
representatives. -/
@[simp]
theorem toFun_precomp (delta : SL(2, ℤ)) (a : MeromorphicField) :
    toFun (precomp delta a) = fun τ ↦ toFun a (delta • τ) :=
  toFun_precompHom delta a

/-- Precomposition by the identity matrix fixes every germ. -/
@[simp]
theorem precomp_one : precomp 1 = RingEquiv.refl MeromorphicField :=
  RingEquiv.ext fun a ↦ toFun_injective (by simp)

/-- Precomposition is a right action: precomposing by `δ₁ * δ₂` precomposes first by `δ₁` and
then by `δ₂`. -/
theorem precomp_mul (delta₁ delta₂ : SL(2, ℤ)) :
    precomp (delta₁ * delta₂) = (precomp delta₁).trans (precomp delta₂) :=
  RingEquiv.ext fun a ↦ toFun_injective (by simp [mul_smul])

/-- The inverse automorphism is precomposition by the inverse matrix. -/
theorem precomp_symm (delta : SL(2, ℤ)) : (precomp delta).symm = precomp delta⁻¹ :=
  RingEquiv.ext fun _ ↦ rfl

/-- Precomposition agrees with composition of holomorphic representatives. -/
@[simp]
theorem precomp_algebraMap (delta : SL(2, ℤ)) (f : HolomorphicFunction) :
    precomp delta (algebraMap HolomorphicFunction MeromorphicField f) =
      algebraMap HolomorphicFunction MeromorphicField
        ⟨fun τ ↦ f.1 (delta • τ), f.property.comp (sl2_mdifferentiable delta)⟩ :=
  precomp_ofMeromorphic delta _

/-- Precomposition of a holomorphic function which transforms into another one. -/
theorem precomp_algebraMap_eq_of_forall (delta : SL(2, ℤ)) (f g : HolomorphicFunction)
    (h : ∀ τ, f.1 (delta • τ) = g.1 τ) :
    precomp delta (algebraMap HolomorphicFunction MeromorphicField f) =
      algebraMap HolomorphicFunction MeromorphicField g := by
  rw [precomp_algebraMap]
  exact congrArg _ (HolomorphicFunction.ext h)

end MeromorphicField

end UpperHalfPlane
