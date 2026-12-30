/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.NumberTheory.ModularFunctions.Basic
public import XYin.ForMathlib.NumberTheory.ModularFunctions.FieldAction

/-!
# The field of modular functions

The field elements of modular functions for `Γ` form an additive subgroup of the meromorphic
function field on the upper half-plane, and form a subfield if `Γ` has determinants in `{±1}`.
We transport these structures to `ModularFunction Γ`.

Since canonical representatives take the value zero at poles, pointwise addition and
multiplication can destroy normal form. We define these operations on `ModularFunction Γ`
through the meromorphic field. The resulting sums and products agree with the pointwise
operations away from a discrete set. Negation and inversion agree pointwise everywhere.

## Main definitions and results

* `UpperHalfPlane.MeromorphicField.IsModular Γ a`: the canonical representative of `a` is
  invariant under `Γ` and has at most exponential growth at every cusp of `Γ`.
* `ModularFunction.ofMeromorphicField`: the modular function with a given field element.
* `ModularFunction.addSubgroup`, `ModularFunction.subring`, `ModularFunction.subfield`: the field
  elements of modular functions.
* `AddCommGroup`, `CommRing` and `Field` instances on `ModularFunction Γ`, and the ring
  homomorphism `ModularFunction.toMeromorphicFieldRingHom`.
* `ModularFunction.range_toMeromorphicField`: the field elements of modular functions for a
  group `Γ` with determinants in `{±1}` form the subfield `ModularFunction.subfield Γ`.
* `ModularFunction.precomp_toMeromorphicField`: field elements of modular functions are fixed by
  precomposition with integral elements of `Γ`.
* For `Γ` of determinant one, the `ℂ`-algebra structure on `ModularFunction Γ` and the algebra
  homomorphism `ModularFunction.toMeromorphicFieldAlgHom`.
-/

@[expose] public section

open Filter UpperHalfPlane Function
open scoped Topology Manifold MatrixGroups ModularForm

noncomputable section

namespace UpperHalfPlane

/-- A function in normal form which agrees away from a discrete set with a function invariant
under the weight-zero slash action of `γ` is itself invariant. -/
theorem slash_zero_eq_of_eventuallyEq_codiscrete {f g : ℍ → ℂ} {γ : GL (Fin 2) ℝ}
    (hf : MMeromorphicNF ℂ f) (hfg : f =ᶠ[codiscrete ℍ] g) (hg : g ∣[(0 : ℤ)] γ = g) :
    f ∣[(0 : ℤ)] γ = f :=
  (hf.slash_zero γ).eq_of_eventuallyEq hf
    ((slash_eventuallyEq_codiscrete 0 γ hfg).trans (hg.symm ▸ hfg.symm))

/-- Near infinity, a normal representative inherits exponential growth from a function
dominating its norm on punctured neighborhoods. -/
theorem IsOfExponentialGrowth.of_eventually_norm_le_nhdsNE {f g : ℍ → ℂ}
    (hg : IsOfExponentialGrowth g) (hf : ∀ᶠ τ in atImInfty, MMeromorphicNFAt ℂ f τ)
    (hfg : ∀ᶠ τ in atImInfty, ∀ᶠ z in 𝓝[≠] τ, ‖f z‖ ≤ ‖g z‖) : IsOfExponentialGrowth f := by
  obtain ⟨ρ, -, hb⟩ := isOfExponentialGrowth_iff_isBigO.1 hg
  obtain ⟨C, hC⟩ := hb.bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hC
  refine of_isBigO_exp (ρ := ρ) (Asymptotics.IsBigO.of_bound C ?_)
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop A), hf, hfg] with τ (hτ : A < τ.im) hfτ hfgτ
  -- At poles the representative is zero. At regular points pass to the limit.
  by_cases h : f τ = 0
  · rw [h, norm_zero]
    exact (norm_nonneg _).trans (hA τ hτ.le)
  have hd := hfτ.mdifferentiableAt_of_order_nonneg
    (hfτ.mmeromorphicOrderAt_nonneg_of_ne_zero h)
  have hc : ContinuousAt (fun z : ℍ ↦ C * ‖Real.exp (ρ * z.im)‖) τ := by fun_prop
  apply le_of_tendsto_of_tendsto (hd.continuousAt.norm.continuousWithinAt (s := {τ}ᶜ))
    hc.continuousWithinAt
  filter_upwards [hfgτ, eventually_nhdsWithin_of_eventually_nhds
    (continuousAt_const.eventually_lt continuous_im.continuousAt hτ)] with z hz hzA
  exact hz.trans (hA z hzA.le)

/-- A normal representative inherits exponential growth from any function agreeing with it
away from a discrete set. -/
theorem IsOfExponentialGrowth.of_eventuallyEq_codiscrete {f g : ℍ → ℂ}
    (hg : IsOfExponentialGrowth g) (hf : MMeromorphicNF ℂ f)
    (hfg : f =ᶠ[codiscrete ℍ] g) : IsOfExponentialGrowth f := by
  rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE] at hfg
  exact hg.of_eventually_norm_le_nhdsNE (Eventually.of_forall hf)
    (Eventually.of_forall fun τ ↦ (hfg τ).mono fun _ h ↦ le_of_eq (congrArg norm h))

end UpperHalfPlane

namespace OnePoint.IsOfExponentialGrowthAt

variable {c : OnePoint ℝ} {f g : ℍ → ℂ}

/-- The scaling transforms of a function in normal form with exponential growth at a cusp are
holomorphic near infinity. -/
theorem eventually_mdifferentiableAt (hc : c.IsOfExponentialGrowthAt f) (hf : MMeromorphicNF ℂ f)
    {γ : GL (Fin 2) ℝ} (hγ : γ • ∞ = c) : ∀ᶠ τ in atImInfty, MDiffAt (f ∣[(0 : ℤ)] γ) τ :=
  eventually_mdifferentiableAt_of_meromorphicNFOn_of_exponential_bound
    (mmeromorphicNF_iff.mp (hf.slash_zero γ)) (hc γ hγ)

/-- A normal representative inherits exponential growth at a cusp from any function agreeing
with it away from a discrete set. -/
theorem of_eventuallyEq_codiscrete (hg : c.IsOfExponentialGrowthAt g) (hf : MMeromorphicNF ℂ f)
    (hfg : f =ᶠ[codiscrete ℍ] g) : c.IsOfExponentialGrowthAt f := fun γ hγ ↦
  (hg γ hγ).of_eventuallyEq_codiscrete (hf.slash_zero γ)
    (slash_eventuallyEq_codiscrete 0 γ hfg)

end OnePoint.IsOfExponentialGrowthAt

namespace UpperHalfPlane.MeromorphicField

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {a b : MeromorphicField}

/-- The canonical representative of `a` is invariant under the weight-zero slash action of
`Γ` and has at most exponential growth at every cusp of `Γ`. -/
def IsModular (Γ : Subgroup (GL (Fin 2) ℝ)) (a : MeromorphicField) : Prop :=
  (∀ γ ∈ Γ, toFun a ∣[(0 : ℤ)] γ = toFun a) ∧
    ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsOfExponentialGrowthAt (toFun a)

namespace IsModular

/-- The zero element is modular for every subgroup. -/
theorem zero : IsModular Γ (0 : MeromorphicField) := by
  rw [IsModular, toFun_zero]
  exact ⟨fun γ _ ↦ SlashAction.zero_slash _ _, fun c _ ↦ OnePoint.IsOfExponentialGrowthAt.const 0⟩

/-- Modular field elements are closed under negation. -/
theorem neg (ha : IsModular Γ a) : IsModular Γ (-a) := by
  rw [IsModular, toFun_neg]
  exact ⟨fun γ hγ ↦ by rw [SlashAction.neg_slash, ha.1 γ hγ], fun c hc ↦ (ha.2 c hc).neg⟩

/-- The field sum is modular even when its pointwise representative needs normalization. -/
theorem add (ha : IsModular Γ a) (hb : IsModular Γ b) : IsModular Γ (a + b) := by
  have hNF := mmeromorphicNF_toFun (a + b)
  have hfg := toFun_add_eventuallyEq a b
  refine ⟨fun γ hγ ↦ slash_zero_eq_of_eventuallyEq_codiscrete hNF hfg ?_, fun c hc ↦ ?_⟩
  · rw [SlashAction.add_slash, ha.1 γ hγ, hb.1 γ hγ]
  · exact ((ha.2 c hc).add (hb.2 c hc)).of_eventuallyEq_codiscrete hNF hfg

private theorem mul_slash_zero (g : GL (Fin 2) ℝ) (f f' : ℍ → ℂ) :
    (f * f') ∣[(0 : ℤ)] g = ((|g.det.val| : ℝ) : ℂ) • (f ∣[(0 : ℤ)] g * f' ∣[(0 : ℤ)] g) := by
  simpa only [zero_add, RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
    ModularForm.mul_slash 0 0 g f f'

/-- The unit is modular when the determinant factor in the slash action has absolute value one. -/
theorem one [Γ.HasDetPlusMinusOne] : IsModular Γ (1 : MeromorphicField) := by
  rw [IsModular, toFun_one]
  refine ⟨fun γ hγ ↦ funext fun τ ↦ ?_, fun c _ ↦ OnePoint.IsOfExponentialGrowthAt.const 1⟩
  simp [ModularForm.slash_apply, Subgroup.HasDetPlusMinusOne.abs_det hγ,
    -Matrix.GeneralLinearGroup.val_det_apply]

/-- Modular field elements are closed under multiplication for determinants in `{±1}`. -/
theorem mul [Γ.HasDetPlusMinusOne] (ha : IsModular Γ a) (hb : IsModular Γ b) :
    IsModular Γ (a * b) := by
  have hNF := mmeromorphicNF_toFun (a * b)
  have hfg := toFun_mul_eventuallyEq a b
  refine ⟨fun γ hγ ↦ slash_zero_eq_of_eventuallyEq_codiscrete hNF hfg ?_, fun c hc ↦ ?_⟩
  · rw [mul_slash_zero, ha.1 γ hγ, hb.1 γ hγ, Subgroup.HasDetPlusMinusOne.abs_det hγ,
      Complex.ofReal_one, one_smul]
  · exact ((ha.2 c hc).mul (hb.2 c hc)).of_eventuallyEq_codiscrete hNF hfg

/-- Inversion preserves modularity when the group admits positive periods at its cusps. -/
theorem inv [Γ.HasDetPlusMinusOne] (ha : IsModular Γ a) : IsModular Γ a⁻¹ := by
  rw [IsModular, toFun_inv]
  refine ⟨fun γ hγ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [ModularForm.inv_slash_zero, ha.1 γ hγ, ← sq_abs,
      Subgroup.HasDetPlusMinusOne.abs_det hγ, one_pow, inv_one, one_smul]
  · exact OnePoint.IsOfExponentialGrowthAt.inv (⟨toFun a, ha.1⟩ : SlashInvariantForm Γ 0)
      (mmeromorphicNF_toFun a) hc (ha.2 c hc)

end IsModular

end UpperHalfPlane.MeromorphicField

namespace ModularFunction

open MeromorphicField

variable {Γ : Subgroup (GL (Fin 2) ℝ)}

/-!
### Modular functions and their field elements
-/

/-- The modular function whose field element is `a`. -/
def ofMeromorphicField (a : MeromorphicField) (ha : IsModular Γ a) : ModularFunction Γ where
  toFun := MeromorphicField.toFun a
  slash_action_eq' := ha.1
  meromorphic' := MeromorphicField.mmeromorphicNF_toFun a
  bdd_at_cusps' hc := ha.2 _ hc

/-- A bundled modular field element evaluates through its canonical representative. -/
@[simp]
theorem coe_ofMeromorphicField (a : MeromorphicField) (ha : IsModular Γ a) :
    ⇑(ofMeromorphicField a ha) = MeromorphicField.toFun a := rfl

/-- Bundling a modular element and returning to the ambient field recovers the element. -/
@[simp]
theorem toMeromorphicField_ofMeromorphicField (a : MeromorphicField) (ha : IsModular Γ a) :
    (ofMeromorphicField a ha).toMeromorphicField = a :=
  ofMeromorphic_toFun a

/-- The field element of a modular function is modular. -/
theorem isModular_toMeromorphicField (f : ModularFunction Γ) :
    IsModular Γ f.toMeromorphicField := by
  rw [IsModular, toFun_toMeromorphicField]
  exact ⟨f.slash_action_eq', fun _ hc ↦ f.bdd_at_cusps hc⟩

/-- A modular function is determined by its ambient field element. -/
@[simp]
theorem ofMeromorphicField_toMeromorphicField (f : ModularFunction Γ) :
    ofMeromorphicField f.toMeromorphicField f.isModular_toMeromorphicField = f :=
  DFunLike.coe_injective f.toFun_toMeromorphicField

/-- An element of the meromorphic field is modular iff it is the field element of a modular
function. -/
theorem isModular_iff_exists {a : MeromorphicField} :
    IsModular Γ a ↔ ∃ f : ModularFunction Γ, f.toMeromorphicField = a :=
  ⟨fun ha ↦ ⟨ofMeromorphicField a ha, toMeromorphicField_ofMeromorphicField a ha⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ f.isModular_toMeromorphicField⟩

/-!
### Subgroups, subrings and subfields of field elements
-/

variable (Γ) in
/-- The field elements of modular functions for `Γ`, as an additive subgroup of the meromorphic
field. -/
def addSubgroup : AddSubgroup MeromorphicField where
  carrier := {a | IsModular Γ a}
  zero_mem' := .zero
  add_mem' := .add
  neg_mem' := .neg

/-- Membership in the additive subgroup is modularity of the canonical representative. -/
theorem mem_addSubgroup_iff {a : MeromorphicField} : a ∈ addSubgroup Γ ↔ IsModular Γ a :=
  Iff.rfl

variable (Γ) in
/-- The field elements of modular functions for `Γ`, as a subring of the meromorphic field. -/
def subring [Γ.HasDetPlusMinusOne] : Subring MeromorphicField where
  __ := addSubgroup Γ
  one_mem' := .one
  mul_mem' := .mul

/-- The determinant condition makes the modular elements a ring with the same membership test. -/
theorem mem_subring_iff [Γ.HasDetPlusMinusOne] {a : MeromorphicField} :
    a ∈ subring Γ ↔ IsModular Γ a :=
  Iff.rfl

variable (Γ) in
/-- The field elements of modular functions for `Γ`, as a subfield of the meromorphic field. -/
def subfield [Γ.HasDetPlusMinusOne] : Subfield MeromorphicField where
  __ := subring Γ
  inv_mem' _ := .inv

/-- Membership in the subfield requires precisely the slash and growth conditions. -/
theorem mem_subfield_iff [Γ.HasDetPlusMinusOne] {a : MeromorphicField} :
    a ∈ subfield Γ ↔ IsModular Γ a :=
  Iff.rfl

/-- The field elements of modular functions form the subfield `ModularFunction.subfield Γ`. -/
theorem range_toMeromorphicField [Γ.HasDetPlusMinusOne] :
    Set.range (toMeromorphicField (Γ := Γ)) = subfield Γ :=
  Set.ext fun _ ↦ isModular_iff_exists.symm

/-!
### The additive group structure
-/

instance : Zero (ModularFunction Γ) := ⟨ofMeromorphicField 0 .zero⟩

instance : Add (ModularFunction Γ) :=
  ⟨fun f g ↦ ofMeromorphicField _ (f.isModular_toMeromorphicField.add
    g.isModular_toMeromorphicField)⟩

instance : Neg (ModularFunction Γ) :=
  ⟨fun f ↦ ofMeromorphicField _ f.isModular_toMeromorphicField.neg⟩

instance : Sub (ModularFunction Γ) :=
  ⟨fun f g ↦ ofMeromorphicField (f.toMeromorphicField - g.toMeromorphicField)
    ((addSubgroup Γ).sub_mem f.isModular_toMeromorphicField g.isModular_toMeromorphicField)⟩

instance : SMul ℕ (ModularFunction Γ) :=
  ⟨fun n f ↦ ofMeromorphicField (n • f.toMeromorphicField)
    ((addSubgroup Γ).nsmul_mem f.isModular_toMeromorphicField n)⟩

instance : SMul ℤ (ModularFunction Γ) :=
  ⟨fun n f ↦ ofMeromorphicField (n • f.toMeromorphicField)
    ((addSubgroup Γ).zsmul_mem f.isModular_toMeromorphicField n)⟩

/-- The zero modular function represents the zero field element. -/
@[simp]
theorem toMeromorphicField_zero : (0 : ModularFunction Γ).toMeromorphicField = 0 :=
  toMeromorphicField_ofMeromorphicField _ _

/-- The field element of the normalized sum is the sum of the field elements. -/
@[simp]
theorem toMeromorphicField_add (f g : ModularFunction Γ) :
    (f + g).toMeromorphicField = f.toMeromorphicField + g.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Negation commutes with passage to the meromorphic field. -/
@[simp]
theorem toMeromorphicField_neg (f : ModularFunction Γ) :
    (-f).toMeromorphicField = -f.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- The field element of a difference can be computed before normalization. -/
@[simp]
theorem toMeromorphicField_sub (f g : ModularFunction Γ) :
    (f - g).toMeromorphicField = f.toMeromorphicField - g.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Repeated addition is compatible with the ambient field embedding. -/
@[simp]
theorem toMeromorphicField_nsmul (n : ℕ) (f : ModularFunction Γ) :
    (n • f).toMeromorphicField = n • f.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Integer scaling commutes with the embedding of additive groups. -/
@[simp]
theorem toMeromorphicField_zsmul (n : ℤ) (f : ModularFunction Γ) :
    (n • f).toMeromorphicField = n • f.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

instance : AddCommGroup (ModularFunction Γ) :=
  toMeromorphicField_injective.addCommGroup _ toMeromorphicField_zero toMeromorphicField_add
    toMeromorphicField_neg toMeromorphicField_sub (swap toMeromorphicField_nsmul)
    (swap toMeromorphicField_zsmul)

/-- The zero modular function is the zero function. -/
@[simp]
theorem coe_zero : ⇑(0 : ModularFunction Γ) = 0 := toFun_zero

/-- Negation preserves normal form, so evaluation commutes with negation everywhere. -/
@[simp]
theorem coe_neg (f : ModularFunction Γ) : ⇑(-f) = -⇑f := by
  simpa only [toFun_toMeromorphicField] using! toFun_neg f.toMeromorphicField

private theorem coe_eq_toMMeromorphicNF {f : ModularFunction Γ} {g : ℍ → ℂ} (hg : MMeromorphic ℂ g)
    (hfg : ⇑f =ᶠ[codiscrete ℍ] g) : ⇑f = toMMeromorphicNF ℂ g :=
  f.mmeromorphicNF.eq_of_eventuallyEq hg.mmeromorphicNF_toMMeromorphicNF
    (hfg.trans hg.eventuallyEq_toMMeromorphicNF)

/-- The canonical representative of a sum agrees with the pointwise sum away from a discrete
subset of `ℍ`. -/
theorem coe_add_eventuallyEq (f g : ModularFunction Γ) : ⇑(f + g) =ᶠ[codiscrete ℍ] ⇑f + ⇑g := by
  simpa only [toFun_toMeromorphicField] using!
    toFun_add_eventuallyEq f.toMeromorphicField g.toMeromorphicField

/-- The bundled sum is the normalization of the pointwise sum. -/
theorem coe_add_eq_toMMeromorphicNF (f g : ModularFunction Γ) :
    ⇑(f + g) = toMMeromorphicNF ℂ (⇑f + ⇑g) :=
  coe_eq_toMMeromorphicNF (f.mmeromorphic.add g.mmeromorphic) (coe_add_eventuallyEq f g)

/-- Evaluation commutes with addition precisely where the pointwise
sum already has normal form. -/
theorem add_apply_eq_iff_mmeromorphicNFAt (f g : ModularFunction Γ) (τ : ℍ) :
    (f + g) τ = f τ + g τ ↔ MMeromorphicNFAt ℂ (fun z : ℍ ↦ f z + g z) τ :=
  ((f + g).mmeromorphicNF τ).apply_eq_iff_mmeromorphicNFAt
    ((coe_add_eventuallyEq f g).filter_mono (nhdsNE_le_codiscrete τ))

/-- Compatibility spelling for `add_apply_eq_iff_mmeromorphicNFAt`. -/
alias add_apply_eq_iff_meromorphicNFAt := add_apply_eq_iff_mmeromorphicNFAt

/-- The sum can be evaluated pointwise at a common regular point. -/
theorem add_apply_of_order_nonneg (f g : ModularFunction Γ) {τ : ℍ}
    (hf : 0 ≤ mmeromorphicOrderAt ℂ ⇑f τ) (hg : 0 ≤ mmeromorphicOrderAt ℂ ⇑g τ) :
    (f + g) τ = f τ + g τ :=
  (f.add_apply_eq_iff_mmeromorphicNFAt g τ).mpr <|
    ((f.mmeromorphic.add g.mmeromorphic) τ).mmeromorphicNFAt_of_continuousAt
      ((f.continuousAt_of_order_nonneg hf).add (g.continuousAt_of_order_nonneg hg))

/-!
### The ring structure
-/

section Ring

variable [Γ.HasDetPlusMinusOne]

instance : One (ModularFunction Γ) := ⟨ofMeromorphicField 1 .one⟩

instance : Mul (ModularFunction Γ) :=
  ⟨fun f g ↦ ofMeromorphicField _ (f.isModular_toMeromorphicField.mul
    g.isModular_toMeromorphicField)⟩

instance : Pow (ModularFunction Γ) ℕ :=
  ⟨fun f n ↦ ofMeromorphicField (f.toMeromorphicField ^ n)
    ((subring Γ).pow_mem f.isModular_toMeromorphicField n)⟩

instance : NatCast (ModularFunction Γ) :=
  ⟨fun n ↦ ofMeromorphicField n (natCast_mem (subring Γ) n)⟩

instance : IntCast (ModularFunction Γ) :=
  ⟨fun n ↦ ofMeromorphicField n (intCast_mem (subring Γ) n)⟩

/-- The constant function one represents the unit of the meromorphic field. -/
@[simp]
theorem toMeromorphicField_one : (1 : ModularFunction Γ).toMeromorphicField = 1 :=
  toMeromorphicField_ofMeromorphicField _ _

/-- The field element of the normalized product is the product of the field elements. -/
@[simp]
theorem toMeromorphicField_mul (f g : ModularFunction Γ) :
    (f * g).toMeromorphicField = f.toMeromorphicField * g.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Natural powers can be computed in the ambient field without assuming discreteness. -/
@[simp]
theorem toMeromorphicField_pow (f : ModularFunction Γ) (n : ℕ) :
    (f ^ n).toMeromorphicField = f.toMeromorphicField ^ n :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Natural number constants map to the corresponding elements of the meromorphic field. -/
@[simp]
theorem toMeromorphicField_natCast (n : ℕ) : (n : ModularFunction Γ).toMeromorphicField = n :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Integer constants map to their integer casts in the meromorphic field. -/
@[simp]
theorem toMeromorphicField_intCast (n : ℤ) : (n : ModularFunction Γ).toMeromorphicField = n :=
  toMeromorphicField_ofMeromorphicField _ _

instance : CommRing (ModularFunction Γ) :=
  toMeromorphicField_injective.commRing _ toMeromorphicField_zero toMeromorphicField_one
    toMeromorphicField_add toMeromorphicField_mul toMeromorphicField_neg toMeromorphicField_sub
    toMeromorphicField_nsmul toMeromorphicField_zsmul toMeromorphicField_pow
    toMeromorphicField_natCast toMeromorphicField_intCast

/-- The unit modular function is the constant function one. -/
@[simp]
theorem coe_one : ⇑(1 : ModularFunction Γ) = 1 := toFun_one

/-- The canonical representative of a product agrees with the pointwise product away from a
discrete subset of `ℍ`. -/
theorem coe_mul_eventuallyEq (f g : ModularFunction Γ) : ⇑(f * g) =ᶠ[codiscrete ℍ] ⇑f * ⇑g := by
  simpa only [toFun_toMeromorphicField] using!
    toFun_mul_eventuallyEq f.toMeromorphicField g.toMeromorphicField

/-- The bundled product is the normalization of the pointwise product. -/
theorem coe_mul_eq_toMMeromorphicNF (f g : ModularFunction Γ) :
    ⇑(f * g) = toMMeromorphicNF ℂ (⇑f * ⇑g) :=
  coe_eq_toMMeromorphicNF (f.mmeromorphic.mul g.mmeromorphic) (coe_mul_eventuallyEq f g)

/-- Evaluation commutes with multiplication precisely where the pointwise
product already has normal form. -/
theorem mul_apply_eq_iff_mmeromorphicNFAt (f g : ModularFunction Γ) (τ : ℍ) :
    (f * g) τ = f τ * g τ ↔ MMeromorphicNFAt ℂ (fun z : ℍ ↦ f z * g z) τ :=
  ((f * g).mmeromorphicNF τ).apply_eq_iff_mmeromorphicNFAt
    ((coe_mul_eventuallyEq f g).filter_mono (nhdsNE_le_codiscrete τ))

/-- Compatibility spelling for `mul_apply_eq_iff_mmeromorphicNFAt`. -/
alias mul_apply_eq_iff_meromorphicNFAt := mul_apply_eq_iff_mmeromorphicNFAt

/-- The product can be evaluated pointwise at a common regular point. -/
theorem mul_apply_of_order_nonneg (f g : ModularFunction Γ) {τ : ℍ}
    (hf : 0 ≤ mmeromorphicOrderAt ℂ ⇑f τ) (hg : 0 ≤ mmeromorphicOrderAt ℂ ⇑g τ) :
    (f * g) τ = f τ * g τ :=
  (f.mul_apply_eq_iff_mmeromorphicNFAt g τ).mpr <|
    ((f.mmeromorphic.mul g.mmeromorphic) τ).mmeromorphicNFAt_of_continuousAt
      ((f.continuousAt_of_order_nonneg hf).mul (g.continuousAt_of_order_nonneg hg))

variable (Γ) in
/-- The field element of a modular function, as a ring homomorphism. -/
def toMeromorphicFieldRingHom : ModularFunction Γ →+* MeromorphicField where
  toFun := toMeromorphicField
  map_one' := toMeromorphicField_one
  map_mul' := toMeromorphicField_mul
  map_zero' := toMeromorphicField_zero
  map_add' := toMeromorphicField_add

/-- The ring homomorphism sends a modular function to its ambient field element. -/
@[simp]
theorem toMeromorphicFieldRingHom_apply (f : ModularFunction Γ) :
    toMeromorphicFieldRingHom Γ f = f.toMeromorphicField := rfl

/-- The ring homomorphism is injective because its representatives are in normal form. -/
theorem toMeromorphicFieldRingHom_injective : Function.Injective (toMeromorphicFieldRingHom Γ) :=
  toMeromorphicField_injective

/-- The ring image consists exactly of the modular elements, even for a nondiscrete group. -/
theorem range_toMeromorphicFieldRingHom : (toMeromorphicFieldRingHom Γ).range = subring Γ :=
  SetLike.ext fun _ ↦ isModular_iff_exists.symm

end Ring

/-!
### The field structure
-/

section Field

variable [Γ.HasDetPlusMinusOne]

instance : Inv (ModularFunction Γ) :=
  ⟨fun f ↦ ofMeromorphicField _ f.isModular_toMeromorphicField.inv⟩

instance : Div (ModularFunction Γ) :=
  ⟨fun f g ↦ ofMeromorphicField (f.toMeromorphicField / g.toMeromorphicField)
    ((subfield Γ).div_mem f.isModular_toMeromorphicField g.isModular_toMeromorphicField)⟩

instance : Pow (ModularFunction Γ) ℤ :=
  ⟨fun f n ↦ ofMeromorphicField (f.toMeromorphicField ^ n)
    ((subfield Γ).zpow_mem f.isModular_toMeromorphicField n)⟩

instance : NNRatCast (ModularFunction Γ) :=
  ⟨fun q ↦ ofMeromorphicField q (SubfieldClass.nnratCast_mem (subfield Γ) q)⟩

instance : RatCast (ModularFunction Γ) :=
  ⟨fun q ↦ ofMeromorphicField q (SubfieldClass.ratCast_mem (subfield Γ) q)⟩

instance : SMul ℚ≥0 (ModularFunction Γ) :=
  ⟨fun q f ↦ ofMeromorphicField (q • f.toMeromorphicField)
    (SubfieldClass.nnqsmul_mem (subfield Γ) q f.isModular_toMeromorphicField)⟩

instance : SMul ℚ (ModularFunction Γ) :=
  ⟨fun q f ↦ ofMeromorphicField (q • f.toMeromorphicField)
    (SubfieldClass.qsmul_mem (subfield Γ) q f.isModular_toMeromorphicField)⟩

/-- The field embedding respects inversion, including the inverse of zero. -/
@[simp]
theorem toMeromorphicField_inv (f : ModularFunction Γ) :
    f⁻¹.toMeromorphicField = f.toMeromorphicField⁻¹ :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Division of modular functions agrees with division in the ambient field. -/
@[simp]
theorem toMeromorphicField_div (f g : ModularFunction Γ) :
    (f / g).toMeromorphicField = f.toMeromorphicField / g.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Integer powers of modular functions map to integer powers in the ambient field. -/
@[simp]
theorem toMeromorphicField_zpow (f : ModularFunction Γ) (n : ℤ) :
    (f ^ n).toMeromorphicField = f.toMeromorphicField ^ n :=
  toMeromorphicField_ofMeromorphicField _ _

/-- The embedding preserves nonnegative rational constants. -/
@[simp]
theorem toMeromorphicField_nnratCast (q : ℚ≥0) : (q : ModularFunction Γ).toMeromorphicField = q :=
  toMeromorphicField_ofMeromorphicField _ _

/-- The embedding preserves rational constants, including negative ones. -/
@[simp]
theorem toMeromorphicField_ratCast (q : ℚ) : (q : ModularFunction Γ).toMeromorphicField = q :=
  toMeromorphicField_ofMeromorphicField _ _

/-- Scaling by a nonnegative rational commutes with the field embedding. -/
@[simp]
theorem toMeromorphicField_nnqsmul (q : ℚ≥0) (f : ModularFunction Γ) :
    (q • f).toMeromorphicField = q • f.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

/-- The embedding is compatible with the rational vector space structure. -/
@[simp]
theorem toMeromorphicField_qsmul (q : ℚ) (f : ModularFunction Γ) :
    (q • f).toMeromorphicField = q • f.toMeromorphicField :=
  toMeromorphicField_ofMeromorphicField _ _

instance : Field (ModularFunction Γ) :=
  toMeromorphicField_injective.field _ toMeromorphicField_zero toMeromorphicField_one
    toMeromorphicField_add toMeromorphicField_mul toMeromorphicField_neg toMeromorphicField_sub
    toMeromorphicField_inv toMeromorphicField_div toMeromorphicField_nsmul toMeromorphicField_zsmul
    toMeromorphicField_nnqsmul toMeromorphicField_qsmul toMeromorphicField_pow
    toMeromorphicField_zpow toMeromorphicField_natCast toMeromorphicField_intCast
    toMeromorphicField_nnratCast toMeromorphicField_ratCast

/-- The reciprocal of a modular function is the pointwise reciprocal. -/
@[simp]
theorem coe_inv (f : ModularFunction Γ) : ⇑f⁻¹ = (⇑f)⁻¹ := by
  simpa only [toFun_toMeromorphicField] using! toFun_inv f.toMeromorphicField

/-- Division is pointwise wherever the numerator and the reciprocal of the denominator
are regular. This includes poles of the denominator. -/
theorem div_apply_of_order_nonneg (f g : ModularFunction Γ) {τ : ℍ}
    (hf : 0 ≤ mmeromorphicOrderAt ℂ ⇑f τ) (hg : 0 ≤ mmeromorphicOrderAt ℂ ⇑(g⁻¹) τ) :
    (f / g) τ = f τ / g τ := by
  rw [div_eq_mul_inv, div_eq_mul_inv, f.mul_apply_of_order_nonneg g⁻¹ hf hg,
    coe_inv, Pi.inv_apply]

/-- A nonzero denominator suffices for pointwise division of normal representatives,
even if the numerator has a pole and therefore takes the value zero. -/
theorem div_apply_of_ne_zero (f g : ModularFunction Γ) {τ : ℍ} (hg : g τ ≠ 0) :
    (f / g) τ = f τ / g τ := by
  by_cases hf : f τ = 0
  · rw [hf, zero_div]
    by_contra hfg
    have hg' : g ≠ 0 := fun h ↦ hg (by simp [h])
    have h := (f / g).mul_apply_of_order_nonneg g
      (((f / g).mmeromorphicNF τ).mmeromorphicOrderAt_nonneg_of_ne_zero hfg)
      ((g.mmeromorphicNF τ).mmeromorphicOrderAt_nonneg_of_ne_zero hg)
    rw [div_mul_cancel₀ _ hg', hf] at h
    exact (mul_ne_zero hfg hg) h.symm
  · have hi : g⁻¹ τ ≠ 0 := by simp [coe_inv, hg]
    exact f.div_apply_of_order_nonneg g
      ((f.mmeromorphicNF τ).mmeromorphicOrderAt_nonneg_of_ne_zero hf)
      (((g⁻¹).mmeromorphicNF τ).mmeromorphicOrderAt_nonneg_of_ne_zero hi)

/-- The field image is the subfield of modular elements. -/
theorem fieldRange_toMeromorphicFieldRingHom :
    (toMeromorphicFieldRingHom Γ).fieldRange = subfield Γ :=
  SetLike.coe_injective range_toMeromorphicField

end Field

/-!
### Invariance under precomposition
-/

/-- Precomposition by an integral element of `Γ` fixes the field element of a modular function
for `Γ`. -/
theorem precomp_toMeromorphicField (f : ModularFunction Γ) {δ : SL(2, ℤ)}
    (hδ : (δ : GL (Fin 2) ℝ) ∈ Γ) : precomp δ f.toMeromorphicField = f.toMeromorphicField := by
  apply toFun_injective
  rw [toFun_precomp, toFun_toMeromorphicField]
  exact funext (ModularForm.SL_slash_zero_eq_iff.1 (f.slash_action_eq' _ hδ))

/-!
### The algebra structure over `ℂ`
-/

section Algebra

variable [Γ.HasDetOne]

/-- Constants are modular for groups of determinant one. -/
theorem _root_.UpperHalfPlane.MeromorphicField.IsModular.algebraMap (c : ℂ) :
    IsModular Γ (algebraMap ℂ MeromorphicField c) := by
  rw [IsModular, toFun_algebraMap_complex]
  refine ⟨fun γ hγ ↦ funext fun τ ↦ ?_, fun _ _ ↦ OnePoint.IsOfExponentialGrowthAt.const c⟩
  simp [ModularForm.slash_apply, σ, Subgroup.HasDetOne.det_eq hγ]

/-- Constant modular functions. -/
def constRingHom : ℂ →+* ModularFunction Γ where
  toFun c := ofMeromorphicField _ (IsModular.algebraMap c)
  map_one' := toMeromorphicField_injective (by simp)
  map_mul' _ _ := toMeromorphicField_injective (by simp)
  map_zero' := toMeromorphicField_injective (by simp)
  map_add' _ _ := toMeromorphicField_injective (by simp)

instance : Algebra ℂ (ModularFunction Γ) := constRingHom.toAlgebra

/-- The complex algebra structure sends constants to the corresponding field elements. -/
@[simp]
theorem toMeromorphicField_algebraMap (c : ℂ) :
    (algebraMap ℂ (ModularFunction Γ) c).toMeromorphicField = algebraMap ℂ MeromorphicField c :=
  toMeromorphicField_ofMeromorphicField _ (IsModular.algebraMap c)

/-- The embedding is complex linear for a group of determinant one. -/
@[simp]
theorem toMeromorphicField_smul (c : ℂ) (f : ModularFunction Γ) :
    (c • f).toMeromorphicField = c • f.toMeromorphicField := by
  rw [Algebra.smul_def, toMeromorphicField_mul, toMeromorphicField_algebraMap, ← Algebra.smul_def]

/-- Constant modular functions are constant functions. -/
@[simp]
theorem coe_algebraMap (c : ℂ) : ⇑(algebraMap ℂ (ModularFunction Γ) c) = fun _ ↦ c :=
  toFun_algebraMap_complex c

variable (Γ) in
/-- The field element of a modular function, as a `ℂ`-algebra homomorphism. -/
def toMeromorphicFieldAlgHom : ModularFunction Γ →ₐ[ℂ] MeromorphicField where
  __ := toMeromorphicFieldRingHom Γ
  commutes' := toMeromorphicField_algebraMap

/-- The algebra homomorphism agrees with the underlying map into the meromorphic field. -/
@[simp]
theorem toMeromorphicFieldAlgHom_apply (f : ModularFunction Γ) :
    toMeromorphicFieldAlgHom Γ f = f.toMeromorphicField := rfl

end Algebra

end ModularFunction
