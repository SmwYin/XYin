/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
import Mathlib.Topology.Perfect
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Foundations of the meromorphic germ field

This file proves facts about the filter `codiscreteWithin U` and the vanishing of
meromorphic functions. On a preconnected set with at least two points, passing to germs
gives a field in which changing values on a discrete exceptional set preserves equality.

## Guide to the germ modules

* `Field` constructs `MeromorphicOn.germRing 𝕜 U` and its conditional field instance.
* The separate `XYin.PhD.Meromorphic.Germ.Divisor` develops orders, valuations and divisors.
* `NormalForm` constructs the canonical representative `MeromorphicOn.GermRing.toNF`.
* `Analysis.Complex.UpperHalfPlane.MeromorphicField` specialises this construction to `ℍ` and
  provides the maps `toFun` and `ofMeromorphic`.

## Implementation notes

The codiscrete germ field and its normal-form API are adapted from Stefan Kebekus's
ProjectVD, pinned at commit `9c218722ad71e9bd2ba357892bc835c8c648aaa8`:
<https://github.com/kebekus/ProjectVD/tree/9c218722ad71e9bd2ba357892bc835c8c648aaa8/VD/Field>.
The five source files are `CodiscreteWithinEventually.lean`, `CodiscreteWithinNeBot.lean`,
`MeromorphicGermZero.lean`, `GermField.lean`, and `GermFieldAPI.lean`.
This series of modules reuses mathlib's codiscrete filters, isolated-zero theorem, and normal forms.

`MeromorphicOn.germRing` is the actual image of meromorphic functions in the codiscrete
quotient of functions; no fraction-field replacement is used. The key input for the field
structure is the identity theorem for meromorphic functions: on a preconnected set, a
meromorphic function whose germ is nonzero has finite order everywhere
(`MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall`), so its zero set is codiscrete
within `U` and the pointwise inverse is a genuine inverse
(`MeromorphicOn.self_mul_inv_eventuallyEq_one_codiscreteWithin`). The upper-half-plane
specialization adds canonical representatives on `ℍ`.
-/

open Filter Set Topology

/-!
## Eventual statements along the filter `codiscreteWithin`

A predicate that holds eventually along every punctured neighborhood of every point of `U` holds
eventually along `codiscreteWithin U`, for arbitrary sets `U`. For open `U`, the converse holds as
well.
-/

section Codiscrete

variable {X Y : Type*} [TopologicalSpace X] {U : Set X} {p : X → Prop} {f g : X → Y}

/--
A predicate holds eventually along `codiscreteWithin U` if it holds eventually along the
punctured neighborhood of every point of `U`.
-/
theorem Filter.eventually_codiscreteWithin_of_forall_eventually_nhdsNE
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, p y) : ∀ᶠ y in codiscreteWithin U, p y :=
  mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun x hx ↦
    mem_of_superset (h x hx) subset_union_left

/--
Two functions agree along `codiscreteWithin U` if they agree along the punctured neighborhood
of every point of `U`.
-/
theorem Filter.eventuallyEq_codiscreteWithin_of_forall_eventuallyEq_nhdsNE
    (h : ∀ x ∈ U, f =ᶠ[𝓝[≠] x] g) : f =ᶠ[codiscreteWithin U] g :=
  eventually_codiscreteWithin_of_forall_eventually_nhdsNE h

/--
On an open set `U`, a predicate holds eventually along `codiscreteWithin U` if and only if it
holds eventually along the punctured neighborhood of every point of `U`.
-/
theorem Filter.eventually_codiscreteWithin_iff_forall_eventually_nhdsNE (hU : IsOpen U) :
    (∀ᶠ y in codiscreteWithin U, p y) ↔ ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, p y := by
  refine ⟨fun h x hx ↦ ?_, eventually_codiscreteWithin_of_forall_eventually_nhdsNE⟩
  have := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h x hx
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)] with z hz h₂z
  exact hz.resolve_right fun h₃z ↦ h₃z h₂z

/--
On an open set `U`, two functions agree along `codiscreteWithin U` if and only if they agree
along the punctured neighborhood of every point of `U`. This is the `EventuallyEq` version of
`Filter.eventually_codiscreteWithin_iff_forall_eventually_nhdsNE`.
-/
theorem Filter.eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsNE (hU : IsOpen U) :
    f =ᶠ[codiscreteWithin U] g ↔ ∀ x ∈ U, f =ᶠ[𝓝[≠] x] g :=
  eventually_codiscreteWithin_iff_forall_eventually_nhdsNE hU

/--
A predicate holds eventually along `codiscrete X` if and only if it holds eventually along the
punctured neighborhood of every point.
-/
theorem Filter.eventually_codiscrete_iff_forall_eventually_nhdsNE :
    (∀ᶠ y in codiscrete X, p y) ↔ ∀ x, ∀ᶠ y in 𝓝[≠] x, p y := by
  simp [codiscrete, eventually_codiscreteWithin_iff_forall_eventually_nhdsNE isOpen_univ]

end Codiscrete

/-!
## Nontriviality of the filter `codiscreteWithin`

The filter `Filter.codiscreteWithin S` is not the bottom filter iff `S` is not discrete, and in
particular whenever `S` has an accumulation point in itself, whenever `S` is preperfect and
nonempty, or whenever `S` is preconnected with more than one point. Nontriviality of
`codiscreteWithin S` guarantees that the germ ring `Filter.Germ (codiscreteWithin S) 𝕜` is
nontrivial.
-/

section NeBot

variable {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}

/-- The filter `codiscreteWithin S` is nontrivial iff `S` is not discrete. -/
theorem Filter.codiscreteWithin_neBot_iff : (codiscreteWithin S).NeBot ↔ ¬IsDiscrete S := by
  rw [neBot_iff, not_iff_not, codiscreteWithin_eq_bot_iff]

/-- The filter `codiscreteWithin S` is nontrivial if some point of `S` is an accumulation point
of `S`. -/
theorem AccPt.codiscreteWithin_neBot (hx : x ∈ S) (h : AccPt x (𝓟 S)) :
    (codiscreteWithin S).NeBot := by
  have := accPt_principal_iff_nhdsWithin.1 h
  exact neBot_of_le (le_iSup₂ (f := fun x _ ↦ 𝓝[S \ {x}] x) x hx)

/-- The filter `codiscreteWithin S` is nontrivial if `S` is preperfect and nonempty. -/
theorem Preperfect.codiscreteWithin_neBot (hS : Preperfect S) (hne : S.Nonempty) :
    (codiscreteWithin S).NeBot := by
  obtain ⟨x, hx⟩ := hne
  exact (hS x hx).codiscreteWithin_neBot hx

/-- The filter `codiscreteWithin S` is nontrivial if `S` is preconnected and has at least two
points. -/
theorem IsPreconnected.codiscreteWithin_neBot [T1Space X] (hS : IsPreconnected S)
    (h2S : S.Nontrivial) : (codiscreteWithin S).NeBot :=
  (hS.preperfect_of_nontrivial h2S).codiscreteWithin_neBot h2S.nonempty

end NeBot

/-!
## Vanishing germs of meromorphic functions

On a preperfect set, the meromorphic functions on `U` that vanish along `codiscreteWithin U` are
exactly the functions of infinite order at every point of `U`; on a preconnected set with at
least two points, infinite order at a single point suffices. As a complement, a function of
finite order everywhere satisfies `f * f⁻¹ =ᶠ[codiscreteWithin U] 1`. These are the key
ingredients in the construction of the field of meromorphic functions on a connected set, where
they identify the invertible germs.
-/

section VanishingGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {f : 𝕜 → E} {s : 𝕜 → 𝕜'} {U : Set 𝕜}

/--
A function meromorphic on a preperfect set `U` vanishes along `codiscreteWithin U` iff it has
infinite order at every point of `U`.
-/
theorem MeromorphicOn.eventuallyEq_zero_codiscreteWithin_iff_forall_meromorphicOrderAt_eq_top
    (hf : MeromorphicOn f U) (hU : Preperfect U) :
    f =ᶠ[codiscreteWithin U] 0 ↔ ∀ x ∈ U, meromorphicOrderAt f x = ⊤ := by
  constructor
  · intro h x hx
    exact meromorphicOrderAt_eq_top_iff.2
      ((hf x hx).eventuallyEq_zero_nhdsNE_of_eventuallyEq_zero_codiscreteWithin hx (hU x hx) h)
  · intro h
    exact eventuallyEq_codiscreteWithin_of_forall_eventuallyEq_nhdsNE fun x hx ↦
      meromorphicOrderAt_eq_top_iff.1 (h x hx)

/--
A function meromorphic on a preconnected set `U` with at least two points vanishes along
`codiscreteWithin U` iff it has infinite order at one point of `U`.
-/
theorem MeromorphicOn.eventuallyEq_zero_codiscreteWithin_iff_exists_meromorphicOrderAt_eq_top
    (hf : MeromorphicOn f U) (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) :
    f =ᶠ[codiscreteWithin U] 0 ↔ ∃ x ∈ U, meromorphicOrderAt f x = ⊤ := by
  have hU : Preperfect U := h₁U.preperfect_of_nontrivial h₂U
  rw [hf.eventuallyEq_zero_codiscreteWithin_iff_forall_meromorphicOrderAt_eq_top hU]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h₂U.nonempty
    exact ⟨x, hx, h x hx⟩
  · rintro ⟨x, h₁x, h₂x⟩ y hy
    by_contra hcon
    exact (hf.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨h₂U.nonempty, h₁U⟩).1 ⟨⟨y, hy⟩, hcon⟩ ⟨x, h₁x⟩ h₂x

/--
If a function meromorphic on `U` has finite order at every point of `U`, then `f * f⁻¹` equals
one along `codiscreteWithin U`.
-/
theorem MeromorphicOn.self_mul_inv_eventuallyEq_one_codiscreteWithin (hs : MeromorphicOn s U)
    (h : ∀ x ∈ U, meromorphicOrderAt s x ≠ ⊤) :
    s * s⁻¹ =ᶠ[codiscreteWithin U] 1 :=
  (hs.codiscreteWithin_setOfPred_ne_zero h).mono
    fun _ hz ↦ mul_inv_cancel₀ hz

end VanishingGerms
