/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
import Mathlib.Analysis.Meromorphic.NormalForm
import XYin.PhD.Meromorphic.Germ.Field

/-! # Normal forms of meromorphic germs -/

open Filter Set Topology

section NormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} {U : Set 𝕜}

/-- Negation preserves meromorphic normal form at a point. -/
theorem MeromorphicNFAt.neg (hf : MeromorphicNFAt f x) : MeromorphicNFAt (-f) x := by
  convert hf.smul_analytic (analyticAt_const (v := (-1 : 𝕜))) (by simp) using 1
  funext z
  simp

/-- Negation preserves meromorphic normal form on a set. -/
theorem MeromorphicNFOn.neg (hf : MeromorphicNFOn f U) : MeromorphicNFOn (-f) U :=
  fun _ hz ↦ (hf hz).neg

end NormalForm

section Germs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {f g : 𝕜 → 𝕜} {x : 𝕜}

namespace MeromorphicOn.GermRing

/-!
### The Normal Form Representative
-/

/-- The canonical representative of a meromorphic germ: the normal form of the chosen
representative. On open sets, this is the unique representative in normal form, up to values
outside of `U`, see `MeromorphicOn.GermRing.eqOn_toNF_of_meromorphicNFOn`.

Since functions in normal form are not stable under addition or multiplication, `toNF` is a
section of `MeromorphicOn.toGermRingHom` as a map of sets, not a ring homomorphism. -/
noncomputable def toNF (a : germRing 𝕜 U) : 𝕜 → 𝕜 := toMeromorphicNFOn (out a) U

/-- The canonical representative is in normal form. -/
theorem meromorphicNFOn_toNF (a : germRing 𝕜 U) : MeromorphicNFOn (toNF a) U :=
  meromorphicNFOn_toMeromorphicNFOn (out a) U

/-- The canonical representative represents the germ. -/
@[simp]
theorem coe_toNF (a : germRing 𝕜 U) :
    ((toNF a : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜) = a := by
  rw [← coe_out a]
  exact (Germ.coe_eq.2 (toMeromorphicNFOn_eqOn_codiscrete (meromorphicOn_out a))).symm

/-- The map `toNF` is a section of the quotient map `toGermRingHom`. -/
theorem toGermRingHom_toNF (a : germRing 𝕜 U) :
    toGermRingHom ⟨toNF a, (meromorphicNFOn_toNF a).meromorphicOn⟩ = a :=
  Subtype.ext (coe_toNF a)

/-- On open sets, any normal-form representative of a germ agrees with the canonical
representative on `U`. Off `U`, representatives of the germ are unconstrained, so this is the
strongest possible uniqueness statement. -/
theorem eqOn_toNF_of_meromorphicNFOn (hU : IsOpen U) {a : germRing 𝕜 U}
    (h₁g : MeromorphicNFOn g U) (h₂g : (g : Germ (codiscreteWithin U) 𝕜) = a) :
    Set.EqOn g (toNF a) U := by
  intro x hx
  have h₁ : g =ᶠ[codiscreteWithin U] toNF a := Germ.coe_eq.1 (by rw [h₂g, coe_toNF])
  have h₂ : g =ᶠ[𝓝[≠] x] toNF a :=
    (eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsNE hU).1 h₁ x hx
  have h₃ : g =ᶠ[𝓝 x] toNF a :=
    ((h₁g hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (meromorphicNFOn_toNF a hx)).1 h₂
  exact h₃.eq_of_nhds

end MeromorphicOn.GermRing

end Germs
