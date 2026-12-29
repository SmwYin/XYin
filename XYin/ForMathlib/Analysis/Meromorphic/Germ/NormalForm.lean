/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Analysis.Meromorphic.Germ.Field
public import XYin.ForMathlib.Analysis.Meromorphic.NormalForm

/-! # Normal forms of meromorphic germs -/

@[expose] public section

open Filter Set Topology

section Germs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {g : 𝕜 → 𝕜}

namespace MeromorphicOn.GermRing

/-!
### The Normal Form Representative
-/

/-- The normal form of the chosen representative of a meromorphic germ.
On open sets it is unique up to values outside `U`, by
`MeromorphicOn.GermRing.eqOn_toNF_of_meromorphicNFOn`.

The section `toNF` of `MeromorphicOn.toGermRingHom` need not preserve sums or products,
since pointwise arithmetic can change the prescribed value at a singularity. -/
noncomputable def toNF (a : germRing 𝕜 U) : 𝕜 → 𝕜 := toMeromorphicNFOn (out a) U

/-- The canonical representative is in normal form. -/
theorem meromorphicNFOn_toNF (a : germRing 𝕜 U) : MeromorphicNFOn (toNF a) U :=
  meromorphicNFOn_toMeromorphicNFOn (out a) U

/-- Passing to normal form preserves the germ along `codiscreteWithin U`. -/
@[simp]
theorem coe_toNF (a : germRing 𝕜 U) : ((toNF a : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜) = a :=
  (toMeromorphicNFOn_eqOn_codiscrete (meromorphicOn_out a)).germ_eq.symm.trans (coe_out a)

/-- The map `toNF` is a section of the quotient map `toGermRingHom`. -/
theorem toGermRingHom_toNF (a : germRing 𝕜 U) :
    toGermRingHom ⟨toNF a, (meromorphicNFOn_toNF a).meromorphicOn⟩ = a :=
  Subtype.ext (coe_toNF a)

/-- On open sets, any normal-form representative of a germ agrees with the canonical
representative on `U`. Off `U`, representatives of the germ are unconstrained, so this is the
strongest possible uniqueness statement. -/
theorem eqOn_toNF_of_meromorphicNFOn (hU : IsOpen U) {a : germRing 𝕜 U} (h₁g : MeromorphicNFOn g U)
    (h₂g : (g : Germ (codiscreteWithin U) 𝕜) = a) : Set.EqOn g (toNF a) U := by
  intro x hx
  have h₁ : g =ᶠ[codiscreteWithin U] toNF a := Germ.coe_eq.mp (h₂g.trans (coe_toNF a).symm)
  have h₂ : g =ᶠ[𝓝[≠] x] toNF a :=
    (eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsNE hU).1 h₁ x hx
  exact (((h₁g hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (meromorphicNFOn_toNF a hx)).mp h₂).eq_of_nhds

end MeromorphicOn.GermRing

end Germs
