/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.Theorem11_1.ClassField.Herbrand.DirectSum
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.GroupTheory.GroupAction.Basic

noncomputable section
open DirectSum
namespace Cox.CyclicCohomology

variable (R G X : Type*) [Semiring R] [Group G] [MulAction G X]

/-- Decompose a permutation module as the direct sum of its orbit modules. -/
def permutationOrbitDecomposition :
    MonoidAlgebra R X ≃ₗ[R] ⨁ c : MulAction.orbitRel.Quotient G X, MonoidAlgebra R c.orbit :=
  (MonoidAlgebra.coeffLinearEquiv R).trans <|
    (Finsupp.domLCongr (MulAction.selfEquivSigmaOrbits' G X)).trans <|
      (sigmaFinsuppLequivDFinsupp R).trans <|
        DirectSum.congrLinearEquiv fun _ ↦ (MonoidAlgebra.coeffLinearEquiv R).symm

/-- The native orbit decomposition evaluates by forgetting the orbit-membership proof. -/
theorem permutation_orbitDecomposition_apply (f : MonoidAlgebra R X)
    (c : MulAction.orbitRel.Quotient G X) (x : c.orbit) :
    ((permutationOrbitDecomposition R G X f) c).coeff x = f.coeff x := rfl

/-- The native orbit decomposition preserves the actual componentwise permutation action. -/
theorem permutation_orbitDecomposition_equivariant (γ : G) (f : MonoidAlgebra R X) :
    permutationOrbitDecomposition R G X ((Representation.ofMulAction R G X) γ f) =
      (Representation.directSum (fun c : MulAction.orbitRel.Quotient G X =>
        Representation.ofMulAction R G c.orbit)) γ
        (permutationOrbitDecomposition R G X f) := by
  ext c x
  change ((permutationOrbitDecomposition R G X
      ((Representation.ofMulAction R G X) γ f)) c).coeff x =
    (Representation.ofMulAction R G c.orbit γ ((permutationOrbitDecomposition R G X f) c)).coeff x
  rw [permutation_orbitDecomposition_apply, Representation.coeff_ofMulAction,
    Representation.coeff_ofMulAction, permutation_orbitDecomposition_apply]
  rfl

open scoped Classical in
/-- Source V1.5 on each orbit and V1.3 on the finite direct sum. -/
theorem herbrandQuotient_permutation_orbits
    [Fintype G] [Fintype X] (g : G) (hg : ∀ γ, γ ∈ Subgroup.zpowers g) :
    herbrandQuotient (Representation.ofMulAction ℤ G X) g =
      ∏ c : MulAction.orbitRel.Quotient G X,
        (Nat.card (MulAction.stabilizer G c.out) : ℚ)⁻¹ := by
  have horbit (c : MulAction.orbitRel.Quotient G X) :
      herbrandQuotient (Representation.ofMulAction ℤ G c.orbit) g =
        (Nat.card (MulAction.stabilizer G c.out) : ℚ)⁻¹ := by
    have hx : c.out ∈ c.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' c)
    have hstab : MulAction.stabilizer G (⟨c.out, hx⟩ : c.orbit) =
        MulAction.stabilizer G c.out := by
      ext γ
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
      exact Subtype.ext_iff
    rw [herbrandQuotient_permutation g c.orbit ⟨c.out, hx⟩ hg, hstab]
  exact (herbrandQuotient_congr g _ _
      (permutationOrbitDecomposition ℤ G X).toAddEquiv
      (permutation_orbitDecomposition_equivariant ℤ G X)).trans
    ((herbrandQuotient_directSum _ g hg (fun _ => finiteHerbrand_of_moduleFinite _ g hg)).trans
      (Finset.prod_congr rfl fun c _ => horbit c))

end Cox.CyclicCohomology
