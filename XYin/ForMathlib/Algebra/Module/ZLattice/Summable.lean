/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Inverse power sums over discrete subgroups

The exponent need only exceed the rank of the subgroup, which can be smaller than the
real dimension of the ambient space.
-/

public section

namespace ZLattice

/-- The rank of a discrete subgroup is bounded by the real dimension of the ambient space. -/
theorem finrank_le_real_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℤ E) [DiscreteTopology A] :
    Module.finrank ℤ A ≤ Module.finrank ℝ E := by
  have hd : DiscreteTopology (Submodule.span ℤ (A : Set E)) := by
    rw [Submodule.span_eq]
    infer_instance
  have hr := Real.finrank_eq_int_finrank_of_discrete hd
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at hr
  rw [← hr]
  exact Submodule.finrank_le _

/-- The translated inverse power sum converges when the exponent exceeds the rank of the
discrete subgroup. If the centre belongs to the subgroup, its summand is zero. -/
theorem summable_inv_pow_sub {K : Type*} [NormedDivisionRing K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] (A : Submodule ℤ K) [DiscreteTopology A] {n : ℕ}
    (hn : Module.finrank ℤ A < n) (x : K) :
    Summable fun w : A ↦ (((w : K) - x) ^ n)⁻¹ := by
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  apply Summable.of_norm
  simpa [norm_inv, norm_pow, inv_pow] using summable_norm_sub_inv_pow A n hn x

end ZLattice
