/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Scaling infinite sums over sets

Reindexing by an injection preserves a scalar relation between two summands. In particular,
scaling a set and a centre by the same unit scales sums of integer powers of differences.
-/

public section

open scoped Pointwise

/-- A scalar relation along an injection passes to sums over the source set and its image,
even without a summability hypothesis. -/
theorem tsum_image_eq_smul {ι κ R M : Type*} [DivisionSemiring R] [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [ContinuousConstSMul R M] [T2Space M]
    {s : Set ι} {e : ι → κ} (he : Set.InjOn e s) {f : ι → M} {g : κ → M} {c : R}
    (h : ∀ x ∈ s, g (e x) = c • f x) :
    (∑' y : e '' s, g y) = c • ∑' x : s, f x := by
  rw [tsum_image g he, ← tsum_const_smul'']
  exact tsum_congr fun x ↦ h x x.property

/-- The sum of the `k`th powers over a set scaled by a unit has weight `k`. -/
theorem tsum_zpow_smul_set {K : Type*} [Semifield K] [TopologicalSpace K]
    [ContinuousConstSMul K K] [T2Space K] (s : Set K) (a : Kˣ) (k : ℤ) :
    (∑' y : ↥(a • s : Set K), (y : K) ^ k) = (a : K) ^ k * ∑' x : s, (x : K) ^ k :=
  tsum_image_eq_smul (MulAction.toPerm a).injective.injOn (s := s)
    (f := fun x ↦ x ^ k) (g := fun y ↦ y ^ k) (c := (a : K) ^ k)
    fun x _ ↦ mul_zpow (a : K) x k

/-- Scaling both a set and the centre of the powers by a unit gives the same weight `k`. -/
theorem tsum_zpow_sub_smul {K : Type*} [Field K] [TopologicalSpace K]
    [ContinuousConstSMul K K] [T2Space K] (s : Set K) (a : Kˣ) (x : K) (k : ℤ) :
    (∑' y : ↥(a • s : Set K), ((y : K) - a * x) ^ k) =
      (a : K) ^ k * ∑' y : s, ((y : K) - x) ^ k := by
  refine tsum_image_eq_smul (MulAction.toPerm a).injective.injOn (s := s)
    (f := fun y ↦ (y - x) ^ k) (g := fun y ↦ (y - a * x) ^ k) (c := (a : K) ^ k) ?_
  intro y _
  change ((a : K) * y - a * x) ^ k = (a : K) ^ k * (y - x) ^ k
  rw [← mul_sub, mul_zpow]

/-- The sum of inverse powers over a submodule scales with the inverse power of the unit. -/
theorem Submodule.tsum_inv_pow_smul {R K : Type*} [Semiring R] [Semifield K]
    [TopologicalSpace K] [ContinuousConstSMul K K] [T2Space K] [Module R K] [SMulCommClass K R K]
    {A B : Submodule R K} (a : Kˣ) (h : a • A = B) (n : ℕ) :
    (∑' w : B, ((w : K) ^ n)⁻¹) = ((a : K) ^ n)⁻¹ * ∑' w : A, ((w : K) ^ n)⁻¹ := by
  subst B
  simpa only [zpow_neg, zpow_natCast] using! tsum_zpow_smul_set (A : Set K) a (-(n : ℤ))
