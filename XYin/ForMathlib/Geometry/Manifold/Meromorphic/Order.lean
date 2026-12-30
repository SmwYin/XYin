/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Arithmetic

/-! # Order of a meromorphic function in one local coordinate -/

@[expose] public section

open Filter
open scoped Manifold Topology

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Order in the preferred chart. A vanishing punctured germ has order `⊤`, a pole has
negative order, and the convention for a nonmeromorphic germ is zero. -/
noncomputable def mmeromorphicOrderAt (f : M → E) (x : M) : WithTop ℤ :=
  meromorphicOrderAt (f ∘ (extChartAt 𝓘(𝕜) x).symm) (extChartAt 𝓘(𝕜) x x)

/-- A constant has order zero unless it vanishes identically, in which case its order is `⊤`. -/
theorem mmeromorphicOrderAt_const (x : M) (c : E) [Decidable (c = 0)] :
    mmeromorphicOrderAt 𝕜 (fun _ ↦ c) x = if c = 0 then ⊤ else 0 :=
  meromorphicOrderAt_const _ _

variable {𝕜} {f g : M → E} {x : M}

/-- The order on the model field agrees with the usual one-variable order. -/
@[simp] theorem mmeromorphicOrderAt_eq_meromorphicOrderAt (f : 𝕜 → E) (x : 𝕜) :
    mmeromorphicOrderAt 𝕜 f x = meromorphicOrderAt f x := rfl

/-- Agreement on a punctured neighborhood suffices for equality of orders. -/
theorem mmeromorphicOrderAt_congr (h : f =ᶠ[𝓝[≠] x] g) :
    mmeromorphicOrderAt 𝕜 f x = mmeromorphicOrderAt 𝕜 g x :=
  meromorphicOrderAt_congr ((eventuallyEq_comp_chart_symm_nhdsNE_iff 𝕜).mpr h)

/-- Infinite order means local vanishing away from the center, regardless of the value there. -/
theorem mmeromorphicOrderAt_eq_top_iff : mmeromorphicOrderAt 𝕜 f x = ⊤ ↔ ∀ᶠ y in 𝓝[≠] x, f y = 0 :=
  meromorphicOrderAt_eq_top_iff.trans
    (eventuallyEq_comp_chart_symm_nhdsNE_iff 𝕜 (f := f) (g := 0))

/-- A nonzero order excludes the default value assigned to a nonmeromorphic germ. -/
theorem mmeromorphicAt_of_mmeromorphicOrderAt_ne_zero (h : mmeromorphicOrderAt 𝕜 f x ≠ 0) :
    MMeromorphicAt 𝕜 f x :=
  meromorphicAt_of_meromorphicOrderAt_ne_zero h

/-- Negation leaves the order unchanged, including for a vanishing germ. -/
@[simp]
theorem mmeromorphicOrderAt_neg : mmeromorphicOrderAt 𝕜 (-f) x = mmeromorphicOrderAt 𝕜 f x :=
  (meromorphicOrderAt_neg (f := f ∘ (extChartAt 𝓘(𝕜) x).symm)).symm

/-- The order of a sum is at least the smaller order and can rise by cancellation. -/
theorem mmeromorphicOrderAt_add (hf : MMeromorphicAt 𝕜 f x) (hg : MMeromorphicAt 𝕜 g x) :
    min (mmeromorphicOrderAt 𝕜 f x) (mmeromorphicOrderAt 𝕜 g x) ≤
      mmeromorphicOrderAt 𝕜 (f + g) x :=
  meromorphicOrderAt_add hf hg

/-- A difference has order at least the minimum, with infinite order for equal germs. -/
theorem mmeromorphicOrderAt_sub (hf : MMeromorphicAt 𝕜 f x) (hg : MMeromorphicAt 𝕜 g x) :
    min (mmeromorphicOrderAt 𝕜 f x) (mmeromorphicOrderAt 𝕜 g x) ≤
      mmeromorphicOrderAt 𝕜 (f - g) x := by
  simpa [sub_eq_add_neg] using mmeromorphicOrderAt_add (g := -g) hf (MeromorphicAt.neg hg)

/-- A meromorphic scalar multiple has order equal to the sum of the scalar and vector orders. -/
theorem mmeromorphicOrderAt_smul {R : Type*} [NormedRing R] [NoZeroDivisors R]
    [Module R E] [IsBoundedSMul R E] [Module.IsTorsionFree R E]
    [NormedAlgebra 𝕜 R] [IsScalarTower 𝕜 R E] {a : M → R} (ha : MMeromorphicAt 𝕜 a x)
    (hf : MMeromorphicAt 𝕜 f x) :
    mmeromorphicOrderAt 𝕜 (a • f) x = mmeromorphicOrderAt 𝕜 a x + mmeromorphicOrderAt 𝕜 f x :=
  meromorphicOrderAt_smul ha hf

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra 𝕜 K] {u v : M → K}

/-- Orders add under multiplication, so a zero can cancel a pole. -/
theorem mmeromorphicOrderAt_mul {K : Type*} [NormedRing K] [NoZeroDivisors K]
    [NormedAlgebra 𝕜 K] {u v : M → K} (hu : MMeromorphicAt 𝕜 u x) (hv : MMeromorphicAt 𝕜 v x) :
    mmeromorphicOrderAt 𝕜 (u * v) x = mmeromorphicOrderAt 𝕜 u x + mmeromorphicOrderAt 𝕜 v x :=
  mmeromorphicOrderAt_smul hu hv

/-- The quotient rule for orders uses subtraction in `WithTop ℤ` even for a zero denominator. -/
theorem mmeromorphicOrderAt_div (hu : MMeromorphicAt 𝕜 u x) (hv : MMeromorphicAt 𝕜 v x) :
    mmeromorphicOrderAt 𝕜 (u / v) x = mmeromorphicOrderAt 𝕜 u x - mmeromorphicOrderAt 𝕜 v x :=
  meromorphicOrderAt_div hu hv

/-- Inversion negates every finite order and leaves `⊤` fixed. -/
theorem mmeromorphicOrderAt_inv : mmeromorphicOrderAt 𝕜 u⁻¹ x = -mmeromorphicOrderAt 𝕜 u x :=
  meromorphicOrderAt_inv (f := u ∘ (extChartAt 𝓘(𝕜) x).symm)

/-- A natural power multiplies the order by its exponent, giving order zero for `u ^ 0`. -/
theorem mmeromorphicOrderAt_pow {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NoZeroDivisors A]
    [Nontrivial A] {u : M → A} (hu : MMeromorphicAt 𝕜 u x) (n : ℕ) :
    mmeromorphicOrderAt 𝕜 (u ^ n) x = n * mmeromorphicOrderAt 𝕜 u x := by
  induction n with
  | zero =>
    classical
    simpa using! (mmeromorphicOrderAt_const 𝕜 x (1 : A))
  | succ n ih =>
    rw [pow_succ, mmeromorphicOrderAt_mul (hu.pow n) hu, ih]
    cases mmeromorphicOrderAt 𝕜 u x
    · rw [WithTop.add_top, WithTop.mul_top (by exact_mod_cast Nat.succ_ne_zero n)]
    · norm_cast
      push_cast
      ring
/-- For integer powers the same order formula covers both powers and reciprocals. -/
theorem mmeromorphicOrderAt_zpow (hu : MMeromorphicAt 𝕜 u x) (n : ℤ) :
    mmeromorphicOrderAt 𝕜 (u ^ n) x = n * mmeromorphicOrderAt 𝕜 u x :=
  meromorphicOrderAt_zpow hu
