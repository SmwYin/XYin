/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Analysis.Meromorphic.Basic
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Basic

/-!
# Pointwise arithmetic for meromorphic functions on a one-dimensional space

Scalar multiplication and polynomial evaluation work over normed algebras.
Products and powers work over normed algebras. Quotients may take values in a normed
field extension.
All operations here are pointwise. When poles cancel, the resulting value at the
singularity may differ from the value of the analytic extension.
-/

@[expose] public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : M → E} {K : Type*} [NontriviallyNormedField K] [NormedAlgebra 𝕜 K]
  {a b : M → K} {x : M} {s : Set M} {ι : Type*} {t : Finset ι}

namespace MMeromorphicAt

/-- Adding two functions meromorphic at `x` preserves meromorphy there. -/
theorem add (hf : MMeromorphicAt 𝕜 f x) (hg : MMeromorphicAt 𝕜 g x) : MMeromorphicAt 𝕜 (f + g) x :=
  MeromorphicAt.add hf hg

/-- The negative of a meromorphic function is meromorphic at the same point. -/
theorem neg (hf : MMeromorphicAt 𝕜 f x) : MMeromorphicAt 𝕜 (-f) x := MeromorphicAt.neg hf

/-- The difference is meromorphic at `x` even if the two functions have canceling poles. -/
theorem sub (hf : MMeromorphicAt 𝕜 f x) (hg : MMeromorphicAt 𝕜 g x) : MMeromorphicAt 𝕜 (f - g) x :=
  MeromorphicAt.sub hf hg

/-- A meromorphic scalar can multiply a meromorphic vector-valued function at `x`. -/
theorem smul {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower 𝕜 R E] {a : M → R}
    (ha : MMeromorphicAt 𝕜 a x) (hf : MMeromorphicAt 𝕜 f x) : MMeromorphicAt 𝕜 (a • f) x :=
  MeromorphicAt.smul ha hf

/-- The pointwise product of two scalar functions meromorphic at `x` is meromorphic at `x`. -/
theorem mul {K : Type*} [NormedRing K] [NormedAlgebra 𝕜 K] {a b : M → K}
    (ha : MMeromorphicAt 𝕜 a x) (hb : MMeromorphicAt 𝕜 b x) : MMeromorphicAt 𝕜 (a * b) x :=
  ha.smul hb

/-- A quotient is meromorphic at `x` without a nonvanishing assumption on the denominator. -/
theorem div (ha : MMeromorphicAt 𝕜 a x) (hb : MMeromorphicAt 𝕜 b x) : MMeromorphicAt 𝕜 (a / b) x :=
  MeromorphicAt.div ha hb

/-- Pointwise inversion preserves meromorphy at `x`, including when `a` vanishes near `x`. -/
theorem inv (ha : MMeromorphicAt 𝕜 a x) : MMeromorphicAt 𝕜 a⁻¹ x := MeromorphicAt.inv ha

/-- Taking a natural power preserves meromorphy at the point. -/
theorem pow {K : Type*} [NormedRing K] [NormedAlgebra 𝕜 K] {a : M → K}
    (ha : MMeromorphicAt 𝕜 a x) (n : ℕ) : MMeromorphicAt 𝕜 (a ^ n) x := by
  simpa only [MMeromorphicAt, Function.comp_def, Pi.pow_apply, Polynomial.eval_X_pow] using
    MeromorphicAt.polynomial_eval ha (Polynomial.X ^ n)

/-- An integer power is meromorphic at `x`, even for a negative exponent. -/
theorem zpow (ha : MMeromorphicAt 𝕜 a x) (n : ℤ) : MMeromorphicAt 𝕜 (a ^ n) x :=
  MeromorphicAt.zpow ha n

/-- Evaluating a polynomial at a function meromorphic at `x` preserves meromorphy there. -/
theorem polynomial_eval {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {a : M → R} (ha : MMeromorphicAt 𝕜 a x) (P : Polynomial R) :
    MMeromorphicAt 𝕜 (fun y ↦ P.eval (a y)) x := MeromorphicAt.polynomial_eval ha P

/-- A finite sum is meromorphic at `x` if every summand indexed by `t` is. -/
theorem sum {F : ι → M → E} (h : ∀ i ∈ t, MMeromorphicAt 𝕜 (F i) x) :
    MMeromorphicAt 𝕜 (∑ i ∈ t, F i) x :=
  Finset.sum_induction F (fun f ↦ MMeromorphicAt 𝕜 f x) (fun _ _ ↦ add)
    (MMeromorphicAt.const 𝕜 0 x) h

/-- A finite product is meromorphic at `x` if every factor indexed by `t` is. -/
theorem prod {K : Type*} [NormedCommRing K] [NormedAlgebra 𝕜 K]
    {F : ι → M → K} (h : ∀ i ∈ t, MMeromorphicAt 𝕜 (F i) x) :
    MMeromorphicAt 𝕜 (∏ i ∈ t, F i) x :=
  Finset.prod_induction F (fun f ↦ MMeromorphicAt 𝕜 f x) (fun _ _ ↦ mul)
    (MMeromorphicAt.const 𝕜 1 x) h

end MMeromorphicAt

namespace MMeromorphic

/-- Meromorphic functions into a normed space are closed under pointwise addition. -/
theorem add (hf : MMeromorphic 𝕜 f) (hg : MMeromorphic 𝕜 g) : MMeromorphic 𝕜 (f + g) :=
  fun y ↦ (hf y).add (hg y)

/-- Pointwise negation preserves global meromorphy. -/
theorem neg (hf : MMeromorphic 𝕜 f) : MMeromorphic 𝕜 (-f) := fun y ↦ (hf y).neg

/-- The pointwise difference of two meromorphic functions is meromorphic. -/
theorem sub (hf : MMeromorphic 𝕜 f) (hg : MMeromorphic 𝕜 g) : MMeromorphic 𝕜 (f - g) :=
  fun y ↦ (hf y).sub (hg y)

/-- Meromorphic scalar functions act pointwise on meromorphic vector-valued functions. -/
theorem smul {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower 𝕜 R E] {a : M → R}
    (ha : MMeromorphic 𝕜 a) (hf : MMeromorphic 𝕜 f) : MMeromorphic 𝕜 (a • f) :=
  fun y ↦ (ha y).smul (hf y)

/-- Scalar-valued meromorphic functions are closed under pointwise multiplication. -/
theorem mul {K : Type*} [NormedRing K] [NormedAlgebra 𝕜 K] {a b : M → K}
    (ha : MMeromorphic 𝕜 a) (hb : MMeromorphic 𝕜 b) : MMeromorphic 𝕜 (a * b) :=
  fun y ↦ (ha y).mul (hb y)

/-- Pointwise division preserves meromorphy, with division by zero interpreted in `K`. -/
theorem div (ha : MMeromorphic 𝕜 a) (hb : MMeromorphic 𝕜 b) : MMeromorphic 𝕜 (a / b) :=
  fun y ↦ (ha y).div (hb y)

/-- The pointwise inverse of a meromorphic scalar function is meromorphic. -/
theorem inv (ha : MMeromorphic 𝕜 a) : MMeromorphic 𝕜 a⁻¹ := fun y ↦ (ha y).inv

/-- A natural power of a meromorphic function is meromorphic. -/
theorem pow {K : Type*} [NormedRing K] [NormedAlgebra 𝕜 K] {a : M → K}
    (ha : MMeromorphic 𝕜 a) (n : ℕ) : MMeromorphic 𝕜 (a ^ n) := fun y ↦ (ha y).pow n

/-- Meromorphic functions are closed under integer powers with pointwise inversion. -/
theorem zpow (ha : MMeromorphic 𝕜 a) (n : ℤ) : MMeromorphic 𝕜 (a ^ n) := fun y ↦ (ha y).zpow n

/-- Substituting a meromorphic function into a polynomial gives a meromorphic function. -/
theorem polynomial_eval {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {a : M → R} (ha : MMeromorphic 𝕜 a) (P : Polynomial R) :
    MMeromorphic 𝕜 (fun y ↦ P.eval (a y)) := fun y ↦ (ha y).polynomial_eval P

/-- A finite sum of meromorphic vector-valued functions is meromorphic. -/
theorem sum {F : ι → M → E} (h : ∀ i ∈ t, MMeromorphic 𝕜 (F i)) : MMeromorphic 𝕜 (∑ i ∈ t, F i) :=
  fun y ↦ MMeromorphicAt.sum fun i hi ↦ h i hi y

/-- A finite product of meromorphic scalar functions is meromorphic. -/
theorem prod {K : Type*} [NormedCommRing K] [NormedAlgebra 𝕜 K]
    {F : ι → M → K} (h : ∀ i ∈ t, MMeromorphic 𝕜 (F i)) : MMeromorphic 𝕜 (∏ i ∈ t, F i) :=
  fun y ↦ MMeromorphicAt.prod fun i hi ↦ h i hi y

end MMeromorphic

namespace MMeromorphicOn

/-- Two functions meromorphic on `s` have a meromorphic sum on `s`. -/
theorem add (hf : MMeromorphicOn 𝕜 f s) (hg : MMeromorphicOn 𝕜 g s) : MMeromorphicOn 𝕜 (f + g) s :=
  fun y hy ↦ (hf y hy).add (hg y hy)

/-- Negating a function meromorphic on `s` preserves meromorphy throughout `s`. -/
theorem neg (hf : MMeromorphicOn 𝕜 f s) : MMeromorphicOn 𝕜 (-f) s := fun y hy ↦ (hf y hy).neg

/-- Subtracting functions meromorphic on `s` preserves meromorphy on `s`. -/
theorem sub (hf : MMeromorphicOn 𝕜 f s) (hg : MMeromorphicOn 𝕜 g s) : MMeromorphicOn 𝕜 (f - g) s :=
  fun y hy ↦ (hf y hy).sub (hg y hy)

/-- Scalar multiplication preserves meromorphy on a common set `s`. -/
theorem smul {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower 𝕜 R E] {a : M → R}
    (ha : MMeromorphicOn 𝕜 a s) (hf : MMeromorphicOn 𝕜 f s) : MMeromorphicOn 𝕜 (a • f) s :=
  fun y hy ↦ (ha y hy).smul (hf y hy)

/-- The product of scalar functions meromorphic on `s` is meromorphic on `s`. -/
theorem mul {K : Type*} [NormedRing K] [NormedAlgebra 𝕜 K] {a b : M → K}
    (ha : MMeromorphicOn 𝕜 a s) (hb : MMeromorphicOn 𝕜 b s) : MMeromorphicOn 𝕜 (a * b) s :=
  fun y hy ↦ (ha y hy).mul (hb y hy)

/-- The quotient is meromorphic throughout `s`, including the zeros of the denominator. -/
theorem div (ha : MMeromorphicOn 𝕜 a s) (hb : MMeromorphicOn 𝕜 b s) : MMeromorphicOn 𝕜 (a / b) s :=
  fun y hy ↦ (ha y hy).div (hb y hy)

/-- A function meromorphic on `s` has a pointwise inverse meromorphic on all of `s`. -/
theorem inv (ha : MMeromorphicOn 𝕜 a s) : MMeromorphicOn 𝕜 a⁻¹ s := fun y hy ↦ (ha y hy).inv

/-- Taking a natural power preserves meromorphy on `s`. -/
theorem pow {K : Type*} [NormedRing K] [NormedAlgebra 𝕜 K] {a : M → K}
    (ha : MMeromorphicOn 𝕜 a s) (n : ℕ) : MMeromorphicOn 𝕜 (a ^ n) s :=
  fun y hy ↦ (ha y hy).pow n

/-- All integer powers are meromorphic on `s`, even if `a` has zeros in `s`. -/
theorem zpow (ha : MMeromorphicOn 𝕜 a s) (n : ℤ) : MMeromorphicOn 𝕜 (a ^ n) s :=
  fun y hy ↦ (ha y hy).zpow n

/-- Polynomial evaluation preserves meromorphy on an arbitrary set. -/
theorem polynomial_eval {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {a : M → R} (ha : MMeromorphicOn 𝕜 a s) (P : Polynomial R) :
    MMeromorphicOn 𝕜 (fun y ↦ P.eval (a y)) s := fun y hy ↦ (ha y hy).polynomial_eval P

/-- Meromorphy on `s` of the summands indexed by `t` suffices for the sum on `s`. -/
theorem sum {F : ι → M → E} (h : ∀ i ∈ t, MMeromorphicOn 𝕜 (F i) s) :
    MMeromorphicOn 𝕜 (∑ i ∈ t, F i) s :=
  fun y hy ↦ MMeromorphicAt.sum fun i hi ↦ h i hi y hy

/-- Meromorphy on `s` of the factors indexed by `t` suffices for the product on `s`. -/
theorem prod {K : Type*} [NormedCommRing K] [NormedAlgebra 𝕜 K]
    {F : ι → M → K} (h : ∀ i ∈ t, MMeromorphicOn 𝕜 (F i) s) :
    MMeromorphicOn 𝕜 (∏ i ∈ t, F i) s :=
  fun y hy ↦ MMeromorphicAt.prod fun i hi ↦ h i hi y hy

end MMeromorphicOn

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

variable (𝕜 M A) in
/-- Pointwise meromorphic functions form a subring before fixing values at singularities. -/
def MMeromorphic.subring : Subring (M → A) where
  carrier := {f | MMeromorphic 𝕜 f}
  zero_mem' := MMeromorphic.const 𝕜 0
  one_mem' := MMeromorphic.const 𝕜 1
  add_mem' := MMeromorphic.add
  mul_mem' := MMeromorphic.mul
  neg_mem' := MMeromorphic.neg

/-- Membership in the pointwise subring is exactly chartwise meromorphy. -/
@[simp] theorem MMeromorphic.mem_subring_iff {a : M → A} :
    a ∈ MMeromorphic.subring 𝕜 M A ↔ MMeromorphic 𝕜 a :=
  Iff.rfl
