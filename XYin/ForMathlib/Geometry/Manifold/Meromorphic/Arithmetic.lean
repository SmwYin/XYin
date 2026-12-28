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

Addition and scalar multiplication work for a normed vector target. Multiplication,
division and polynomial evaluation below use scalar-valued functions.
-/

@[expose] public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : M → E} {a b : M → 𝕜} {x : M} {s : Set M} {ι : Type*} {t : Finset ι}

namespace MMeromorphicAt

theorem add (hf : MMeromorphicAt 𝕜 f x) (hg : MMeromorphicAt 𝕜 g x) :
    MMeromorphicAt 𝕜 (f + g) x := MeromorphicAt.add hf hg

theorem neg (hf : MMeromorphicAt 𝕜 f x) :
    MMeromorphicAt 𝕜 (-f) x := MeromorphicAt.neg hf

theorem sub (hf : MMeromorphicAt 𝕜 f x) (hg : MMeromorphicAt 𝕜 g x) :
    MMeromorphicAt 𝕜 (f - g) x := MeromorphicAt.sub hf hg

theorem smul (ha : MMeromorphicAt 𝕜 a x) (hf : MMeromorphicAt 𝕜 f x) :
    MMeromorphicAt 𝕜 (a • f) x := MeromorphicAt.smul ha hf

theorem mul (ha : MMeromorphicAt 𝕜 a x) (hb : MMeromorphicAt 𝕜 b x) :
    MMeromorphicAt 𝕜 (a * b) x := MeromorphicAt.mul ha hb

theorem div (ha : MMeromorphicAt 𝕜 a x) (hb : MMeromorphicAt 𝕜 b x) :
    MMeromorphicAt 𝕜 (a / b) x := MeromorphicAt.div ha hb

theorem inv (ha : MMeromorphicAt 𝕜 a x) :
    MMeromorphicAt 𝕜 a⁻¹ x := MeromorphicAt.inv ha

theorem pow (ha : MMeromorphicAt 𝕜 a x) (n : ℕ) :
    MMeromorphicAt 𝕜 (a ^ n) x := MeromorphicAt.pow ha n

theorem zpow (ha : MMeromorphicAt 𝕜 a x) (n : ℤ) :
    MMeromorphicAt 𝕜 (a ^ n) x := MeromorphicAt.zpow ha n

theorem polynomial_eval (ha : MMeromorphicAt 𝕜 a x) (P : Polynomial 𝕜) :
    MMeromorphicAt 𝕜 (fun y ↦ P.eval (a y)) x := MeromorphicAt.polynomial_eval ha P

theorem sum {F : ι → M → E} (h : ∀ i ∈ t, MMeromorphicAt 𝕜 (F i) x) :
    MMeromorphicAt 𝕜 (∑ i ∈ t, F i) x := by
  unfold MMeromorphicAt
  simp only [Function.comp_def, Finset.sum_apply]
  exact MeromorphicAt.fun_sum (G := fun i ↦ F i ∘ (extChartAt 𝓘(𝕜) x).symm) h

theorem prod {F : ι → M → 𝕜} (h : ∀ i ∈ t, MMeromorphicAt 𝕜 (F i) x) :
    MMeromorphicAt 𝕜 (∏ i ∈ t, F i) x := by
  unfold MMeromorphicAt
  simp only [Function.comp_def, Finset.prod_apply]
  exact MeromorphicAt.fun_prod (F := fun i ↦ F i ∘ (extChartAt 𝓘(𝕜) x).symm) h

end MMeromorphicAt

namespace MMeromorphic

theorem add (hf : MMeromorphic 𝕜 f) (hg : MMeromorphic 𝕜 g) :
    MMeromorphic 𝕜 (f + g) := fun y ↦ (hf y).add (hg y)

theorem neg (hf : MMeromorphic 𝕜 f) :
    MMeromorphic 𝕜 (-f) := fun y ↦ (hf y).neg

theorem sub (hf : MMeromorphic 𝕜 f) (hg : MMeromorphic 𝕜 g) :
    MMeromorphic 𝕜 (f - g) := fun y ↦ (hf y).sub (hg y)

theorem smul (ha : MMeromorphic 𝕜 a) (hf : MMeromorphic 𝕜 f) :
    MMeromorphic 𝕜 (a • f) := fun y ↦ (ha y).smul (hf y)

theorem mul (ha : MMeromorphic 𝕜 a) (hb : MMeromorphic 𝕜 b) :
    MMeromorphic 𝕜 (a * b) := fun y ↦ (ha y).mul (hb y)

theorem div (ha : MMeromorphic 𝕜 a) (hb : MMeromorphic 𝕜 b) :
    MMeromorphic 𝕜 (a / b) := fun y ↦ (ha y).div (hb y)

theorem inv (ha : MMeromorphic 𝕜 a) :
    MMeromorphic 𝕜 a⁻¹ := fun y ↦ (ha y).inv

theorem pow (ha : MMeromorphic 𝕜 a) (n : ℕ) :
    MMeromorphic 𝕜 (a ^ n) := fun y ↦ (ha y).pow n

theorem zpow (ha : MMeromorphic 𝕜 a) (n : ℤ) :
    MMeromorphic 𝕜 (a ^ n) := fun y ↦ (ha y).zpow n

theorem polynomial_eval (ha : MMeromorphic 𝕜 a) (P : Polynomial 𝕜) :
    MMeromorphic 𝕜 (fun y ↦ P.eval (a y)) := fun y ↦ (ha y).polynomial_eval P

theorem sum {F : ι → M → E} (h : ∀ i ∈ t, MMeromorphic 𝕜 (F i)) :
    MMeromorphic 𝕜 (∑ i ∈ t, F i) :=
  fun y ↦ MMeromorphicAt.sum fun i hi ↦ h i hi y

theorem prod {F : ι → M → 𝕜} (h : ∀ i ∈ t, MMeromorphic 𝕜 (F i)) :
    MMeromorphic 𝕜 (∏ i ∈ t, F i) :=
  fun y ↦ MMeromorphicAt.prod fun i hi ↦ h i hi y

end MMeromorphic

namespace MMeromorphicOn

theorem add (hf : MMeromorphicOn 𝕜 f s) (hg : MMeromorphicOn 𝕜 g s) :
    MMeromorphicOn 𝕜 (f + g) s := fun y hy ↦ (hf y hy).add (hg y hy)

theorem neg (hf : MMeromorphicOn 𝕜 f s) :
    MMeromorphicOn 𝕜 (-f) s := fun y hy ↦ (hf y hy).neg

theorem sub (hf : MMeromorphicOn 𝕜 f s) (hg : MMeromorphicOn 𝕜 g s) :
    MMeromorphicOn 𝕜 (f - g) s := fun y hy ↦ (hf y hy).sub (hg y hy)

theorem smul (ha : MMeromorphicOn 𝕜 a s) (hf : MMeromorphicOn 𝕜 f s) :
    MMeromorphicOn 𝕜 (a • f) s := fun y hy ↦ (ha y hy).smul (hf y hy)

theorem mul (ha : MMeromorphicOn 𝕜 a s) (hb : MMeromorphicOn 𝕜 b s) :
    MMeromorphicOn 𝕜 (a * b) s := fun y hy ↦ (ha y hy).mul (hb y hy)

theorem div (ha : MMeromorphicOn 𝕜 a s) (hb : MMeromorphicOn 𝕜 b s) :
    MMeromorphicOn 𝕜 (a / b) s := fun y hy ↦ (ha y hy).div (hb y hy)

theorem inv (ha : MMeromorphicOn 𝕜 a s) :
    MMeromorphicOn 𝕜 a⁻¹ s := fun y hy ↦ (ha y hy).inv

theorem pow (ha : MMeromorphicOn 𝕜 a s) (n : ℕ) :
    MMeromorphicOn 𝕜 (a ^ n) s := fun y hy ↦ (ha y hy).pow n

theorem zpow (ha : MMeromorphicOn 𝕜 a s) (n : ℤ) :
    MMeromorphicOn 𝕜 (a ^ n) s := fun y hy ↦ (ha y hy).zpow n

theorem polynomial_eval (ha : MMeromorphicOn 𝕜 a s) (P : Polynomial 𝕜) :
    MMeromorphicOn 𝕜 (fun y ↦ P.eval (a y)) s := fun y hy ↦ (ha y hy).polynomial_eval P

theorem sum {F : ι → M → E} (h : ∀ i ∈ t, MMeromorphicOn 𝕜 (F i) s) :
    MMeromorphicOn 𝕜 (∑ i ∈ t, F i) s :=
  fun y hy ↦ MMeromorphicAt.sum fun i hi ↦ h i hi y hy

theorem prod {F : ι → M → 𝕜} (h : ∀ i ∈ t, MMeromorphicOn 𝕜 (F i) s) :
    MMeromorphicOn 𝕜 (∏ i ∈ t, F i) s :=
  fun y hy ↦ MMeromorphicAt.prod fun i hi ↦ h i hi y hy

end MMeromorphicOn

variable (𝕜 M) in
/-- Pointwise meromorphic functions form a subring before fixing values at singularities. -/
def MMeromorphic.subring : Subring (M → 𝕜) where
  carrier := {f | MMeromorphic 𝕜 f}
  zero_mem' := MMeromorphic.const 𝕜 0
  one_mem' := MMeromorphic.const 𝕜 1
  add_mem' := MMeromorphic.add
  mul_mem' := MMeromorphic.mul
  neg_mem' := MMeromorphic.neg

@[simp] theorem MMeromorphic.mem_subring_iff :
    a ∈ MMeromorphic.subring 𝕜 M ↔ MMeromorphic 𝕜 a := Iff.rfl
