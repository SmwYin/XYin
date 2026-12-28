/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Xiangmiao Yin
-/
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.RingTheory.Valuation.Basic
import XYin.ForMathlib.Analysis.Meromorphic.Germ.Field

/-! # Orders, valuations and divisors of meromorphic germs -/

open Filter Set Topology

section Germs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {f g : 𝕜 → 𝕜} {x : 𝕜}

namespace MeromorphicOn.GermRing

/-!
### Order at a Point
-/

/-- The order of a meromorphic germ at a point, defined as the order of the chosen
representative. On preperfect sets, this is the order of any representative, see
`MeromorphicOn.GermRing.orderAt_coe`. -/
noncomputable def orderAt (a : germRing 𝕜 U) (x : 𝕜) : WithTop ℤ :=
  meromorphicOrderAt (out a) x

/-- On preperfect sets, the order of a germ at a point of `U` equals the order of any
meromorphic representative. -/
theorem orderAt_coe (hU : Preperfect U) (hf : MeromorphicOn f U) (hx : x ∈ U)
    {a : germRing 𝕜 U} (hfa : (f : Germ (codiscreteWithin U) 𝕜) = a) :
    orderAt a x = meromorphicOrderAt f x :=
  (meromorphicOrderAt_congr
    ((hf x hx).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (meromorphicOn_out a x hx) hx hU (out_eventuallyEq hfa))).symm

/-- The order at points of a preperfect set is additive on products of germs. -/
theorem orderAt_mul (hU : Preperfect U) (hx : x ∈ U) (a b : germRing 𝕜 U) :
    orderAt (a * b) x = orderAt a x + orderAt b x := by
  rw [orderAt_coe hU ((meromorphicOn_out a).mul (meromorphicOn_out b)) hx
    (by push_cast [coe_out]; rfl)]
  exact meromorphicOrderAt_mul (meromorphicOn_out a x hx) (meromorphicOn_out b x hx)

/-- On a preperfect set, a germ vanishes iff its order is infinite at every point of `U`. -/
theorem eq_zero_iff_forall_orderAt_eq_top (hU : Preperfect U) {a : germRing 𝕜 U} :
    a = 0 ↔ ∀ x ∈ U, orderAt a x = ⊤ := by
  rw [Subtype.ext_iff, ← coe_out a]
  exact coe_eq_zero_iff (meromorphicOn_out a) hU

/-- On a preconnected set with at least two points, nonzero germs have finite order at every
point of `U`. In particular, `orderAt · x` restricts to a `ℤ`-valued valuation on the field of
meromorphic germs, see `MeromorphicOn.GermRing.orderAtAddValuation`. -/
theorem orderAt_ne_top (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) {a : germRing 𝕜 U}
    (ha : a ≠ 0) (hx : x ∈ U) : orderAt a x ≠ ⊤ := by
  have hU := h₁U.preperfect_of_nontrivial h₂U
  have h : ¬∀ y ∈ U, orderAt a y = ⊤ := fun h ↦ ha ((eq_zero_iff_forall_orderAt_eq_top hU).2 h)
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  exact ((meromorphicOn_out a).exists_meromorphicOrderAt_ne_top_iff_forall
    ⟨h₂U.nonempty, h₁U⟩).1 ⟨⟨y, hy⟩, hne⟩ ⟨x, hx⟩

/-- The zero germ has infinite order at every point of a preperfect set. -/
@[simp]
theorem orderAt_zero (hU : Preperfect U) (hx : x ∈ U) : orderAt (0 : germRing 𝕜 U) x = ⊤ :=
  (eq_zero_iff_forall_orderAt_eq_top hU).1 rfl x hx

/-- The unit germ has order zero at every point of a preperfect set. -/
@[simp]
theorem orderAt_one (hU : Preperfect U) (hx : x ∈ U) : orderAt (1 : germRing 𝕜 U) x = 0 := by
  classical
  rw [orderAt_coe hU (f := fun _ ↦ 1) (MeromorphicOn.const 1) hx rfl]
  simp [meromorphicOrderAt_const]

/-- A nonzero constant germ has order zero at every point of a preperfect set. -/
theorem orderAt_algebraMap (hU : Preperfect U) (hx : x ∈ U) {c : 𝕜} (hc : c ≠ 0) :
    orderAt (algebraMap 𝕜 (germRing 𝕜 U) c) x = 0 := by
  classical
  rw [orderAt_coe hU (f := fun _ ↦ c) (MeromorphicOn.const c) hx rfl]
  simp [meromorphicOrderAt_const, hc]

/-- The order of the negative of a germ is the order of the germ. -/
@[simp]
theorem orderAt_neg (hU : Preperfect U) (hx : x ∈ U) (a : germRing 𝕜 U) :
    orderAt (-a) x = orderAt a x := by
  rw [orderAt_coe hU (meromorphicOn_out a).neg hx (by rw [Germ.coe_neg, coe_out]; rfl),
    ← meromorphicOrderAt_neg]
  rfl

/-- The order of the inverse of a germ is the negative of the order. -/
@[simp]
theorem orderAt_inv (hU : Preperfect U) (hx : x ∈ U) (a : germRing 𝕜 U) :
    orderAt a⁻¹ x = -orderAt a x := by
  rw [orderAt_coe hU (meromorphicOn_out a).inv hx (by rw [Germ.coe_inv, coe_out, coe_inv]),
    meromorphicOrderAt_inv]
  rfl

/-- The order of a quotient of germs is the difference of the orders. -/
theorem orderAt_div (hU : Preperfect U) (hx : x ∈ U) (a b : germRing 𝕜 U) :
    orderAt (a / b) x = orderAt a x - orderAt b x := by
  rw [div_eq_mul_inv, orderAt_mul hU hx, orderAt_inv hU hx, sub_eq_add_neg]

/-- The order of a sum of germs is at least the minimum of the orders of the summands. -/
theorem min_orderAt_le_orderAt_add (hU : Preperfect U) (hx : x ∈ U) (a b : germRing 𝕜 U) :
    min (orderAt a x) (orderAt b x) ≤ orderAt (a + b) x := by
  rw [orderAt_coe hU ((meromorphicOn_out a).add (meromorphicOn_out b)) hx (a := a + b)
    (by push_cast [coe_out]; rfl), orderAt, orderAt]
  exact meromorphicOrderAt_add (meromorphicOn_out a x hx) (meromorphicOn_out b x hx)

/-- On a preperfect set, the order at a point `x ∈ U` is an additive valuation on the ring of
meromorphic germs. -/
noncomputable def orderAtAddValuation (hU : Preperfect U) (hx : x ∈ U) :
    AddValuation (germRing 𝕜 U) (WithTop ℤ) :=
  AddValuation.of (orderAt · x) (orderAt_zero hU hx) (orderAt_one hU hx)
    (min_orderAt_le_orderAt_add hU hx) (fun a b ↦ orderAt_mul hU hx a b)

@[simp]
theorem orderAtAddValuation_apply (hU : Preperfect U) (hx : x ∈ U) (a : germRing 𝕜 U) :
    orderAtAddValuation hU hx a = orderAt a x :=
  rfl

/-!
### The Divisor of a Germ
-/

/-- The divisor of a meromorphic germ, defined as the divisor of the chosen representative. On
preperfect sets, this is the divisor of any representative, see
`MeromorphicOn.GermRing.divisor_coe`. -/
noncomputable def divisor (a : germRing 𝕜 U) : Function.locallyFinsuppWithin U ℤ :=
  MeromorphicOn.divisor (out a) U

/-- On preperfect sets, the divisor of a germ equals the divisor of any meromorphic
representative. -/
theorem divisor_coe (hU : Preperfect U) (hf : MeromorphicOn f U) {a : germRing 𝕜 U}
    (hfa : (f : Germ (codiscreteWithin U) 𝕜) = a) :
    divisor a = MeromorphicOn.divisor f U :=
  divisor_of_eventuallyEq_codiscreteWithin_preperfect (meromorphicOn_out a) hf hU
    (out_eventuallyEq hfa).symm

/-- On a preconnected set with at least two points, the divisor is additive on products of
nonzero germs. In particular, it restricts to a group homomorphism on the units of the field of
meromorphic germs. -/
theorem divisor_mul (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) {a b : germRing 𝕜 U}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    divisor (a * b) = divisor a + divisor b := by
  have hU := h₁U.preperfect_of_nontrivial h₂U
  rw [divisor_coe hU ((meromorphicOn_out a).mul (meromorphicOn_out b))
    (by push_cast [coe_out]; rfl)]
  exact MeromorphicOn.divisor_mul (meromorphicOn_out a) (meromorphicOn_out b)
    (fun z hz ↦ orderAt_ne_top h₁U h₂U ha hz) (fun z hz ↦ orderAt_ne_top h₁U h₂U hb hz)

/-- On a preperfect set, the divisor of the inverse germ is the negative of the divisor. -/
theorem divisor_inv (hU : Preperfect U) (a : germRing 𝕜 U) : divisor a⁻¹ = -divisor a := by
  rw [divisor_coe hU (meromorphicOn_out a).inv (by rw [Germ.coe_inv, coe_out, coe_inv])]
  exact MeromorphicOn.divisor_inv

/-- On a preperfect set, the divisor of the zero germ vanishes. -/
@[simp]
theorem divisor_zero (hU : Preperfect U) : divisor (0 : germRing 𝕜 U) = 0 := by
  rw [divisor_coe hU (f := fun _ ↦ 0) (MeromorphicOn.const 0) rfl]
  exact MeromorphicOn.divisor_const 0

/-- On a preperfect set, the divisor of the unit germ vanishes. -/
@[simp]
theorem divisor_one (hU : Preperfect U) : divisor (1 : germRing 𝕜 U) = 0 := by
  rw [divisor_coe hU (f := fun _ ↦ 1) (MeromorphicOn.const 1) rfl]
  exact MeromorphicOn.divisor_const 1

/-- On a preperfect set, the divisor of a constant germ vanishes. -/
@[simp]
theorem divisor_algebraMap (hU : Preperfect U) (c : 𝕜) :
    divisor (algebraMap 𝕜 (germRing 𝕜 U) c) = 0 := by
  rw [divisor_coe hU (f := fun _ ↦ c) (MeromorphicOn.const c) rfl]
  exact MeromorphicOn.divisor_const c

/-- On a preconnected set with at least two points, the divisor of a quotient of nonzero germs
is the difference of the divisors. -/
theorem divisor_div (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) {a b : germRing 𝕜 U}
    (ha : a ≠ 0) (hb : b ≠ 0) : divisor (a / b) = divisor a - divisor b := by
  have : Fact (IsPreconnected U) := ⟨h₁U⟩
  have : Fact U.Nontrivial := ⟨h₂U⟩
  rw [div_eq_mul_inv, divisor_mul h₁U h₂U ha (inv_ne_zero hb),
    divisor_inv (h₁U.preperfect_of_nontrivial h₂U), sub_eq_add_neg]

end MeromorphicOn.GermRing

end Germs
