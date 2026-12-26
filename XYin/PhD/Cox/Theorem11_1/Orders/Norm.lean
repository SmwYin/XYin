/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import XYin.PhD.Cox.Theorem11_1.Orders.Quadratic

/-!
# Ideal and element norms in quadratic orders

The ideal norm is the additive index. We compute it for principal ideals and in
normalized coordinates, then use conjugation to prove multiplicativity for invertible ideals.
-/

open scoped nonZeroDivisors Pointwise NumberField

noncomputable section

namespace Cox.Order

variable {K : IntermediateField ℚ ℂ}
variable [hNF : NumberField K]
variable (O : Subalgebra ℤ K) [hO : IsOrder O]
variable [hIQ : IsImaginaryQuadraticField K]

include hNF hO
omit hIQ

/-- The norm of an integral ideal is its additive index; Cox, p. 134. -/
def idealNorm (a : Ideal O) : ℕ := Nat.card (O ⧸ a)

/-- The absolute determinant norm of an order element; Cox, Lemma 7.14(i), p. 140. -/
def elementNorm (α : O) : ℕ := (Algebra.norm ℤ α).natAbs

/-- Cox, Proposition 7.4: package an integral invertible ideal as a unit fractional ideal. -/
def integralIdealUnit (a : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K)) :
    (FractionalIdeal O⁰ K)ˣ := ha.unit

omit hNF hO in
/-- Cox, Proposition 7.4, the underlying fractional ideal of an integral ideal. -/
theorem coe_integralIdealUnit (a : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K)) :
    (integralIdealUnit O a ha : FractionalIdeal O⁰ K) = a :=
  ha.unit_spec

/-- Cox, p. 134 and Exercise 7.4: a nonzero ideal has positive finite norm. -/
theorem idealNorm_pos (a : Ideal O) (ha : a ≠ ⊥) : 0 < idealNorm O a := by
  obtain ⟨α, hαa, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  let N : Submodule ℤ O := a.restrictScalars ℤ
  let g : O →ₗ[ℤ] N :=
    { toFun := fun x => ⟨α * x, a.mul_mem_right x hαa⟩
      map_add' := fun x y => Subtype.ext (mul_add α x y)
      map_smul' := fun n x => Subtype.ext (mul_smul_comm n α x) }
  have hg : Function.Injective g := fun x y h =>
    mul_left_cancel₀ hα0 (congrArg Subtype.val h)
  have hrank : Module.finrank ℤ N = Module.finrank ℤ O :=
    le_antisymm (Submodule.finrank_le N) (LinearMap.finrank_le_finrank_of_injective hg)
  haveI := Submodule.finiteQuotientOfFreeOfRankEq N hrank
  haveI : Finite (O ⧸ a) :=
    Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv ℤ a).toEquiv
  exact Nat.card_pos

/-- Cox, Lemma 7.14(i), p. 140. -/
theorem idealNorm_span_singleton (α : O) :
    idealNorm O (Ideal.span {α}) = elementNorm O α := by
  classical
  rcases eq_or_ne α 0 with rfl | hα
  · have hinf : Infinite O := Infinite.of_injective (fun n : ℕ => (n : O)) fun m n h => by
      have h' := congrArg (fun y : O => (y : K)) h
      simpa using h'
    rw [idealNorm, elementNorm, Set.singleton_zero, Ideal.span_zero,
      Nat.card_congr (RingEquiv.quotientBot O).toEquiv, Nat.card_eq_zero_of_infinite,
      Algebra.norm_zero, Int.natAbs_zero]
  · let b := Module.Free.chooseBasis ℤ O
    have h := Submodule.natAbs_det_basis_change b ((Ideal.span {α}).restrictScalars ℤ)
      (Ideal.basisSpanSingleton b hα)
    rw [idealNorm, ← Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv ℤ
      (Ideal.span {α})).toEquiv, ← h, elementNorm]
    have hv : (Subtype.val ∘ Ideal.basisSpanSingleton b hα) = (Algebra.lmul ℤ O α) ∘ b := by
      ext i
      simp [Ideal.basisSpanSingleton_apply]
    have hdet : b.det ((Algebra.lmul ℤ O α) ∘ b) = Algebra.norm ℤ α := by
      rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, Algebra.norm_apply]
    rw [← hdet, ← hv]
    rfl

include hIQ in
/-- Cox, Lemma 7.14(i), p. 140, compatibility with the quadratic field norm. -/
theorem elementNorm_eq_fieldNorm (α : O) :
    (elementNorm O α : ℚ) = Algebra.norm ℚ (α : K) := by
  have h := Algebra.norm_localization (R := ℤ) (S := O) (Rₘ := ℚ) (Sₘ := K) ℤ⁰ α
  have hnn : 0 ≤ Algebra.norm ℚ (α : K) := by
    have h2 := fieldNorm_eq_mul_conj (α : K)
    rw [Complex.star_def, Complex.mul_conj] at h2
    have h3 : ((Algebra.norm ℚ (α : K) : ℚ) : ℝ) = Complex.normSq ((α : K) : ℂ) := by
      exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ ((Algebra.norm ℚ (α : K) : ℚ) : ℝ) := h3 ▸ Complex.normSq_nonneg _
    exact_mod_cast h4
  rw [elementNorm, Nat.cast_natAbs, Int.cast_abs, ← eq_intCast (algebraMap ℤ ℚ), ← h]
  exact abs_of_nonneg hnn

/-- Cox, equation (7.15), p. 140. -/
theorem idealNorm_principal_mul (α : O) (a : Ideal O) (hα : α ≠ 0) :
    idealNorm O (Ideal.span {α} * a) = elementNorm O α * idealNorm O a := by
  let Kα := (Ideal.span {α}).toAddSubgroup
  let H := (Ideal.span {α} * a).toAddSubgroup
  have hle : H ≤ Kα := Ideal.mul_le_left
  let φ : O →+ Kα :=
    { toFun := fun x => ⟨α * x, Ideal.mem_span_singleton'.mpr ⟨x, mul_comm x α⟩⟩
      map_zero' := Subtype.ext (mul_zero α)
      map_add' := fun x y => Subtype.ext (mul_add α x y) }
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨x, Subtype.ext (mul_comm α x)⟩
  have hcomap : (H.addSubgroupOf Kα).comap φ = a.toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf,
      Submodule.mem_toAddSubgroup]
    change α * x ∈ Ideal.span {α} * a ↔ x ∈ a
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rwa [mul_left_cancel₀ hα hzx] at hz
    · exact fun hx => ⟨x, hx, rfl⟩
  have hrel : H.relIndex Kα = idealNorm O a := by
    rw [AddSubgroup.relIndex, ← AddSubgroup.index_comap_of_surjective _ hφ, hcomap,
      AddSubgroup.index_eq_card]
    rfl
  have hK : Kα.index = elementNorm O α := by
    rw [← idealNorm_span_singleton O α, AddSubgroup.index_eq_card]
    rfl
  have hH : idealNorm O (Ideal.span {α} * a) = H.index := by
    rw [AddSubgroup.index_eq_card]
    rfl
  rw [hH, ← AddSubgroup.relIndex_mul_index hle, hrel, hK, mul_comm]

include hIQ in
/-- Cox, conjugation preserves an imaginary quadratic order, pp. 134–136. -/
theorem exists_conjugation :
    ∃ σ : O ≃+* O, ∀ x : O, ((σ x : K) : ℂ) = star ((x : K) : ℂ) := by
  have htr : ∀ x : O, ∃ t : ℤ, Algebra.trace ℚ K (x : K) = (t : ℚ) := fun x =>
    ((isIntegral_iff_trace_norm_int (x : K)).mp (isIntegral_of_mem O x.2)).1
  let f : O → O := fun x => ⟨(Algebra.trace ℚ K (x : K) : K) - x, by
    obtain ⟨t, ht⟩ := htr x
    rw [ht]
    exact O.sub_mem (by simp) x.2⟩
  have hf : ∀ x : O, ((f x : K) : ℂ) = star ((x : K) : ℂ) := fun x =>
    (star_coe_eq_trace_sub (x : K)).symm
  have hinj : ∀ y z : O, ((y : K) : ℂ) = ((z : K) : ℂ) → y = z := fun y z h =>
    Subtype.ext (Subtype.ext h)
  have hff : ∀ x, f (f x) = x := fun x => hinj _ _ (by rw [hf, hf, star_star])
  refine ⟨
    { toFun := f
      invFun := f
      left_inv := hff
      right_inv := hff
      map_mul' := fun x y => hinj _ _ ?_
      map_add' := fun x y => hinj _ _ ?_ }, hf⟩
  · rw [hf]
    push_cast
    rw [star_mul', hf, hf]
  · rw [hf]
    push_cast
    rw [star_add, hf, hf]

omit hNF hO in
/-- Membership in an integral ideal with normalized coordinates `α[1, τ]`, inside `K`. -/
theorem mem_coeIdeal_iff_of_coord (a : Ideal O) (α : Kˣ) (τ : K)
    (hcoord : ((a : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ =
      (α : K) • Submodule.span ℤ ({1, τ} : Set K)) (y : K) :
    y ∈ (a : FractionalIdeal O⁰ K) ↔ ∃ m n : ℤ, y = (α : K) * (m + n * τ) := by
  rw [← FractionalIdeal.mem_coe, ← Submodule.restrictScalars_mem ℤ, hcoord,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hz
    exact ⟨m, n, by simp [smul_eq_mul, zsmul_eq_mul]⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m + n * τ, Submodule.mem_span_pair.mpr ⟨m, n, by simp [zsmul_eq_mul]⟩, rfl⟩

omit hNF hO in
/-- Membership in an integral ideal with normalized coordinates `α[1, τ]`. -/
theorem mem_iff_of_coord (a : Ideal O) (α : Kˣ) (τ : K)
    (hcoord : ((a : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ =
      (α : K) • Submodule.span ℤ ({1, τ} : Set K)) (y : O) :
    y ∈ a ↔ ∃ m n : ℤ, (y : K) = (α : K) * (m + n * τ) := by
  rw [← mem_coeIdeal_iff_of_coord O a α τ hcoord, FractionalIdeal.mem_coeIdeal]
  exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨y', hy', e⟩ => by rwa [← Subtype.ext e]⟩

omit hNF hO in
/-- An element of the fractional ideal of an integral ideal lies in the order. -/
theorem mem_of_mem_coeIdeal (a : Ideal O) {y : K} (hy : y ∈ (a : FractionalIdeal O⁰ K)) :
    y ∈ O := by
  obtain ⟨y', -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  exact y'.2

omit hNF hO in
/-- Cox, Lemma 7.5, pp. 135–136: the order of a proper lattice `α[1, τ]` is `[1, Aτ]`. -/
theorem toSubmodule_eq_normalized_span (a : FractionalIdeal O⁰ K) (ha : IsUnit a)
    (α : Kˣ) (τ : K) (A B C : ℤ) (hA : A ≠ 0) (hτ : LinearIndependent ℚ ![1, τ])
    (hq : (A : K) * τ ^ 2 + B * τ + C = 0)
    (hprim : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1)
    (hcoord : (a : Submodule O K).restrictScalars ℤ =
      (α : K) • Submodule.span ℤ ({1, τ} : Set K)) :
    O.toSubmodule = Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
  have hmem : ∀ y : K, y ∈ a ↔ ∃ z ∈ Submodule.span ℤ ({1, τ} : Set K), (α : K) * z = y := by
    intro y
    rw [← FractionalIdeal.mem_coe, ← Submodule.restrictScalars_mem ℤ, hcoord,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [smul_eq_mul]
  ext x
  rw [Subalgebra.mem_toSubmodule, ← IsProper.multiplier_iff O (isProper_of_isUnit O ha) x,
    ← normalized_multiplier_iff τ hτ A B C hA hq hprim x]
  constructor
  · intro h z hz
    obtain ⟨w, hw, hw'⟩ := (hmem _).mp (h _ ((hmem _).mpr ⟨z, hz, rfl⟩))
    have e : x * z = w := mul_left_cancel₀ α.ne_zero (by rw [hw']; ring)
    rwa [e]
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := (hmem y).mp hy
    exact (hmem _).mpr ⟨x * z, h z hz, by ring⟩

include hIQ in
/-- Cox, equation (7.16), p. 140: compute a proper ideal norm in normalized coordinates. -/
theorem idealNorm_normalized (a : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K))
    (α : Kˣ) (τ : K) (A B C : ℤ) (hA : 0 < A)
    (hτ : LinearIndependent ℚ ![1, τ])
    (hq : (A : K) * τ ^ 2 + B * τ + C = 0)
    (hprim : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1)
    (hcoord : ((a : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ =
      (α : K) • Submodule.span ℤ ({1, τ} : Set K)) :
    (idealNorm O a : ℚ) = Algebra.norm ℚ (α : K) / A := by
  have hOspan := toSubmodule_eq_normalized_span O _ ha α τ A B C hA.ne' hτ hq hprim hcoord
  have hαK : (α : K) ≠ 0 := α.ne_zero
  have hrange : Set.range ![(1 : K), τ] = {1, τ} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have hliZ : LinearIndependent ℤ ![(1 : K), τ] := LinearIndependent.restrict_scalars' (R := ℤ) hτ
  let S := Submodule.span ℤ (Set.range ![(1 : K), τ])
  let bs : Module.Basis (Fin 2) ℤ S := Module.Basis.span hliZ
  have hmemK := mem_coeIdeal_iff_of_coord O a α τ hcoord
  have hmemO := mem_iff_of_coord O a α τ hcoord
  have hinO : ∀ y : K, y ∈ (a : FractionalIdeal O⁰ K) → y ∈ O := fun y hy =>
    mem_of_mem_coeIdeal O a hy
  let α' : O := ⟨α, hinO _ ((hmemK _).mpr ⟨1, 0, by simp⟩)⟩
  let β : O := ⟨(α : K) * τ, hinO _ ((hmemK _).mpr ⟨0, 1, by simp⟩)⟩
  have hα'a : α' ∈ a := (hmemO α').mpr ⟨1, 0, by simp [α']⟩
  have hβa : β ∈ a := (hmemO β).mpr ⟨0, 1, by simp [β]⟩
  let φ : a.toAddSubgroup →+ S :=
    { toFun := fun y => ⟨(y.1 : K) / α, by
        obtain ⟨m, n, hmn⟩ := (hmemO y.1).mp y.2
        change _ ∈ Submodule.span ℤ (Set.range ![(1 : K), τ])
        rw [hmn, mul_div_cancel_left₀ _ hαK, hrange]
        exact Submodule.mem_span_pair.mpr ⟨m, n, by simp [zsmul_eq_mul]⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp [add_div]) }
  let ψ : a.toAddSubgroup →+ ZMod A.natAbs :=
    (Int.castAddHom (ZMod A.natAbs)).comp ((bs.coord 1).toAddMonoidHom.comp φ)
  have hcoordval : ∀ (z : S) (m n : ℤ), (z : K) = m + n * τ → bs.repr z 1 = n := by
    intro z m n hz
    have e : z = m • bs 0 + n • bs 1 := by
      apply Subtype.ext
      rw [hz, Module.Basis.span_apply, Module.Basis.span_apply]
      simp [zsmul_eq_mul]
    rw [e, map_add, map_zsmul, map_zsmul, bs.repr_self, bs.repr_self]
    simp
  have hψ : ∀ (y : a.toAddSubgroup) (m n : ℤ), (y.1 : K) = (α : K) * (m + n * τ) →
      ψ y = n := by
    intro y m n hy
    have h := hcoordval (φ y) m n (by
      change (y.1 : K) / α = _
      rw [hy, mul_div_cancel_left₀ _ hαK])
    simp [ψ, Module.Basis.coord_apply, h]
  have hsurj : Function.Surjective ψ := by
    intro k
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    refine ⟨k • ⟨β, hβa⟩, ?_⟩
    rw [map_zsmul, hψ ⟨β, hβa⟩ 0 1 (by simp [β])]
    simp
  have hker : ψ.ker = (Ideal.span {α'}).toAddSubgroup.addSubgroupOf a.toAddSubgroup := by
    ext ⟨y, hy⟩
    obtain ⟨m, n, hmn⟩ := (hmemO y).mp hy
    rw [AddMonoidHom.mem_ker, hψ ⟨y, hy⟩ m n hmn, AddSubgroup.mem_addSubgroupOf,
      Submodule.mem_toAddSubgroup, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨k, rfl⟩
      have hz : (m : K) + k * ((A : K) * τ) ∈ O := by
        rw [← Subalgebra.mem_toSubmodule, hOspan]
        exact Submodule.mem_span_pair.mpr ⟨m, k, by simp [zsmul_eq_mul]⟩
      refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
      change ((m : K) + k * ((A : K) * τ)) * α = (y : K)
      rw [hmn]
      push_cast
      ring
    · rintro ⟨z, hz⟩
      have hzO : (z : K) ∈ Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
        rw [← hOspan]
        exact z.2
      obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hzO
      have h1 : (z : K) * α = (y : K) := congrArg Subtype.val hz
      have h2 : m • (1 : K) + n • τ = p • (1 : K) + (q * A) • τ := by
        apply mul_left_cancel₀ hαK
        rw [← hpq] at h1
        simp only [zsmul_eq_mul, mul_one] at h1 ⊢
        push_cast
        linear_combination -hmn - h1
      exact ⟨q, by rw [(hliZ.eq_of_pair h2).2, mul_comm]⟩
  have hle : (Ideal.span {α'}).toAddSubgroup ≤ a.toAddSubgroup := by
    intro x hx
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα'a)) hx
  have hmul := AddSubgroup.relIndex_mul_index hle
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    AddSubgroup.card_top, Nat.card_zmod] at hmul
  have h1 : a.toAddSubgroup.index = idealNorm O a := by
    rw [AddSubgroup.index_eq_card]
    rfl
  have h2 : (Ideal.span {α'}).toAddSubgroup.index = elementNorm O α' := by
    rw [AddSubgroup.index_eq_card, ← idealNorm_span_singleton O α']
    rfl
  rw [h1, h2] at hmul
  have h3 : (elementNorm O α' : ℚ) = Algebra.norm ℚ (α : K) := elementNorm_eq_fieldNorm O α'
  have hAabs : (A.natAbs : ℚ) = A := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hA)]
  rw [eq_div_iff (by exact_mod_cast hA.ne' : (A : ℚ) ≠ 0), ← h3, ← hmul]
  push_cast
  rw [hAabs]
  ring

omit hNF hO in
include hIQ in
/-- Cox, Exercise 7.12: the trace of a normalized quadratic root is `-B/A`. -/
theorem trace_eq_of_quadratic (τ : K) (hτ : LinearIndependent ℚ ![1, τ]) (A B C : ℤ)
    (hA : A ≠ 0) (hq : (A : K) * τ ^ 2 + B * τ + C = 0) :
    Algebra.trace ℚ K τ = -(B : ℚ) / A := by
  have h1 := quadratic_characteristic_relation τ
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  rw [LinearIndependent.pair_iff] at hτ
  have h2 := hτ (C - A * Algebra.norm ℚ τ) (A * Algebra.trace ℚ K τ + B) (by
    simp only [Rat.smul_def, mul_one]
    push_cast
    linear_combination (-(A : K)) * h1 + hq)
  field_simp
  linarith [h2.2]

omit hNF hO in
include hIQ in
/-- Complex conjugation on `K`, written as trace minus identity, is multiplicative. -/
theorem trace_sub_mul (x y : K) :
    (Algebra.trace ℚ K (x * y) : K) - x * y =
      ((Algebra.trace ℚ K x : K) - x) * ((Algebra.trace ℚ K y : K) - y) := by
  apply Subtype.ext
  rw [← star_coe_eq_trace_sub, IntermediateField.coe_mul, IntermediateField.coe_mul,
    ← star_coe_eq_trace_sub, ← star_coe_eq_trace_sub, star_mul']

omit hNF hO in
/-- Trace minus identity is additive. -/
theorem trace_sub_add (x y : K) :
    (Algebra.trace ℚ K (x + y) : K) - (x + y) =
      ((Algebra.trace ℚ K x : K) - x) + ((Algebra.trace ℚ K y : K) - y) := by
  rw [map_add]
  push_cast
  ring

omit hNF hO in
include hIQ in
/-- Trace minus identity fixes the integers. -/
theorem trace_sub_intCast (m : ℤ) : (Algebra.trace ℚ K (m : K) : K) - m = m := by
  apply Subtype.ext
  rw [← star_coe_eq_trace_sub]
  simp

omit hNF hO in
include hIQ in
/-- Cox, (7.6): the field norm is `x` times its conjugate. -/
theorem norm_eq_mul_trace_sub (x : K) :
    ((Algebra.norm ℚ x : ℚ) : K) = x * ((Algebra.trace ℚ K x : K) - x) := by
  apply Subtype.ext
  rw [IntermediateField.coe_mul, ← star_coe_eq_trace_sub, ← fieldNorm_eq_mul_conj]
  simp

omit hNF hO in
/-- A principal ideal of the order, viewed as an integer lattice. -/
theorem restrictScalars_span_singleton (x : O) :
    (Submodule.span O {algebraMap O K x}).restrictScalars ℤ = (x : K) • O.toSubmodule := by
  ext y
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨o, rfl⟩
    exact ⟨o, o.2, by simp [Algebra.smul_def, mul_comm]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, by simp [Algebra.smul_def, mul_comm]⟩

omit hNF hO in
include hIQ in
/-- Cox, pp. 136 and 140: conjugating an ideal `α[1, τ]` gives `ᾱ[1, τ̄]`. -/
theorem restrictScalars_map_conj (a : Ideal O) (σ : O ≃+* O)
    (hσ : ∀ x : O, ((σ x : K) : ℂ) = star ((x : K) : ℂ)) (α : Kˣ) (τ : K)
    (hcoord : ((a : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ =
      (α : K) • Submodule.span ℤ ({1, τ} : Set K)) :
    ((a.map σ.toRingHom : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ =
      ((Algebra.trace ℚ K (α : K) : K) - α) •
        Submodule.span ℤ ({1, (Algebra.trace ℚ K τ : K) - τ} : Set K) := by
  have hσc : ∀ x : O, ((σ x : O) : K) = (Algebra.trace ℚ K (x : K) : K) - x := fun x =>
    Subtype.ext ((hσ x).trans (star_coe_eq_trace_sub _))
  ext y
  rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective).mp hx'
    obtain ⟨m, n, hmn⟩ := (mem_iff_of_coord O a α τ hcoord x).mp hx
    refine ⟨m + n * ((Algebra.trace ℚ K τ : K) - τ),
      Submodule.mem_span_pair.mpr ⟨m, n, by simp [zsmul_eq_mul]⟩, ?_⟩
    change _ = ((σ x : O) : K)
    rw [hσc, hmn, smul_eq_mul, trace_sub_mul, trace_sub_add, trace_sub_mul, trace_sub_intCast,
      trace_sub_intCast]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hz
    let x : O := ⟨(α : K) * (m + n * τ), mem_of_mem_coeIdeal O a
      ((mem_coeIdeal_iff_of_coord O a α τ hcoord _).mpr ⟨m, n, rfl⟩)⟩
    refine ⟨σ x, (Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective).mpr
      ⟨x, (mem_iff_of_coord O a α τ hcoord x).mpr ⟨m, n, rfl⟩, rfl⟩, ?_⟩
    change ((σ x : O) : K) = _
    rw [hσc]
    simp only [x, trace_sub_mul, trace_sub_add, trace_sub_intCast, smul_eq_mul, zsmul_eq_mul,
      mul_one]

omit hNF hO in
/-- Scalars pull out of products of integer lattices in a field. -/
theorem smul_mul_smul_submodule {F : Type*} [Field F] (x y : F) (M N : Submodule ℤ F) :
    (x • M) * (y • N) = (x * y) • (M * N) := by
  rw [← Submodule.span_singleton_mul, ← Submodule.span_singleton_mul,
    ← Submodule.span_singleton_mul, mul_mul_mul_comm, Submodule.span_mul_span,
    Set.singleton_mul_singleton]

omit hNF hO in
/-- Successive scalings of an integer lattice in a field compose. -/
theorem smul_smul_submodule {F : Type*} [Field F] (x y : F) (M : Submodule ℤ F) :
    x • y • M = (x * y) • M :=
  smul_smul x y M

include hIQ in
/-- Cox, Lemma 7.14(iii), pp. 140–141, from (7.6) and (7.16). -/
theorem ideal_mul_conjugate (a : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K))
    (σ : O ≃+* O) (hσ : ∀ x : O, ((σ x : K) : ℂ) = star ((x : K) : ℂ)) :
    a * a.map σ.toRingHom = Ideal.span {(idealNorm O a : O)} := by
  obtain ⟨α, τ, hτ, hcoord⟩ := exists_normalized_basis O (a : FractionalIdeal O⁰ K) ha.ne_zero
  obtain ⟨A, B, C, hA, hq, hprim⟩ : ∃ A B C : ℤ, 0 < A ∧ (A : K) * τ ^ 2 + B * τ + C = 0 ∧
      Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1 := by
    obtain ⟨A, B, C, hA, hq, hprim⟩ := exists_primitive_quadratic_relation τ hτ
    rcases hA.lt_or_gt with hneg | hpos
    · exact ⟨-A, -B, -C, by omega, by push_cast; linear_combination -hq,
        by simpa only [Int.natAbs_neg] using hprim⟩
    · exact ⟨A, B, C, hpos, hq, hprim⟩
  have hnorm := idealNorm_normalized O a ha α τ A B C hA hτ hq hprim hcoord
  have hOspan := toSubmodule_eq_normalized_span O _ ha α τ A B C hA.ne' hτ hq hprim hcoord
  have hcτ : (Algebra.trace ℚ K τ : K) - τ = -(B : K) / A - τ := by
    rw [trace_eq_of_quadratic τ hτ A B C hA.ne' hq]
    push_cast
    ring
  have key : (α : K) * ((Algebra.trace ℚ K (α : K) : K) - α) * (A : K)⁻¹ =
      ((idealNorm O a : O) : K) := by
    have h : ((idealNorm O a : ℚ) : K) = ((Algebra.norm ℚ (α : K) / A : ℚ) : K) := by
      rw [hnorm]
    rw [← norm_eq_mul_trace_sub, show ((idealNorm O a : O) : K) = ((idealNorm O a : ℚ) : K) by
      simp, h]
    push_cast
    ring
  apply FractionalIdeal.coeIdeal_injective (K := K)
  change ((a * a.map σ.toRingHom : Ideal O) : FractionalIdeal O⁰ K) =
    ((Ideal.span {(idealNorm O a : O)} : Ideal O) : FractionalIdeal O⁰ K)
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton]
  apply Submodule.restrictScalars_injective ℤ
  rw [Submodule.restrictScalars_mul, hcoord, restrictScalars_map_conj O a σ hσ α τ hcoord,
    restrictScalars_span_singleton, hcτ, smul_mul_smul_submodule,
    normalized_span_mul τ A B C hA.ne' hq hprim, ← hOspan, smul_smul_submodule, key]

include hIQ in
/-- Cox, Lemma 7.14(i): the ideal generated by a natural number `n` has norm `n²`. -/
theorem idealNorm_span_natCast (n : ℕ) : idealNorm O (Ideal.span {(n : O)}) = n ^ 2 := by
  let b : Module.Basis (Fin 2) ℤ O := Module.finBasisOfFinrankEq ℤ O (finrank O)
  rw [idealNorm_span_singleton, elementNorm, show (n : O) = algebraMap ℤ O (n : ℤ) by simp,
    Algebra.norm_algebraMap_of_basis b, Fintype.card_fin]
  simp

include hIQ in
/-- Cox, Lemma 7.14(ii), pp. 140–141. -/
theorem idealNorm_mul (a b : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K))
    (hb : IsUnit (b : FractionalIdeal O⁰ K)) :
    idealNorm O (a * b) = idealNorm O a * idealNorm O b := by
  obtain ⟨σ, hσ⟩ := exists_conjugation O
  have hab : IsUnit ((a * b : Ideal O) : FractionalIdeal O⁰ K) := by
    rw [FractionalIdeal.coeIdeal_mul]
    exact ha.mul hb
  have h := ideal_mul_conjugate O (a * b) hab σ hσ
  rw [Ideal.map_mul, mul_mul_mul_comm, ideal_mul_conjugate O a ha σ hσ,
    ideal_mul_conjugate O b hb σ hσ, Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul] at h
  have h2 := congrArg (idealNorm O) h
  rw [idealNorm_span_natCast, idealNorm_span_natCast] at h2
  exact (Nat.pow_left_injective two_ne_zero h2).symm

end Cox.Order
