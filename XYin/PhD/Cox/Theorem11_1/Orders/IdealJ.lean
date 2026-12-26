/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.CyclicSublattice
import XYin.PhD.Cox.Theorem11_1.Orders.Lattice
import XYin.PhD.Cox.Theorem11_1.Orders.PrimitiveIdeal

/-!
# The j-invariant of an ideal

Two invertible ideals have the same j-invariant exactly when they have the same
ideal class. Multiplication by a primitive ideal gives a cyclic sublattice.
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

/-- The lattice invariant of an invertible fractional ideal; Cox, Theorem 11.1, p. 237. -/
def idealJ (I : (FractionalIdeal O⁰ K)ˣ) : ℂ := (periodPair O I).j

include hIQ in
/-- Cox, Theorem 10.9 and Exercise 10.11(a): the ideal invariant is basis independent. -/
theorem idealJ_eq_of_lattice_eq (I : (FractionalIdeal O⁰ K)ˣ) (L : PeriodPair)
    (hL : L.lattice = complexLattice O (I : FractionalIdeal O⁰ K)) :
    idealJ O I = L.j :=
  PeriodPair.j_congr ((periodPair_lattice O I).trans hL.symm)

include hIQ in
/-- Cox, Theorem 10.9, p. 207: scaling the period pair of `I` by a field element gives the
lattice of the product with the corresponding principal ideal. -/
theorem smul_periodPair_lattice (I : (FractionalIdeal O⁰ K)ˣ) (a : Kˣ) (u : ℂˣ)
    (hu : (u : ℂ) = ((a : K) : ℂ)) :
    (u • periodPair O I).lattice =
      complexLattice O ((I * toPrincipalIdeal O K a : (FractionalIdeal O⁰ K)ˣ) :
        FractionalIdeal O⁰ K) := by
  ext z
  rw [PeriodPair.mem_smul_lattice, mem_complexLattice, Units.val_mul, coe_toPrincipalIdeal,
    mul_comm, periodPair_lattice]
  simp only [FractionalIdeal.mem_singleton_mul, mem_complexLattice]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(a : K) * x, ⟨x, hx, rfl⟩, by simp [hu]⟩
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x : ℂ), ⟨x, hx, rfl⟩, by simp [hu]⟩

include hIQ in
/-- Cox, Theorem 10.9: multiplication by a nonzero field element preserves the invariant. -/
theorem idealJ_mul_principal (I : (FractionalIdeal O⁰ K)ˣ) (a : Kˣ) :
    idealJ O (I * toPrincipalIdeal O K a) = idealJ O I := by
  have ha : ((a : K) : ℂ) ≠ 0 := by simp
  rw [idealJ_eq_of_lattice_eq O _ _
    (smul_periodPair_lattice O I a (Units.mk0 _ ha) rfl), PeriodPair.j_smul]
  rfl

include hIQ in
/-- Cox, Exercise 10.11(a): a homothety between nonzero ideals has scalar in the field. -/
theorem homothety_scalar_mem (I J : (FractionalIdeal O⁰ K)ˣ) (a : ℂˣ)
    (ha : (a • periodPair O I).lattice = (periodPair O J).lattice) :
    (a : ℂ) ∈ K := by
  obtain ⟨x, hx0, hxI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger I.ne_zero
  have hy0 : algebraMap O K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hx0
  have hmem : (a : ℂ) * ((algebraMap O K x : K) : ℂ) ∈ (periodPair O J).lattice := by
    rw [← ha, PeriodPair.mem_smul_lattice]
    exact ⟨_, by rw [periodPair_lattice, mem_complexLattice]; exact ⟨_, hxI, rfl⟩, rfl⟩
  rw [periodPair_lattice, mem_complexLattice] at hmem
  obtain ⟨z, -, hz⟩ := hmem
  have hyC : ((algebraMap O K x : K) : ℂ) ≠ 0 := by simpa using hy0
  have h : (a : ℂ) = (z : ℂ) / ((algebraMap O K x : K) : ℂ) := by
    rw [hz]; field_simp
  rw [h]
  exact K.div_mem z.2 (algebraMap O K x).2

include hIQ in
/-- Cox, Theorem 10.9 and the ideal-class argument in Theorem 11.1, pp. 238–239. -/
theorem idealJ_eq_iff_idealClass_eq (I J : (FractionalIdeal O⁰ K)ˣ) :
    idealJ O I = idealJ O J ↔ idealClass O I = idealClass O J := by
  rw [idealClass_eq_iff_exists_principal]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := PeriodPair.j_eq_iff_homothetic.mp h
    set k : K := ⟨a, homothety_scalar_mem O I J a ha⟩ with hkdef
    have hk0 : k ≠ 0 := fun hk => a.ne_zero (by simpa [hkdef] using congrArg Subtype.val hk)
    refine ⟨Units.mk0 k hk0, Units.ext (complexLattice_injective O ?_)⟩
    rw [← smul_periodPair_lattice O I (Units.mk0 k hk0) a rfl, ha, periodPair_lattice]
  · rintro ⟨a, rfl⟩
    exact (idealJ_mul_principal O I a).symm

include hIQ in
/-- Cox, Lemma 11.26, pp. 236–237, realization as a cyclic period sublattice. -/
theorem exists_cyclicSublattice (a : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K))
    (hprim : IsPrimitiveIdeal O a) (I : (FractionalIdeal O⁰ K)ˣ)
    (hpos : 0 < idealNorm O a) :
    ∃ S : PeriodPair.CyclicSublattice (periodPair O I) ⟨idealNorm O a, hpos⟩,
      S.j = idealJ O (integralIdealUnit O a ha * I) := by
  let IZ : Submodule ℤ K := ((I : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ
  let f : K →ₗ[ℤ] ℂ := K.val.toLinearMap.restrictScalars ℤ
  have hlatI : IZ.map f = (periodPair O I).lattice := (periodPair_lattice O I).symm
  let e : IZ ≃ₗ[ℤ] (periodPair O I).lattice :=
    (Submodule.equivMapOfInjective f Subtype.val_injective IZ).trans
      (LinearEquiv.ofEq _ _ hlatI)
  let carrier : Submodule ℤ (periodPair O I).lattice :=
    (productSubmodule O a I).map e.toLinearMap
  have hindex : carrier.toAddSubgroup.index = ((⟨idealNorm O a, hpos⟩ : ℕ+) : ℕ) := by
    exact (AddSubgroup.index_map_equiv (productSubmodule O a I).toAddSubgroup
      e.toAddEquiv).trans (index_productSubmodule O a ha I)
  have hcyc : IsAddCyclic ((periodPair O I).lattice ⧸ carrier) := by
    haveI : IsAddCyclic (IZ ⧸ productSubmodule O a I) :=
      (quotient_isAddCyclic_iff O a ha I).mpr hprim
    let q := Submodule.Quotient.equiv (productSubmodule O a I) carrier e rfl
    exact isAddCyclic_of_surjective q q.surjective
  refine ⟨⟨carrier, hindex, hcyc⟩, ?_⟩
  have hlat : (⟨carrier, hindex, hcyc⟩ : PeriodPair.CyclicSublattice (periodPair O I)
      ⟨idealNorm O a, hpos⟩).toPeriodPair.lattice =
      complexLattice O ((integralIdealUnit O a ha * I : (FractionalIdeal O⁰ K)ˣ) :
        FractionalIdeal O⁰ K) := by
    refine (PeriodPair.CyclicSublattice.toPeriodPair_lattice
      (m := (⟨idealNorm O a, hpos⟩ : ℕ+)) ⟨carrier, hindex, hcyc⟩).trans ?_
    change carrier.map (periodPair O I).lattice.subtype = _
    rw [Units.val_mul, coe_integralIdealUnit, complexLattice, ← map_subtype_productSubmodule]
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z : K), ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, rfl⟩
  exact (idealJ_eq_of_lattice_eq O _ _ hlat).symm

include hIQ in
/-- Cox, Corollary 11.27, p. 237, the principal cyclic sublattice. -/
theorem exists_principal_cyclicSublattice (α : O) (hα : α ≠ 0)
    (hprim : IsPrimitiveElement O α) (I : (FractionalIdeal O⁰ K)ˣ)
    (hpos : 0 < elementNorm O α) :
    ∃ S : PeriodPair.CyclicSublattice (periodPair O I) ⟨elementNorm O α, hpos⟩,
      S.j = idealJ O I := by
  have hαK : (α : K) ≠ 0 := fun h => hα (Subtype.ext h)
  have hunit : IsUnit ((Ideal.span {α} : Ideal O) : FractionalIdeal O⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact ⟨toPrincipalIdeal O K (Units.mk0 _ hαK), coe_toPrincipalIdeal _⟩
  have hN : idealNorm O (Ideal.span {α}) = elementNorm O α := idealNorm_span_singleton O α
  obtain ⟨S, hS⟩ := exists_cyclicSublattice O (Ideal.span {α}) hunit
    ((isPrimitiveIdeal_span_singleton_iff O α hα).mpr hprim) I (hN ▸ hpos)
  let S' : PeriodPair.CyclicSublattice (periodPair O I) ⟨elementNorm O α, hpos⟩ :=
    ⟨S.carrier, S.index_eq.trans hN, S.cyclic⟩
  have hunitEq : integralIdealUnit O (Ideal.span {α}) hunit =
      toPrincipalIdeal O K (Units.mk0 _ hαK) := by
    ext1
    rw [coe_integralIdealUnit, FractionalIdeal.coeIdeal_span_singleton, coe_toPrincipalIdeal]
    rfl
  refine ⟨S', ?_⟩
  have hj : S'.j = S.j := PeriodPair.j_congr
    ((PeriodPair.CyclicSublattice.toPeriodPair_lattice S').trans
      (PeriodPair.CyclicSublattice.toPeriodPair_lattice S).symm)
  rw [hj, hS, hunitEq, mul_comm, idealJ_mul_principal]

end Cox.Order
