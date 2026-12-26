/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import XYin.PhD.Cox.Theorem11_1.Orders.Quadratic

/-!
# Complex lattices of fractional ideals

The embedding of an imaginary quadratic field realizes nonzero fractional ideals
as complex lattices. We choose a period pair for each invertible ideal.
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

/-- The complex lattice underlying a fractional ideal; Cox, Exercise 10.11(a), p. 217. -/
def complexLattice (I : FractionalIdeal O⁰ K) : Submodule ℤ ℂ :=
  ((I : Submodule O K).restrictScalars ℤ).map (K.val.toLinearMap.restrictScalars ℤ)

omit hNF hO in
/-- Cox, the embedding of a fractional ideal into the complex plane, Exercise 10.11(a), p. 217. -/
theorem mem_complexLattice (I : FractionalIdeal O⁰ K) (z : ℂ) :
    z ∈ complexLattice O I ↔ ∃ x : K, x ∈ I ∧ (x : ℂ) = z := by
  simp [complexLattice, Submodule.mem_map]

omit hNF hO in
/-- Cox, Exercise 10.11(a), p. 217: an ideal basis gives real-independent periods. -/
theorem basis_complex_linearIndependent [IsImaginaryQuadraticField K]
    (I : FractionalIdeal O⁰ K) (b : Module.Basis (Fin 2) ℤ (I : Submodule O K)) :
    LinearIndependent ℝ (fun i ↦ ((b i : K) : ℂ)) := by
  let f : (I : Submodule O K) →ₗ[ℤ] K :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hZ : LinearIndependent ℤ ![(b 0 : K), (b 1 : K)] := by
    have h := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr fun _ _ h => Subtype.ext h)
    convert h using 1
    ext i; fin_cases i <;> rfl
  have hQ := LinearIndependent.pair_iff.mp ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hZ)
  have hu : ((b 0 : K) : ℂ) ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext (Subtype.ext h))
  have hfun : (fun i ↦ ((b i : K) : ℂ)) = ![((b 0 : K) : ℂ), ((b 1 : K) : ℂ)] := by
    ext i; fin_cases i <;> rfl
  rw [hfun, LinearIndependent.pair_iff]
  intro s t hst
  simp only [Complex.real_smul] at hst
  by_cases ht : t = 0
  · subst ht
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hst
    exact ⟨hst.resolve_right hu, rfl⟩
  · exfalso
    have hw : (((b 1 : K) / (b 0 : K) : K) : ℂ).im = 0 := by
      have hv : ((b 1 : K) : ℂ) = -((s : ℂ) / t) * ((b 0 : K) : ℂ) := by
        have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        field_simp
        linear_combination hst
      rw [IntermediateField.coe_div, hv, mul_div_assoc, div_self hu, mul_one]
      simp [← Complex.ofReal_div]
    obtain ⟨q, hq⟩ := (real_mem_iff_rat _).mp hw
    have hu' : (b 0 : K) ≠ 0 := fun h => hu (by rw [h]; rfl)
    have h := hQ q (-1) (by
      rw [div_eq_iff hu'] at hq
      simp only [Rat.smul_def, neg_one_smul, hq]
      ring)
    exact one_ne_zero (neg_eq_zero.mp h.2)

/-- Cox, Exercise 10.11(a), p. 217, applied to a nonzero ideal lattice. -/
theorem exists_periodPair [IsImaginaryQuadraticField K]
    (I : FractionalIdeal O⁰ K) (hI : I ≠ 0) :
    ∃ L : PeriodPair, L.lattice = complexLattice O I := by
  let b : Module.Basis (Fin 2) ℤ (I : Submodule O K) :=
    Module.finBasisOfFinrankEq ℤ _ (fractionalIdeal_finrank O I hI)
  have hind := basis_complex_linearIndependent O I b
  have hfun : (fun i ↦ ((b i : K) : ℂ)) = ![((b 0 : K) : ℂ), ((b 1 : K) : ℂ)] := by
    ext i; fin_cases i <;> rfl
  rw [hfun] at hind
  refine ⟨⟨_, _, hind⟩, ?_⟩
  have hspan : (I : Submodule O K).restrictScalars ℤ =
      Submodule.span ℤ ({(b 0 : K), (b 1 : K)} : Set K) := by
    apply le_antisymm
    · intro x hx
      have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add] at h
      rw [← h]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact (b 0).2
      · exact (b 1).2
  rw [PeriodPair.lattice, complexLattice, hspan, Submodule.map_span, Set.image_pair]
  rfl

/-- A choice of period pair for an invertible fractional ideal; Cox, Exercise 10.11(a), p. 217. -/
def periodPair (I : (FractionalIdeal O⁰ K)ˣ) : PeriodPair :=
  (exists_periodPair O (I : FractionalIdeal O⁰ K) I.ne_zero).choose

include hIQ in
/-- Cox, Exercise 10.11(a), p. 217, the lattice of the chosen period pair. -/
theorem periodPair_lattice (I : (FractionalIdeal O⁰ K)ˣ) :
    (periodPair O I).lattice = complexLattice O (I : FractionalIdeal O⁰ K) :=
  (exists_periodPair O (I : FractionalIdeal O⁰ K) I.ne_zero).choose_spec

omit hNF hO in
/-- Cox, Exercise 10.11(a), p. 217: the embedded lattice determines the fractional ideal. -/
theorem complexLattice_injective : Function.Injective (complexLattice O) := by
  intro I J h
  apply FractionalIdeal.coeToSubmodule_injective
  apply Submodule.restrictScalars_injective ℤ
  exact Submodule.map_injective_of_injective
    (f := K.val.toLinearMap.restrictScalars ℤ) Subtype.val_injective h

end Cox.Order
