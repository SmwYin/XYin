/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.Algebra.Module.Lattice
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.ClassGroup
import Mathlib.RingTheory.Ideal.Basis
import XYin.PhD.Cox.Theorem11_1.Orders.Arithmetic

/-!
# Quadratic orders and proper fractional ideals

An order is a finite integral lattice spanning its ambient field. Properness is the
multiplier-ring condition. We prove that proper fractional ideals are invertible
and describe their classes in Mathlib's quotient by principal ideals.
-/

open scoped nonZeroDivisors Pointwise NumberField

noncomputable section

namespace Cox

/-- An embedded imaginary quadratic field; Cox, §7, pp. 133–134. -/
class IsImaginaryQuadraticField (K : IntermediateField ℚ ℂ) : Prop where
  finrank_eq_two : Module.finrank ℚ K = 2
  exists_nonreal : ∃ z : K, (z : ℂ).im ≠ 0

/-- Cox, p. 103: an imaginary quadratic field is in particular a quadratic extension. -/
instance IsImaginaryQuadraticField.isQuadraticExtension (K : IntermediateField ℚ ℂ)
    [IsImaginaryQuadraticField K] : Algebra.IsQuadraticExtension ℚ K :=
  ⟨IsImaginaryQuadraticField.finrank_eq_two⟩

/-- An order is a finite integral lattice spanning its ambient field; Cox, §7.A, p. 133. -/
class IsOrder {K : IntermediateField ℚ ℂ} (O : Subalgebra ℤ K) : Prop where
  fg : O.toSubmodule.FG
  span_eq_top : Submodule.span ℚ (O : Set K) = ⊤

namespace Order

variable {K : IntermediateField ℚ ℂ}

/-- Cox, definition of an order, p. 133, condition (ii). -/
instance moduleFinite (O : Subalgebra ℤ K) [NumberField K]
    [hO' : IsOrder O] : Module.Finite ℤ O :=
  Module.Finite.of_fg hO'.fg

/-- Cox, definition of an order, p. 133, torsion-free lattice observation. -/
instance moduleFree (O : Subalgebra ℤ K) [NumberField K]
    [IsOrder O] : Module.Free ℤ O :=
  Module.free_of_finite_type_torsion_free'

section DenominatorContext

variable [hNF : NumberField K]
variable (O : Subalgebra ℤ K) [hO : IsOrder O]
variable [hIQ : IsImaginaryQuadraticField K]

include hNF hO
omit hIQ

omit hNF in
/-- Cox, the fraction-field observation following the order definition, p. 133:
clear the denominators of a rational spanning expression. -/
theorem exists_pos_nat_mul_mem (x : K) : ∃ n : ℕ, 0 < n ∧ (n : K) * x ∈ O := by
  have hx : x ∈ Submodule.span ℚ (O : Set K) := by rw [hO.span_eq_top]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm, hmy⟩ := hy
    obtain ⟨n, hn, hnz⟩ := hz
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have h : ((m * n : ℕ) : K) * (y + z) = (n : K) * ((m : K) * y) + (m : K) * ((n : K) * z) := by
      push_cast; ring
    rw [h]
    exact O.add_mem (O.mul_mem (natCast_mem O n) hmy) (O.mul_mem (natCast_mem O m) hnz)
  | smul q y _ hy =>
    obtain ⟨n, hn, hny⟩ := hy
    refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
    have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h : ((n * q.den : ℕ) : K) * (q • y) = (q.num : K) * ((n : K) * y) := by
      rw [Rat.smul_def, Rat.cast_def]
      push_cast
      field_simp
    rw [h]
    exact O.mul_mem (intCast_mem O q.num) hny

end DenominatorContext

/-- Cox, definition of an order, p. 133, fraction-field observation. -/
instance isFractionRing (O : Subalgebra ℤ K) [NumberField K]
    [IsOrder O] : IsFractionRing O K :=
  IsFractionRing.of_field O K fun z => by
    obtain ⟨n, hn, hz⟩ := exists_pos_nat_mul_mem O z
    refine ⟨⟨_, hz⟩, (n : O), ?_⟩
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Subalgebra.algebraMap_eq, hn']

/-- Cox, p. 133, rational localization of the integral order lattice. -/
instance isLocalizationIntegers (O : Subalgebra ℤ K) [NumberField K]
    [IsOrder O] :
    IsLocalization (Algebra.algebraMapSubmonoid O (nonZeroDivisors ℤ)) K := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    exact IsUnit.mk0 _ (by simpa using nonZeroDivisors.ne_zero hm)
  · obtain ⟨n, hn, hz⟩ := exists_pos_nat_mul_mem O z
    refine ⟨(⟨_, hz⟩, ⟨(n : O), (n : ℤ), ?_, by simp⟩), ?_⟩
    · exact mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')
    · simp [Subalgebra.algebraMap_eq, mul_comm]
  · simpa [Subalgebra.algebraMap_eq] using h

section LatticeContext

variable [hNF : NumberField K]
variable (O : Subalgebra ℤ K) [hO : IsOrder O]
variable [hIQ : IsImaginaryQuadraticField K]

include hNF hO
omit hIQ

omit hNF in
/-- Cox, Exercise 7.2, cited on p. 133: every order element is integral. -/
theorem isIntegral_of_mem {x : K} (hx : x ∈ O) : IsIntegral ℤ x :=
  IsIntegral.of_mem_of_fg O hO.fg x hx

omit hNF in
/-- The full order lattice has the ambient rational degree as its integer rank;
Cox, the rank assertion in the order definition, p.133, before specializing to degree two. -/
theorem finrank_eq_degree : Module.finrank ℤ O = Module.finrank ℚ K := by
  haveI : Submodule.IsLattice ℚ O.toSubmodule := ⟨hO.fg, hO.span_eq_top⟩
  exact congrArg Cardinal.toNat (Submodule.IsLattice.rank' (K := ℚ) O.toSubmodule)

omit hNF in
/-- Cox, Exercise 7.1, cited on p. 133: a quadratic order has rank two. -/
theorem finrank [Algebra.IsQuadraticExtension ℚ K] : Module.finrank ℤ O = 2 := by
  rw [finrank_eq_degree O, Algebra.IsQuadraticExtension.finrank_eq_two]

/-- Properness is equality with the multiplier ring of a nonzero fractional ideal;
Cox, §7.A, pp. 134–135. -/
def IsProper (I : FractionalIdeal O⁰ K) : Prop :=
  I ≠ 0 ∧ ∀ x : K, (∀ y ∈ I, x * y ∈ I) ↔ x ∈ O

omit hNF hO in
/-- Cox, definition of fractional ideals and properness, p. 135. -/
theorem IsProper.ne_zero {I : FractionalIdeal O⁰ K} (hI : IsProper O I) : I ≠ 0 :=
  hI.1

omit hNF hO in
/-- Cox, multiplier-ring characterization of properness, pp. 134–135. -/
theorem IsProper.multiplier_iff {I : FractionalIdeal O⁰ K} (hI : IsProper O I) (x : K) :
    (∀ y ∈ I, x * y ∈ I) ↔ x ∈ O :=
  hI.2 x

omit hNF hO in
/-- Cox, Proposition 7.4, p. 135, invertibility implies properness. -/
theorem isProper_of_isUnit {I : FractionalIdeal O⁰ K} (hI : IsUnit I) : IsProper O I := by
  obtain ⟨u, rfl⟩ := hI
  refine ⟨u.ne_zero, fun x => ⟨fun hx => ?_, fun hx y hy => ?_⟩⟩
  · have h1 : (1 : K) ∈ ((u : Submodule O K) * (↑u⁻¹ : FractionalIdeal O⁰ K) : Submodule O K) := by
      rw [← FractionalIdeal.coe_mul, u.mul_inv]
      exact FractionalIdeal.one_mem_one _
    have h2 : x * 1 ∈ ((u : Submodule O K) * (↑u⁻¹ : FractionalIdeal O⁰ K) : Submodule O K) := by
      refine Submodule.mul_induction_on (C := fun z => x * z ∈
        ((u : Submodule O K) * (↑u⁻¹ : FractionalIdeal O⁰ K) : Submodule O K)) h1 ?_ ?_
      · intro a ha b hb
        rw [← mul_assoc]
        exact Submodule.mul_mem_mul (hx a ha) hb
      · intro a b ha hb
        rw [mul_add]
        exact Submodule.add_mem _ ha hb
    rw [mul_one, ← FractionalIdeal.coe_mul, u.mul_inv] at h2
    obtain ⟨x', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp h2
    simp [Subalgebra.algebraMap_eq]
  · simpa [Algebra.smul_def, Subalgebra.algebraMap_eq] using
      Submodule.smul_mem (u : Submodule O K) (⟨x, hx⟩ : O) hy

omit hNF hO in
/-- Cox, Lemma 7.5, pp. 135–136, the multiplier calculation for a normalized lattice. -/
theorem normalized_multiplier_iff (τ : K) (hτ : LinearIndependent ℚ ![1, τ])
    (A B C : ℤ) (_hA : A ≠ 0) (hq : (A : K) * τ ^ 2 + B * τ + C = 0)
    (hprim : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1) (x : K) :
    (∀ y ∈ Submodule.span ℤ ({1, τ} : Set K),
      x * y ∈ Submodule.span ℤ ({1, τ} : Set K)) ↔
      x ∈ Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
  constructor
  · intro hx
    have h1 := hx 1 (Submodule.subset_span (by simp))
    rw [mul_one] at h1
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp h1
    have hx' : x = (m : K) + n * τ := by rw [← hmn]; simp [zsmul_eq_mul]
    have h2 := hx τ (Submodule.subset_span (by simp))
    rw [hx'] at h2
    obtain ⟨k, rfl⟩ := OrderArithmetic.dvd_of_primitive_triple A B C n hprim
      (OrderArithmetic.dvd_linear_of_mul_tau_mem τ hτ A B C m n hq h2)
      (OrderArithmetic.dvd_constant_of_mul_tau_mem τ hτ A B C m n hq h2)
    refine Submodule.mem_span_pair.mpr ⟨m, k, ?_⟩
    rw [hx']
    push_cast
    simp only [zsmul_eq_mul, mul_one]
    ring
  · intro hx y hy
    obtain ⟨m, k, hmk⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hy
    have hx' : x = (m : K) + ((A * k : ℤ) : K) * τ := by
      rw [← hmk]
      push_cast
      simp only [zsmul_eq_mul, mul_one]
      ring
    have hxτ := OrderArithmetic.mul_tau_mem_of_dvd τ A B C m (A * k) hq (dvd_mul_right A k)
    rw [← hx'] at hxτ
    have hxs : x ∈ Submodule.span ℤ ({1, τ} : Set K) :=
      Submodule.mem_span_pair.mpr ⟨m, A * k, by rw [hx']; simp [zsmul_eq_mul]⟩
    have hxy : x * y = a • x + b • (x * τ) := by
      rw [← hab]
      simp only [zsmul_eq_mul, mul_one]
      ring
    rw [hxy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hxs) (Submodule.smul_mem _ b hxτ)

omit hNF hO in
/-- Cox, Proposition 7.4, p. 136, expansion of the product in equation (7.6). -/
theorem normalized_span_mul_generators (τ : K) (A B C : ℤ) (hA : A ≠ 0)
    (hq : (A : K) * τ ^ 2 + B * τ + C = 0) :
    (A : K) • (Submodule.span ℤ ({1, τ} : Set K) *
      Submodule.span ℤ ({1, -(B : K) / A - τ} : Set K)) =
        Submodule.span ℤ ({(A : K), (A : K) * τ, -(B : K), (C : K)} : Set K) := by
  have hA' : (A : K) ≠ 0 := Int.cast_ne_zero.mpr hA
  set τ' : K := -(B : K) / A - τ with hτ'
  have e1 : (A : K) * (1 * τ') = -(B : K) - A * τ := by rw [hτ']; field_simp
  have e2 : (A : K) * (τ * τ') = C := by
    rw [hτ']; field_simp; linear_combination -hq
  rw [Submodule.span_mul_span, Submodule.smul_span]
  have mem : ∀ s ∈ ({1, τ} : Set K), ∀ u ∈ ({1, τ'} : Set K),
      (A : K) * (s * u) ∈ Submodule.span ℤ ((A : K) • (({1, τ} : Set K) * {1, τ'})) :=
    fun s hs u hu => Submodule.subset_span (Set.smul_mem_smul_set (Set.mul_mem_mul hs hu))
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    obtain ⟨s, hs, u, hu, rfl⟩ := Set.mem_mul.mp hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hu
    rw [smul_eq_mul, SetLike.mem_coe]
    rcases hs with hs | hs <;> rcases hu with hu | hu <;> subst s <;> subst u
    · simpa using Submodule.subset_span (R := ℤ) (by simp : (A : K) ∈
        ({(A : K), (A : K) * τ, -(B : K), (C : K)} : Set K))
    · rw [e1]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    · simpa using Submodule.subset_span (R := ℤ) (by simp : (A : K) * τ ∈
        ({(A : K), (A : K) * τ, -(B : K), (C : K)} : Set K))
    · rw [e2]
      exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simpa using mem 1 (by simp) 1 (by simp)
    · simpa using mem τ (by simp) 1 (by simp)
    · have h := Submodule.add_mem _ (mem 1 (by simp) τ' (by simp)) (mem τ (by simp) 1 (by simp))
      rwa [e1, mul_one, sub_add_cancel] at h
    · simpa [e2] using mem τ (by simp) τ' (by simp)

omit hNF hO in
/-- Cox, Proposition 7.4, p. 136, the primitive-coefficient step in equation (7.6). -/
theorem primitive_normalized_span (τ : K) (A B C : ℤ)
    (hprim : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1) :
    Submodule.span ℤ ({(A : K), (A : K) * τ, -(B : K), (C : K)} : Set K) =
      Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
  have hg : Int.gcd (Int.gcd A B : ℤ) C = 1 := by simpa [Int.gcd] using hprim
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (Int.gcd A B : ℤ) = A * a + B * b :=
    ⟨_, _, Int.gcd_eq_gcd_ab A B⟩
  obtain ⟨c, d, hcd⟩ : ∃ c d : ℤ, (1 : ℤ) = (Int.gcd A B : ℤ) * c + C * d :=
    ⟨_, _, by rw [← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]⟩
  rw [hab] at hcd
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Submodule.mem_span_pair.mpr ⟨A, 0, by simp⟩
    · exact Submodule.subset_span (by simp)
    · exact Submodule.mem_span_pair.mpr ⟨-B, 0, by simp⟩
    · exact Submodule.mem_span_pair.mpr ⟨C, 0, by simp⟩
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · have h1 : (1 : K) = (a * c) • (A : K) + (-(b * c)) • (-(B : K)) + d • (C : K) := by
        have h := congrArg (fun z : ℤ => (z : K)) hcd
        push_cast at h
        rw [h]
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [SetLike.mem_coe, h1]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)

omit hNF hO in
/-- Cox, Proposition 7.4, p. 136, expansion of the product in equation (7.6). -/
theorem normalized_span_mul (τ : K) (A B C : ℤ) (hA : A ≠ 0)
    (hq : (A : K) * τ ^ 2 + B * τ + C = 0)
    (hprim : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1) :
    Submodule.span ℤ ({1, τ} : Set K) *
        Submodule.span ℤ ({1, -(B : K) / A - τ} : Set K) =
      (A : K)⁻¹ • Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
  rw [← primitive_normalized_span τ A B C hprim, ← normalized_span_mul_generators τ A B C hA hq,
    inv_smul_smul₀ (Int.cast_ne_zero.mpr hA)]

end LatticeContext

/-- Cox, Exercises 7.4 and 7.7, p. 135: a bounded-denominator ideal is a finite integer module. -/
instance fractionalIdeal_moduleFinite (O : Subalgebra ℤ K) [NumberField K]
    [IsOrder O]
    (I : FractionalIdeal O⁰ K) :
    Module.Finite ℤ (I : Submodule O K) := by
  haveI : IsNoetherianRing O := isNoetherian_of_tower ℤ inferInstance
  letI : Module O (I : Submodule O K) := (I : Submodule O K).module
  haveI : IsNoetherian O (I : Submodule O K) := FractionalIdeal.isNoetherian I
  exact Module.Finite.trans O (I : Submodule O K)

/-- Cox, Exercise 7.8, p. 136: an ideal is torsion free over the integers. -/
instance fractionalIdeal_moduleFree (O : Subalgebra ℤ K) [NumberField K]
    [IsOrder O]
    (I : FractionalIdeal O⁰ K) :
    Module.Free ℤ (I : Submodule O K) :=
  Module.free_of_finite_type_torsion_free'

variable [hNF : NumberField K]
variable (O : Subalgebra ℤ K) [hO : IsOrder O]
variable [hIQ : IsImaginaryQuadraticField K]

include hNF hO
omit hIQ

omit hNF in
/-- Cox, Exercise 7.8, used on p. 136: a nonzero ideal spans its fraction field. -/
theorem fractionalIdeal_span (I : FractionalIdeal O⁰ K) (hI : I ≠ 0) :
    Submodule.span ℚ (I : Set K) = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr hI)
  rw [eq_top_iff]
  intro y _
  have h1 : x⁻¹ * y ∈ Submodule.span ℚ (O : Set K) := by rw [hO.span_eq_top]; trivial
  have h2 := Submodule.smul_mem_pointwise_smul _ x _ h1
  rw [Submodule.smul_span, smul_eq_mul, mul_inv_cancel_left₀ hx0] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨o, ho, rfl⟩
  have := Submodule.smul_mem (I : Submodule O K) (⟨o, ho⟩ : O) hxI
  simpa [Algebra.smul_def, Subalgebra.algebraMap_eq, mul_comm] using this

/-- Cox, Exercise 7.8, used in the proof of Proposition 7.4 on p. 136. -/
theorem fractionalIdeal_finrank [Algebra.IsQuadraticExtension ℚ K]
    (I : FractionalIdeal O⁰ K) (hI : I ≠ 0) :
    Module.finrank ℤ (I : Submodule O K) = 2 := by
  haveI : Submodule.IsLattice ℚ ((I : Submodule O K).restrictScalars ℤ) :=
    ⟨Module.Finite.iff_fg.mp (fractionalIdeal_moduleFinite O I), fractionalIdeal_span O I hI⟩
  have h := Submodule.IsLattice.rank' (K := ℚ) ((I : Submodule O K).restrictScalars ℤ)
  have h2 := congrArg Cardinal.toNat h
  rw [← Module.finrank, ← Module.finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at h2
  exact h2

/-- Cox, Proposition 7.4, p. 136: normalize a rank-two ideal basis by its first vector. -/
theorem exists_normalized_basis [Algebra.IsQuadraticExtension ℚ K]
    (I : FractionalIdeal O⁰ K) (hI : I ≠ 0) :
    ∃ (a : Kˣ) (τ : K), LinearIndependent ℚ ![1, τ] ∧
      (I : Submodule O K).restrictScalars ℤ =
        (a : K) • Submodule.span ℤ ({1, τ} : Set K) := by
  let b : Module.Basis (Fin 2) ℤ (I : Submodule O K) :=
    Module.finBasisOfFinrankEq ℤ _ (fractionalIdeal_finrank O I hI)
  set α : K := (b 0 : K) with hα_def
  set β : K := (b 1 : K) with hβ_def
  have hα : α ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  let f : (I : Submodule O K) →ₗ[ℤ] K :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hZ : LinearIndependent ℤ ![α, β] := by
    have h := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr fun _ _ h => Subtype.ext h)
    convert h using 1
    ext i; fin_cases i <;> rfl
  refine ⟨Units.mk0 α hα, α⁻¹ * β, ?_, ?_⟩
  · have hQ : LinearIndependent ℚ ![α, β] := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hZ
    have h := hQ.map' (LinearMap.mulLeft ℚ α⁻¹)
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (inv_ne_zero hα)))
    convert h using 1
    ext i; fin_cases i <;> simp [hα]
  · have hspan : (I : Submodule O K).restrictScalars ℤ = Submodule.span ℤ ({α, β} : Set K) := by
      apply le_antisymm
      · intro x hx
        have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        simp only [Fin.sum_univ_two, Submodule.coe_add] at h
        rw [← h]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hα_def])))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hβ_def])))
      · rw [Submodule.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact (b 0).2
        · exact (b 1).2
    rw [hspan, Units.val_mk0, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton,
      smul_eq_mul, smul_eq_mul, mul_one, mul_inv_cancel_left₀ hα]

omit hNF hO in
/-- Cox, Lemma 7.5, p. 135: first express the square of a quadratic generator rationally. -/
theorem exists_rational_quadratic_relation [Algebra.IsQuadraticExtension ℚ K]
    (τ : K) (hτ : LinearIndependent ℚ ![1, τ]) :
    ∃ u v : ℚ, τ ^ 2 = (u : K) + v * τ := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank hτ hcard
  refine ⟨bs.repr (τ ^ 2) 0, bs.repr (τ ^ 2) 1, ?_⟩
  have h := bs.sum_repr (τ ^ 2)
  rw [Fin.sum_univ_two] at h
  simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.smul_def, mul_one] at h
  exact h.symm

omit hNF hO in
/-- Cox, Lemma 7.5, p. 135: clear the two rational denominators before normalization. -/
theorem exists_integer_quadratic_relation {F : Type*} [Field F] [CharZero F]
    (τ : F) (u v : ℚ) (hτ : τ ^ 2 = (u : F) + v * τ) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A : F) * τ ^ 2 + B * τ + C = 0 := by
  refine ⟨u.den * v.den, -(v.num * u.den), -(u.num * v.den), by positivity, ?_⟩
  have hud : (u.den : F) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hvd : (v.den : F) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
  have hu : (u.den : F) * u = u.num := by rw [Rat.cast_def]; field_simp
  have hv : (v.den : F) * v = v.num := by rw [Rat.cast_def]; field_simp
  push_cast
  rw [hτ]
  linear_combination (v.den : F) * hu + ((u.den : F) * τ) * hv

omit hNF hO in
/-- Cox, Lemma 7.5, p. 135: the common gcd divides each of the three coefficients. -/
theorem gcd_triple_dvd (A B C x : ℤ) (hx : x ∈ ({A, B, C} : Set ℤ)) :
    (Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs : ℤ) ∣ x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> rw [Int.natCast_dvd]
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

omit hNF hO in
/-- Cox, Lemma 7.5, p. 135: divide the integer coefficients by their positive common gcd. -/
theorem primitive_triple_div_gcd (A B C : ℤ) (hA : A ≠ 0) :
    let d : ℤ := Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs
    Nat.gcd (Nat.gcd (A / d).natAbs (B / d).natAbs) (C / d).natAbs = 1 := by
  intro d
  have hgAB : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs ∣ Nat.gcd A.natAbs B.natAbs :=
    Nat.gcd_dvd_left _ _
  have hgA := hgAB.trans (Nat.gcd_dvd_left _ _)
  have hgB := hgAB.trans (Nat.gcd_dvd_right A.natAbs B.natAbs)
  have hgC : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs ∣ C.natAbs := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hA))
  simp only [d, Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hgA),
    Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hgB),
    Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hgC), Int.natAbs_natCast]
  rw [Nat.gcd_div hgA hgB, Nat.gcd_div hgAB hgC, Nat.div_self hgpos]

omit hNF hO in
/-- Cox, Lemma 7.5, p. 135: the normalized primitive coefficients share one positive factor. -/
theorem exists_primitive_triple (A B C : ℤ) (hA : A ≠ 0) :
    ∃ (d : ℕ) (a b c : ℤ), 0 < d ∧ A = d * a ∧ B = d * b ∧ C = d * c ∧
      a ≠ 0 ∧ Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 := by
  have hgAB : Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs ∣ Nat.gcd A.natAbs B.natAbs :=
    Nat.gcd_dvd_left _ _
  have hgA := Int.natCast_dvd.mpr (hgAB.trans (Nat.gcd_dvd_left _ _))
  have hgB := Int.natCast_dvd.mpr (hgAB.trans (Nat.gcd_dvd_right A.natAbs B.natAbs))
  have hgC := Int.natCast_dvd.mpr
    (Nat.gcd_dvd_right (Nat.gcd A.natAbs B.natAbs) C.natAbs)
  refine ⟨_, _, _, _, Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr hA)), (Int.mul_ediv_cancel' hgA).symm, (Int.mul_ediv_cancel' hgB).symm,
    (Int.mul_ediv_cancel' hgC).symm, ?_, primitive_triple_div_gcd A B C hA⟩
  intro h
  apply hA
  rw [← Int.mul_ediv_cancel' hgA, h, mul_zero]

omit hNF hO in
/-- Cox, Lemma 7.5 and Proposition 7.4, pp. 135–136, primitive quadratic relation. -/
theorem exists_primitive_quadratic_relation [Algebra.IsQuadraticExtension ℚ K]
    (τ : K) (hτ : LinearIndependent ℚ ![1, τ]) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A : K) * τ ^ 2 + B * τ + C = 0 ∧
      Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs = 1 := by
  obtain ⟨u, v, huv⟩ := exists_rational_quadratic_relation τ hτ
  obtain ⟨A, B, C, hA, hq⟩ := exists_integer_quadratic_relation τ u v huv
  obtain ⟨d, a, b, c, hd, rfl, rfl, rfl, ha, hprim⟩ := exists_primitive_triple A B C hA
  refine ⟨a, b, c, ha, ?_, hprim⟩
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h : (d : K) * ((a : K) * τ ^ 2 + b * τ + c) = 0 := by
    push_cast at hq
    linear_combination hq
  exact (mul_eq_zero.mp h).resolve_left hd'

/-- Cox, Proposition 7.4, p. 136, the inverse supplied by equation (7.6). -/
theorem exists_inverse_of_isProper [Algebra.IsQuadraticExtension ℚ K]
    (I : FractionalIdeal O⁰ K) (hI : IsProper O I) :
    ∃ J : FractionalIdeal O⁰ K, I * J = 1 := by
  obtain ⟨a, τ, hτ, hIspan⟩ := exists_normalized_basis O I hI.ne_zero
  obtain ⟨A, B, C, hA, hq, hprim⟩ := exists_primitive_quadratic_relation τ hτ
  have hA' : (A : K) ≠ 0 := Int.cast_ne_zero.mpr hA
  have ha : (a : K) ≠ 0 := a.ne_zero
  -- membership in a scaled pair lattice
  have hpair : ∀ c t y : K, c ≠ 0 → (y ∈ Submodule.span ℤ ({c, c * t} : Set K) ↔
      c⁻¹ * y ∈ Submodule.span ℤ ({1, t} : Set K)) := by
    intro c t y hc
    simp only [Submodule.mem_span_pair, zsmul_eq_mul]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, n, by field_simp⟩
    · rintro ⟨m, n, h⟩
      exact ⟨m, n, by rw [← mul_inv_cancel_left₀ hc y, ← h]; ring⟩
  have hIsp : (I : Submodule O K).restrictScalars ℤ =
      Submodule.span ℤ ({(a : K), a * τ} : Set K) := by
    rw [hIspan, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
      smul_eq_mul, mul_one]
  have hmemI : ∀ y : K, y ∈ I ↔ (a : K)⁻¹ * y ∈ Submodule.span ℤ ({1, τ} : Set K) := by
    intro y
    rw [← hpair _ _ _ ha, ← hIsp]
    rfl
  -- properness identifies the order with the multiplier ring `[1, Aτ]`
  have hO_eq : ∀ x : K, x ∈ O ↔ x ∈ Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
    intro x
    rw [← IsProper.multiplier_iff O hI x, ← normalized_multiplier_iff τ hτ A B C hA hq hprim x]
    constructor
    · intro h z hz
      have h1 := h (a * z) ((hmemI _).mpr (by rwa [inv_mul_cancel_left₀ ha]))
      rw [hmemI] at h1
      convert h1 using 1
      field_simp
    · intro h y hy
      rw [hmemI] at hy ⊢
      convert h _ hy using 1
      ring
  -- the conjugate root
  set τ' : K := -(B : K) / A - τ with hτ'
  have hq' : (A : K) * τ' ^ 2 + B * τ' + C = 0 := by
    rw [hτ']
    field_simp
    linear_combination (A : K) * hq
  have hτ'lin : LinearIndependent ℚ ![1, τ'] := by
    rw [LinearIndependent.pair_iff] at hτ ⊢
    intro s t hst
    have h := hτ (s - t * (B / A)) (-t) (by
      rw [hτ'] at hst
      simp only [Rat.smul_def, mul_one] at hst ⊢
      push_cast
      linear_combination hst)
    have ht : t = 0 := neg_eq_zero.mp h.2
    refine ⟨?_, ht⟩
    simpa [ht] using h.1
  have hstable : ∀ x ∈ O, ∀ z ∈ Submodule.span ℤ ({1, τ'} : Set K),
      x * z ∈ Submodule.span ℤ ({1, τ'} : Set K) := by
    intro x hx
    refine (normalized_multiplier_iff τ' hτ'lin A B C hA hq' hprim x).mpr ?_
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp ((hO_eq x).mp hx)
    refine Submodule.mem_span_pair.mpr ⟨m - n * B, -n, ?_⟩
    rw [← hmn, hτ']
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    field_simp
    ring
  -- the inverse lattice `β [1, τ']`, with `β = A / a`
  set β : K := (a : K)⁻¹ * A with hβdef
  have hβ : β ≠ 0 := mul_ne_zero (inv_ne_zero ha) hA'
  let Jsub : Submodule O K :=
    { carrier := {y | β⁻¹ * y ∈ Submodule.span ℤ ({1, τ'} : Set K)}
      add_mem' := fun {y z} hy hz => by
        simp only [Set.mem_setOf_eq, mul_add] at hy hz ⊢
        exact Submodule.add_mem _ hy hz
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        simp only [Set.mem_setOf_eq] at hy ⊢
        change β⁻¹ * ((c : K) * y) ∈ _
        convert hstable (c : K) c.2 _ hy using 1
        ring }
  have hJsp : Jsub.restrictScalars ℤ = Submodule.span ℤ ({β, β * τ'} : Set K) := by
    ext y
    rw [hpair _ _ _ hβ]
    rfl
  have hfrac : IsFractional O⁰ Jsub := by
    refine FractionalIdeal.isFractional_of_le (J := ⟨Submodule.span O ({β, β * τ'} : Set K),
      FractionalIdeal.isFractional_of_fg (Submodule.fg_span (by simp))⟩) ?_
    intro y hy
    have hy' : y ∈ Submodule.span ℤ ({β, β * τ'} : Set K) := by
      rw [← hJsp]
      exact hy
    exact Submodule.span_le_restrictScalars ℤ O _ hy'
  have hone : (1 : Submodule O K).restrictScalars ℤ =
      Submodule.span ℤ ({1, (A : K) * τ} : Set K) := by
    ext x
    rw [Submodule.restrictScalars_mem, Submodule.mem_one, ← hO_eq]
    constructor
    · rintro ⟨y, rfl⟩
      simp [Subalgebra.algebraMap_eq]
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have p1 : (a : K) * β = A := by rw [hβdef]; field_simp
  have p2 : (a : K) * (β * τ') = -(B : K) - A * τ := by rw [hβdef, hτ']; field_simp
  have p3 : (a : K) * τ * β = A * τ := by rw [hβdef]; field_simp
  have p4 : (a : K) * τ * (β * τ') = C := by
    rw [hβdef, hτ']
    field_simp
    linear_combination -hq
  let J : FractionalIdeal O⁰ K := ⟨Jsub, hfrac⟩
  refine ⟨J, FractionalIdeal.coeToSubmodule_injective ?_⟩
  refine (FractionalIdeal.coe_mul I J).trans (Eq.trans ?_ FractionalIdeal.coe_one.symm)
  change (I : Submodule O K) * Jsub = (1 : Submodule O K)
  apply Submodule.restrictScalars_injective ℤ O K
  rw [Submodule.restrictScalars_mul]
  change (I : Submodule O K).restrictScalars ℤ * Jsub.restrictScalars ℤ = _
  rw [hIsp, hJsp, Submodule.span_mul_span, hone, ← primitive_normalized_span τ A B C hprim]
  have mem : ∀ s ∈ ({(a : K), a * τ} : Set K), ∀ u ∈ ({β, β * τ'} : Set K),
      s * u ∈ Submodule.span ℤ (({(a : K), a * τ} : Set K) * {β, β * τ'}) :=
    fun s hs u hu => Submodule.subset_span (Set.mul_mem_mul hs hu)
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨s, hs, u, hu, rfl⟩ := Set.mem_mul.mp hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hu
    rw [SetLike.mem_coe]
    rcases hs with hs | hs <;> rcases hu with hu | hu <;> subst s <;> subst u
    · rw [p1]
      exact Submodule.subset_span (by simp)
    · rw [p2]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    · rw [p3]
      exact Submodule.subset_span (by simp)
    · rw [p4]
      exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · have h := mem (a : K) (by simp) β (by simp)
      rwa [p1] at h
    · have h := mem ((a : K) * τ) (by simp) β (by simp)
      rwa [p3] at h
    · have h := Submodule.add_mem _ (mem (a : K) (by simp) (β * τ') (by simp))
        (mem ((a : K) * τ) (by simp) β (by simp))
      rwa [p2, p3, sub_add_cancel] at h
    · have h := mem ((a : K) * τ) (by simp) (β * τ') (by simp)
      rwa [p4] at h

/-- Cox, Proposition 7.4, pp. 135–136, properness implies invertibility. -/
theorem isUnit_of_isProper [Algebra.IsQuadraticExtension ℚ K] {I : FractionalIdeal O⁰ K}
    (hI : IsProper O I) : IsUnit I := by
  obtain ⟨J, hJ⟩ := exists_inverse_of_isProper O I hI
  exact IsUnit.of_mul_eq_one J hJ

/-- Cox, Proposition 7.4, pp. 135–136. -/
theorem isProper_iff_isUnit [Algebra.IsQuadraticExtension ℚ K] (I : FractionalIdeal O⁰ K) :
    IsProper O I ↔ IsUnit I :=
  ⟨isUnit_of_isProper O, isProper_of_isUnit O⟩

/-- The ideal class in Mathlib's quotient by principal fractional ideals; Cox, p. 136. -/
def idealClass (I : (FractionalIdeal O⁰ K)ˣ) : ClassGroup O :=
  ClassGroup.mk K I

/-- Cox, Theorem 10.9 and the definition of ideal classes on p. 136. -/
theorem idealClass_eq_iff_exists_principal (I J : (FractionalIdeal O⁰ K)ˣ) :
    idealClass O I = idealClass O J ↔ ∃ a : Kˣ, I * toPrincipalIdeal O K a = J := by
  rw [idealClass, idealClass, ← (ClassGroup.equiv (R := O) K).injective.eq_iff,
    ClassGroup.equiv_mk, ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    QuotientGroup.mk'_eq_mk']
  simp only [MonoidHom.mem_range, exists_exists_eq_and]
  rfl

end Order

end Cox
