/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib

/-!
# `ℚ(√2)` Basic

Field definition, chosen generator, defining polynomial, degree, and basic algebraic facts.

This file is part of the reorganized `FieldExamples` case-study layout. The core files are
intended to import almost linearly:
`Basic → Galois → Embeddings → RingOfIntegers → Discriminant → PrimeSplitting →
ClassGroup → Units → Euclidean → LocalGlobal`, with a few field-specific special-topic files
kept separate.
-/

/-!
## Basic
-/

noncomputable section

attribute [-instance] DivisionRing.toRatAlgebra

open scoped NumberField nonZeroDivisors Real ENNReal QuadraticAlgebra

open Module NumberField Polynomial

namespace NumberField.SqrtTwo

/-!
Unlike the cyclotomic side, this field is not cyclotomic-specific: there is no
primitive-root-of-unity generator, and no direct analogue of `IsCyclotomicExtension {3} ℚ K`.
-/

instance : Fact (∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + (0 : ℚ) * r) := by
  refine ⟨?_⟩
  intro r hr
  have hsquare : IsSquare (2 : ℚ) := by
    rw [isSquare_iff_exists_sq]
    refine ⟨r, ?_⟩
    nlinarith
  norm_num at hsquare

/-- The real quadratic field `ℚ(√2)`, constructed as a quadratic algebra. -/
abbrev K : Type := QuadraticAlgebra ℚ (2 : ℚ) 0

instance : NumberField K :=
  NumberField.of_module_finite ℚ K

/-- The distinguished square root of `2` in the quadratic-algebra model. -/
abbrev sqrtTwoRoot : K := QuadraticAlgebra.omega

theorem sqrtTwoRoot_sq : sqrtTwoRoot ^ 2 = (2 : K) := by
  rw [pow_two, sqrtTwoRoot, QuadraticAlgebra.omega_mul_omega_eq_add]
  ext <;> norm_num

/-- The polynomial defining the real quadratic field `ℚ(√2)`. -/
abbrev sqrtTwoPolynomial : ℚ[X] := X ^ 2 - C (2 : ℚ)

instance : Fact (Irreducible sqrtTwoPolynomial) := by
  refine ⟨?_⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [sqrtTwoPolynomial, Finset.mem_Icc]
    change 1 ≤ (X ^ 2 - C (2 : ℚ)).natDegree ∧
      (X ^ 2 - C (2 : ℚ)).natDegree ≤ 3
    rw [natDegree_X_pow_sub_C]
    norm_num
  · intro x hx
    have hx2 : x ^ 2 = 2 := by
      have hzero : x ^ 2 - 2 = 0 := by
        simpa [sqrtTwoPolynomial, IsRoot] using hx
      nlinarith
    have hsquare : IsSquare (2 : ℚ) := by
      rw [isSquare_iff_exists_sq]
      exact ⟨x, hx2.symm⟩
    norm_num at hsquare

/-- The `AdjoinRoot` presentation of `ℚ(√2)`. -/
abbrev KAdjoinRoot : Type := AdjoinRoot sqrtTwoPolynomial

/-- The formal square root of `2` in the `AdjoinRoot` presentation. -/
abbrev sqrtTwoAdjoinRoot : KAdjoinRoot := AdjoinRoot.root sqrtTwoPolynomial

theorem sqrtTwoAdjoinRoot_sq : sqrtTwoAdjoinRoot ^ 2 = (2 : KAdjoinRoot) := by
  have hroot : sqrtTwoAdjoinRoot ^ 2 - 2 = 0 := by
    simpa [sqrtTwoAdjoinRoot, sqrtTwoPolynomial] using
      (AdjoinRoot.eval₂_root sqrtTwoPolynomial)
  calc
    sqrtTwoAdjoinRoot ^ 2 = sqrtTwoAdjoinRoot ^ 2 - 2 + 2 := by ring
    _ = 2 := by rw [hroot]; ring

def sqrtTwoAdjoinRootToQuadratic : KAdjoinRoot →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom sqrtTwoPolynomial (Algebra.ofId ℚ K) sqrtTwoRoot (by
    calc
      sqrtTwoPolynomial.eval₂ (Algebra.ofId ℚ K) sqrtTwoRoot =
          sqrtTwoRoot ^ 2 - 2 := by
        simp [sqrtTwoPolynomial]
      _ = 0 := by rw [sqrtTwoRoot_sq]; ring)

@[simp]
theorem sqrtTwoAdjoinRootToQuadratic_root :
    sqrtTwoAdjoinRootToQuadratic sqrtTwoAdjoinRoot = sqrtTwoRoot := by
  rw [sqrtTwoAdjoinRootToQuadratic, sqrtTwoAdjoinRoot]
  exact AdjoinRoot.liftAlgHom_root sqrtTwoPolynomial (Algebra.ofId ℚ K) sqrtTwoRoot _

def sqrtTwoQuadraticToAdjoinRoot : K →ₐ[ℚ] KAdjoinRoot :=
  (QuadraticAlgebra.lift (R := ℚ) (a := (2 : ℚ)) (b := 0)) ⟨sqrtTwoAdjoinRoot, by
    rw [← pow_two, sqrtTwoAdjoinRoot_sq]
    simp⟩

@[simp]
theorem sqrtTwoQuadraticToAdjoinRoot_root :
    sqrtTwoQuadraticToAdjoinRoot sqrtTwoRoot = sqrtTwoAdjoinRoot := by
  simp [sqrtTwoQuadraticToAdjoinRoot, sqrtTwoRoot]

def sqrtTwoAdjoinRootEquivQuadratic : KAdjoinRoot ≃ₐ[ℚ] K where
  __ := sqrtTwoAdjoinRootToQuadratic
  invFun := sqrtTwoQuadraticToAdjoinRoot
  left_inv x := by
    have hcomp :
        sqrtTwoQuadraticToAdjoinRoot.comp sqrtTwoAdjoinRootToQuadratic =
          AlgHom.id ℚ KAdjoinRoot := by
      apply AdjoinRoot.algHom_ext
      change sqrtTwoQuadraticToAdjoinRoot
          (sqrtTwoAdjoinRootToQuadratic sqrtTwoAdjoinRoot) = sqrtTwoAdjoinRoot
      rw [sqrtTwoAdjoinRootToQuadratic_root, sqrtTwoQuadraticToAdjoinRoot_root]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp :
        sqrtTwoAdjoinRootToQuadratic.comp sqrtTwoQuadraticToAdjoinRoot =
          AlgHom.id ℚ K := by
      apply QuadraticAlgebra.algHom_ext
      change sqrtTwoAdjoinRootToQuadratic
          (sqrtTwoQuadraticToAdjoinRoot sqrtTwoRoot) = sqrtTwoRoot
      rw [sqrtTwoQuadraticToAdjoinRoot_root, sqrtTwoAdjoinRootToQuadratic_root]
    exact DFunLike.congr_fun hcomp x

/-- The usual power basis `1, √2`. -/
abbrev sqrtTwoAdjoinRootPowerBasis : PowerBasis ℚ KAdjoinRoot :=
  AdjoinRoot.powerBasis (f := sqrtTwoPolynomial)
    ((Fact.out : Irreducible sqrtTwoPolynomial).ne_zero)

abbrev sqrtTwoPowerBasis : PowerBasis ℚ K :=
  sqrtTwoAdjoinRootPowerBasis.map sqrtTwoAdjoinRootEquivQuadratic

@[simp]
theorem sqrtTwoPowerBasis_gen : sqrtTwoPowerBasis.gen = sqrtTwoRoot := by
  change sqrtTwoAdjoinRootEquivQuadratic sqrtTwoAdjoinRoot = sqrtTwoRoot
  exact sqrtTwoAdjoinRootToQuadratic_root

/-- The field is generated by the single element `√2`. -/
theorem adjoin_sqrtTwoRoot_eq_top : Algebra.adjoin ℚ ({sqrtTwoRoot} : Set K) = ⊤ := by
  rw [← sqrtTwoPowerBasis_gen]
  exact sqrtTwoPowerBasis.adjoin_gen_eq_top

theorem sqrtTwoPowerBasis_dim : sqrtTwoPowerBasis.dim = 2 := by
  change sqrtTwoAdjoinRootPowerBasis.dim = 2
  change sqrtTwoPolynomial.natDegree = 2
  rw [sqrtTwoPolynomial, natDegree_X_pow_sub_C]

/-- The extension degree of `ℚ(√2)` over `ℚ` is `2`. -/
theorem degree_eq_two : Module.finrank ℚ K = 2 := by
  rw [PowerBasis.finrank sqrtTwoPowerBasis]
  exact sqrtTwoPowerBasis_dim

instance : Algebra.IsQuadraticExtension ℚ K where
  finrank_eq_two' := degree_eq_two

/--
The element `1 + √2` satisfies `X^2 - 2X - 1`.
This is a useful second presentation because `1 + √2` is a unit.
-/
abbrev sqrtTwoUnitPolynomial : ℚ[X] :=
  C (1 : ℚ) * X ^ 2 + C (-2 : ℚ) * X + C (-1 : ℚ)

instance : Fact (Irreducible sqrtTwoUnitPolynomial) := by
  refine ⟨?_⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [sqrtTwoUnitPolynomial, Finset.mem_Icc, natDegree_quadratic (by norm_num : (1 : ℚ) ≠ 0)]
    norm_num
  · intro x hx
    have hzero : x ^ 2 + -(2 * x) + -1 = 0 := by
      simpa [sqrtTwoUnitPolynomial, IsRoot] using hx
    have hsquare : IsSquare (2 : ℚ) := by
      rw [isSquare_iff_exists_sq]
      refine ⟨x - 1, ?_⟩
      nlinarith
    norm_num at hsquare

/-- The same field, now generated by a root of `X^2 - 2X - 1`. -/
abbrev KUnitModel : Type := AdjoinRoot sqrtTwoUnitPolynomial

/-- The formal root corresponding to `1 + √2`. -/
abbrev sqrtTwoUnitRoot : KUnitModel := AdjoinRoot.root sqrtTwoUnitPolynomial

theorem sqrtTwoUnitRoot_relation :
    sqrtTwoUnitRoot ^ 2 - 2 * sqrtTwoUnitRoot - 1 = 0 := by
  simpa [sqrtTwoUnitRoot, sqrtTwoUnitPolynomial] using
    (AdjoinRoot.eval₂_root sqrtTwoUnitPolynomial)

/-- The map from `ℚ(√2)` to the `1 + √2` presentation sends `√2` to `β - 1`. -/
def sqrtTwoToUnitModel : K →ₐ[ℚ] KUnitModel :=
  (QuadraticAlgebra.lift (R := ℚ) (a := (2 : ℚ)) (b := 0))
    ⟨sqrtTwoUnitRoot - 1, by
      calc
        _ = (2 : KUnitModel) := by
          calc
            _ = sqrtTwoUnitRoot ^ 2 - 2 * sqrtTwoUnitRoot + 1 := by ring
            _ = 2 := by
              have h := sqrtTwoUnitRoot_relation
              ring_nf at h ⊢
              linear_combination h
        _ = _ := by norm_num [Algebra.smul_def]⟩

@[simp]
theorem sqrtTwoToUnitModel_root :
    sqrtTwoToUnitModel sqrtTwoRoot = sqrtTwoUnitRoot - 1 := by
  simp [sqrtTwoToUnitModel, sqrtTwoRoot]

/-- The inverse map sends the shifted generator to `√2 + 1`. -/
def unitModelToSqrtTwo : KUnitModel →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom sqrtTwoUnitPolynomial (Algebra.ofId ℚ K)
    (sqrtTwoRoot + 1) (by
      calc
        sqrtTwoUnitPolynomial.eval₂ (Algebra.ofId ℚ K) (sqrtTwoRoot + 1)
            = (sqrtTwoRoot + 1) ^ 2 + -(2 * (sqrtTwoRoot + 1)) + -1 := by
              simp [sqrtTwoUnitPolynomial]
        _ = sqrtTwoRoot ^ 2 - 2 := by ring
        _ = 0 := by rw [sqrtTwoRoot_sq]; ring)

@[simp]
theorem unitModelToSqrtTwo_root :
    unitModelToSqrtTwo sqrtTwoUnitRoot = sqrtTwoRoot + 1 := by
  rw [unitModelToSqrtTwo, sqrtTwoUnitRoot]
  exact AdjoinRoot.liftAlgHom_root sqrtTwoUnitPolynomial (Algebra.ofId ℚ K)
    (sqrtTwoRoot + 1) _

/-- The two `AdjoinRoot` presentations of `ℚ(√2)` are equivalent. -/
def sqrtTwoEquivUnitModel : K ≃ₐ[ℚ] KUnitModel where
  __ := sqrtTwoToUnitModel
  invFun := unitModelToSqrtTwo
  left_inv x := by
    have hcomp :
        unitModelToSqrtTwo.comp sqrtTwoToUnitModel = AlgHom.id ℚ K := by
      apply QuadraticAlgebra.algHom_ext
      change unitModelToSqrtTwo (sqrtTwoToUnitModel sqrtTwoRoot) = sqrtTwoRoot
      rw [sqrtTwoToUnitModel_root]
      simp only [map_sub, map_one, unitModelToSqrtTwo_root]
      ring
    change (unitModelToSqrtTwo.comp sqrtTwoToUnitModel) x = (AlgHom.id ℚ K) x
    rw [hcomp]
  right_inv x := by
    have hcomp :
        sqrtTwoToUnitModel.comp unitModelToSqrtTwo = AlgHom.id ℚ KUnitModel := by
      apply AdjoinRoot.algHom_ext
      change sqrtTwoToUnitModel (unitModelToSqrtTwo sqrtTwoUnitRoot) = sqrtTwoUnitRoot
      rw [unitModelToSqrtTwo_root]
      simp only [map_add, map_one, sqrtTwoToUnitModel_root]
      ring
    change (sqrtTwoToUnitModel.comp unitModelToSqrtTwo) x =
      (AlgHom.id ℚ KUnitModel) x
    rw [hcomp]

theorem sqrtTwoEquivUnitModel_root :
    sqrtTwoEquivUnitModel sqrtTwoRoot = sqrtTwoUnitRoot - 1 :=
  sqrtTwoToUnitModel_root


end NumberField.SqrtTwo
