/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.Arithmetic
import XYin.PhD.Cox.Theorem11_1.Orders.Conductor
import XYin.PhD.Cox.Theorem11_1.Orders.IdealJ

/-!
# Alternative proof of Cox Theorem 11.1(i) via a nonsquare norm

These deferred statements follow the conductor-generator argument on page 237.
The proof in `Main` uses integrality of singular moduli and is independent of this file.
-/

open scoped nonZeroDivisors Pointwise NumberField

noncomputable section

namespace Cox

namespace Order

variable {K : IntermediateField ℚ ℂ} [hNF : NumberField K]
variable (O : Subalgebra ℤ K) [hO : IsOrder O]
variable [hIQ : IsImaginaryQuadraticField K]

include hNF hO
omit hIQ

include hIQ in
/-- Cox, imaginary quadratic discriminant, pp. 103 and 134. -/
theorem discr_neg : NumberField.discr K < 0 := by
  sorry

/-- The second basis element `f w_K` of an order; Cox, Lemma 7.2, p. 133. -/
def conductorGenerator : O :=
  ⟨(conductor O : K) * (integerGenerator O : K), conductor_mul_mem O (integerGenerator O)⟩

include hIQ in
/-- Cox, Lemma 7.2, p. 133, the field value of the second order generator. -/
theorem conductorGenerator_coe :
    (conductorGenerator O : K) = (conductor O : K) * (integerGenerator O : K) := by
  sorry

include hIQ in
/-- Cox, Lemma 7.2, p. 133, the basis of the order. -/
theorem conductorGenerator_span :
    Submodule.span ℤ ({1, conductorGenerator O} : Set O) = ⊤ := by
  sorry

include hIQ in
/-- Cox, Lemma 7.2, p. 133, linear independence of the integral order basis. -/
theorem conductorGenerator_linearIndependent :
    LinearIndependent ℤ ![1, conductorGenerator O] := by
  sorry

include hIQ in
/-- Cox, Exercise 11.20, p. 248, the primitive second basis element. -/
theorem conductorGenerator_isPrimitive : IsPrimitiveElement O (conductorGenerator O) := by
  sorry

include hIQ in
/-- Cox, Exercise 11.20, p. 248, the norm computation for `f w_K`. -/
theorem elementNorm_conductorGenerator :
    (elementNorm O (conductorGenerator O) : ℚ) =
      (conductor O : ℚ) ^ 2 * NumberField.discr K * (NumberField.discr K - 1) / 4 := by
  sorry

omit hNF hO in
/-- Cox, Exercise 11.20, p. 248, the consecutive-square obstruction over the rationals. -/
theorem not_isSquare_rat_mul_succ (t : ℕ) (ht : 0 < t) :
    ¬ IsSquare ((t : ℚ) * (t + 1)) := by
  sorry

include hIQ in
/-- Cox, Exercise 11.20, p. 248, positivity of the chosen norm. -/
theorem elementNorm_conductorGenerator_pos : 0 < elementNorm O (conductorGenerator O) := by
  sorry

include hIQ in
/-- Cox, Exercise 11.20, p. 248, the nonsquare norm of the chosen element. -/
theorem elementNorm_conductorGenerator_not_isSquare :
    ¬ IsSquare (elementNorm O (conductorGenerator O)) := by
  sorry

include hIQ in
/-- Cox, Theorem 11.1, p. 237, the diagonal modular-polynomial root from a principal sublattice. -/
theorem exists_nonsquare_diagonal_root (I : (FractionalIdeal O⁰ K)ˣ) :
    ∃ m : ℕ+, ¬ IsSquare (m : ℕ) ∧
      (modularPolynomialDiagonal m).eval₂ (Int.castRingHom ℂ) (idealJ O I) = 0 := by
  sorry

end Order

/-- Cox, proof of Theorem 11.1, p. 237: a nonsquare diagonal root is integral. -/
theorem isIntegral_of_modularPolynomialDiagonal_root {R : Type*} [CommRing R]
    (m : ℕ+) (hm : ¬ IsSquare (m : ℕ)) {x : R}
    (hx : (modularPolynomialDiagonal m).eval₂ (Int.castRingHom R) x = 0) :
    IsIntegral ℤ x := by
  sorry

end Cox
