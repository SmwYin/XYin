/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import XYin.PhD.Cox.Theorem11_1.Orders.Proper

/-!
# Arithmetic of embedded imaginary quadratic fields

We construct a squarefree generator and compute trace, norm, the integral basis and
discriminant in its coordinates. Real elements of the field are rational.
-/

open scoped nonZeroDivisors Pointwise NumberField

noncomputable section

namespace Cox.Order

variable {K : IntermediateField ℚ ℂ}
variable [hNF : NumberField K]
variable [hIQ : IsImaginaryQuadraticField K]

include hNF
omit hIQ

omit hNF in
/-- Cox, the quadratic-field description preceding (5.12), p. 103:
a nonreal generator gives an independent rational pair. -/
theorem nonreal_linearIndependent (x : K) (hx : (x : ℂ).im ≠ 0) :
    LinearIndependent ℚ ![1, x] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h : (s : ℂ) + (t : ℂ) * (x : ℂ) = 0 := by
    have := congrArg (fun y : K => (y : ℂ)) hst
    simpa [Rat.smul_def] using this
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re, zero_mul,
    add_zero, zero_add, Complex.zero_im, mul_eq_zero, Rat.cast_eq_zero] at him
  have ht : t = 0 := him.resolve_right hx
  subst ht
  refine ⟨?_, rfl⟩
  simpa using h

omit hNF in
include hIQ in
/-- Cox, the description `K = Q(sqrt N)` preceding (5.12), p. 103:
complete the square in a quadratic relation of a nonreal element. -/
theorem exists_negative_square_generator :
    ∃ (D : ℤ) (r : K), D < 0 ∧ r ^ 2 = (D : K) ∧
      LinearIndependent ℚ ![1, r] := by
  haveI := IsImaginaryQuadraticField.isQuadraticExtension K
  obtain ⟨z, hz⟩ := IsImaginaryQuadraticField.exists_nonreal (K := K)
  obtain ⟨A, B, C, hA, hq, -⟩ :=
    exists_primitive_quadratic_relation z (nonreal_linearIndependent z hz)
  have hr : (2 * A * z + B) ^ 2 = ((B ^ 2 - 4 * A * C : ℤ) : K) := by
    push_cast
    linear_combination (4 * (A : K)) * hq
  set w : ℂ := ((2 * A * z + B : K) : ℂ) with hw
  have hwe : w = 2 * (A : ℂ) * (z : ℂ) + (B : ℂ) := by
    rw [hw]
    push_cast
    rfl
  have him : w.im ≠ 0 := by
    have hA' : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
    rw [hwe]
    simpa [hA'] using hz
  refine ⟨B ^ 2 - 4 * A * C, 2 * A * z + B, ?_, hr, nonreal_linearIndependent _ him⟩
  have hwsq : w ^ 2 = ((B ^ 2 - 4 * A * C : ℤ) : ℂ) := by
    have h := congrArg (fun y : K => (y : ℂ)) hr
    simp only [IntermediateField.coe_pow] at h
    rw [hw, h]
    push_cast
    rfl
  have hre : w.re ^ 2 - w.im ^ 2 = ((B ^ 2 - 4 * A * C : ℤ) : ℝ) := by
    have h := congrArg Complex.re hwsq
    rw [sq, Complex.mul_re, Complex.intCast_re] at h
    rw [← h]
    ring
  have him2 : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hwsq
    rw [sq, Complex.mul_im, Complex.intCast_im] at h
    linarith
  have hwre : w.re = 0 := by
    rcases mul_eq_zero.mp him2 with h | h
    · linarith
    · exact absurd h him
  have hD : ((B ^ 2 - 4 * A * C : ℤ) : ℝ) < 0 := by
    rw [← hre, hwre]
    nlinarith [sq_pos_of_ne_zero him]
  exact_mod_cast hD

omit hNF in
/-- Cox, the squarefree radicand description preceding (5.12), p. 103, remove an integer square. -/
theorem exists_negative_squarefree_factor (D : ℤ) (hD : D < 0) :
    ∃ N b : ℤ, N < 0 ∧ Squarefree N ∧ 0 < b ∧ D = N * b ^ 2 := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree D.natAbs
  have hD0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD.ne
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hD0 (by simpa using hab.symm)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hD0 (by simpa using hab.symm)
  refine ⟨-(a : ℤ), b, by have := Nat.pos_of_ne_zero ha0; omega, ?_, by
    have := Nat.pos_of_ne_zero hb0; omega, ?_⟩
  · rw [← Int.squarefree_natAbs]
    simpa using ha
  · have h1 : |D| = -D := abs_of_neg hD
    have h2 : ((b ^ 2 * a : ℕ) : ℤ) = (D.natAbs : ℤ) := by rw [hab]
    push_cast at h2
    linear_combination h2 + h1

omit hNF in
include hIQ in
/-- Cox, the squarefree radicand description preceding (5.12), p. 103. -/
theorem exists_squarefree_generator :
    ∃ (N : ℤ) (r : K), N < 0 ∧ Squarefree N ∧ r ^ 2 = (N : K) ∧
      LinearIndependent ℚ ![1, r] ∧ (r : ℂ) = Complex.sqrt (N : ℂ) := by
  obtain ⟨D, r0, hD, hr0, hlin0⟩ := exists_negative_square_generator (K := K)
  obtain ⟨N, b, hN, hsq, hb, rfl⟩ := exists_negative_squarefree_factor D hD
  have hb' : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  have hr1sq : (r0 / b) ^ 2 = (N : K) := by
    rw [div_pow, hr0]
    push_cast
    field_simp
  have hlin1 : LinearIndependent ℚ ![1, r0 / b] := by
    rw [LinearIndependent.pair_iff] at hlin0 ⊢
    intro s t hst
    have h := hlin0 s (t / b) (by
      simp only [Rat.smul_def, mul_one] at hst ⊢
      push_cast
      rw [← hst]
      field_simp)
    refine ⟨h.1, ?_⟩
    have hb'' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
    simpa [hb''] using h.2
  have hsqrt : (Complex.sqrt (N : ℂ)) ^ 2 = (N : ℂ) := Complex.cpow_ofNat_inv_pow _ 2
  have hr1C : (((r0 / b : K)) : ℂ) ^ 2 = (N : ℂ) := by
    have h := congrArg (fun y : K => (y : ℂ)) hr1sq
    simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr1C.trans hsqrt.symm) with h | h
  · exact ⟨N, r0 / b, hN, hsq, hr1sq, hlin1, h⟩
  · refine ⟨N, -(r0 / b), hN, hsq, by rw [neg_sq, hr1sq], ?_, ?_⟩
    · rw [LinearIndependent.pair_iff] at hlin1 ⊢
      intro s t hst
      have h' := hlin1 s (-t) (by rw [neg_smul, ← smul_neg]; exact hst)
      exact ⟨h'.1, neg_eq_zero.mp h'.2⟩
    · rw [IntermediateField.coe_neg, h, neg_neg]

omit hNF in
include hIQ in
/-- Cox, the imaginary quadratic field description, p. 103: its real elements are rational. -/
theorem real_mem_iff_rat (x : K) :
    (x : ℂ).im = 0 ↔ ∃ q : ℚ, x = (q : K) := by
  constructor
  · intro hx
    obtain ⟨D, r, hD, hr, hlin⟩ := exists_negative_square_generator (K := K)
    have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
      rw [IsImaginaryQuadraticField.finrank_eq_two]; rfl
    let bs := basisOfLinearIndependentOfCardEqFinrank hlin hcard
    have hsum := bs.sum_repr x
    rw [Fin.sum_univ_two] at hsum
    simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
      Matrix.cons_val_one, Rat.smul_def, mul_one] at hsum
    have hrim : (r : ℂ).im ≠ 0 := by
      intro h0
      have h := congrArg (fun y : K => (y : ℂ)) hr
      simp only [IntermediateField.coe_pow] at h
      have hre := congrArg Complex.re h
      rw [sq, Complex.mul_re, h0] at hre
      have hD' : ((D : K) : ℂ).re = D := by simp
      rw [hD'] at hre
      have hDr : (D : ℝ) < 0 := by exact_mod_cast hD
      nlinarith [mul_self_nonneg (r : ℂ).re]
    refine ⟨bs.repr x 0, ?_⟩
    have him := congrArg (fun y : K => (y : ℂ).im) hsum
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, Complex.add_im,
      Complex.mul_im, hx] at him
    have h1 : ((((bs.repr x 1 : ℚ) : K) : ℂ)) = ((bs.repr x 1 : ℚ) : ℂ) := by simp
    have h0 : ((((bs.repr x 0 : ℚ) : K) : ℂ)) = ((bs.repr x 0 : ℚ) : ℂ) := by simp
    rw [h1, h0] at him
    simp only [Complex.ratCast_im, Complex.ratCast_re, zero_mul, zero_add, add_zero] at him
    have hb1 : bs.repr x 1 = 0 := by
      have := mul_eq_zero.mp him
      rcases this with h | h
      · exact_mod_cast h
      · exact absurd h hrim
    have hsum' : ((bs.repr x 0 : ℚ) : K) + ((bs.repr x 1 : ℚ) : K) * r = x := hsum
    rw [hb1] at hsum'
    simpa using hsum'.symm
  · rintro ⟨q, rfl⟩
    simp

omit hNF in
/-- Cox, Exercise 5.7(a), p. 117, the trace in square-root coordinates. -/
theorem quadratic_trace [Algebra.IsQuadraticExtension ℚ K] (N : ℤ) (r : K) (hr : r ^ 2 = (N : K))
    (hlin : LinearIndependent ℚ ![1, r]) (a b : ℚ) :
    Algebra.trace ℚ K ((a : K) + b * r) = 2 * a := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hb0 : bs 0 = 1 := by simp [bs]
  have hb1 : bs 1 = r := by simp [bs]
  have hrepr : ∀ c d : ℚ, bs.repr ((c : K) + d * r) = Finsupp.single 0 c + Finsupp.single 1 d := by
    intro c d
    have h : (c : K) + d * r = c • bs 0 + d • bs 1 := by rw [hb0, hb1]; simp [Rat.smul_def]
    rw [h, map_add, map_smul, map_smul, bs.repr_self, bs.repr_self]
    simp
  have e2 : ((a : K) + b * r) * r = ((b * N : ℚ) : K) + a * r := by
    push_cast
    linear_combination (b : K) * hr
  have e1 : ((a : K) + b * r) * 1 = (a : K) + b * r := mul_one _
  rw [Algebra.trace_eq_matrix_trace bs, Matrix.trace_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hb0, hb1, e1, e2, hrepr]
  simp
  ring

omit hNF in
/-- Cox, Exercise 5.7(a), p. 117, the norm in square-root coordinates. -/
theorem quadratic_norm [Algebra.IsQuadraticExtension ℚ K] (N : ℤ) (r : K) (hr : r ^ 2 = (N : K))
    (hlin : LinearIndependent ℚ ![1, r]) (a b : ℚ) :
    Algebra.norm ℚ ((a : K) + b * r) = a ^ 2 - N * b ^ 2 := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hb0 : bs 0 = 1 := by simp [bs]
  have hb1 : bs 1 = r := by simp [bs]
  have hrepr : ∀ c d : ℚ, bs.repr ((c : K) + d * r) = Finsupp.single 0 c + Finsupp.single 1 d := by
    intro c d
    have h : (c : K) + d * r = c • bs 0 + d • bs 1 := by rw [hb0, hb1]; simp [Rat.smul_def]
    rw [h, map_add, map_smul, map_smul, bs.repr_self, bs.repr_self]
    simp
  have e2 : ((a : K) + b * r) * r = ((b * N : ℚ) : K) + a * r := by
    push_cast
    linear_combination (b : K) * hr
  have e1 : ((a : K) + b * r) * 1 = (a : K) + b * r := mul_one _
  rw [Algebra.norm_eq_matrix_det bs, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hb0, hb1, e1, e2, hrepr]
  simp
  ring

omit hNF in
include hIQ in
/-- Cox, Exercise 5.7(b), p. 117, the monic equation formed from trace and norm. -/
theorem quadratic_characteristic_relation (x : K) :
    x ^ 2 - (Algebra.trace ℚ K x : K) * x + (Algebra.norm ℚ x : K) = 0 := by
  obtain ⟨D, r, -, hr, hlin⟩ := exists_negative_square_generator (K := K)
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [IsImaginaryQuadraticField.finrank_eq_two]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hsum := bs.sum_repr x
  rw [Fin.sum_univ_two] at hsum
  simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.smul_def, mul_one] at hsum
  rw [← hsum, quadratic_trace D r hr hlin, quadratic_norm D r hr hlin]
  push_cast
  linear_combination ((bs.repr x 1 : ℚ) : K) ^ 2 * hr

include hIQ in
/-- Cox, Exercise 5.7(b), p. 117: integral trace and norm characterize quadratic integers. -/
theorem isIntegral_iff_trace_norm_int (x : K) :
    IsIntegral ℤ x ↔
      (∃ t : ℤ, Algebra.trace ℚ K x = (t : ℚ)) ∧
      (∃ n : ℤ, Algebra.norm ℚ x = (n : ℚ)) := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
    exact ⟨⟨t, by rw [← ht]; simp⟩, ⟨n, by rw [← hn]; simp⟩⟩
  · rintro ⟨⟨t, ht⟩, ⟨n, hn⟩⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n, by monicity!, ?_⟩
    have h := quadratic_characteristic_relation x
    rw [ht, hn] at h
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow, eq_intCast, eq_intCast]
    simpa using h

omit hNF in
/-- Cox, Exercise 5.7(c), p. 117, denominator divisibility before applying squarefreeness. -/
theorem rat_den_sq_dvd_of_sq_mul_int (N : ℤ) (q : ℚ)
    (hq : ∃ m : ℤ, q ^ 2 * N = (m : ℚ)) : (q.den : ℤ) ^ 2 ∣ N := by
  obtain ⟨m, hm⟩ := hq
  have h1 : (q.num : ℚ) ^ 2 * N = m * (q.den : ℚ) ^ 2 := by
    rw [← Rat.mul_den_eq_num]
    linear_combination (q.den : ℚ) ^ 2 * hm
  have h2 : q.num ^ 2 * N = m * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hcop : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  exact hcop.dvd_of_dvd_mul_right ⟨m, by linear_combination h2⟩

omit hNF in
/-- Cox, Exercise 5.7(c), p. 117, squarefreeness forces a unit rational denominator. -/
theorem rat_den_eq_one_of_squarefree (N : ℤ) (hN : Squarefree N) (q : ℚ)
    (hq : (q.den : ℤ) ^ 2 ∣ N) : q.den = 1 := by
  have h := hN (q.den : ℤ) (by rwa [← sq])
  rw [Int.isUnit_iff_natAbs_eq] at h
  simpa using h

omit hNF in
/-- Cox, Exercise 5.7(c), p. 117: squarefreeness clears the remaining denominator. -/
theorem rat_int_of_sq_mul_squarefree_int (N : ℤ) (hN : Squarefree N) (q : ℚ)
    (hq : ∃ m : ℤ, q ^ 2 * N = (m : ℚ)) : ∃ n : ℤ, q = (n : ℚ) :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one
    (rat_den_eq_one_of_squarefree N hN q (rat_den_sq_dvd_of_sq_mul_int N q hq))).symm⟩

include hIQ in
/-- Cox, Exercise 5.7(c), p. 117: an integer is `(u + v sqrt N)/2` with a parity constraint. -/
theorem integral_half_coordinates (N : ℤ) (hN : Squarefree N) (r : K)
    (hr : r ^ 2 = (N : K)) (hlin : LinearIndependent ℚ ![1, r])
    (x : K) (hx : IsIntegral ℤ x) :
    ∃ u v : ℤ, x = ((u : K) + v * r) / 2 ∧ 4 ∣ u ^ 2 - N * v ^ 2 := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := (isIntegral_iff_trace_norm_int x).mp hx
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [IsImaginaryQuadraticField.finrank_eq_two]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hsum := bs.sum_repr x
  rw [Fin.sum_univ_two] at hsum
  simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.smul_def, mul_one] at hsum
  have hsum' : ((bs.repr x 0 : ℚ) : K) + ((bs.repr x 1 : ℚ) : K) * r = x := hsum
  set a := bs.repr x 0
  set b := bs.repr x 1
  rw [← hsum', quadratic_trace N r hr hlin] at ht
  rw [← hsum', quadratic_norm N r hr hlin] at hn
  obtain ⟨v, hv⟩ := rat_int_of_sq_mul_squarefree_int N hN (2 * b)
    ⟨t ^ 2 - 4 * n, by push_cast; rw [← ht, ← hn]; ring⟩
  refine ⟨t, v, ?_, ⟨n, ?_⟩⟩
  · have htK : (t : K) = 2 * (a : K) := by
      have h := congrArg (fun q : ℚ => (q : K)) ht
      push_cast at h
      rw [← h]
    have hvK : (v : K) = 2 * (b : K) := by
      have h := congrArg (fun q : ℚ => (q : K)) hv
      push_cast at h
      rw [← h]
    rw [← hsum', htK, hvK]
    ring
  · have h : ((t ^ 2 - N * v ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast
      rw [← ht, ← hn, ← hv]
      ring
    exact_mod_cast h

omit hNF in
/-- Cox, Exercise 5.7(c), p. 117: reduce the integrality constraint modulo four. -/
theorem half_coordinates_parity (N u v : ℤ) (hN : Squarefree N)
    (h : 4 ∣ u ^ 2 - N * v ^ 2) :
    if N % 4 = 1 then Even (u - v) else Even u ∧ Even v := by
  have hN4 : N % 4 ≠ 0 := by
    intro h0
    have h2 := hN 2 (by norm_num; exact Int.dvd_of_emod_eq_zero h0)
    rcases Int.isUnit_iff.mp h2 with h | h <;> norm_num at h
  have hdecomp := Int.emod_add_mul_ediv N 4
  have hs0 := Int.emod_nonneg N (by norm_num : (4 : ℤ) ≠ 0)
  have hs4 := Int.emod_lt_of_pos N (by norm_num : (0 : ℤ) < 4)
  generalize N % 4 = s at *
  generalize N / 4 = m at *
  subst hdecomp
  split_ifs with hs1
  · subst hs1
    rw [Int.even_iff]
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' u <;> obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' v <;>
      ring_nf at h ⊢ <;> omega
  · rw [Int.even_iff, Int.even_iff]
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' u <;> obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' v <;>
      interval_cases s <;> ring_nf at h ⊢ <;> omega

include hIQ in
/-- Cox, equation (5.13), p. 103, proved in Exercise 5.7(c), p. 117. -/
theorem isIntegral_iff_squarefree_coordinates (N : ℤ) (hN : Squarefree N)
    (r : K) (hr : r ^ 2 = (N : K)) (hlin : LinearIndependent ℚ ![1, r]) (x : K) :
    IsIntegral ℤ x ↔ ∃ a b : ℤ,
      x = (a : K) + b * (if N % 4 = 1 then (1 + r) / 2 else r) := by
  constructor
  · intro hx
    obtain ⟨u, v, rfl, h4⟩ := integral_half_coordinates N hN r hr hlin x hx
    have hpar := half_coordinates_parity N u v hN h4
    split_ifs at hpar ⊢ with h1
    · obtain ⟨c, hc⟩ := hpar
      refine ⟨c, v, ?_⟩
      have hu : (u : K) = 2 * c + v := by
        have h := congrArg (fun z : ℤ => (z : K)) hc
        push_cast at h
        linear_combination h
      rw [hu]
      ring
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hpar
      refine ⟨a, b, ?_⟩
      subst ha hb
      push_cast
      ring
  · rintro ⟨a, b, rfl⟩
    have hω : IsIntegral ℤ (if N % 4 = 1 then (1 + r) / 2 else r) := by
      split_ifs with h1
      · obtain ⟨c, hc⟩ : ∃ c : ℤ, N = 4 * c + 1 := ⟨N / 4, by omega⟩
        refine ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C c, by monicity!, ?_⟩
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X,
          Polynomial.eval₂_X_pow, eq_intCast]
        rw [hc] at hr
        push_cast at hr
        linear_combination (1 / 4 : K) * hr
      · refine ⟨Polynomial.X ^ 2 - Polynomial.C N, by monicity!, ?_⟩
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, eq_intCast, hr,
          sub_self]
    have hint : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z => by
      simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := z)
    exact (hint a).add ((hint b).mul hω)

include hIQ in
/-- Cox, equation (5.13), p. 103: the displayed generators are an integral basis. -/
theorem exists_integralBasis_of_squarefree (N : ℤ) (hN : Squarefree N)
    (r : K) (hr : r ^ 2 = (N : K)) (hlin : LinearIndependent ℚ ![1, r]) :
    ∃ b : Module.Basis (Fin 2) ℤ (𝓞 K),
      (b 0 : K) = 1 ∧ (b 1 : K) = if N % 4 = 1 then (1 + r) / 2 else r := by
  set ω : K := if N % 4 = 1 then (1 + r) / 2 else r with hωdef
  have hωint : IsIntegral ℤ ω :=
    (isIntegral_iff_squarefree_coordinates N hN r hr hlin ω).mpr ⟨0, 1, by simp [hωdef]⟩
  let ω' : 𝓞 K := ⟨ω, hωint⟩
  have hQ : LinearIndependent ℚ ![(1 : K), ω] := by
    rw [LinearIndependent.pair_iff] at hlin ⊢
    intro s t hst
    rw [hωdef] at hst
    split_ifs at hst
    · have h := hlin (s + t / 2) (t / 2) (by
        simp only [Rat.smul_def, mul_one] at hst ⊢
        push_cast
        linear_combination hst)
      constructor <;> linarith [h.1, h.2]
    · exact hlin s t hst
  let f : 𝓞 K →ₗ[ℤ] K :=
    { toFun := fun y => (y : K), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hZ : LinearIndependent ℤ ![(1 : 𝓞 K), ω'] := by
    refine LinearIndependent.of_comp f ?_
    have h : f ∘ ![(1 : 𝓞 K), ω'] = ![(1 : K), ω] := by
      ext i; fin_cases i <;> rfl
    rw [h]
    exact LinearIndependent.restrict_scalars' (R := ℤ) hQ
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), ω']) := by
    rintro y -
    obtain ⟨a, b, hab⟩ := (isIntegral_iff_squarefree_coordinates N hN r hr hlin y).mp
      (NumberField.RingOfIntegers.isIntegral_coe y)
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
    refine Submodule.mem_span_pair.mpr ⟨a, b, NumberField.RingOfIntegers.ext ?_⟩
    have e : ((a • (1 : 𝓞 K) + b • ω' : 𝓞 K) : K) = (a : K) + b * ω := by
      simp only [map_add, zsmul_eq_mul, mul_one]
      rfl
    rw [e, hab, hωdef]
  exact ⟨Module.Basis.mk hZ hsp, by simp, by simp [ω']; rfl⟩

include hIQ in
/-- Cox, equation (5.12), p. 103, compared with the integral trace-basis discriminant. -/
theorem discr_eq_of_squarefree (N : ℤ) (hN : Squarefree N)
    (r : K) (hr : r ^ 2 = (N : K)) (hlin : LinearIndependent ℚ ![1, r]) :
    NumberField.discr K = if N % 4 = 1 then N else 4 * N := by
  obtain ⟨b, hb0, hb1⟩ := exists_integralBasis_of_squarefree N hN r hr hlin
  have hb0' : algebraMap (𝓞 K) K (b 0) = 1 := hb0
  have hb1' : algebraMap (𝓞 K) K (b 1) = if N % 4 = 1 then (1 + r) / 2 else r := hb1
  have htr := quadratic_trace N r hr hlin
  rw [← NumberField.discr_eq_discr K b]
  apply Int.cast_injective (α := ℚ)
  rw [← eq_intCast (algebraMap ℤ ℚ) (Algebra.discr ℤ b),
    ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K b, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Module.Basis.localizationLocalization_apply, hb0', hb1']
  split_ifs
  · have e00 : (1 : K) * 1 = ((1 : ℚ) : K) + ((0 : ℚ) : K) * r := by push_cast; ring
    have e01 : (1 : K) * ((1 + r) / 2) = ((1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * r := by
      push_cast; ring
    have e10 : (1 + r) / 2 * (1 : K) = ((1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * r := by
      push_cast; ring
    have e11 : (1 + r) / 2 * ((1 + r) / 2) =
        (((1 + N) / 4 : ℚ) : K) + ((1 / 2 : ℚ) : K) * r := by
      push_cast; linear_combination (1 / 4 : K) * hr
    rw [e00, e01, e10, e11]
    simp only [htr]
    ring
  · have e00 : (1 : K) * 1 = ((1 : ℚ) : K) + ((0 : ℚ) : K) * r := by push_cast; ring
    have e01 : (1 : K) * r = ((0 : ℚ) : K) + ((1 : ℚ) : K) * r := by push_cast; ring
    have e10 : r * (1 : K) = ((0 : ℚ) : K) + ((1 : ℚ) : K) * r := by push_cast; ring
    have e11 : r * r = ((N : ℚ) : K) + ((0 : ℚ) : K) * r := by
      push_cast; linear_combination hr
    rw [e00, e01, e10, e11]
    simp only [htr]
    push_cast; ring

omit hNF in
include hIQ in
/-- Cox, the quadratic norm calculation used in (7.6) and (7.16), pp. 136 and 140. -/
theorem fieldNorm_eq_mul_conj (x : K) :
    (Algebra.norm ℚ x : ℂ) = (x : ℂ) * star (x : ℂ) := by
  obtain ⟨D, r, hD, hr, hlin⟩ := exists_negative_square_generator (K := K)
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [IsImaginaryQuadraticField.finrank_eq_two]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hsum := bs.sum_repr x
  rw [Fin.sum_univ_two] at hsum
  simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.smul_def, mul_one] at hsum
  have hrC : ((r : K) : ℂ) ^ 2 = (D : ℂ) := by
    simpa using congrArg (fun w : K => (w : ℂ)) hr
  have hre : ((r : K) : ℂ).re = 0 := by
    have h1 := congrArg Complex.re hrC
    have h2 := congrArg Complex.im hrC
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im] at h1 h2
    by_contra hne
    have him : ((r : K) : ℂ).im = 0 :=
      (mul_eq_zero.mp (by linarith : ((r : K) : ℂ).re * ((r : K) : ℂ).im = 0)).resolve_left hne
    rw [him] at h1
    have hDneg : (D : ℝ) < 0 := by exact_mod_cast hD
    nlinarith [mul_self_nonneg ((r : K) : ℂ).re]
  have hconj : star ((r : K) : ℂ) = -((r : K) : ℂ) := by
    apply Complex.ext <;> simp [hre]
  rw [← hsum, quadratic_norm D r hr hlin]
  generalize bs.repr x 0 = a
  generalize bs.repr x 1 = b
  push_cast
  rw [star_add, star_mul', hconj]
  simp only [Complex.star_def, map_ratCast]
  linear_combination (b : ℂ) ^ 2 * hrC

omit hNF in
include hIQ in
/-- Cox, Exercise 5.7(b), p. 117: complex conjugation on `K` is the trace minus the identity. -/
theorem star_coe_eq_trace_sub (x : K) :
    star ((x : K) : ℂ) = (((Algebra.trace ℚ K x : K) - x : K) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h1 : ((x : K) : ℂ) ^ 2 - ((Algebra.trace ℚ K x : ℚ) : ℂ) * (x : ℂ) +
      ((Algebra.norm ℚ x : ℚ) : ℂ) = 0 := by
    simpa using congrArg (fun w : K => (w : ℂ)) (quadratic_characteristic_relation x)
  rw [fieldNorm_eq_mul_conj x] at h1
  have hxC : ((x : K) : ℂ) ≠ 0 := by simpa using hx
  have h2 : ((x : K) : ℂ) * ((x : ℂ) - ((Algebra.trace ℚ K x : ℚ) : ℂ) + star (x : ℂ)) = 0 := by
    linear_combination h1
  have h3 := (mul_eq_zero.mp h2).resolve_left hxC
  push_cast
  linear_combination h3

end Cox.Order
