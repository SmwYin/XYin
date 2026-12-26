/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import XYin.PhD.Cox.Theorem11_1.Orders.Quadratic

/-!
# The conductor of a quadratic order

The conductor is the index in the ring of integers. An integral basis of the maximal
order gives the generators and the membership criterion for any order.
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

/-- Inclusion of an order in the ring of integers; Cox, Exercise 7.2, p. 133. -/
def toRingOfIntegers : O →+* 𝓞 K where
  toFun x := ⟨(x : K), isIntegral_of_mem O x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The conductor is the additive index in the maximal order; Cox, Lemma 7.2, pp. 133–134. -/
def conductor : ℕ := (toRingOfIntegers O).toAddMonoidHom.range.index

omit hNF in
/-- Cox, Exercise 7.2, the canonical inclusion of an order. -/
theorem toRingOfIntegers_injective : Function.Injective (toRingOfIntegers O) := by
  intro x y h
  exact Subtype.ext (congrArg NumberField.RingOfIntegers.val h)

/-- Cox, Lemma 7.2, p. 133: the conductor is positive. -/
theorem conductor_pos : 0 < conductor O := by
  let f : O →ₗ[ℤ] 𝓞 K := (toRingOfIntegers O).toAddMonoidHom.toIntLinearMap
  have hrank : Module.finrank ℤ (LinearMap.range f) = Module.finrank ℤ (𝓞 K) := by
    rw [LinearMap.finrank_range_of_inj (toRingOfIntegers_injective O), finrank_eq_degree O,
      NumberField.RingOfIntegers.rank]
  have h : Finite (𝓞 K ⧸ (LinearMap.range f).toAddSubgroup) :=
    Submodule.finiteQuotientOfFreeOfRankEq (LinearMap.range f) hrank
  have e : (LinearMap.range f).toAddSubgroup = (toRingOfIntegers O).toAddMonoidHom.range := rfl
  rw [e] at h
  exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite

omit hNF in
/-- Cox, Lemma 7.2, p. 133: the conductor times the maximal order lies in the order. -/
theorem conductor_mul_mem (x : 𝓞 K) : (conductor O : K) * (x : K) ∈ O := by
  obtain ⟨y, hy⟩ := AddSubgroup.nsmul_index_mem (toRingOfIntegers O).toAddMonoidHom.range x
  have h : (y : K) = (conductor O : K) * (x : K) := by
    have h' := congrArg NumberField.RingOfIntegers.val hy
    simp only [nsmul_eq_mul, map_mul, map_natCast] at h'
    exact h'
  exact h ▸ y.2

omit hNF in
/-- Cox, Exercise 7.2, p. 133: the inclusion preserves the underlying field element. -/
theorem toRingOfIntegers_coe (x : O) : (toRingOfIntegers O x : K) = (x : K) :=
  rfl

omit hNF hO in
/-- The principal square root satisfies `√(4N) = 2√N` for a nonpositive integer `N`. -/
theorem sqrt_four_mul_intCast {N : ℤ} (hN : N ≤ 0) :
    Complex.sqrt ((4 * N : ℤ) : ℂ) = 2 * Complex.sqrt (N : ℂ) := by
  have hNR : (N : ℝ) ≤ 0 := by exact_mod_cast hN
  have h4R : ((4 * N : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
  have e1 : ((4 * N : ℤ) : ℂ) = (((4 * N : ℤ) : ℝ) : ℂ) := by norm_cast
  have e2 : ((N : ℤ) : ℂ) = (((N : ℤ) : ℝ) : ℂ) := by norm_cast
  simp only [Complex.sqrt]
  rw [e1, e2, Complex.ofReal_cpow_of_nonpos h4R, Complex.ofReal_cpow_of_nonpos hNR]
  have e3 : -(((4 * N : ℤ) : ℝ) : ℂ) = ((4 : ℝ) : ℂ) * ((-(N : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have e4 : -(((N : ℤ) : ℝ) : ℂ) = ((-(N : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e3, e4, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by linarith)]
  have h2 : ((4 : ℝ) : ℂ) ^ (2⁻¹ : ℂ) = 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h2]
  ring

-- `O` and `hO` are parameters only so that `integerGenerator O` keeps its planned signature.
set_option linter.unusedSectionVars false in
include hIQ in
/-- Cox, equations (5.13)–(5.14) and (7.1), pp. 103 and 133. -/
theorem exists_integerGenerator :
    ∃ ω : 𝓞 K, ((ω : K) : ℂ) =
      ((NumberField.discr K : ℂ) + Complex.sqrt (NumberField.discr K : ℂ)) / 2 := by
  obtain ⟨N, r, hN, hsq, hr, hlin, hrC⟩ := exists_squarefree_generator (K := K)
  have hint := fun x => isIntegral_iff_squarefree_coordinates N hsq r hr hlin x
  have h2 : ((2 : K) : ℂ) = 2 := map_ofNat K.val 2
  rw [discr_eq_of_squarefree N hsq r hr hlin]
  split_ifs with h4
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, N = 2 * m + 1 := ⟨N / 2, by omega⟩
    refine ⟨⟨(m : K) + (1 + r) / 2, (hint _).mpr ⟨m, 1, by simp [h4]⟩⟩, ?_⟩
    rw [← hrC]
    change (((m : K) + (1 + r) / 2 : K) : ℂ) = _
    push_cast [h2, hm]
    ring
  · refine ⟨⟨(2 * N : K) + r, (hint _).mpr ⟨2 * N, 1, by simp [h4]⟩⟩, ?_⟩
    rw [sqrt_four_mul_intCast hN.le, ← hrC]
    change (((2 * N : K) + r : K) : ℂ) = _
    push_cast [h2]
    ring

/-- Cox's generator `(d_K + sqrt(d_K))/2`, equation (7.1), p. 133. -/
def integerGenerator : 𝓞 K := (exists_integerGenerator (O := O)).choose

include hIQ in
/-- Cox, equation (7.1), p. 133, the precise normalization of the generator. -/
theorem integerGenerator_coe : ((integerGenerator O : K) : ℂ) =
    ((NumberField.discr K : ℂ) + Complex.sqrt (NumberField.discr K : ℂ)) / 2 :=
  (exists_integerGenerator (O := O)).choose_spec

include hIQ in
/-- Cox, equation (7.1), p. 133, the integral basis of the maximal order. -/
theorem integerGenerator_span :
    Submodule.span ℤ ({1, integerGenerator O} : Set (𝓞 K)) = ⊤ := by
  obtain ⟨N, r, hN, hsq, hr, hlin, hrC⟩ := exists_squarefree_generator (K := K)
  obtain ⟨b, hb0, hb1⟩ := exists_integralBasis_of_squarefree N hsq r hr hlin
  have hg := integerGenerator_coe O
  have h2 : ((2 : K) : ℂ) = 2 := map_ofNat K.val 2
  rw [discr_eq_of_squarefree N hsq r hr hlin] at hg
  obtain ⟨c, hc⟩ : ∃ c : ℤ, integerGenerator O = (c : 𝓞 K) + b 1 := by
    split_ifs at hg hb1 with h4
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, N = 2 * m + 1 := ⟨N / 2, by omega⟩
      have hb1' : algebraMap (𝓞 K) K (b 1) = (1 + r) / 2 := hb1
      refine ⟨m, NumberField.RingOfIntegers.ext (Subtype.ext ?_)⟩
      rw [hg, ← hrC]
      simp only [map_add, map_intCast, hb1']
      push_cast [h2, hm]
      ring
    · have hb1' : algebraMap (𝓞 K) K (b 1) = r := hb1
      refine ⟨2 * N, NumberField.RingOfIntegers.ext (Subtype.ext ?_)⟩
      rw [hg, sqrt_four_mul_intCast hN.le, ← hrC]
      simp only [map_add, map_intCast, hb1']
      push_cast [h2]
      ring
  have hb0' : b 0 = 1 := NumberField.RingOfIntegers.ext (by simpa using hb0)
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h1 : (1 : 𝓞 K) ∈ Submodule.span ℤ ({1, integerGenerator O} : Set (𝓞 K)) :=
    Submodule.subset_span (by simp)
  have hgm : integerGenerator O ∈ Submodule.span ℤ ({1, integerGenerator O} : Set (𝓞 K)) :=
    Submodule.subset_span (by simp)
  fin_cases i
  · simpa [hb0'] using h1
  · have e : b 1 = integerGenerator O - c • (1 : 𝓞 K) := by rw [hc]; simp
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact Submodule.sub_mem _ hgm (Submodule.smul_mem _ _ h1)

include hIQ in
/-- Cox, Lemma 7.2, p. 133: `O = Z + f O_K`. -/
theorem mem_iff_int_add_conductor (x : K) :
    x ∈ O ↔ ∃ (a : ℤ) (b : 𝓞 K), x = a + (conductor O : K) * (b : K) := by
  constructor
  · intro hx
    let R := (toRingOfIntegers O).toAddMonoidHom.range
    have hR : ∀ a : ℤ, (a : 𝓞 K) ∈ R := fun a => ⟨(a : O), map_intCast (toRingOfIntegers O) a⟩
    have hspan : ∀ z : 𝓞 K, ∃ a b : ℤ, a • (1 : 𝓞 K) + b • integerGenerator O = z := fun z =>
      Submodule.mem_span_pair.mp (by rw [integerGenerator_span O]; trivial)
    have hmk : ∀ a b : ℤ, (QuotientAddGroup.mk (a • (1 : 𝓞 K) + b • integerGenerator O) :
        𝓞 K ⧸ R) = b • (QuotientAddGroup.mk (integerGenerator O) : 𝓞 K ⧸ R) := by
      intro a b
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr (by simpa using hR a),
        zero_add, QuotientAddGroup.mk_zsmul]
    have hord : addOrderOf (QuotientAddGroup.mk (integerGenerator O) : 𝓞 K ⧸ R) =
        conductor O := by
      rw [addOrderOf_eq_card_of_forall_mem_zmultiples, conductor, AddSubgroup.index_eq_card]
      intro y
      induction y using QuotientAddGroup.induction_on with
      | H z =>
        obtain ⟨a, b, rfl⟩ := hspan z
        exact ⟨b, (hmk a b).symm⟩
    obtain ⟨a, b, hab⟩ := hspan (toRingOfIntegers O ⟨x, hx⟩)
    have hb : b • (QuotientAddGroup.mk (integerGenerator O) : 𝓞 K ⧸ R) = 0 := by
      rw [← hmk a b, hab, QuotientAddGroup.eq_zero_iff]
      exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨k, hk⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hb
    rw [hord] at hk
    refine ⟨a, k • integerGenerator O, ?_⟩
    have hx' : x = ((toRingOfIntegers O ⟨x, hx⟩ : 𝓞 K) : K) := rfl
    rw [hx', ← hab, hk]
    simp only [map_add, zsmul_eq_mul, mul_one, map_intCast]
    push_cast
    ring
  · rintro ⟨a, b, rfl⟩
    exact O.add_mem (by simp) (conductor_mul_mem O b)

end Cox.Order
