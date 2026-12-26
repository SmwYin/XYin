/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.HermiteNormalForm.Quotient
import XYin.PhD.Cox.Theorem11_1.Orders.Norm

/-!
# Primitive ideals and cyclic quotients

For a proper integral ideal and an invertible fractional ideal we compute the index
of the product and characterize cyclicity of the quotient by primitivity.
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

/-- A primitive proper ideal has no nontrivial integral scalar factor; Cox, p. 236. -/
def IsPrimitiveIdeal (a : Ideal O) : Prop :=
  ∀ (d : ℕ) (b : Ideal O), 1 < d → IsUnit (b : FractionalIdeal O⁰ K) →
    a ≠ Ideal.span {(d : O)} * b

/-- A primitive order element has no nontrivial integral scalar factor; Cox, p. 237. -/
def IsPrimitiveElement (α : O) : Prop :=
  ∀ (d : ℕ) (β : O), 1 < d → α ≠ (d : O) * β

/-- Cox, the paragraph preceding Corollary 11.27, p. 237. -/
theorem isPrimitiveIdeal_span_singleton_iff (α : O) (hα : α ≠ 0) :
    IsPrimitiveIdeal O (Ideal.span {α}) ↔ IsPrimitiveElement O α := by
  constructor
  · intro h d β hd hαβ
    have hβ : (β : K) ≠ 0 := by
      rintro hβ
      apply hα
      rw [hαβ, show β = 0 from Subtype.ext hβ, mul_zero]
    refine h d (Ideal.span {β}) hd ?_ (by rw [hαβ, Ideal.span_singleton_mul_span_singleton])
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact ⟨toPrincipalIdeal O K (Units.mk0 _ hβ), coe_toPrincipalIdeal _⟩
  · intro h d b hd _ hab
    have hmem : α ∈ Ideal.span {(d : O)} * b := hab ▸ Ideal.mem_span_singleton_self α
    obtain ⟨z, -, hz⟩ := Ideal.mem_span_singleton_mul.mp hmem
    exact h d z hd hz.symm

include hIQ in
/-- Cox, the prime-norm observation in the proof of Theorem 11.1, p. 237. -/
theorem isPrimitiveIdeal_of_prime_norm (a : Ideal O)
    (_ha : IsUnit (a : FractionalIdeal O⁰ K)) (hp : (idealNorm O a).Prime) :
    IsPrimitiveIdeal O a := by
  intro d b hd hb hab
  have hd0 : ((d : O) : K) ≠ 0 := by
    have h : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using h
  have hdunit : IsUnit ((Ideal.span {(d : O)} : Ideal O) : FractionalIdeal O⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact ⟨toPrincipalIdeal O K (Units.mk0 _ hd0), coe_toPrincipalIdeal _⟩
  have hN := idealNorm_mul O _ b hdunit hb
  rw [← hab, idealNorm_span_natCast] at hN
  have hdvd : d ∣ idealNorm O a := ⟨d * idealNorm O b, by rw [hN]; ring⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
  · omega
  · have hpos : 0 < idealNorm O b := by
      rcases Nat.eq_zero_or_pos (idealNorm O b) with h0 | h0
      · rw [h0, mul_zero] at hN
        exact absurd hN hp.ne_zero
      · exact h0
    have : d ^ 2 * idealNorm O b > d := by
      calc d ^ 2 * idealNorm O b ≥ d ^ 2 := Nat.le_mul_of_pos_right _ hpos
        _ > d := by nlinarith
    omega

/-- The product ideal viewed inside the underlying integer module; Cox, Lemma 11.26, p. 236. -/
def productSubmodule (a : Ideal O) (I : (FractionalIdeal O⁰ K)ˣ) :
    Submodule ℤ (I : Submodule O K) :=
  ((((a : FractionalIdeal O⁰ K) * (I : FractionalIdeal O⁰ K) :
      FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ).comap
    (((I : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ).subtype

omit hNF hO in
/-- Cox, Lemma 11.26, p. 236, membership in the product viewed as a sublattice. -/
theorem mem_productSubmodule (a : Ideal O) (I : (FractionalIdeal O⁰ K)ˣ)
    (x : (I : Submodule O K)) :
    x ∈ productSubmodule O a I ↔
      (x : K) ∈ (a : FractionalIdeal O⁰ K) * (I : FractionalIdeal O⁰ K) :=
  Iff.rfl

omit hNF hO in
/-- Cox, Lemma 11.26, p. 236, inclusion of the product lattice. -/
theorem fractionalIdeal_mul_le (a : Ideal O) (I : (FractionalIdeal O⁰ K)ˣ) :
    (a : FractionalIdeal O⁰ K) * (I : FractionalIdeal O⁰ K) ≤ I :=
  (mul_le_mul_left FractionalIdeal.coeIdeal_le_one _).trans_eq (one_mul _)

omit hNF hO in
/-- The norm of an integral ideal is its index in the order, as lattices of `K`. -/
theorem relIndex_coeIdeal (J : Ideal O) :
    ((J : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup.relIndex
      O.toSubmodule.toAddSubgroup = idealNorm O J := by
  let f : O →+ K := O.val.toAddMonoidHom
  have hJ : J.toAddSubgroup.map f =
      ((J : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe,
      FractionalIdeal.mem_coeIdeal]
    rfl
  have hOK : (⊤ : AddSubgroup O).map f = O.toSubmodule.toAddSubgroup := by
    ext x
    simp [f]
  rw [← hJ, ← hOK, AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
    AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card]
  rfl

/-- Multiplying two lattices by the same nonzero scalar preserves their relative index. -/
theorem relIndex_spanSingleton_mul {c : K} (hc : c ≠ 0) (J₁ J₂ : FractionalIdeal O⁰ K) :
    ((FractionalIdeal.spanSingleton O⁰ c * J₁ : FractionalIdeal O⁰ K) :
        Submodule O K).toAddSubgroup.relIndex
      ((FractionalIdeal.spanSingleton O⁰ c * J₂ : FractionalIdeal O⁰ K) :
        Submodule O K).toAddSubgroup =
    ((J₁ : Submodule O K).toAddSubgroup).relIndex (J₂ : Submodule O K).toAddSubgroup := by
  let μ : K →+ K := AddMonoidHom.mulLeft c
  have hmap : ∀ J : FractionalIdeal O⁰ K, ((J : Submodule O K).toAddSubgroup).map μ =
      ((FractionalIdeal.spanSingleton O⁰ c * J : FractionalIdeal O⁰ K) :
        Submodule O K).toAddSubgroup := by
    intro J
    ext x
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe,
      FractionalIdeal.mem_singleton_mul, μ, AddMonoidHom.coe_mulLeft]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩
  rw [← hmap, ← hmap, AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ hc)]

include hIQ in
/-- Cox, Lemma 11.26, p. 236: `[b : ab] = N(a)` for invertible integral ideals. -/
theorem relIndex_coeIdeal_mul (a b : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K))
    (hb : IsUnit (b : FractionalIdeal O⁰ K)) :
    (((a * b : Ideal O) : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup.relIndex
      ((b : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup = idealNorm O a := by
  have hle1 : (((a * b : Ideal O) : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup ≤
      ((b : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup := by
    intro x hx
    change x ∈ ((a * b : Ideal O) : FractionalIdeal O⁰ K) at hx
    change x ∈ (b : FractionalIdeal O⁰ K)
    obtain ⟨x', hx', rfl⟩ := (FractionalIdeal.mem_coeIdeal O⁰ (I := a * b)).mp hx
    exact FractionalIdeal.mem_coeIdeal_of_mem O⁰ (Ideal.mul_le_right hx')
  have hle2 : ((b : FractionalIdeal O⁰ K) : Submodule O K).toAddSubgroup ≤
      O.toSubmodule.toAddSubgroup := by
    intro x hx
    change x ∈ (b : FractionalIdeal O⁰ K) at hx
    obtain ⟨x', _, hxx'⟩ := (FractionalIdeal.mem_coeIdeal O⁰ (I := b)).mp hx
    change x ∈ O
    rw [← hxx']
    exact x'.2
  have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ hle1 hle2
  rw [relIndex_coeIdeal, relIndex_coeIdeal, idealNorm_mul O a b ha hb] at hmul
  have hb0 : b ≠ ⊥ := fun h => hb.ne_zero (FractionalIdeal.coeIdeal_eq_zero.mpr h)
  exact Nat.eq_of_mul_eq_mul_right (idealNorm_pos O b hb0) hmul

include hIQ in
/-- Cox, Lemma 11.26, p. 236, the index calculation. -/
theorem index_productSubmodule (a : Ideal O) (ha : IsUnit (a : FractionalIdeal O⁰ K))
    (I : (FractionalIdeal O⁰ K)ˣ) :
    (productSubmodule O a I).toAddSubgroup.index = idealNorm O a := by
  have hidx : (productSubmodule O a I).toAddSubgroup.index =
      (((a : FractionalIdeal O⁰ K) * I : FractionalIdeal O⁰ K) :
        Submodule O K).toAddSubgroup.relIndex ((I : FractionalIdeal O⁰ K) :
          Submodule O K).toAddSubgroup := rfl
  obtain ⟨c, b, hc0, hIb⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal O⁰ K)
  have hcK : algebraMap O K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hc0
  have hcI : FractionalIdeal.spanSingleton O⁰ (algebraMap O K c) * I = b := by
    rw [hIb, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hcK,
      FractionalIdeal.spanSingleton_one, one_mul]
  have hcaI : FractionalIdeal.spanSingleton O⁰ (algebraMap O K c) *
      ((a : FractionalIdeal O⁰ K) * I) = ((a * b : Ideal O) : FractionalIdeal O⁰ K) := by
    rw [mul_left_comm, hcI, FractionalIdeal.coeIdeal_mul]
  have hb : IsUnit (b : FractionalIdeal O⁰ K) := by
    rw [← hcI]
    exact IsUnit.mul ⟨toPrincipalIdeal O K (Units.mk0 _ hcK), coe_toPrincipalIdeal _⟩ I.isUnit
  rw [hidx, ← relIndex_spanSingleton_mul O hcK, hcaI, hcI, relIndex_coeIdeal_mul O a b ha hb]

omit hNF hO in
/-- Cox, Exercise 11.16(a), used in Lemma 11.26, p. 236: a noncyclic rank-two quotient
has a common scalar divisor in its inclusion matrix. -/
theorem not_isAddCyclic_iff_exists_scalar {M : Type*} [AddCommGroup M] [Module ℤ M]
    (bM : Module.Basis (Fin 2) ℤ M) (N : Submodule ℤ M)
    (bN : Module.Basis (Fin 2) ℤ N) :
    ¬ IsAddCyclic (M ⧸ N) ↔
      ∃ d : ℕ, 1 < d ∧ ∀ x ∈ N, ∃ y : M, x = (d : ℤ) • y := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  classical
  let A := LinearMap.toMatrix bN bM N.subtype
  have hA : ∀ i j, A i j = bM.repr (bN j : M) i := fun i j => LinearMap.toMatrix_apply _ _ _ _ _
  rw [Module.Basis.quotient_isAddCyclic_iff_content_toMatrix_eq_one
    bM N bN]
  constructor
  · intro hne
    refine ⟨A.content, ?_, ?_⟩
    · rcases Nat.lt_or_ge 1 A.content with h | h
      · exact h
      · interval_cases hc : A.content
        · exfalso
          have hzero : ∀ i, bM.repr (bN 0 : M) i = 0 := fun i => by
            have := Matrix.content_dvd_entry A i 0
            rw [hc, zero_dvd_iff, Int.natAbs_eq_zero, hA] at this
            exact this
          have h0 : (bN 0 : M) = 0 := bM.repr.injective (Finsupp.ext fun i => by simp [hzero i])
          exact bN.ne_zero 0 (Subtype.ext h0)
        · exact absurd rfl hne
    · intro x hx
      have hdiv : ∀ i, (A.content : ℤ) ∣ bM.repr x i := by
        intro i
        have h : bM.repr x i = ∑ j, bN.repr ⟨x, hx⟩ j * A i j := by
          have hx' := congrArg (fun z : N => bM.repr (z : M) i) (bN.sum_repr ⟨x, hx⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul,
            Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hx'
          rw [← hx']
          simp [hA]
        rw [h]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right
          (Int.natCast_dvd.mpr (Matrix.content_dvd_entry A i j)) _
      refine ⟨∑ i, (bM.repr x i / A.content) • bM i, ?_⟩
      rw [Finset.smul_sum]
      conv_lhs => rw [← bM.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, Int.mul_ediv_cancel' (hdiv i)]
  · rintro ⟨d, hd, hN⟩ h1
    have hdvd : d ∣ A.content := Matrix.dvd_content fun i j => by
      obtain ⟨y, hy⟩ := hN (bN j : M) (bN j).2
      rw [← Int.natCast_dvd, hA, hy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    rw [h1, Nat.dvd_one] at hdvd
    omega

include hIQ in
/-- Cox, Lemma 11.26, p. 236: the product lattice `aI` has rank two. -/
theorem finrank_productSubmodule (a : Ideal O) (ha : a ≠ ⊥) (I : (FractionalIdeal O⁰ K)ˣ) :
    Module.finrank ℤ (productSubmodule O a I) = 2 := by
  have hne : (a : FractionalIdeal O⁰ K) * I ≠ 0 := fun h =>
    FractionalIdeal.coeIdeal_ne_zero.mpr ha ((Units.mul_left_eq_zero I).mp h)
  rw [← fractionalIdeal_finrank O _ hne]
  exact (Submodule.comapSubtypeEquivOfLe
    (p := (((a : FractionalIdeal O⁰ K) * I : FractionalIdeal O⁰ K) :
      Submodule O K).restrictScalars ℤ)
    (q := ((I : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ)
    fun x hx => fractionalIdeal_mul_le O a I hx).finrank_eq

include hIQ in
/-- Cox, Exercise 11.16(a) applied to `aI ⊆ I`: the quotient is noncyclic exactly when the
product lattice is divisible by a common integer `d > 1`. -/
theorem not_isAddCyclic_productSubmodule_iff (a : Ideal O) (ha : a ≠ ⊥)
    (I : (FractionalIdeal O⁰ K)ˣ) :
    ¬ IsAddCyclic ((I : Submodule O K) ⧸ productSubmodule O a I) ↔
      ∃ d : ℕ, 1 < d ∧ ∀ x ∈ productSubmodule O a I,
        ∃ y : (I : Submodule O K), x = (d : ℤ) • y := by
  haveI : Module.Finite ℤ (I : Submodule O K) := fractionalIdeal_moduleFinite O I
  haveI : Module.Free ℤ (I : Submodule O K) := Module.free_of_finite_type_torsion_free'
  haveI : Module.Finite ℤ (productSubmodule O a I) :=
    Module.IsNoetherian.finite ℤ (productSubmodule O a I)
  haveI : Module.Free ℤ (productSubmodule O a I) := Module.free_of_finite_type_torsion_free'
  exact not_isAddCyclic_iff_exists_scalar
    (Module.finBasisOfFinrankEq ℤ _ (fractionalIdeal_finrank O I I.ne_zero)) _
    (Module.finBasisOfFinrankEq ℤ _ (finrank_productSubmodule O a ha I))

include hIQ in
/-- Cox, Lemma 11.26, pp. 236–237: cancellation of the invertible ideal gives
an integral proper scalar factor. -/
theorem exists_scalar_factor_of_not_cyclic (a : Ideal O)
    (ha : IsUnit (a : FractionalIdeal O⁰ K)) (I : (FractionalIdeal O⁰ K)ˣ)
    (h : ¬ IsAddCyclic ((I : Submodule O K) ⧸ productSubmodule O a I)) :
    ∃ (d : ℕ) (b : Ideal O), 1 < d ∧ IsUnit (b : FractionalIdeal O⁰ K) ∧
      a = Ideal.span {(d : O)} * b := by
  have ha0 : a ≠ ⊥ := fun h0 => ha.ne_zero (FractionalIdeal.coeIdeal_eq_zero.mpr h0)
  obtain ⟨d, hd, hdiv⟩ := (not_isAddCyclic_productSubmodule_iff O a ha0 I).mp h
  have hδ : algebraMap O K (d : O) = (d : K) := by simp
  have hδ0 : algebraMap O K (d : O) ≠ 0 := by
    rw [hδ]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h1 : FractionalIdeal.spanSingleton O⁰ (algebraMap O K (d : O))⁻¹ *
      ((a : FractionalIdeal O⁰ K) * I) ≤ I := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
    obtain ⟨z, hz⟩ := hdiv ⟨y, fractionalIdeal_mul_le O a I hy⟩ hy
    have hyz : y = algebraMap O K (d : O) * z := by
      have := congrArg Subtype.val hz
      simpa [hδ] using this
    rw [hyz, ← mul_assoc, inv_mul_cancel₀ hδ0, one_mul]
    exact z.2
  have h2 : FractionalIdeal.spanSingleton O⁰ (algebraMap O K (d : O))⁻¹ *
      (a : FractionalIdeal O⁰ K) ≤ 1 := by
    have h3 := mul_le_mul_left h1 (↑I⁻¹ : FractionalIdeal O⁰ K)
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h3
  obtain ⟨b, hb⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp h2
  refine ⟨d, b, hd, ?_, ?_⟩
  · rw [hb]
    exact IsUnit.mul ⟨toPrincipalIdeal O K (Units.mk0 _ (inv_ne_zero hδ0)),
      coe_toPrincipalIdeal _⟩ ha
  · apply (FractionalIdeal.coeIdeal_inj (K := K)).mp
    rw [FractionalIdeal.coeIdeal_mul, hb, FractionalIdeal.coeIdeal_span_singleton, ← mul_assoc,
      FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hδ0,
      FractionalIdeal.spanSingleton_one, one_mul]

include hIQ in
/-- Cox, Exercise 11.19, p. 248: a scalar factor gives a quotient of `(Z/dZ)^2`. -/
theorem not_cyclic_of_scalar_factor (a b : Ideal O) (d : ℕ) (hd : 1 < d)
    (hb : IsUnit (b : FractionalIdeal O⁰ K))
    (hab : a = Ideal.span {(d : O)} * b) (I : (FractionalIdeal O⁰ K)ˣ) :
    ¬ IsAddCyclic ((I : Submodule O K) ⧸ productSubmodule O a I) := by
  have hd0 : ((d : O) : K) ≠ 0 := by
    have h : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using h
  have ha0 : a ≠ ⊥ := by
    rw [hab]
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hd0 (by simp [Ideal.span_singleton_eq_bot.mp h])
    · exact hb.ne_zero (FractionalIdeal.coeIdeal_eq_zero.mpr h)
  rw [not_isAddCyclic_productSubmodule_iff O a ha0 I]
  refine ⟨d, hd, fun x hx => ?_⟩
  rw [mem_productSubmodule, hab, FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.coeIdeal_span_singleton, mul_assoc, FractionalIdeal.mem_singleton_mul] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  refine ⟨⟨z, fractionalIdeal_mul_le O b I hz⟩, Subtype.ext ?_⟩
  rw [hxz]
  simp

include hIQ in
/-- Cox, Lemma 11.26 and Exercise 11.19, pp. 236–237 and 248. -/
theorem quotient_isAddCyclic_iff (a : Ideal O)
    (ha : IsUnit (a : FractionalIdeal O⁰ K)) (I : (FractionalIdeal O⁰ K)ˣ) :
    IsAddCyclic ((I : Submodule O K) ⧸ productSubmodule O a I) ↔ IsPrimitiveIdeal O a := by
  constructor
  · intro hcyc d b hd hb hab
    exact not_cyclic_of_scalar_factor O a b d hd hb hab I hcyc
  · intro hprim
    by_contra hnot
    obtain ⟨d, b, hd, hb, hab⟩ := exists_scalar_factor_of_not_cyclic O a ha I hnot
    exact hprim d b hd hb hab

omit hNF hO in
/-- The product lattice `aI`, embedded back into `K`. -/
theorem map_subtype_productSubmodule (a : Ideal O) (I : (FractionalIdeal O⁰ K)ˣ) :
    (productSubmodule O a I).map
        (((I : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ).subtype =
      (((a : FractionalIdeal O⁰ K) * I : FractionalIdeal O⁰ K) :
        Submodule O K).restrictScalars ℤ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, fractionalIdeal_mul_le O a I hx⟩, hx, rfl⟩

end Cox.Order
