/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.Theorem11_1.Orders.Conductor
import XYin.PhD.Cox.Theorem11_1.Orders.Coprimality
import XYin.PhD.Cox.Theorem11_1.Orders.Norm

/-!
# Extension and contraction of ideals prime to the conductor

Extension to the maximal order and contraction are inverse and preserve norms
on ideals prime to the conductor. Contracted ideals in this range are invertible.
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

/-- Extension of an order ideal to the maximal order; Cox, Proposition 7.20, pp. 144–145. -/
def extendIdeal (a : Ideal O) : Ideal (𝓞 K) := a.map (toRingOfIntegers O)

/-- Contraction from the maximal order; Cox, Proposition 7.20, pp. 144–145. -/
def contractIdeal (a : Ideal (𝓞 K)) : Ideal O := a.comap (toRingOfIntegers O)

/-- Coprimality with the conductor in the norm formulation; Cox, Lemma 7.18, p. 143. -/
def IsPrimeToConductor (a : Ideal O) : Prop := (idealNorm O a).Coprime (conductor O)

/-- Cox, Lemma 7.18, p. 143: norm coprimality is equivalent to the ideal-sum condition. -/
theorem isPrimeToConductor_iff_sup (a : Ideal O) (ha : a ≠ ⊥) :
    IsPrimeToConductor O a ↔ a ⊔ Ideal.span {(conductor O : O)} = ⊤ := by
  haveI : Finite (O ⧸ a) := Nat.finite_of_card_ne_zero (idealNorm_pos O a ha).ne'
  rw [OrderCoprimality.sup_span_natCast_eq_top_iff_coprime_card]
  rfl

omit hNF in
/-- Cox, Proposition 7.20(i), p. 144, preservation of norm under contraction. -/
theorem idealNorm_contract (a : Ideal (𝓞 K))
    (ha : (Nat.card ((𝓞 K) ⧸ a)).Coprime (conductor O)) :
    idealNorm O (contractIdeal O a) = Nat.card ((𝓞 K) ⧸ a) := by
  let φ := Ideal.quotientMap a (toRingOfIntegers O) (le_refl (contractIdeal O a))
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨s, hs⟩ : ∃ s : 𝓞 K, Ideal.Quotient.mk a ((conductor O : 𝓞 K) * s) =
        Ideal.Quotient.mk a z := by
      rcases Nat.eq_zero_or_pos (Nat.card ((𝓞 K) ⧸ a)) with h0 | hpos
      · rw [h0, Nat.coprime_zero_left] at ha
        exact ⟨z, by rw [ha, Nat.cast_one, one_mul]⟩
      · haveI : Finite ((𝓞 K) ⧸ a) := Nat.finite_of_card_ne_zero hpos.ne'
        obtain ⟨t, ht⟩ := ((OrderCoprimality.bijective_nsmul_iff_coprime_card _).mpr ha).2
          (Ideal.Quotient.mk a z)
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
        dsimp only at ht
        refine ⟨s, ?_⟩
        rw [← ht, map_mul, map_natCast, nsmul_eq_mul]
    refine ⟨Ideal.Quotient.mk _ ⟨(conductor O : K) * (s : K), conductor_mul_mem O s⟩, ?_⟩
    exact (Ideal.quotientMap_mk (I := a) (f := toRingOfIntegers O)
      (H := le_refl (contractIdeal O a))).trans hs
  exact Nat.card_congr (Equiv.ofBijective φ ⟨Ideal.quotientMap_injective, hsurj⟩)

omit hNF in
/-- Cox, Proposition 7.20(i), p. 144, preservation of conductor coprimality. -/
theorem isPrimeToConductor_contract (a : Ideal (𝓞 K))
    (ha : (Nat.card ((𝓞 K) ⧸ a)).Coprime (conductor O)) :
    IsPrimeToConductor O (contractIdeal O a) := by
  rw [IsPrimeToConductor, idealNorm_contract O a ha]
  exact ha

/-- Cox, equation (7.21), pp. 144–145, extension followed by contraction. -/
theorem contract_extend (a : Ideal O) (ha : IsPrimeToConductor O a) :
    contractIdeal O (extendIdeal O a) = a := by
  rcases eq_or_ne a ⊥ with rfl | hne
  · rw [extendIdeal, Ideal.map_bot, contractIdeal, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (toRingOfIntegers_injective O)]
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
    (((isPrimeToConductor_iff_sup O a hne).mp ha).symm ▸ Submodule.mem_top : (1 : O) ∈ _)
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  have hkey : ∀ z ∈ Submodule.span (𝓞 K) ((toRingOfIntegers O) '' a), ∀ r : 𝓞 K,
      ∃ y ∈ a, toRingOfIntegers O y = (conductor O : 𝓞 K) * r * z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      intro r
      refine ⟨⟨(conductor O : K) * r, conductor_mul_mem O r⟩ * y, a.mul_mem_left _ hy, ?_⟩
      rw [map_mul]
      rfl
    | zero => exact fun r => ⟨0, a.zero_mem, by simp⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      intro r
      obtain ⟨y₁, hy₁, e₁⟩ := h₁ r
      obtain ⟨y₂, hy₂, e₂⟩ := h₂ r
      exact ⟨y₁ + y₂, a.add_mem hy₁ hy₂, by rw [map_add, e₁, e₂]; ring⟩
    | smul s z _ h =>
      intro r
      obtain ⟨y, hy, e⟩ := h (r * s)
      exact ⟨y, hy, by rw [e, smul_eq_mul]; ring⟩
  obtain ⟨y, hy, hyx⟩ := hkey _ hx 1
  have hyx' : y = (conductor O : O) * x :=
    toRingOfIntegers_injective O (by rw [hyx, map_mul, map_natCast, mul_one])
  have hx_eq : x = x * u + v * y := by
    rw [hyx']
    linear_combination (-x) * huw
  rw [hx_eq]
  exact a.add_mem (a.mul_mem_left x hu) (a.mul_mem_left v hy)

/-- Cox, equation (7.21), pp. 144–145, contraction followed by extension. -/
theorem extend_contract (a : Ideal (𝓞 K))
    (ha : (Nat.card ((𝓞 K) ⧸ a)).Coprime (conductor O)) :
    extendIdeal O (contractIdeal O a) = a := by
  have hfK : (conductor O : K) ≠ 0 := Nat.cast_ne_zero.mpr (conductor_pos O).ne'
  refine le_antisymm Ideal.map_comap_le fun y hy => ?_
  let fy : O := ⟨(conductor O : K) * y, conductor_mul_mem O y⟩
  have hfy : toRingOfIntegers O fy = (conductor O : 𝓞 K) * y := by
    apply NumberField.RingOfIntegers.ext
    rw [toRingOfIntegers_coe]
    change (conductor O : K) * (y : K) =
      (algebraMap (𝓞 K) K) ((conductor O : 𝓞 K) * y)
    simp only [map_mul, map_natCast]
  have hfy_mem : fy ∈ contractIdeal O a := by
    change toRingOfIntegers O fy ∈ a
    rw [hfy]
    exact a.mul_mem_left _ hy
  rcases eq_or_ne (contractIdeal O a) ⊥ with h0 | hne
  · rw [h0, Ideal.mem_bot] at hfy_mem
    have h1 : (conductor O : K) * (y : K) = 0 := congrArg Subtype.val hfy_mem
    have hy0 : y = 0 := NumberField.RingOfIntegers.ext (by
      simpa using (mul_eq_zero.mp h1).resolve_left hfK)
    rw [hy0]
    exact zero_mem _
  · obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
      (((isPrimeToConductor_iff_sup O _ hne).mp (isPrimeToConductor_contract O a ha)).symm ▸
        Submodule.mem_top : (1 : O) ∈ _)
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    have h1 := congrArg (toRingOfIntegers O) huw
    rw [map_add, map_mul, map_natCast, map_one] at h1
    have hy_eq : y = y * toRingOfIntegers O u + toRingOfIntegers O v * toRingOfIntegers O fy := by
      rw [hfy]
      linear_combination (-y) * h1
    rw [hy_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ y (Ideal.mem_map_of_mem _ hu))
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfy_mem))

/-- Cox, Proposition 7.20(ii), pp. 144–145, preservation of norm under extension. -/
theorem idealNorm_extend (a : Ideal O) (ha : IsPrimeToConductor O a) :
    Nat.card ((𝓞 K) ⧸ extendIdeal O a) = idealNorm O a := by
  rcases eq_or_ne a ⊥ with rfl | hne
  · haveI : Infinite O := Infinite.of_injective (fun n : ℕ => (n : O)) fun m n h => by
      have h' := congrArg (fun y : O => (y : K)) h
      simpa using h'
    haveI : Infinite (𝓞 K) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 K)) fun m n h => by
      have h' := congrArg (fun y : 𝓞 K => (y : K)) h
      simpa using h'
    rw [extendIdeal, Ideal.map_bot, idealNorm,
      Nat.card_congr (RingEquiv.quotientBot (𝓞 K)).toEquiv,
      Nat.card_congr (RingEquiv.quotientBot O).toEquiv, Nat.card_eq_zero_of_infinite,
      Nat.card_eq_zero_of_infinite]
  have hsup' : extendIdeal O a ⊔ Ideal.span {((conductor O : ℕ) : 𝓞 K)} = ⊤ := by
    have h := congrArg (Ideal.map (toRingOfIntegers O)) ((isPrimeToConductor_iff_sup O a hne).mp ha)
    rwa [Ideal.map_sup, Ideal.map_top, Ideal.map_span, Set.image_singleton, map_natCast] at h
  have hext : extendIdeal O a ≠ ⊥ := by
    rw [extendIdeal, Ne, Ideal.map_eq_bot_iff_of_injective (toRingOfIntegers_injective O)]
    exact hne
  haveI : Finite ((𝓞 K) ⧸ extendIdeal O a) := Ideal.finiteQuotientOfFreeOfNeBot _ hext
  have hcop := (OrderCoprimality.sup_span_natCast_eq_top_iff_coprime_card _ _).mp hsup'
  rw [← idealNorm_contract O _ hcop, contract_extend O a ha]

include hIQ in
/-- Cox, Lemma 7.18, p. 143: ideals prime to the conductor are proper. -/
theorem isUnit_of_isPrimeToConductor (a : Ideal O) (ha : IsPrimeToConductor O a)
    (hne : a ≠ ⊥) : IsUnit (a : FractionalIdeal O⁰ K) := by
  apply isUnit_of_isProper O
  refine ⟨FractionalIdeal.coeIdeal_ne_zero.mpr hne, fun x => ⟨fun hx => ?_, fun hx y hy => ?_⟩⟩
  · let N : Submodule ℤ K := ((a : FractionalIdeal O⁰ K) : Submodule O K).restrictScalars ℤ
    have hNfg : N.FG := Module.Finite.iff_fg.mp (fractionalIdeal_moduleFinite O _)
    have hN0 : N ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine (Submodule.ne_bot_iff N).mpr ⟨(u : K), ?_, fun h => hu0 (Subtype.ext h)⟩
      exact (FractionalIdeal.mem_coeIdeal O⁰).mpr ⟨u, hu, rfl⟩
    have hint : IsIntegral ℤ x :=
      isIntegral_of_smul_mem_submodule (A := K) (M := K) N hN0 hNfg x fun n hn => hx n hn
    have hfx : (conductor O : K) * x ∈ O := conductor_mul_mem O ⟨x, hint⟩
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
      (((isPrimeToConductor_iff_sup O a hne).mp ha).symm ▸ Submodule.mem_top : (1 : O) ∈ _)
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    have hxu : x * (u : K) ∈ O :=
      mem_of_mem_coeIdeal O a (hx _ ((FractionalIdeal.mem_coeIdeal O⁰).mpr ⟨u, hu, rfl⟩))
    have h1 : (u : K) + (v : K) * (conductor O : K) = 1 := by
      have := congrArg (fun z : O => (z : K)) huw
      simpa using this
    have hx_eq : x = x * (u : K) + (conductor O : K) * x * (v : K) := by
      linear_combination (-x) * h1
    rw [hx_eq]
    exact O.add_mem hxu (O.mul_mem hfx v.2)
  · simpa [Algebra.smul_def, Subalgebra.algebraMap_eq] using
      Submodule.smul_mem ((a : FractionalIdeal O⁰ K) : Submodule O K) (⟨x, hx⟩ : O) hy

end Cox.Order
