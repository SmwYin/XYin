/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.Theorem11_1.ClassField.Artin.Auxiliary.Ambient
import XYin.PhD.Cox.Theorem11_1.ClassField.Artin.Auxiliary.ResidueData
import XYin.PhD.Cox.Theorem11_1.ClassField.Artin.Surjectivity
import XYin.PhD.Cox.Theorem11_1.ClassField.Cyclotomic.Reciprocity
import XYin.PhD.Cox.Theorem11_1.ClassField.Norm.DegreePower
import XYin.PhD.Cox.Theorem11_1.ClassField.Norm.Inequality
import XYin.PhD.Cox.Theorem11_1.ClassField.Norm.Modulus
import XYin.PhD.Cox.Theorem11_1.ClassField.Norm.RayTransport
import XYin.PhD.Cox.Theorem11_1.ClassField.SUnit.Indices
import XYin.PhD.Cox.Theorem11_1.ClassField.Unramified.Modulus

/-!
# The norm and ray subgroups in cyclic reciprocity

We formulate reciprocity and reduce membership in the norm-ray subgroup to
relations between Artin images of ideals. The final reduction combines these
relations over the prime factors of a kernel element (Janusz V.5.6).
-/

open NumberField IsDedekindDomain
open NumberField.InfinitePlace
open scoped nonZeroDivisors BigOperators

noncomputable section

namespace Cox.ClassFieldTheory

variable (K : Type*) [Field K] [NumberField K]

/-- Janusz V.9 setup: finitely many class representatives and exponent divisors suffice. -/
theorem exists_suitable_support (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      SupportsClassRepresentatives K S ∧ CoversNthPrimes K n S := by
  classical
  have hrep : ∀ c : ClassGroup (𝓞 K), ∃ u : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ClassGroup.mk K u = c := fun c => ClassGroup.induction K (fun I => ⟨I, rfl⟩) c
  choose u hu using hrep
  have hfin : ∀ c, {v : HeightOneSpectrum (𝓞 K) |
      FractionalIdeal.count K v (u c : FractionalIdeal (𝓞 K)⁰ K) ≠ 0}.Finite := fun c =>
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (u c : FractionalIdeal (𝓞 K)⁰ K))
  have hn0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  have hfinn := Ideal.finite_factors hn0
  refine ⟨(Finset.univ.biUnion fun c => (hfin c).toFinset) ∪ hfinn.toFinset,
    fun c => ⟨u c, ?_, hu c⟩, fun v hv => ?_⟩
  · rw [mem_supportedIdeals_iff_count_eq_zero]
    intro v hv
    by_contra h
    exact hv (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, (hfin c).mem_toFinset.mpr h⟩))
  · refine Finset.mem_union_right _ (hfinn.mem_toFinset.mpr ?_)
    rw [Set.mem_setOf_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hv

section AuxiliaryFields

/-- Janusz V.5.5: the cyclotomic auxiliary field makes a selected prime split while
retaining the cyclic extension after adjoining the same roots of unity. -/
theorem exists_artin_auxiliary_field
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (s : ℕ) (hs : 0 < s)
    (q : Ideal (𝓞 K)) (hq : q.IsPrime) (hq0 : q ≠ ⊥)
    (hU : ∀ P ∈ q.primesOver (𝓞 L), Ideal.ramificationIdx' q P = 1) :
    ∃ (m : ℕ) (ζ : AlgebraicClosure K) (F : IntermediateField K (AlgebraicClosure K)),
      0 < m ∧ m.Coprime s ∧ m.Coprime q.absNorm ∧ IsPrimitiveRoot ζ m ∧
      L ⊓ F = ⊥ ∧ L ⊓ IntermediateField.adjoin K {ζ} = ⊥ ∧
      L ⊔ IntermediateField.adjoin K {ζ} = F ⊔ IntermediateField.adjoin K {ζ} ∧
      q ∈ splittingIdeals K F := by
  haveI := hq
  have hroots : ∀ m : ℕ, 0 < m → ∃ ξ : AlgebraicClosure K, IsPrimitiveRoot ξ m := by
    intro m hm
    haveI : NeZero (m : AlgebraicClosure K) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  haveI : FiniteDimensional ℚ (L.restrictScalars ℚ) := inferInstanceAs (FiniteDimensional ℚ L)
  haveI : Finite (IntermediateField ℚ (L.restrictScalars ℚ)) :=
    CyclotomicCapture.finite_intermediateFields_of_finite_separable ℚ _
  have ha : 2 ≤ q.absNorm := HeightOneSpectrum.one_lt_absNorm ⟨q, hq, hq0⟩
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hn : 0 < Nat.card (L ≃ₐ[K] L) := Nat.card_pos
  obtain ⟨m, ξ, hm, hms, hmq, hξ, hinter, u, v, hu, hnu, hnv, hind⟩ :=
    ArtinAuxiliary.exists_cyclotomic_residue_data hroots (L.restrictScalars ℚ) q.absNorm
      (Nat.card (L ≃ₐ[K] L)) s ha hn hs
  have hUq := ArtinAuxiliary.unramifiedIn_of_ramificationIdx_eq_one K L q hq0 hU
  obtain ⟨F, hLF, hjoin, hsplit⟩ := ArtinAuxiliary.exists_auxiliary_field_of_cyclotomic_data L m hm
    ξ hξ hinter q hUq hmq.symm u v hu hnu hnv hind
  exact ⟨m, ξ, F, hm, hms, hmq, hξ, hLF,
    CyclotomicBaseChange.relative_intersection_of_rational_intersection L m hm ξ hξ hinter,
    hjoin, hsplit⟩

end AuxiliaryFields

section Reciprocity

variable (m : Ideal (𝓞 K)) (L : Type*) [Field L] [NumberField L] [Algebra K L]
variable [Module.Finite (𝓞 K) (𝓞 L)]

/-- Reciprocity at a fixed modulus: ray principals act trivially under arithmetic Artin. -/
def IsReciprocityLaw : Prop :=
  ∃ φ : coprimeIdeals K m →* (L ≃ₐ[K] L), IsArtinMap K m L φ ∧
    Function.Surjective φ ∧ raySubgroup K m ≤ φ.ker

-- `[Module.Finite (𝓞 K) (𝓞 L)]` is a section variable; the planned signature keeps it.
set_option linter.unusedSectionVars false in
/-- Prime ideal Frobenius extends to a surjective Artin map in an abelian extension. -/
theorem exists_artinMap [IsAbelianGalois K L] (hm : m ≠ ⊥)
    (hU : IsUnramifiedAway K m L) :
    ∃ φ : coprimeIdeals K m →* (L ≃ₐ[K] L),
      IsArtinMap K m L φ ∧ Function.Surjective φ := by
  exact ⟨arithmeticArtin K m L, arithmeticArtin_isArtinMap K m L hU,
    surjective_of_frobenius_prime_values K m hm L _
      fun q hq hq0 u hu => arithmeticArtin_prime K m L q hq hq0 u hu⟩

/-- Janusz III.3.2 / V.5.1: relative ideal norms act trivially under Artin. -/
theorem normImage_le_artin_ker [IsGalois K L]
    (hU : IsUnramifiedAway K m L)
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L)) (hφ : IsArtinMap K m L φ) :
    normImage K m L ≤ φ.ker := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro u ⟨A, hA0, hAm, hAu⟩
  exact artin_integral_norm_eq_one K m L hU φ hφ A hA0 hAm u hAu

/-- Janusz V.5.1: reciprocity and the first inequality identify the Artin kernel. -/
theorem artin_ker_eq_normRaySubgroup [IsAbelianGalois K L] (hm : m ≠ ⊥)
    (hU : IsUnramifiedAway K m L)
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K m L φ) (hsurj : Function.Surjective φ)
    (hray : raySubgroup K m ≤ φ.ker) : φ.ker = normRaySubgroup K m L := by
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hle : normRaySubgroup K m L ≤ φ.ker := sup_le (normImage_le_artin_ker K m L hU φ hφ) hray
  have hker : φ.ker.index = Module.finrank K L := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective φ hsurj, Subgroup.card_top,
      IsGalois.card_aut_eq_finrank]
  have hidx := normRaySubgroup_index_le K m L hm
  haveI : (normRaySubgroup K m L).FiniteIndex :=
    finiteIndex_of_raySubgroup_le K m hm _ le_sup_right
  have hrel := Subgroup.relIndex_mul_index hle
  rw [hker] at hrel
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hne : (normRaySubgroup K m L).relIndex φ.ker ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrel
    exact Subgroup.FiniteIndex.index_ne_zero hrel.symm
  have hle1 : (normRaySubgroup K m L).relIndex φ.ker ≤ 1 := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    rw [hrel, one_mul]
    exact hidx
  have hrel1 : (normRaySubgroup K m L).relIndex φ.ker = 1 := by omega
  exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hle

end Reciprocity

/-- An Artin map at a modulus restricts along the inclusion from a more divisible modulus.
The proof rewrites with `Subgroup.coe_inclusion`: a definitional check would make the kernel
compare the two coprime-ideal groups, which times out. -/
theorem isArtinMap_comp_inclusion (K L : Type*) [Field K] [NumberField K] [Field L]
    [Algebra K L] {m r : Ideal (𝓞 K)} (hrm : r ≤ m)
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L)) (hφ : IsArtinMap K m L φ) :
    IsArtinMap K r L (φ.comp (Subgroup.inclusion (coprimeIdeals_mono K hrm))) := by
  intro q hq hq0 hqr u hu P hP x
  have hu' : (((Subgroup.inclusion (coprimeIdeals_mono K hrm) u : coprimeIdeals K m) :
      (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = q := by
    rw [Subgroup.coe_inclusion]
    exact hu
  rw [MonoidHom.comp_apply]
  exact hφ q hq hq0 (eq_top_mono (sup_le_sup_left hrm q) hqr) _ hu' P hP x

/-- The away-from-the-modulus ideal norm has the underlying fractional-ideal norm. -/
theorem coe_awayIdealNorm (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (m : Ideal (𝓞 K)) (x : coprimeIdeals L (m.map (algebraMap (𝓞 K) (𝓞 L)))) :
    ((awayIdealNorm K L m x : coprimeIdeals K m) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      idealUnitNorm K L (x : (FractionalIdeal (𝓞 L)⁰ L)ˣ) := rfl

/-- Source: Janusz, Algebraic Number Fields (1973), V.5.6, printed163/PDF174. -/
theorem exists_common_artin_norm_preimage
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (L F : IntermediateField K M)
    [IsGalois K L] [IsAbelianGalois F M]
    (hLF : L ⊓ F = ⊥)
    (m t : Ideal (𝓞 K)) (ht : t ≠ ⊥) (htm : t ≤ m)
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K m L φ) (hU : IsUnramifiedAway K m L)
    (σ : L ≃ₐ[K] L) :
    ∃ B_F : coprimeIdeals F (t.map (algebraMap (𝓞 K) (𝓞 F))),
      φ (Subgroup.inclusion (coprimeIdeals_mono K htm)
        (awayIdealNorm K F t B_F)) = σ := by
  classical
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  haveI : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  haveI : Module.Finite (𝓞 K) (𝓞 F) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  haveI : Module.Finite (𝓞 F) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 M)
  obtain ⟨τ, hτ⟩ := IntermediateField.restrictRestrictAlgEquivMapHom_surjective L F hLF σ
  obtain ⟨d, hd0, hdU⟩ := exists_unramifiedAway_modulus F M
  set r := t * Ideal.under (𝓞 K) d with hr
  have hr0 : r ≠ ⊥ := by
    rw [hr, Ne, ← Ideal.zero_eq_bot, mul_eq_zero, Ideal.zero_eq_bot]
    exact not_or.mpr ⟨ht, Ideal.under_ne_bot (𝓞 K) hd0⟩
  have hrt : r ≤ t := Ideal.mul_le_left
  have hrm : r ≤ m := hrt.trans htm
  have hrd : r.map (algebraMap (𝓞 K) (𝓞 F)) ≤ d := by
    rw [hr, Ideal.map_mul]
    exact Ideal.mul_le_right.trans Ideal.map_comap_le
  have hUF : IsUnramifiedAway F (r.map (algebraMap (𝓞 K) (𝓞 F))) M := fun Q hQ hQ0 hQr =>
    hdU Q hQ hQ0 (eq_top_mono (sup_le_sup_left hrd Q) hQr)
  obtain ⟨ψ, hψ, hψs⟩ := exists_artinMap F (r.map (algebraMap (𝓞 K) (𝓞 F))) M
    (Ideal.map_ne_bot_of_ne_bot hr0) hUF
  obtain ⟨β, hβ⟩ := hψs τ
  obtain ⟨A, B, hA, hB, hAm, hBm, hAB⟩ := exists_coprime_ideal_quotient F _ β
  have hφr := isArtinMap_comp_inclusion K L hrm φ hφ
  have hUr : IsUnramifiedAway K r L := fun q hq hq0 hqr =>
    hU q hq hq0 (eq_top_mono (sup_le_sup_left hrm q) hqr)
  have hAne : (A : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hA
  have hBne : (B : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hB
  have hunit : (β : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * Units.mk0 _ hBne = Units.mk0 _ hAne :=
    Units.ext hAB
  have hN : ((awayIdealNorm K F r β : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
      (Ideal.relNorm (𝓞 K) B : FractionalIdeal (𝓞 K)⁰ K) = Ideal.relNorm (𝓞 K) A := by
    have h1 := congrArg (fun u => ((idealUnitNorm K F u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K)) hunit
    simp only [map_mul, Units.val_mul] at h1
    rw [idealUnitNorm_integral K F (Units.mk0 _ hBne) B rfl,
      idealUnitNorm_integral K F (Units.mk0 _ hAne) A rfl] at h1
    rw [coe_awayIdealNorm]
    exact h1
  have key := artin_baseChange_quotient_norm K L F M r _ hφr hUr ψ hψ β A B hA hB hAm hBm hAB _
    hN
  have hres : AlgEquiv.restrictNormalHom L ((ψ β).restrictScalars K) = σ := by
    rw [hβ, ← hτ]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [IntermediateField.restrictRestrictAlgEquivMapHom_apply]
    exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L x
  have hBF : (Subgroup.inclusion (coprimeIdeals_mono K htm) (awayIdealNorm K F t
      (Subgroup.inclusion (coprimeIdeals_mono F (Ideal.map_mono hrt)) β)) : coprimeIdeals K m) =
        Subgroup.inclusion (coprimeIdeals_mono K hrm) (awayIdealNorm K F r β) := by
    apply Subtype.ext
    rw [Subgroup.coe_inclusion, Subgroup.coe_inclusion, coe_awayIdealNorm, coe_awayIdealNorm,
      Subgroup.coe_inclusion]
  refine ⟨Subgroup.inclusion (coprimeIdeals_mono F (Ideal.map_mono hrt)) β, ?_⟩
  rw [hBF, ← hres, key, MonoidHom.comp_apply]

namespace CyclicReciprocity

/-- Janusz V.5.6, p. 163: the norm relation of `C` forces its upper Artin value to be one. -/
theorem artin_eq_one_of_same_norm_relation
    (K L E M : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Field M]
    [Algebra K L] [Algebra K E] [Algebra K M] [Algebra L M] [Algebra E M]
    [IsScalarTower K L M] [IsScalarTower K E M] [IsGalois K L]
    (hgen : Algebra.adjoin E (Set.range (algebraMap L M)) = ⊤)
    (m : Ideal (𝓞 K))
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K m L φ) (hU : IsUnramifiedAway K m L)
    (ψ : coprimeIdeals E (m.map (algebraMap (𝓞 K) (𝓞 E))) →* (M ≃ₐ[E] M))
    (hψ : IsArtinMap E (m.map (algebraMap (𝓞 K) (𝓞 E))) M ψ)
    (C : coprimeIdeals E (m.map (algebraMap (𝓞 K) (𝓞 E))))
    (B u : coprimeIdeals K m) (σ : L ≃ₐ[K] L) (d : ℕ)
    (hNorm : awayIdealNorm K E m C = u * B ^ (-(d : ℤ)))
    (hu : φ u = σ ^ d) (hB : φ B = σ) : ψ C = 1 := by
  have hBase : φ (awayIdealNorm K E m C) = 1 := by
    rw [hNorm, map_mul, map_zpow, hu, hB, zpow_neg, zpow_natCast, mul_inv_cancel]
  obtain ⟨A, D, hA, hD, hAm, hDm, hC⟩ :=
    exists_coprime_ideal_quotient E (m.map (algebraMap (𝓞 K) (𝓞 E))) C
  obtain ⟨a, ha⟩ := exists_coprimeIdealUnit E _ A hA hAm
  obtain ⟨b, hb⟩ := exists_coprimeIdealUnit E _ D hD hDm
  have hCb : (C : (FractionalIdeal (𝓞 E)⁰ E)ˣ) *
      (b : (FractionalIdeal (𝓞 E)⁰ E)ˣ) = a := by
    apply Units.ext
    simpa only [Units.val_mul, hb, ha] using hC
  have hNa := idealUnitNorm_integral K E (a : (FractionalIdeal (𝓞 E)⁰ E)ˣ) A ha
  have hNb := idealUnitNorm_integral K E (b : (FractionalIdeal (𝓞 E)⁰ E)ˣ) D hb
  have hN : (((awayIdealNorm K E m C) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) * (Ideal.relNorm (𝓞 K) D : FractionalIdeal (𝓞 K)⁰ K) =
        Ideal.relNorm (𝓞 K) A := by
    have hNormUnits := congrArg (idealUnitNorm K E) hCb
    rw [map_mul] at hNormUnits
    have hNormValues := congrArg
      (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦ (I : FractionalIdeal (𝓞 K)⁰ K)) hNormUnits
    change (idealUnitNorm K E (C : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) * (Ideal.relNorm (𝓞 K) D : FractionalIdeal (𝓞 K)⁰ K) =
        Ideal.relNorm (𝓞 K) A
    simpa only [Units.val_mul, hNa, hNb] using hNormValues
  have hCompatibility := artin_baseChange_quotient_norm K L E M m φ hφ hU ψ hψ
    C A D hA hD hAm hDm hC (awayIdealNorm K E m C) hN
  apply compositum_restriction_injective K L E M hgen
  have hOne : (1 : M ≃ₐ[E] M).restrictScalars K = (1 : M ≃ₐ[K] M) := by
    ext x
    rfl
  change AlgEquiv.restrictNormalHom L ((ψ C).restrictScalars K) =
    AlgEquiv.restrictNormalHom L ((1 : M ≃ₐ[E] M).restrictScalars K)
  rw [hOne, map_one]
  exact hCompatibility.trans hBase

/-- Janusz V.5.6, p. 163: a kernel element of the upper Artin map is a norm-ray element. -/
theorem mem_normRay_of_artin_eq_one
    (K Ω : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field Ω] [Algebra K Ω]
    (L F : IntermediateField K Ω) [NumberField L] [NumberField F]
    (n : ℕ) [NeZero n] (ξ : Ω) (hξ : IsPrimitiveRoot ξ n)
    (hjoin : F ⊔ IntermediateField.adjoin K {ξ} = L ⊔ IntermediateField.adjoin K {ξ})
    (t : Ideal (𝓞 K)) (ht0 : t ≠ ⊥)
    (htn : t ≤ Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K))) :
    let M : IntermediateField K Ω := L ⊔ F
    letI : NumberField M := NumberField.of_module_finite K M
    letI : Algebra F M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
    letI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' (by rfl)
    ∀ (ψ : coprimeIdeals F (t.map (algebraMap (𝓞 K) (𝓞 F))) →* (M ≃ₐ[F] M)),
      IsArtinMap F (t.map (algebraMap (𝓞 K) (𝓞 F))) M ψ →
      ∀ C : coprimeIdeals F (t.map (algebraMap (𝓞 K) (𝓞 F))),
      ψ C = 1 → C ∈ normRaySubgroup F (t.map (algebraMap (𝓞 K) (𝓞 F))) M := by
  let M : IntermediateField K Ω := L ⊔ F
  letI : NumberField M := NumberField.of_module_finite K M
  letI : Algebra F M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  letI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' (by rfl)
  dsimp only
  intro ψ hψ C hc
  letI : IsTotallyComplex F := NumberField.isTotallyComplex_of_algebra K F
  let Q : IntermediateField F Ω := IntermediateField.adjoin F {ξ}
  have hQeq : Q.restrictScalars K = F ⊔ IntermediateField.adjoin K {ξ} :=
    IntermediateField.restrictScalars_adjoin_eq_sup K F {ξ}
  have hLQ : L ≤ Q.restrictScalars K := by
    rw [hQeq, hjoin]
    exact le_sup_left
  have hFQ : F ≤ Q.restrictScalars K := by
    rw [hQeq]
    exact le_sup_left
  have hMQ : M ≤ Q.restrictScalars K := sup_le hLQ hFQ
  -- This is an actual inclusion of the original M, not an equivalence to a new carrier.
  let ι : M →ₐ[F] Q :=
    { (IntermediateField.inclusion hMQ).toRingHom with
      commutes' := by intro x; rfl }
  letI : Algebra M Q := ι.toRingHom.toAlgebra
  letI : IsScalarTower F M Q := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  letI : IsCyclotomicExtension {n} F Q :=
    CyclotomicBaseChange.rootField_isCyclotomic n (NeZero.pos n) ξ hξ
  letI : NumberField Q := IsCyclotomicExtension.numberField {n} F Q
  letI : IsAbelianGalois F Q := IsCyclotomicExtension.isAbelianGalois {n} F Q
  letI : IsAbelianGalois F M := IsAbelianGalois.tower_bot F M Q
  let ζ : Q := ⟨ξ, IntermediateField.mem_adjoin_simple_self F ξ⟩
  have hζ : IsPrimitiveRoot ζ n := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hξ
  let N : Ideal (𝓞 F) := Ideal.span ({(n : 𝓞 F)} : Set (𝓞 F))
  let tF : Ideal (𝓞 F) := t.map (algebraMap (𝓞 K) (𝓞 F))
  have hN0 : N ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have htF0 : tF ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot ht0
  have htFN : tF ≤ N := by
    have h := Ideal.map_mono (f := algebraMap (𝓞 K) (𝓞 F)) htn
    simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using h
  have hUQN : IsUnramifiedAway F N Q := cyclotomic_isUnramifiedAway F Q n
  have hUQt : IsUnramifiedAway F tF Q := by
    intro q hq hq0 hqt
    exact hUQN q hq hq0 (top_unique (hqt ▸ sup_le_sup_left htFN q))
  have hUMt : IsUnramifiedAway F tF M := by
    -- This tower proof works directly on M, independently of Embedding and Existence.
    intro q hq hq0 hqt P hP
    letI := hq
    rcases hP with ⟨hPprime, hPover⟩
    letI := hPprime
    letI := hPover
    obtain ⟨R, hRprime, hRover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 Q) P (by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp
          (FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 Q))]
        exact bot_le)
    letI := hRprime
    letI : R.LiesOver P := ⟨hRover.symm⟩
    letI : R.LiesOver q := Ideal.LiesOver.trans R P q
    have hR : Ideal.ramificationIdx' q R = 1 :=
      hUQt q hq hq0 hqt R ⟨hRprime, inferInstance⟩
    rw [Ideal.ramificationIdx_algebra_tower' q P R] at hR
    exact Nat.eq_one_of_mul_eq_one_right hR
  obtain ⟨φN, hφN, _⟩ := exists_artinMap F N Q hN0 hUQN
  obtain ⟨φt, hφt, _⟩ := exists_artinMap F tF Q htF0 hUQt
  have hRayN := cyclotomic_ray_le_artin_ker F Q n ζ hζ φN hφN
  have hRayt := ray_le_artin_ker_of_modulus_le F Q tF N htFN hUQt
    φN hφN φt hφt hRayN
  have hRayM := ray_le_artin_ker_subfield F Q M tF hUMt φt hφt ψ hψ hRayt
  obtain ⟨ρ, hρ, hsurj⟩ := exists_artinMap F tF M htF0 hUMt
  have heq : ψ = ρ := isArtinMap_unique F tF M hUMt hψ hρ
  have hψsurj : Function.Surjective ψ := heq.symm ▸ hsurj
  rw [← artin_ker_eq_normRaySubgroup F tF M htF0 hUMt ψ hψ hψsurj hRayM]
  exact hc

end CyclicReciprocity

/-- Source: Janusz, Algebraic Number Fields (1973), V.5.6, printed163/PDF174;
III.3.1, printed103–104/PDF114–115. -/
theorem same_ideal_mem_normRay
    (K Ω : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field Ω] [Algebra K Ω]
    (L F : IntermediateField K Ω) [NumberField L] [NumberField F] [IsGalois K L]
    (n : ℕ) [NeZero n] (ξ : Ω) (hξ : IsPrimitiveRoot ξ n)
    (hjoin : F ⊔ IntermediateField.adjoin K {ξ} = L ⊔ IntermediateField.adjoin K {ξ})
    (t : Ideal (𝓞 K)) (ht0 : t ≠ ⊥)
    (htn : t ≤ Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)))
    (φ : coprimeIdeals K t →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K t L φ) (hU : IsUnramifiedAway K t L)
    (C : coprimeIdeals F (t.map (algebraMap (𝓞 K) (𝓞 F))))
    (B u : coprimeIdeals K t) (σ : L ≃ₐ[K] L) (d : ℕ)
    (hNorm : awayIdealNorm K F t C = u * B ^ (-(d : ℤ)))
    (hu : φ u = σ ^ d) (hB : φ B = σ) :
    let M : IntermediateField K Ω := L ⊔ F
    letI : NumberField M := NumberField.of_module_finite K M
    letI : Algebra F M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
    letI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' (by rfl)
    C ∈ normRaySubgroup F (t.map (algebraMap (𝓞 K) (𝓞 F))) M := by
  let M : IntermediateField K Ω := L ⊔ F
  letI : NumberField M := NumberField.of_module_finite K M
  letI : Algebra F M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  letI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' (by rfl)
  letI : Algebra L M := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' (by rfl)
  dsimp only
  letI : IsTotallyComplex F := NumberField.isTotallyComplex_of_algebra K F
  let Q : IntermediateField F Ω := IntermediateField.adjoin F {ξ}
  have hQeq : Q.restrictScalars K = F ⊔ IntermediateField.adjoin K {ξ} :=
    IntermediateField.restrictScalars_adjoin_eq_sup K F {ξ}
  have hLQ : L ≤ Q.restrictScalars K := by
    rw [hQeq, hjoin]
    exact le_sup_left
  have hFQ : F ≤ Q.restrictScalars K := by
    rw [hQeq]
    exact le_sup_left
  have hMQ : M ≤ Q.restrictScalars K := sup_le hLQ hFQ
  -- This is an actual inclusion of the original M, not an equivalence to a new carrier.
  let ι : M →ₐ[F] Q :=
    { (IntermediateField.inclusion hMQ).toRingHom with
      commutes' := by intro x; rfl }
  letI : Algebra M Q := ι.toRingHom.toAlgebra
  letI : IsScalarTower F M Q := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  letI : IsCyclotomicExtension {n} F Q :=
    CyclotomicBaseChange.rootField_isCyclotomic n (NeZero.pos n) ξ hξ
  letI : NumberField Q := IsCyclotomicExtension.numberField {n} F Q
  letI : IsAbelianGalois F Q := IsCyclotomicExtension.isAbelianGalois {n} F Q
  letI : IsAbelianGalois F M := IsAbelianGalois.tower_bot F M Q
  let N : Ideal (𝓞 F) := Ideal.span ({(n : 𝓞 F)} : Set (𝓞 F))
  let tF : Ideal (𝓞 F) := t.map (algebraMap (𝓞 K) (𝓞 F))
  have htF0 : tF ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot ht0
  have htFN : tF ≤ N := by
    have h := Ideal.map_mono (f := algebraMap (𝓞 K) (𝓞 F)) htn
    simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using h
  have hUQN : IsUnramifiedAway F N Q := cyclotomic_isUnramifiedAway F Q n
  have hUQt : IsUnramifiedAway F tF Q := by
    intro q hq hq0 hqt
    exact hUQN q hq hq0 (top_unique (hqt ▸ sup_le_sup_left htFN q))
  have hUMt : IsUnramifiedAway F tF M := by
    -- This tower proof works directly on M, independently of Embedding and Existence.
    intro q hq hq0 hqt P hP
    letI := hq
    rcases hP with ⟨hPprime, hPover⟩
    letI := hPprime
    letI := hPover
    obtain ⟨R, hRprime, hRover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 Q) P (by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp
          (FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 Q))]
        exact bot_le)
    letI := hRprime
    letI : R.LiesOver P := ⟨hRover.symm⟩
    letI : R.LiesOver q := Ideal.LiesOver.trans R P q
    have hR : Ideal.ramificationIdx' q R = 1 :=
      hUQt q hq hq0 hqt R ⟨hRprime, inferInstance⟩
    rw [Ideal.ramificationIdx_algebra_tower' q P R] at hR
    exact Nat.eq_one_of_mul_eq_one_right hR
  -- This choice uses only unramifiedness and abelian Galoisness, not ψ C = 1 or reciprocity.
  obtain ⟨ψ, hψ, _⟩ := exists_artinMap F tF M htF0 hUMt
  have hgen : Algebra.adjoin F (Set.range (algebraMap L M)) = ⊤ := by
    let A : Subalgebra F M := Algebra.adjoin F (Set.range (algebraMap L M))
    have hL : L.toSubalgebra ≤ (A.restrictScalars K).map M.val := by
      intro x hx
      apply Subalgebra.mem_map.mpr
      refine ⟨algebraMap L M ⟨x, hx⟩, ?_, ?_⟩
      · change algebraMap L M ⟨x, hx⟩ ∈
          Algebra.adjoin F (Set.range (algebraMap L M))
        exact (Algebra.subset_adjoin (R := F) (A := M)
          (s := Set.range (algebraMap L M))) ⟨⟨x, hx⟩, rfl⟩
      · rfl
    have hF : F.toSubalgebra ≤ (A.restrictScalars K).map M.val := by
      intro x hx
      apply Subalgebra.mem_map.mpr
      refine ⟨algebraMap F M ⟨x, hx⟩, ?_, ?_⟩
      · change algebraMap F M ⟨x, hx⟩ ∈ A
        exact A.algebraMap_mem ⟨x, hx⟩
      · rfl
    have hM : M.toSubalgebra ≤ (A.restrictScalars K).map M.val := by
      change (L ⊔ F).toSubalgebra ≤ _
      rw [IntermediateField.sup_toSubalgebra_of_isAlgebraic_left]
      exact sup_le hL hF
    change A = ⊤
    apply top_unique
    intro x _
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp (hM x.property)
    have hyx' : y = x := Subtype.ext hyx
    exact hyx' ▸ (show y ∈ A from hy)
  have hc : ψ C = 1 := CyclicReciprocity.artin_eq_one_of_same_norm_relation
    K L F M hgen t φ hφ hU ψ hψ C B u σ d hNorm hu hB
  exact CyclicReciprocity.mem_normRay_of_artin_eq_one K Ω L F n ξ hξ hjoin t ht0 htn
    ψ hψ C hc

namespace CyclicReciprocity

theorem exists_nat_exponents_orderOf_dvd_sum
    {G ι : Type*} [CommGroup G] (σ : G) (hσ : IsOfFinOrder σ)
    (s : Finset ι) (g : ι → G)
    (hg : ∀ i ∈ s, g i ∈ Subgroup.zpowers σ)
    (hprod : ∏ i ∈ s, g i = 1) :
    ∃ d : ι → ℕ, (∀ i ∈ s, g i = σ ^ d i) ∧ orderOf σ ∣ ∑ i ∈ s, d i := by
  classical
  have hex : ∀ i, ∃ n : ℕ, i ∈ s → g i = σ ^ n := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (g i) σ).mp
        (hσ.mem_powers_iff_mem_zpowers.mpr (hg i hi))
      exact ⟨n, fun _ ↦ hn.symm⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose d hd using hex
  refine ⟨d, hd, orderOf_dvd_iff_pow_eq_one.mpr ?_⟩
  calc
    σ ^ (∑ i ∈ s, d i) = ∏ i ∈ s, σ ^ d i :=
      (Finset.prod_pow_eq_pow_sum s d σ).symm
    _ = ∏ i ∈ s, g i := Finset.prod_congr rfl fun i hi ↦ (hd i hi).symm
    _ = 1 := hprod


theorem normImage_map_awayIdealNorm_le
    (K E F : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra K E] [Algebra K F] [Algebra E F]
    [IsScalarTower K E F] (m : Ideal (𝓞 K)) :
    (normImage E (m.map (algebraMap (𝓞 K) (𝓞 E))) F).map
      (awayIdealNorm K E m) ≤ normImage K m F := by
  have hmF : (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 F)) =
      m.map (algebraMap (𝓞 K) (𝓞 F)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) (𝓞 F)]
  rintro u ⟨v, hv, rfl⟩
  rw [← awayIdealNorm_range E F] at hv
  obtain ⟨w, rfl⟩ := hv
  let wF : coprimeIdeals F (m.map (algebraMap (𝓞 K) (𝓞 F))) :=
    ⟨w, by simpa only [hmF] using w.property⟩
  rw [← awayIdealNorm_range K F]
  refine ⟨wF, ?_⟩
  apply Subtype.ext
  exact (idealUnitNorm_tower K E F w).symm

theorem normImage_tower_le
    (K E F : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra K E] [Algebra K F] [Algebra E F]
    [IsScalarTower K E F] (m : Ideal (𝓞 K)) :
    normImage K m F ≤ normImage K m E := by
  have hmF : (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 F)) =
      m.map (algebraMap (𝓞 K) (𝓞 F)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) (𝓞 F)]
  intro u hu
  rw [← awayIdealNorm_range K F] at hu
  obtain ⟨w, rfl⟩ := hu
  let wF : coprimeIdeals F
      ((m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 F))) :=
    ⟨w, by simpa only [hmF] using w.property⟩
  rw [← awayIdealNorm_range K E]
  refine ⟨awayIdealNorm E F (m.map (algebraMap (𝓞 K) (𝓞 E))) wF, ?_⟩
  apply Subtype.ext
  exact idealUnitNorm_tower K E F w


theorem normRay_transport
    (K L E F : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K L] [Algebra K E] [Algebra K F] [Algebra L F] [Algebra E F]
    [IsScalarTower K L F] [IsScalarTower K E F] (m : Ideal (𝓞 K)) :
    (normRaySubgroup E (m.map (algebraMap (𝓞 K) (𝓞 E))) F).map
      (awayIdealNorm K E m) ≤ normRaySubgroup K m L := by
  unfold normRaySubgroup
  rw [Subgroup.map_sup]
  exact sup_le_sup
    ((normImage_map_awayIdealNorm_le K E F m).trans (normImage_tower_le K L F m))
    (raySubgroup_map_awayIdealNorm_le K E m)


theorem exists_norm_lifts_of_splitting
    {ι : Type*} (K F : Type*) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (E : ι → Type*) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra K (E i)] [∀ i, Algebra (E i) F] [∀ i, IsScalarTower K (E i) F]
    (m : Ideal (𝓞 K))
    (B_F : coprimeIdeals F (m.map (algebraMap (𝓞 K) (𝓞 F))))
    (q : ι → Ideal (𝓞 K)) (hq : ∀ i, q i ∈ splittingIdeals K (E i))
    (hqm : ∀ i, q i ⊔ m = ⊤) (u : ι → coprimeIdeals K m)
    (hu : ∀ i, ((u i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = q i)
    (e : ι → ℤ) (d : ι → ℕ) :
    ∀ i, ∃ C : coprimeIdeals (E i) (m.map (algebraMap (𝓞 K) (𝓞 (E i)))),
      awayIdealNorm K (E i) m C = u i ^ e i * (awayIdealNorm K F m B_F ^ d i)⁻¹ := by
  intro i
  have hB : awayIdealNorm K F m B_F ∈ normImage K m F := by
    rw [← awayIdealNorm_range K F]
    exact ⟨B_F, rfl⟩
  have hBi := normImage_tower_le K (E i) F m hB
  have hqi := mem_normImage_of_splits K m (E i) (hq i) (hqm i) (u i) (hu i)
  have hC : u i ^ e i * (awayIdealNorm K F m B_F ^ d i)⁻¹ ∈ normImage K m (E i) :=
    (normImage K m (E i)).mul_mem
      ((normImage K m (E i)).zpow_mem hqi (e i))
      ((normImage K m (E i)).inv_mem ((normImage K m (E i)).pow_mem hBi (d i)))
  rw [← awayIdealNorm_range K (E i)] at hC
  exact hC


theorem mem_normRay_of_factor_products {ι : Type*}
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (m t : Ideal (𝓞 K)) (htm : t ≤ m)
    (s : Finset ι) (u : ι → coprimeIdeals K t) (e : ι → ℤ)
    (B : coprimeIdeals K t) (d : ι → ℕ) (A : coprimeIdeals K m)
    (hfactor : A = Subgroup.inclusion (coprimeIdeals_mono K htm)
      (∏ i ∈ s, u i ^ e i))
    (hCi : ∀ i ∈ s,
      Subgroup.inclusion (coprimeIdeals_mono K htm)
        (u i ^ e i * (B ^ d i)⁻¹) ∈ normRaySubgroup K m L)
    (hdiv : Module.finrank K L ∣ ∑ i ∈ s, d i) :
    A ∈ normRaySubgroup K m L := by
  let j : coprimeIdeals K t →* coprimeIdeals K m :=
    Subgroup.inclusion (coprimeIdeals_mono K htm)
  let H : Subgroup (coprimeIdeals K m) := normRaySubgroup K m L
  have hc : ∀ i ∈ s, j (u i ^ e i) * (j B ^ d i)⁻¹ ∈ H := by
    intro i hi
    have h := hCi i hi
    change j (u i ^ e i * (B ^ d i)⁻¹) ∈ H at h
    simpa only [map_mul, map_inv, map_pow] using h
  have hprod := H.prod_mem hc
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum] at hprod
  have hBn : j B ^ Module.finrank K L ∈ H :=
    (show normImage K m L ≤ H from le_sup_left)
      (pow_finrank_mem_normImage K L m (j B))
  have hpow : j B ^ (∑ i ∈ s, d i) ∈ H := by
    obtain ⟨c, hc⟩ := hdiv
    rw [hc, pow_mul]
    exact H.pow_mem hBn c
  have hmem : (∏ i ∈ s, j (u i ^ e i)) ∈ H := by
    have h := H.mul_mem hprod hpow
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
  have hA : A = ∏ i ∈ s, j (u i ^ e i) := by
    change A = j (∏ i ∈ s, u i ^ e i) at hfactor
    simpa only [map_prod] using hfactor
  rw [hA]
  exact hmem

end CyclicReciprocity

open scoped IsMulCommutative in
/-- Source: Janusz, Algebraic Number Fields (1973), V.5.6, printed163–164/PDF174–175. -/
theorem cyclic_kernel_element_mem_normRay
    {ι : Type*} [Fintype ι]
    (K M : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (L F : IntermediateField K M) (Fi : ι → IntermediateField K M)
    (hF : F = ⨆ i, Fi i) (hFL : F ⊓ L = ⊥)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (ξ : ι → M)
    (hξ : ∀ i, IsPrimitiveRoot (ξ i) (n i))
    (hjoin : ∀ i, Fi i ⊔ IntermediateField.adjoin K {ξ i} =
      L ⊔ IntermediateField.adjoin K {ξ i})
    (q : ι → Ideal (𝓞 K)) (hq : ∀ i, q i ∈ splittingIdeals K (Fi i))
    (m t : Ideal (𝓞 K)) (ht0 : t ≠ ⊥) (htm : t ≤ m)
    (htn : ∀ i, t ≤ Ideal.span ({(n i : 𝓞 K)} : Set (𝓞 K)))
    (hqt : ∀ i, q i ⊔ t = ⊤)
    (u : ι → coprimeIdeals K t)
    (hu : ∀ i, ((u i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = q i)
    (e : ι → ℤ) (A : coprimeIdeals K m)
    (hfactor : A = Subgroup.inclusion (coprimeIdeals_mono K htm) (∏ i, u i ^ e i))
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K m L φ) (hU : IsUnramifiedAway K m L)
    (hA : A ∈ φ.ker) (σ : L ≃ₐ[K] L) (hgen : Subgroup.zpowers σ = ⊤) :
    A ∈ normRaySubgroup K m L := by
  classical
  let j : coprimeIdeals K t →* coprimeIdeals K m :=
    Subgroup.inclusion (coprimeIdeals_mono K htm)
  let φt : coprimeIdeals K t →* (L ≃ₐ[K] L) := φ.comp j
  have hUt : IsUnramifiedAway K t L := by
    intro p hp hp0 hpt P hP
    have hpm : p ⊔ m = ⊤ := by
      apply top_unique
      rw [← hpt]
      exact sup_le_sup_left htm p
    exact hU p hp hp0 hpm P hP
  have hφt : IsArtinMap K t L φt := by
    intro p hp hp0 hpt v hv P hP x
    have hpm : p ⊔ m = ⊤ := by
      apply top_unique
      rw [← hpt]
      exact sup_le_sup_left htm p
    exact hφ p hp hp0 hpm (j v)
      (by simpa only [j, Subgroup.coe_inclusion] using hv) P hP x
  have hprod : ∏ i, φt (u i ^ e i) = 1 := by
    rw [← map_prod]
    change φ (Subgroup.inclusion (coprimeIdeals_mono K htm) (∏ i, u i ^ e i)) = 1
    rw [← hfactor]
    exact hA
  obtain ⟨d, hd, hdiv⟩ := CyclicReciprocity.exists_nat_exponents_orderOf_dvd_sum σ
    (isOfFinOrder_of_finite σ) Finset.univ (fun i ↦ φt (u i ^ e i))
    (fun i _ ↦ hgen.ge (Subgroup.mem_top _)) hprod
  have horder : orderOf σ = Module.finrank K L := by
    calc
      orderOf σ = Nat.card (L ≃ₐ[K] L) := orderOf_eq_card_of_zpowers_eq_top hgen
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [horder] at hdiv
  obtain ⟨B_F, hBφ⟩ := exists_common_artin_norm_preimage K M L F
    (by simpa only [inf_comm] using hFL) m t ht0 htm φ hφ hU σ
  let B : coprimeIdeals K t := awayIdealNorm K F t B_F
  have hBt : φt B = σ := hBφ
  have hiF : ∀ i, Fi i ≤ F := by
    intro i
    rw [hF]
    exact le_iSup Fi i
  letI algebraFiF : ∀ i, Algebra (Fi i) F :=
    fun i ↦ (IntermediateField.inclusion (hiF i)).toRingHom.toAlgebra
  letI towerFiF : ∀ i, IsScalarTower K (Fi i) F :=
    fun _ ↦ IsScalarTower.of_algebraMap_eq' (by rfl)
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice
    (CyclicReciprocity.exists_norm_lifts_of_splitting K F (fun i ↦ ↥(Fi i)) t B_F q hq hqt u hu e d)
  have hCi : ∀ i ∈ (Finset.univ : Finset ι),
      Subgroup.inclusion (coprimeIdeals_mono K htm)
        (u i ^ e i * (B ^ d i)⁻¹) ∈ normRaySubgroup K m L := by
    intro i hi
    letI : NeZero (n i) := ⟨(hn i).ne'⟩
    let J : IntermediateField K M := L ⊔ Fi i
    letI : NumberField J := NumberField.of_module_finite K J
    letI : Algebra (Fi i) J := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
    letI : IsScalarTower K (Fi i) J := IsScalarTower.of_algebraMap_eq' (by rfl)
    letI : Algebra L J := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
    letI : IsScalarTower K L J := IsScalarTower.of_algebraMap_eq' (by rfl)
    have hnorm : awayIdealNorm K (Fi i) t (C i) =
        u i ^ e i * B ^ (-(d i : ℤ)) := by
      simpa only [B, zpow_neg, zpow_natCast] using hC i
    have hlocal : C i ∈ normRaySubgroup (Fi i)
        (t.map (algebraMap (𝓞 K) (𝓞 (Fi i)))) J :=
      same_ideal_mem_normRay K M L (Fi i) (n i) (ξ i) (hξ i) (hjoin i)
        t ht0 (htn i) φt hφt hUt (C i) B (u i ^ e i) σ (d i)
        hnorm (hd i hi) hBt
    have hnormt : awayIdealNorm K (Fi i) t (C i) ∈ normRaySubgroup K t L :=
      CyclicReciprocity.normRay_transport K L (Fi i) J t ⟨C i, hlocal, rfl⟩
    have hvaluet : u i ^ e i * (B ^ d i)⁻¹ ∈ normRaySubgroup K t L := by
      simpa only [hC i] using hnormt
    exact normRaySubgroup_restrictModulus K L t m htm
      ⟨u i ^ e i * (B ^ d i)⁻¹, hvaluet, rfl⟩
  exact CyclicReciprocity.mem_normRay_of_factor_products K L m t htm Finset.univ u e B d A hfactor
    hCi hdiv

end Cox.ClassFieldTheory
