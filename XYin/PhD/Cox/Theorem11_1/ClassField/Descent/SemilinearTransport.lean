/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.Theorem11_1.ClassField.Ideal.Groups

/-!
# Semilinear transport of Artin kernels

Compatible isomorphisms of the base and extension transport fractional ideals,
congruence subgroups, Frobenius congruences and exact Artin kernels.
These results supply the transport step of Janusz V.7.1–7.2.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
namespace Cox.ClassFieldTheory
variable (K : Type*) [Field K] [hNF : NumberField K]

section SemilinearTransport
variable {K' : Type*} [Field K'] [hNF' : NumberField K']

/-- Transport actual fractional ideals along a ring isomorphism of number fields. -/
def transportFractional (σ : K ≃+* K') :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ ≃* (FractionalIdeal (𝓞 K')⁰ K')ˣ :=
  Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K'
    (RingOfIntegers.mapRingEquiv σ)).toMulEquiv

/-- The fractional-ideal transport agrees with ideal image on integral ideals. -/
theorem ringEquivOfRingEquiv_coeIdeal (σ : K ≃+* K') (A : Ideal (𝓞 K)) :
    FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv σ)
        (A : FractionalIdeal (𝓞 K)⁰ K) =
      (A.map (RingOfIntegers.mapRingEquiv σ).toRingHom : FractionalIdeal (𝓞 K')⁰ K') := by
  ext x
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.ringEquivOfRingEquiv_apply,
    FractionalIdeal.coe_mk, Submodule.mem_map, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [FractionalIdeal.val_eq_coe, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    refine ⟨(RingOfIntegers.mapRingEquiv σ) a, Ideal.mem_map_of_mem _ ha, ?_⟩
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K := K) (L := K') (RingOfIntegers.mapRingEquiv σ) a).symm
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective).mp hb
    refine ⟨algebraMap (𝓞 K) K a, ?_, ?_⟩
    · rw [FractionalIdeal.val_eq_coe, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal]
      exact ⟨a, ha, rfl⟩
    · exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
        (K := K) (L := K') (RingOfIntegers.mapRingEquiv σ) a

/-- Semilinear transport agrees with ideal image on integral ideals. -/
theorem transportFractional_integral (σ : K ≃+* K')
    (u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (A : Ideal (𝓞 K))
    (hu : (u : FractionalIdeal (𝓞 K)⁰ K) = A) :
    (transportFractional K σ u : FractionalIdeal (𝓞 K')⁰ K') =
      A.map (RingOfIntegers.mapRingEquiv σ).toRingHom := by
  rw [← ringEquivOfRingEquiv_coeIdeal, ← hu]
  rfl

/-- The image of the good-ideal subgroup is the subgroup for the image modulus. -/
theorem transportFractional_coprime (σ : K ≃+* K') (m : Ideal (𝓞 K)) :
    (coprimeIdeals K m).map (transportFractional K σ).toMonoidHom =
      coprimeIdeals K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom) := by
  have hmm : (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom).map
      (RingOfIntegers.mapRingEquiv σ).symm.toRingHom = m := by
    rw [Ideal.map_map]
    convert Ideal.map_id m using 2
    exact RingHom.ext fun x => (RingOfIntegers.mapRingEquiv σ).symm_apply_apply x
  rw [coprimeIdeals, coprimeIdeals, MonoidHom.map_closure]
  congr 1
  ext v
  constructor
  · rintro ⟨u, ⟨A, hA, hAm, hu⟩, rfl⟩
    refine ⟨A.map (RingOfIntegers.mapRingEquiv σ).toRingHom, ?_, ?_,
      transportFractional_integral K σ u A hu⟩
    · exact (Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv σ).injective).not.mpr hA
    · rw [← Ideal.map_sup, hAm, Ideal.map_top]
  · rintro ⟨B, hB, hBm, hv⟩
    set A := B.map (RingOfIntegers.mapRingEquiv σ).symm.toRingHom with hAdef
    have hAB : A.map (RingOfIntegers.mapRingEquiv σ).toRingHom = B := by
      rw [hAdef, Ideal.map_map]
      convert Ideal.map_id B using 2
      exact RingHom.ext fun x => (RingOfIntegers.mapRingEquiv σ).apply_symm_apply x
    have hA : A ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv σ).symm.injective).not.mpr hB
    have hAne : (A : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hA
    refine ⟨Units.mk0 _ hAne, ⟨A, hA, ?_, rfl⟩, ?_⟩
    · have h := congrArg (Ideal.map (RingOfIntegers.mapRingEquiv σ).symm.toRingHom) hBm
      rwa [Ideal.map_sup, Ideal.map_top, hmm] at h
    · apply Units.ext
      rw [hv]
      exact (transportFractional_integral K σ _ A rfl).trans (congrArg _ hAB)

/-- Restrict the actual ideal transport to the two good-ideal subgroups. -/
theorem exists_transportCoprime (σ : K ≃+* K') (m : Ideal (𝓞 K)) :
    ∃ e : coprimeIdeals K m ≃*
        coprimeIdeals K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom),
      ∀ u, (e u : (FractionalIdeal (𝓞 K')⁰ K')ˣ) = transportFractional K σ u := by
  refine ⟨((transportFractional K σ).subgroupMap (coprimeIdeals K m)).trans
    (MulEquiv.subgroupCongr (transportFractional_coprime K σ m)), fun u => ?_⟩
  rfl

/-- The canonical good-ideal equivalence, specified by its ambient transport API. -/
def transportCoprime (σ : K ≃+* K') (m : Ideal (𝓞 K)) :
    coprimeIdeals K m ≃*
      coprimeIdeals K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom) :=
  (exists_transportCoprime K σ m).choose

/-- Choice independence is fixed by the equality of the ambient ideal values. -/
theorem transportCoprime_coe (σ : K ≃+* K') (m : Ideal (𝓞 K))
    (u : coprimeIdeals K m) :
    (transportCoprime K σ m u : (FractionalIdeal (𝓞 K')⁰ K')ˣ) =
      transportFractional K σ u := by
  exact (exists_transportCoprime K σ m).choose_spec u

/-- Transport carries the closure of the ray generators onto the image-modulus closure. -/
theorem transportFractional_rayClosure (σ : K ≃+* K') (m : Ideal (𝓞 K)) :
    (Subgroup.closure (rayGenerators K m)).map (transportFractional K σ).toMonoidHom =
      Subgroup.closure (rayGenerators K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom)) := by
  rw [MonoidHom.map_closure]
  congr 1
  ext v
  constructor
  · rintro ⟨u, ⟨α, hα, hαm, hu⟩, rfl⟩
    refine ⟨RingOfIntegers.mapRingEquiv σ α, ?_, ?_, ?_⟩
    · exact (map_ne_zero_iff _ (RingOfIntegers.mapRingEquiv σ).injective).mpr hα
    · rw [← map_one (RingOfIntegers.mapRingEquiv σ), ← map_sub]
      exact Ideal.mem_map_of_mem _ hαm
    · change FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv σ)
          (u : FractionalIdeal (𝓞 K)⁰ K) = _
      rw [hu, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
      exact congrArg _ (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ α)
  · rintro ⟨β, hβ, hβm, hv⟩
    set α := (RingOfIntegers.mapRingEquiv σ).symm β with hαdef
    have hα : α ≠ 0 := (map_ne_zero_iff _ (RingOfIntegers.mapRingEquiv σ).symm.injective).mpr hβ
    have hαK : (α : K) ≠ 0 := fun h => hα (RingOfIntegers.ext h)
    have hαne : FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) ≠ 0 :=
      (FractionalIdeal.spanSingleton_ne_zero_iff).mpr hαK
    refine ⟨Units.mk0 _ hαne, ⟨α, hα, ?_, rfl⟩, ?_⟩
    · obtain ⟨γ, hγ, hγβ⟩ := (Ideal.mem_map_iff_of_surjective _
        (RingOfIntegers.mapRingEquiv σ).surjective).mp hβm
      have hαγ : α - 1 = γ := by
        apply (RingOfIntegers.mapRingEquiv σ).injective
        rw [map_sub, map_one, hαdef, RingEquiv.apply_symm_apply]
        exact hγβ.symm
      rw [hαγ]
      exact hγ
    · apply Units.ext
      rw [hv]
      change FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv σ)
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K)) = _
      rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
      refine congrArg _ ((IsFractionRing.ringEquivOfRingEquiv_algebraMap _ α).trans ?_)
      rw [hαdef, RingEquiv.apply_symm_apply]

/-- Ring isomorphisms carry ray principals to ray principals at the image modulus. -/
theorem transportCoprime_ray (σ : K ≃+* K') (m : Ideal (𝓞 K)) :
    (raySubgroup K m).map (transportCoprime K σ m).toMonoidHom =
      raySubgroup K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom) := by
  ext v
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [raySubgroup, Subgroup.mem_comap, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      transportCoprime_coe, ← transportFractional_rayClosure]
    exact Subgroup.mem_map_of_mem _ hu
  · intro hv
    refine ⟨(transportCoprime K σ m).symm v, ?_, (transportCoprime K σ m).apply_symm_apply v⟩
    rw [raySubgroup, Subgroup.mem_comap, Subgroup.coe_subtype,
      ← transportFractional_rayClosure] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    have hw' : w = (((transportCoprime K σ m).symm v : coprimeIdeals K m) :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
      apply (transportFractional K σ).injective
      rw [← transportCoprime_coe, MulEquiv.apply_symm_apply]
      exact hwv
    rw [raySubgroup, Subgroup.mem_comap, Subgroup.coe_subtype, ← hw']
    exact hw

-- The unused section instances are kept: the planned signature includes them.
set_option linter.unusedSectionVars false in
/-- The transported modulus remains nonzero. -/
theorem transport_modulus_ne_bot (σ : K ≃+* K') (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    m.map (RingOfIntegers.mapRingEquiv σ).toRingHom ≠ ⊥ := by
  exact (Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv σ).injective).not.mpr hm

/-- Transported congruence subgroups contain the transported ray subgroup. -/
theorem transport_contains_ray (σ : K ≃+* K') (H : CongruenceSubgroup K) :
    raySubgroup K' (H.modulus.map (RingOfIntegers.mapRingEquiv σ).toRingHom) ≤
      H.subgroup.map (transportCoprime K σ H.modulus).toMonoidHom := by
  rw [← transportCoprime_ray]
  exact Subgroup.map_mono H.contains_ray

/-- The actual image of a congruence subgroup under a base-field isomorphism. -/
def transportCongruence (σ : K ≃+* K') (H : CongruenceSubgroup K) : CongruenceSubgroup K' where
  modulus := H.modulus.map (RingOfIntegers.mapRingEquiv σ).toRingHom
  modulus_ne_bot := transport_modulus_ne_bot K σ H.modulus H.modulus_ne_bot
  subgroup := H.subgroup.map (transportCoprime K σ H.modulus).toMonoidHom
  contains_ray := transport_contains_ray K σ H

/-- The ambient group of a transported congruence subgroup is the transported ambient group. -/
theorem transportCongruence_ambient (σ : K ≃+* K') (H : CongruenceSubgroup K) :
    (transportCongruence K σ H).ambient =
      H.ambient.map (transportFractional K σ).toMonoidHom := by
  change (H.subgroup.map (transportCoprime K σ H.modulus).toMonoidHom).map
      (coprimeIdeals K' (H.modulus.map (RingOfIntegers.mapRingEquiv σ).toRingHom)).subtype = _
  rw [Subgroup.map_map, CongruenceSubgroup.ambient, Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun u => transportCoprime_coe K σ H.modulus u

/-- Transport preserves equivalence of congruence representatives. -/
theorem transportCongruence_equivalent (σ : K ≃+* K') (H J : CongruenceSubgroup K)
    (h : CongruenceEquivalent K H J) :
    CongruenceEquivalent K' (transportCongruence K σ H) (transportCongruence K σ J) := by
  obtain ⟨m, hm0, hmH, hmJ, hHJ⟩ := h
  refine ⟨m.map (RingOfIntegers.mapRingEquiv σ).toRingHom, transport_modulus_ne_bot K σ m hm0,
    Ideal.map_mono hmH, Ideal.map_mono hmJ, ?_⟩
  rw [transportCongruence_ambient, transportCongruence_ambient, ← transportFractional_coprime,
    ← Subgroup.map_inf_eq _ _ (transportFractional K σ).toMonoidHom
      (transportFractional K σ).injective,
    ← Subgroup.map_inf_eq _ _ (transportFractional K σ).toMonoidHom
      (transportFractional K σ).injective, hHJ]

/-- Transport along the identity of the base is an equivalent congruence subgroup. -/
theorem transportCongruence_refl_equivalent (H : CongruenceSubgroup K) :
    CongruenceEquivalent K (transportCongruence K (RingEquiv.refl K) H) H := by
  have hrefl : RingOfIntegers.mapRingEquiv (RingEquiv.refl K) = RingEquiv.refl (𝓞 K) :=
    RingEquiv.ext fun _ => rfl
  have hT : ∀ x, transportFractional K (RingEquiv.refl K) x = x := fun x => by
    apply Units.ext
    change FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapRingEquiv (RingEquiv.refl K))
      (x : FractionalIdeal (𝓞 K)⁰ K) = x
    rw [hrefl, FractionalIdeal.ringEquivOfRingEquiv_refl, RingEquiv.refl_apply]
  have hmod : H.modulus.map (RingOfIntegers.mapRingEquiv (RingEquiv.refl K)).toRingHom =
      H.modulus := by
    rw [hrefl]
    exact Ideal.map_id H.modulus
  refine ⟨H.modulus, H.modulus_ne_bot, hmod.ge, le_rfl, ?_⟩
  rw [transportCongruence_ambient]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, hT]
    exact hy
  · intro hx
    exact ⟨x, hx, hT x⟩

/-- A residue quotient has the same cardinal after an isomorphism. -/
theorem absNorm_transport (σ : K ≃+* K') (q : Ideal (𝓞 K)) :
    (q.map (RingOfIntegers.mapRingEquiv σ).toRingHom).absNorm = q.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv q _ (RingOfIntegers.mapRingEquiv σ) rfl).toEquiv).symm

variable {L L' : Type*} [Field L] [Field L'] [Algebra K L] [Algebra K' L']

omit hNF hNF' in
/-- The inverse extension isomorphism carries the target base field to the source one. -/
theorem symm_algebraMap_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) (c : K') :
    τ.symm (algebraMap K' L' c) = algebraMap K L (σ.symm c) := by
  rw [RingEquiv.symm_apply_eq, hτ, RingEquiv.apply_symm_apply]

omit hNF hNF' in
/-- Conjugate a relative automorphism by a compatible pair of field isomorphisms. -/
def semilinearConj (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) (g : L ≃ₐ[K] L) :
    L' ≃ₐ[K'] L' :=
  AlgEquiv.ofRingEquiv (f := (τ.symm.trans g.toRingEquiv).trans τ) fun c => by
    change τ (g (τ.symm (algebraMap K' L' c))) = algebraMap K' L' c
    rw [symm_algebraMap_semilinear K σ τ hτ, AlgEquiv.commutes, hτ, RingEquiv.apply_symm_apply]

omit hNF hNF' in
theorem semilinearConj_apply (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) (g : L ≃ₐ[K] L) (y : L') :
    semilinearConj K σ τ hτ g y = τ (g (τ.symm y)) :=
  rfl

omit hNF hNF' in
/-- Conjugation by a semilinear field equivalence transports relative automorphisms. -/
theorem exists_semilinearAutEquiv (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) :
    ∃ e : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L'),
      ∀ g x, e g (τ x) = τ (g x) := by
  have hτ' : ∀ c, τ.symm (algebraMap K' L' c) = algebraMap K L (σ.symm c) :=
    symm_algebraMap_semilinear K σ τ hτ
  refine ⟨{ toFun := semilinearConj K σ τ hτ
            invFun := semilinearConj K' σ.symm τ.symm hτ'
            left_inv := fun g => AlgEquiv.ext fun y => ?_
            right_inv := fun g => AlgEquiv.ext fun y => ?_
            map_mul' := fun g h => AlgEquiv.ext fun y => ?_ }, fun g x => ?_⟩
  · rw [semilinearConj_apply, semilinearConj_apply, RingEquiv.symm_symm,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  · rw [semilinearConj_apply, semilinearConj_apply, RingEquiv.symm_symm,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  · rw [AlgEquiv.mul_apply, semilinearConj_apply, semilinearConj_apply, semilinearConj_apply,
      AlgEquiv.mul_apply, RingEquiv.symm_apply_apply]
  · change semilinearConj K σ τ hτ g (τ x) = τ (g x)
    rw [semilinearConj_apply, RingEquiv.symm_apply_apply]

/-- The canonical automorphism-group conjugation for a semilinear field equivalence. -/
def semilinearAutEquiv (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) :
    (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L') :=
  (exists_semilinearAutEquiv K σ τ hτ).choose

omit hNF hNF' in
/-- The chosen group equivalence acts by the explicit conjugation formula. -/
theorem semilinearAutEquiv_apply (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (g : L ≃ₐ[K] L) (x : L) :
    semilinearAutEquiv K σ τ hτ g (τ x) = τ (g x) := by
  exact (exists_semilinearAutEquiv K σ τ hτ).choose_spec g x

/-- Apply a semilinear equivalence to the arithmetic Frobenius congruence. -/
theorem frobenius_congruence_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (q : Ideal (𝓞 K)) (P : Ideal (𝓞 L)) (g : L ≃ₐ[K] L)
    (hg : ∀ x : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom x - x ^ q.absNorm ∈ P) :
    ∀ x : 𝓞 L',
      RingOfIntegers.mapRingHom (semilinearAutEquiv K σ τ hτ g).toRingHom x -
          x ^ (q.map (RingOfIntegers.mapRingEquiv σ).toRingHom).absNorm ∈
        P.map (RingOfIntegers.mapRingEquiv τ).toRingHom := by
  intro x
  obtain ⟨y, rfl⟩ := (RingOfIntegers.mapRingEquiv τ).surjective x
  have hconj : RingOfIntegers.mapRingHom (semilinearAutEquiv K σ τ hτ g).toRingHom
      (RingOfIntegers.mapRingEquiv τ y) =
        RingOfIntegers.mapRingEquiv τ (RingOfIntegers.mapRingHom g.toRingHom y) :=
    RingOfIntegers.ext (semilinearAutEquiv_apply K σ τ hτ g y)
  rw [hconj, absNorm_transport, ← map_pow (RingOfIntegers.mapRingEquiv τ),
    ← map_sub (RingOfIntegers.mapRingEquiv τ)]
  exact Ideal.mem_map_of_mem _ (hg y)

omit hNF hNF' in
/-- Compatible field isomorphisms give a commuting square of rings of integers. -/
theorem algebraMap_comp_mapRingEquiv (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) :
    (algebraMap (𝓞 K') (𝓞 L')).comp (RingOfIntegers.mapRingEquiv σ).toRingHom =
      (RingOfIntegers.mapRingEquiv τ).toRingHom.comp (algebraMap (𝓞 K) (𝓞 L)) :=
  RingHom.ext fun x => RingOfIntegers.ext (hτ x).symm

omit hNF hNF' in
/-- Pull a good prime and a prime above it back along compatible isomorphisms. -/
theorem exists_pullback_primesOver (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (m : Ideal (𝓞 K)) (q' : Ideal (𝓞 K')) (hq : q'.IsPrime) (hq0 : q' ≠ ⊥)
    (hqm : q' ⊔ m.map (RingOfIntegers.mapRingEquiv σ).toRingHom = ⊤)
    (P' : Ideal (𝓞 L')) (hP : P' ∈ q'.primesOver (𝓞 L')) :
    ∃ (q : Ideal (𝓞 K)) (P : Ideal (𝓞 L)), q.IsPrime ∧ q ≠ ⊥ ∧ q ⊔ m = ⊤ ∧
      P ∈ q.primesOver (𝓞 L) ∧ q.map (RingOfIntegers.mapRingEquiv σ).toRingHom = q' ∧
        P.map (RingOfIntegers.mapRingEquiv τ).toRingHom = P' := by
  have hq' : (q'.comap (RingOfIntegers.mapRingEquiv σ).toRingHom).map
      (RingOfIntegers.mapRingEquiv σ).toRingHom = q' :=
    Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective q'
  have hP' : (P'.comap (RingOfIntegers.mapRingEquiv τ).toRingHom).map
      (RingOfIntegers.mapRingEquiv τ).toRingHom = P' :=
    Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv τ).surjective P'
  obtain ⟨hPp, hPo⟩ := hP
  refine ⟨q'.comap (RingOfIntegers.mapRingEquiv σ).toRingHom,
    P'.comap (RingOfIntegers.mapRingEquiv τ).toRingHom, Ideal.comap_isPrime _ _, ?_, ?_,
    ⟨Ideal.comap_isPrime _ _, ?_⟩, hq', hP'⟩
  · intro h
    apply hq0
    rw [← hq', h, Ideal.map_bot]
  · have h1 : (q'.comap (RingOfIntegers.mapRingEquiv σ).toRingHom ⊔ m).map
        (RingOfIntegers.mapRingEquiv σ).toRingHom = ⊤ := by
      rw [Ideal.map_sup, hq', hqm]
    rw [← Ideal.comap_map_of_bijective (RingOfIntegers.mapRingEquiv σ).toRingHom
      (RingOfIntegers.mapRingEquiv σ).bijective
      (I := q'.comap (RingOfIntegers.mapRingEquiv σ).toRingHom ⊔ m), h1, Ideal.comap_top]
  · constructor
    rw [Ideal.under, Ideal.comap_comap, ← algebraMap_comp_mapRingEquiv K σ τ hτ,
      ← Ideal.comap_comap]
    exact congrArg _ hPo.over

-- The unused section instances are kept: the planned signature includes them.
set_option linter.unusedSectionVars false in
/-- Ramification indices are unchanged by compatible isomorphisms of both fields. -/
theorem ramificationIdx_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (q : Ideal (𝓞 K)) (P : Ideal (𝓞 L)) :
    Ideal.ramificationIdx' (q.map (RingOfIntegers.mapRingEquiv σ).toRingHom)
      (P.map (RingOfIntegers.mapRingEquiv τ).toRingHom) = Ideal.ramificationIdx' q P := by
  unfold Ideal.ramificationIdx'
  congr 1
  ext n
  simp only [Set.mem_setOf_eq]
  rw [Ideal.map_map, algebraMap_comp_mapRingEquiv K σ τ hτ, ← Ideal.map_map, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_bijective (RingOfIntegers.mapRingEquiv τ).toRingHom
      (RingOfIntegers.mapRingEquiv τ).bijective]

/-- No good prime becomes ramified under semilinear transport. -/
theorem isUnramifiedAway_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (m : Ideal (𝓞 K)) (hU : IsUnramifiedAway K m L) :
    IsUnramifiedAway K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom) L' := by
  intro q' hq hq0 hqm P' hP
  obtain ⟨q, P, hqp, hq0', hqm', hPq, rfl, rfl⟩ :=
    exists_pullback_primesOver K σ τ hτ m q' hq hq0 hqm P' hP
  rw [ramificationIdx_semilinear K σ τ hτ q P]
  exact hU q hqp hq0' hqm' P hPq

/-- Arithmetic Artin is transported using ideal image and group conjugation. -/
theorem isArtinMap_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (m : Ideal (𝓞 K)) (φ : coprimeIdeals K m →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K m L φ) :
    IsArtinMap K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom) L'
      (((semilinearAutEquiv K σ τ hτ).toMonoidHom.comp φ).comp
        (transportCoprime K σ m).symm.toMonoidHom) := by
  intro q' hq hq0 hqm u' hu' P' hP x
  obtain ⟨q, P, hqp, hq0', hqm', hPq, rfl, rfl⟩ :=
    exists_pullback_primesOver K σ τ hτ m q' hq hq0 hqm P' hP
  set u := (transportCoprime K σ m).symm u' with hudef
  have hu : ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = q := by
    have hqne : (q : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hq0'
    have hT : transportFractional K σ (u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
        transportFractional K σ (Units.mk0 _ hqne) := by
      apply Units.ext
      rw [transportFractional_integral K σ (Units.mk0 _ hqne) q rfl,
        ← transportCoprime_coe K σ m u, hudef, MulEquiv.apply_symm_apply]
      exact hu'
    rw [(transportFractional K σ).injective hT, Units.val_mk0]
  exact frobenius_congruence_semilinear K σ τ hτ q P (φ u) (hφ q hqp hq0' hqm' u hu P hPq) x

omit hNF hNF' in
/-- Finite extension degree is unchanged by compatible base/extension isomorphisms. -/
theorem finiteDimensional_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    [FiniteDimensional K L] : FiniteDimensional K' L' := by
  exact Module.Finite.of_equiv_equiv σ τ (RingHom.ext fun x => (hτ x).symm)

omit hNF hNF' in
/-- Equality between automorphism cardinality and degree transports Galoisness. -/
theorem isGalois_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    [FiniteDimensional K L] [IsGalois K L] : IsGalois K' L' := by
  exact IsGalois.of_equiv_equiv (f := σ) (g := τ) (RingHom.ext fun x => (hτ x).symm)

/-- Exact Artin kernels transport under a compatible pair of base/extension isomorphisms. -/
theorem hasArtinKernel_semilinear (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x))
    (m : Ideal (𝓞 K)) (H : Subgroup (coprimeIdeals K m))
    (hH : HasArtinKernel K m L H) :
    HasArtinKernel K' (m.map (RingOfIntegers.mapRingEquiv σ).toRingHom) L'
      (H.map (transportCoprime K σ m).toMonoidHom) := by
  obtain ⟨hfin, hgal, hcomm, hU, φ, hφ, hsurj, hφk⟩ := hH
  haveI := hfin
  haveI := hgal
  haveI := finiteDimensional_semilinear K σ τ hτ
  refine ⟨inferInstance, isGalois_semilinear K σ τ hτ, ?_,
    isUnramifiedAway_semilinear K σ τ hτ m hU,
    ((semilinearAutEquiv K σ τ hτ).toMonoidHom.comp φ).comp
      (transportCoprime K σ m).symm.toMonoidHom,
    isArtinMap_semilinear K σ τ hτ m φ hφ, ?_, ?_⟩
  · refine ⟨⟨fun a b => (semilinearAutEquiv K σ τ hτ).symm.injective ?_⟩⟩
    rw [map_mul, map_mul]
    exact hcomm.is_comm.comm _ _
  · exact (semilinearAutEquiv K σ τ hτ).surjective.comp
      (hsurj.comp (transportCoprime K σ m).symm.surjective)
  · ext v
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ (semilinearAutEquiv K σ τ hτ).injective, ← MonoidHom.mem_ker, hφk,
      Subgroup.mem_map_equiv]

end SemilinearTransport

end Cox.ClassFieldTheory
