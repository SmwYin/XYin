/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.Cox.Theorem11_1.ClassField.Artin.Auxiliary.SameFamily
import XYin.PhD.Cox.Theorem11_1.ClassField.Theory

/-!
# Auxiliary fields for cyclic reciprocity

We choose a common family of auxiliary fields for the prime factors of an ideal,
transport the Frobenius data and construct a common modulus (Janusz V.5.6).
-/

open NumberField IsDedekindDomain
open NumberField.InfinitePlace
open scoped nonZeroDivisors BigOperators

noncomputable section

namespace Cox.ClassFieldTheory

variable (K : Type*) [Field K] [NumberField K]

namespace CyclicReciprocity

section Families
open NumberField IntermediateField Polynomial Cox.Chebotarev
open AuxiliaryFields ArtinAuxiliary CyclotomicFrobenius
open scoped IsMulCommutative

-- Janusz V.5.6, pp162–163: one selected partner family, actual Frobenius
-- coordinates, and the same fixed fields in a common finite abelian ambient.
theorem same_auxiliary_family
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsAbelianGalois K M]
    (r : ℕ) (L : IntermediateField K M) (E : Fin r → IntermediateField K M)
    (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤)
    (m : Fin r → ℕ) [∀ i, NeZero (m i)]
    [∀ i, IsCyclotomicExtension {m i} K (E i)]
    (hirr : ∀ i, Irreducible (cyclotomic (m i) K))
    (q : Fin r → Ideal (𝓞 K)) [∀ i, (q i).IsPrime]
    (hU : ∀ i, UnramifiedIn K M (q i))
    (hcop : ∀ i, (q i).absNorm.Coprime (m i))
    (u v : ∀ i, (ZMod (m i))ˣ)
    (hu : ∀ i, (u i : ZMod (m i)) = (q i).absNorm)
    (hnu : ∀ i, Nat.card Gal(L/K) ∣ orderOf (u i))
    (hnv : ∀ i, Nat.card Gal(L/K) ∣ orderOf (v i))
    (hind : ∀ i, Disjoint (Subgroup.zpowers (u i)) (Subgroup.zpowers (v i)))
    (hInf : ∀ i,
      (L ⊔ ⨆ j : {j : Fin r // j < i}, E j.1) ⊓ E i = ⊥) :
    ∃ τ : ∀ i, Gal(E i/K),
      (∀ i, q i ∈ splittingIdeals K
        (auxiliaryFixedField L (E i) σ (frobeniusClass K L (q i)).out
          (τ i) (frobeniusClass K (E i) (q i)).out)) ∧
      (∀ i, auxiliaryFixedField L (E i) σ (frobeniusClass K L (q i)).out
          (τ i) (frobeniusClass K (E i) (q i)).out ⊔ E i = L ⊔ E i) ∧
      (⨆ i, auxiliaryFixedField L (E i) σ (frobeniusClass K L (q i)).out
          (τ i) (frobeniusClass K (E i) (q i)).out) ⊓ L = ⊥ := by
  have hUE (i : Fin r) : UnramifiedIn K (E i) (q i) :=
    unramifiedIn_tower_descend K (E i) M (q i) (hU i)
  have hpartners (i : Fin r) : ∃ τ : Gal(E i/K),
      Nat.card Gal(L/K) ∣ orderOf τ ∧
      Disjoint (Subgroup.zpowers τ)
        (Subgroup.zpowers (frobeniusClass K (E i) (q i)).out) :=
    independent_frobenius_partner K (E i) (m i) (hirr i) (q i) (hUE i)
      (hcop i) (Nat.card Gal(L/K)) (u i) (v i) (hu i) (hnv i) (hind i)
  choose τ hτ hindτ using hpartners
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro i
    exact splits_auxiliaryFixedField K M L (E i) σ (τ i) (q i) (hU i)
  · intro i
    have hu' : ZMod.unitOfCoprime (q i).absNorm (hcop i) = u i := by
      apply Units.ext
      exact (hu i).symm
    have horder : orderOf (frobeniusClass K (E i) (q i)).out = orderOf (u i) := by
      rw [← MulEquiv.orderOf_eq (IsCyclotomicExtension.autEquivPow (E i) (hirr i))]
      rw [autEquivPow_frobeniusClass_out K (E i) (m i) (hirr i) (q i) (hUE i)
        (hcop i), hu']
    apply auxiliaryFixedField_sup_eq_sup L (E i) σ _ (τ i) _
    · exact (orderOf_dvd_natCard σ).trans (hτ i)
    · rw [horder]
      exact (orderOf_dvd_natCard (frobeniusClass K L (q i)).out).trans (hnu i)
    · exact hindτ i
  · exact auxiliary_iSup_inf_eq_bot_of_simultaneous_restriction L E σ hσ
      (fun i => (frobeniusClass K L (q i)).out) τ
      (fun i => (frobeniusClass K (E i) (q i)).out)
      (simultaneous_restriction_surjective_of_prefix_inf r L E hInf)



theorem common_ambient (K : Type*) [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (r : ℕ) (m : Fin r → ℕ) (ξ : Fin r → AlgebraicClosure K)
    (hm : ∀ i, 0 < m i) (hξ : ∀ i, IsPrimitiveRoot (ξ i) (m i)) :
    let M := L ⊔ ⨆ i, adjoin K {ξ i}
    NumberField M ∧ IsAbelianGalois K M := by
  let E : Fin r → IntermediateField K (AlgebraicClosure K) := fun i => adjoin K {ξ i}
  let M := L ⊔ ⨆ i, E i
  change NumberField M ∧ IsAbelianGalois K M
  letI : ∀ i : Fin r, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  letI : ∀ i : Fin r, IsCyclotomicExtension {m i} K (E i) := fun i =>
    CyclotomicBaseChange.rootField_isCyclotomic (m i) (hm i) (ξ i) (hξ i)
  letI : ∀ i : Fin r, FiniteDimensional K (E i) := fun i =>
    IsCyclotomicExtension.finite_of_singleton (m i) K (E i)
  letI : FiniteDimensional K M := inferInstance
  letI : NumberField M := NumberField.of_module_finite K M
  letI : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  letI : ∀ i : Fin r, IsAbelianGalois K (E i) := fun i =>
    IsCyclotomicExtension.isAbelianGalois {m i} K (E i)
  letI : IsGalois K M := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hL : L ≤ M := le_sup_left
  have hE (i : Fin r) : E i ≤ M := le_sup_of_le_right (le_iSup E i)
  let L' := L.restrict hL
  let E' (i : Fin r) := (E i).restrict (hE i)
  letI : IsAbelianGalois K L' :=
    IsAbelianGalois.of_algHom (restrict_algEquiv hL).symm.toAlgHom
  letI : ∀ i : Fin r, IsAbelianGalois K (E' i) := fun i =>
    IsAbelianGalois.of_algHom (restrict_algEquiv (hE i)).symm.toAlgHom
  have hAll : lift (⨆ i, E' i) = ⨆ i, E i := by
    change (⨆ i, E' i).map M.val = _
    rw [IntermediateField.map_iSup]
    change (⨆ i, lift ((E i).restrict (hE i))) = _
    simp only [lift_restrict]
  have hSup : L' ⊔ ⨆ i, E' i = ⊤ := by
    apply lift_injective M
    rw [lift_sup, lift_top]
    change lift (L.restrict hL) ⊔ lift (⨆ i, E' i) = M
    rw [lift_restrict, hAll]
  have hcomm : IsMulCommutative (M ≃ₐ[K] M) := IsMulCommutative.of_comm (by
    intro σ τ
    apply Cox.ClassFieldTheory.AuxiliaryFields.simultaneous_restriction_injective_of_sup_eq_top
      L' E' hSup
    apply Prod.ext
    · change (AlgEquiv.restrictNormalHom L') (σ * τ) =
        (AlgEquiv.restrictNormalHom L') (τ * σ)
      rw [map_mul, map_mul, mul_comm']
    · funext i
      change (AlgEquiv.restrictNormalHom (E' i)) (σ * τ) =
        (AlgEquiv.restrictNormalHom (E' i)) (τ * σ)
      rw [map_mul, map_mul, mul_comm'])
  exact ⟨inferInstance, { toIsGalois := inferInstance, is_comm := hcomm.is_comm }⟩

-- Instantiate the preceding contract with the same selected roots and then
-- lift the actual fixed fields back into the original ambient closure.
theorem same_root_field_family
    (K : Type*) [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [IsGalois K L] [IsCyclic Gal(L/K)]
    (r : ℕ) (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤)
    (m : Fin r → ℕ) (ξ : Fin r → AlgebraicClosure K)
    (hm : ∀ i, 0 < m i) (hξ : ∀ i, IsPrimitiveRoot (ξ i) (m i))
    (q : Fin r → Ideal (𝓞 K)) [∀ i, (q i).IsPrime]
    (hU : ∀ i, UnramifiedIn K L (q i))
    (hcop : ∀ i j, (q i).absNorm.Coprime (m j))
    (u v : ∀ i, (ZMod (m i))ˣ)
    (hu : ∀ i, (u i : ZMod (m i)) = (q i).absNorm)
    (hnu : ∀ i, Nat.card Gal(L/K) ∣ orderOf (u i))
    (hnv : ∀ i, Nat.card Gal(L/K) ∣ orderOf (v i))
    (hind : ∀ i, Disjoint (Subgroup.zpowers (u i)) (Subgroup.zpowers (v i)))
    (hInf : ∀ i,
      (L.restrictScalars ℚ ⊔ ⨆ j : {j : Fin r // j < i}, adjoin ℚ {ξ j.1}) ⊓
        adjoin ℚ {ξ i} = ⊥) :
    ∃ F : Fin r → IntermediateField K (AlgebraicClosure K),
      (∀ i, F i ≤ L ⊔ ⨆ j, adjoin K {ξ j}) ∧
      (∀ i, q i ∈ splittingIdeals K (F i)) ∧
      (∀ i, F i ⊔ adjoin K {ξ i} = L ⊔ adjoin K {ξ i}) ∧
      (⨆ i, F i) ⊓ L = ⊥ := by
  let E : Fin r → IntermediateField K (AlgebraicClosure K) := fun i => adjoin K {ξ i}
  let M := L ⊔ ⨆ i, E i
  have hambient := common_ambient K L r m ξ hm hξ
  letI : NumberField M := hambient.1
  letI : IsAbelianGalois K M := hambient.2
  have hL : L ≤ M := le_sup_left
  have hE (i : Fin r) : E i ≤ M := le_sup_of_le_right (le_iSup E i)
  let L' := L.restrict hL
  let E' (i : Fin r) := (E i).restrict (hE i)
  let e : L ≃ₐ[K] L' := restrict_algEquiv hL
  let σ' : Gal(L'/K) := e.autCongr σ
  have hσ' : Subgroup.zpowers σ' = ⊤ := by
    change Subgroup.zpowers (e.autCongr.toMonoidHom σ) = ⊤
    rw [← MonoidHom.map_zpowers, hσ,
      Subgroup.map_top_of_surjective _ e.autCongr.surjective]
  have hcard : Nat.card Gal(L'/K) = Nat.card Gal(L/K) :=
    Nat.card_congr e.autCongr.toEquiv.symm
  letI : ∀ i : Fin r, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  letI : ∀ i : Fin r, IsCyclotomicExtension {m i} K (E i) := fun i =>
    CyclotomicBaseChange.rootField_isCyclotomic (m i) (hm i) (ξ i) (hξ i)
  letI : ∀ i : Fin r, IsCyclotomicExtension {m i} K (E' i) := fun i =>
    IsCyclotomicExtension.equiv {m i} K (E i) (restrict_algEquiv (hE i))
  have hirr (i : Fin r) : Irreducible (cyclotomic (m i) K) := by
    apply irreducible_cyclotomic_of_rational_intersection L (m i) (hm i) (ξ i) (hξ i)
    apply le_antisymm _ bot_le
    calc
      L.restrictScalars ℚ ⊓ adjoin ℚ {ξ i} ≤
          (L.restrictScalars ℚ ⊔ ⨆ j : {j : Fin r // j < i}, adjoin ℚ {ξ j.1}) ⊓
            adjoin ℚ {ξ i} := inf_le_inf_right _ le_sup_left
      _ = ⊥ := hInf i
  have hUM (i : Fin r) : UnramifiedIn K M (q i) :=
    unramifiedIn_sup_iSup_rootField L m ξ hm hξ (q i) (hU i) (hcop i)
  have hInf' := restricted_prefix_inf_eq_bot_of_rational M L r m ξ hm hξ hL hE hInf
  obtain ⟨τ, hsplit, hjoin, hinter⟩ := same_auxiliary_family K M r L' E' σ' hσ'
    m hirr q hUM (fun i => hcop i i) u v hu
    (fun i => hcard ▸ hnu i) (fun i => hcard ▸ hnv i) hind hInf'
  let F' (i : Fin r) := auxiliaryFixedField L' (E' i) σ'
    (frobeniusClass K L' (q i)).out (τ i) (frobeniusClass K (E' i) (q i)).out
  refine ⟨fun i => lift (F' i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact lift_le (F' i)
  · intro i
    rw [← splittingIdeals_algEquiv (liftAlgEquiv (F' i))]
    exact hsplit i
  · intro i
    have h := congrArg (fun A : IntermediateField K M => lift A) (hjoin i)
    simpa only [lift_sup, L', E', lift_restrict, F', E] using h
  · have h := congrArg (fun A : IntermediateField K M => lift A) hinter
    change lift ((⨆ i, F' i) ⊓ L.restrict hL) = lift (⊥ : IntermediateField K M) at h
    rw [lift_inf, lift_restrict, lift_bot] at h
    change ((⨆ i, F' i).map M.val) ⊓ L = ⊥ at h
    rw [IntermediateField.map_iSup] at h
    exact h

-- The source's sequential selection avoids every selected prime norm from
-- the outset; diagonal-only coprimality would not unramify the common M.
theorem selected_root_field_family
    (K : Type*) [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [IsGalois K L] [IsCyclic Gal(L/K)]
    (r : ℕ) (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤)
    (q : Fin r → Ideal (𝓞 K)) [∀ i, (q i).IsPrime]
    (hq0 : ∀ i, q i ≠ ⊥) (hU : ∀ i, UnramifiedIn K L (q i)) :
    ∃ (m : Fin r → ℕ) (ξ : Fin r → AlgebraicClosure K)
      (F : Fin r → IntermediateField K (AlgebraicClosure K)),
      (∀ i, 0 < m i) ∧ (∀ i, IsPrimitiveRoot (ξ i) (m i)) ∧
      (∀ i j, (q i).absNorm.Coprime (m j)) ∧
      (∀ i, F i ≤ L ⊔ ⨆ j, adjoin K {ξ j}) ∧
      (∀ i, q i ∈ splittingIdeals K (F i)) ∧
      (∀ i, F i ⊔ adjoin K {ξ i} = L ⊔ adjoin K {ξ i}) ∧
      (⨆ i, F i) ⊓ L = ⊥ := by
  classical
  letI : FiniteDimensional ℚ (L.restrictScalars ℚ) := by
    change FiniteDimensional ℚ L
    infer_instance
  have hroots (n : ℕ) (hn : 0 < n) :
      ∃ ξ : AlgebraicClosure K, IsPrimitiveRoot ξ n := by
    letI : NeZero (n : AlgebraicClosure K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  have hnorm (i : Fin r) : 2 ≤ (q i).absNorm :=
    NumberField.HeightOneSpectrum.one_lt_absNorm ⟨q i, inferInstance, hq0 i⟩
  let s := ∏ i, (q i).absNorm
  have hs : 0 < s := Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 2) (hnorm i)
  obtain ⟨m, ξ, u, v, hdata⟩ := exists_sequential_cyclotomic_residue_family hroots
    (L.restrictScalars ℚ) r (fun i => (q i).absNorm) hnorm
    (Nat.card Gal(L/K)) s Nat.card_pos hs
  have hm (i : Fin r) := (hdata i).1
  have hξ (i : Fin r) := (hdata i).2.2.2.1
  have hcross (i j : Fin r) : (q i).absNorm.Coprime (m j) := by
    have hms : (m j).Coprime s :=
      (hdata j).2.1.of_dvd_right (dvd_mul_right s _)
    exact (hms.of_dvd_right (Finset.dvd_prod_of_mem (fun i : Fin r => (q i).absNorm)
      (Finset.mem_univ i))).symm
  obtain ⟨F, hF, hsplit, hjoin, hinter⟩ := same_root_field_family K L r σ hσ
    m ξ hm hξ q hU hcross u v (fun i => (hdata i).2.2.2.2.2.1)
    (fun i => (hdata i).2.2.2.2.2.2.1) (fun i => (hdata i).2.2.2.2.2.2.2.1)
    (fun i => (hdata i).2.2.2.2.2.2.2.2) (fun i => (hdata i).2.2.2.2.1)
  exact ⟨m, ξ, F, hm, hξ, hcross, hF, hsplit, hjoin, hinter⟩

end Families

section Factors
open NumberField IsDedekindDomain

-- Janusz V.5.6 p162: the actual given fractional ideal, with its finite
-- signed prime-exponent family; no new ideal is chosen in its place.
theorem prime_factor_family
    (K : Type*) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (A : coprimeIdeals K m) :
    ∃ (r : ℕ) (p : Fin r → HeightOneSpectrum (𝓞 K)) (e : Fin r → ℤ),
      (∀ i, (p i).asIdeal ⊔ m = ⊤) ∧
      (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = ∏ i, primeIdealUnit K (p i) ^ e i := by
  classical
  let a := idealExponentVector K A
  let s := a.support
  let p : Fin s.card → HeightOneSpectrum (𝓞 K) := fun i => (s.equivFin.symm i).val
  let e : Fin s.card → ℤ := fun i => a (p i)
  refine ⟨s.card, p, e, ?_, ?_⟩
  · intro i
    have hne : a (p i) ≠ 0 := Finsupp.mem_support_iff.mp (s.equivFin.symm i).property
    have hnot : ¬ m ≤ (p i).asIdeal := by
      intro hm
      apply hne
      exact (idealExponentVector_apply K A (p i)).trans
        ((mem_coprimeIdeals_iff_count_eq_zero K m A).mp A.property (p i) hm)
    exact codisjoint_iff.mp
      ((Ideal.isMaximal_def.mp (inferInstance : (p i).asIdeal.IsMaximal)).not_le_iff_codisjoint.mp
        hnot)
  · have hprod : (∏ i, primeIdealUnit K (p i) ^ e i) =
        ∏ v : s, primeIdealUnit K v.val ^ a v.val :=
      Fintype.prod_equiv s.equivFin.symm _ _ (fun _ => rfl)
    rw [hprod, Finset.prod_coe_sort s (fun v => primeIdealUnit K v ^ a v)]
    exact (exponentIdealProduct_idealExponentVector K A).symm

-- At any common deeper modulus, the same primes represented by the supplied
-- good ideals reconstruct A through the actual subgroup inclusion.
theorem reconstruct_factor_family (K : Type*) [Field K] [NumberField K]
    (m t : Ideal (𝓞 K)) (htm : t ≤ m) (A : coprimeIdeals K m)
    (r : ℕ) (p : Fin r → HeightOneSpectrum (𝓞 K)) (e : Fin r → ℤ)
    (hA : (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = ∏ i, primeIdealUnit K (p i) ^ e i)
    (u : Fin r → coprimeIdeals K t)
    (hu : ∀ i, ((u i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (p i).asIdeal) :
    A = Subgroup.inclusion (coprimeIdeals_mono K htm) (∏ i, u i ^ e i) := by
  have hu' (i : Fin r) : (u i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = primeIdealUnit K (p i) := by
    apply Units.ext
    exact (hu i).trans (primeIdealUnit_coe K (p i)).symm
  apply Subtype.ext
  change (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
    (coprimeIdeals K t).subtype (∏ i, u i ^ e i)
  rw [map_prod]
  simpa only [map_zpow, Subgroup.coe_subtype, hu'] using hA

end Factors

section Restriction
open NumberField IntermediateField Cox.Chebotarev

-- Fix these equivalent presentations before any B or C ideal is selected.
theorem restrict_selected_family
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (M L : IntermediateField K Ω) (hL : L ≤ M)
    (r : ℕ) (F : Fin r → IntermediateField K Ω) (hF : ∀ i, F i ≤ M)
    (n : Fin r → ℕ) (ξ : Fin r → Ω) (hξM : ∀ i, ξ i ∈ M)
    (hξ : ∀ i, IsPrimitiveRoot (ξ i) (n i))
    (q : Fin r → Ideal (𝓞 K))
    (hsplit : ∀ i, q i ∈ splittingIdeals K (F i))
    (hjoin : ∀ i, F i ⊔ adjoin K {ξ i} = L ⊔ adjoin K {ξ i})
    (hinter : (⨆ i, F i) ⊓ L = ⊥) :
    let ξ' : Fin r → M := fun i => ⟨ξ i, hξM i⟩
    let F' : Fin r → IntermediateField K M := fun i => (F i).restrict (hF i)
    (∀ i, IsPrimitiveRoot (ξ' i) (n i)) ∧
      (∀ i, q i ∈ splittingIdeals K (F' i)) ∧
      (∀ i, F' i ⊔ adjoin K {ξ' i} = L.restrict hL ⊔ adjoin K {ξ' i}) ∧
      (⨆ i, F' i) ⊓ L.restrict hL = ⊥ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (hξ i).of_map_of_injective (f := M.val) M.val.injective
  · intro i
    rw [← ArtinAuxiliary.splittingIdeals_algEquiv (restrict_algEquiv (hF i))]
    exact hsplit i
  · intro i
    apply lift_injective M
    simpa only [lift_sup, lift_restrict, lift_adjoin_simple] using hjoin i
  · apply lift_injective M
    rw [lift_inf, lift_restrict, lift_bot]
    change ((⨆ i, (F i).restrict (hF i)).map M.val) ⊓ L = ⊥
    rw [IntermediateField.map_iSup]
    change (⨆ i, lift ((F i).restrict (hF i))) ⊓ L = ⊥
    simpa only [lift_restrict] using hinter

end Restriction

section Transport

variable (K : Type*) [Field K] [NumberField K] (m : Ideal (𝓞 K))
variable (L M : Type*) [Field L] [NumberField L] [Field M] [NumberField M]
variable [Algebra K L] [Algebra K M]

omit [NumberField K] [NumberField L] [NumberField M] in
theorem unramified_transport (e : L ≃ₐ[K] M)
    (hL : IsUnramifiedAway K m L) : IsUnramifiedAway K m M := by
  intro q hq hq0 hqm P hP
  letI := hq
  letI := hP.1
  letI := hP.2
  let eO := RingOfIntegers.mapAlgEquiv e
  have hP' : P.comap eO ∈ q.primesOver (𝓞 L) := ⟨inferInstance, inferInstance⟩
  exact (Ideal.ramificationIdx_comap_eq q eO P).symm.trans (hL q hq hq0 hqm _ hP')

omit [NumberField L] [NumberField M] in
theorem artin_transport (e : L ≃ₐ[K] M)
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L)) (hφ : IsArtinMap K m L φ) :
    IsArtinMap K m M ((e.autCongr.toMonoidHom).comp φ) := by
  intro q hq hq0 hqm u hu P hP x
  letI := hq
  letI := hP.1
  letI := hP.2
  let eO := RingOfIntegers.mapAlgEquiv e
  have hP' : P.comap eO ∈ q.primesOver (𝓞 L) := ⟨inferInstance, inferInstance⟩
  have h := hφ q hq hq0 hqm u hu _ hP' (eO.symm x)
  change eO (RingOfIntegers.mapRingHom (φ u).toRingHom (eO.symm x) -
    eO.symm x ^ q.absNorm) ∈ P at h
  rw [map_sub, map_pow, AlgEquiv.apply_symm_apply] at h
  have hconj : RingOfIntegers.mapRingHom (((e.autCongr.toMonoidHom).comp φ) u).toRingHom x =
      eO (RingOfIntegers.mapRingHom (φ u).toRingHom (eO.symm x)) :=
    RingOfIntegers.ext rfl
  rwa [hconj]

theorem normImage_transport (e : L ≃ₐ[K] M) :
    normImage K m L = normImage K m M := by
  let eO : (𝓞 L) ≃ₐ[𝓞 K] (𝓞 M) := RingOfIntegers.mapAlgEquiv e
  unfold normImage
  apply congrArg Subgroup.closure
  ext u
  constructor
  · rintro ⟨A, hA, hAm, hu⟩
    refine ⟨A.map eO, (Ideal.map_eq_bot_iff_of_injective eO.injective).not.mpr hA,
      ?_, ?_⟩
    · have hmmap : (m.map (algebraMap (𝓞 K) (𝓞 L))).map eO =
          m.map (algebraMap (𝓞 K) (𝓞 M)) := by
        change (m.map (algebraMap (𝓞 K) (𝓞 L))).map eO.toRingHom =
          m.map (algebraMap (𝓞 K) (𝓞 M))
        rw [Ideal.map_map]
        exact congrArg (fun f : (𝓞 K) →+* (𝓞 M) => m.map f)
          eO.toAlgHom.comp_algebraMap
      rw [← hmmap, ← Ideal.map_sup, hAm, Ideal.map_top]
    · simpa only [Ideal.relNorm_map_algEquiv] using hu
  · rintro ⟨A, hA, hAm, hu⟩
    refine ⟨A.map eO.symm,
      (Ideal.map_eq_bot_iff_of_injective eO.symm.injective).not.mpr hA, ?_, ?_⟩
    · have hmmap : (m.map (algebraMap (𝓞 K) (𝓞 M))).map eO.symm =
          m.map (algebraMap (𝓞 K) (𝓞 L)) := by
        change (m.map (algebraMap (𝓞 K) (𝓞 M))).map eO.symm.toRingHom =
          m.map (algebraMap (𝓞 K) (𝓞 L))
        rw [Ideal.map_map]
        exact congrArg (fun f : (𝓞 K) →+* (𝓞 L) => m.map f)
          eO.symm.toAlgHom.comp_algebraMap
      rw [← hmmap, ← Ideal.map_sup, hAm, Ideal.map_top]
    · simpa only [Ideal.relNorm_map_algEquiv] using hu

end Transport

local instance {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] : Infinite R :=
  Module.Free.infinite ℤ R

-- The absolute norm supplies an actual element of the ideal, so Bezout lifts coprimality.
theorem sup_span_natCast_eq_top
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    (q : Ideal R) (n : ℕ) (hcop : q.absNorm.Coprime n) :
    q ⊔ Ideal.span ({(n : R)} : Set R) = ⊤ := by
  obtain ⟨a, b, hab⟩ := hcop.cast (R := R)
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hab]
  apply Ideal.add_mem
  · exact Ideal.mul_mem_left _ _ ((show q ≤ q ⊔ Ideal.span ({(n : R)} : Set R) from le_sup_left)
        (Ideal.absNorm_mem q))
  · exact Ideal.mul_mem_left _ _
      ((show Ideal.span ({(n : R)} : Set R) ≤ q ⊔ Ideal.span ({(n : R)} : Set R) from
        le_sup_right) (Ideal.subset_span (Set.mem_singleton (n : R))))

-- Janusz V.5.6 pp163–164: fix a common modulus before choosing B_F and C_i.
-- One explicit witness handles all avoidance and later local product-modulus inclusions.
theorem exists_common_modulus
    {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    [Finite ι]
    (m : Ideal R) (hm : m ≠ ⊥) (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (q : ι → Ideal R) (hqm : ∀ i, q i ⊔ m = ⊤)
    (hcop : ∀ i j, (q i).absNorm.Coprime (n j)) :
    ∃ t : Ideal R, t ≠ ⊥ ∧ t ≤ m ∧
      (∀ i, t ≤ m * Ideal.span ({(n i : R)} : Set R)) ∧
      ∀ i, q i ⊔ t = ⊤ := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : CharZero R := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective ℤ R)
  let J : ι → Ideal R := fun i => Ideal.span ({(n i : R)} : Set R)
  let t := m * ∏ i, J i
  have hJ (i : ι) : J i ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (hn i).ne')
  have ht : t ≠ ⊥ := mul_ne_zero hm (Finset.prod_ne_zero_iff.mpr (fun i _ => hJ i))
  refine ⟨t, ht, Ideal.mul_le_left, ?_, ?_⟩
  · intro i
    exact Ideal.mul_mono_right
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i)))
  · intro i
    change q i ⊔ m * ∏ j, J j = ⊤
    rw [Ideal.sup_mul_eq_of_coprime_left (hqm i)]
    exact Ideal.sup_prod_eq_top (fun j _ => sup_span_natCast_eq_top (q i) (n j) (hcop i j))

end CyclicReciprocity

end Cox.ClassFieldTheory
