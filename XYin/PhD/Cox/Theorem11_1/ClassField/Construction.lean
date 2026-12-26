/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import XYin.PhD.Cox.Theorem11_1.ClassField.Artin.Auxiliary.Core
import XYin.PhD.Cox.Theorem11_1.ClassField.Construction.AuxiliaryFamily
import XYin.PhD.Cox.Theorem11_1.ClassField.Construction.NormRay
import XYin.PhD.Cox.Theorem11_1.ClassField.Cyclic
import XYin.PhD.Cox.Theorem11_1.ClassField.Cyclic.Quotients
import XYin.PhD.Cox.Theorem11_1.ClassField.ExtensionEquiv
import XYin.PhD.Cox.Theorem11_1.ClassField.Kummer
import XYin.PhD.Cox.Theorem11_1.ClassField.Local.Power

/-!
# Artin reciprocity over totally complex number fields

We combine the auxiliary families with the norm-ray criterion to prove cyclic
reciprocity. The cyclic quotients give the abelian result `artin_reciprocity`
used in the class-field construction (Janusz V.5–V.9).
-/

open NumberField IsDedekindDomain
open NumberField.InfinitePlace
open scoped nonZeroDivisors BigOperators

noncomputable section

namespace Cox.ClassFieldTheory

variable (K : Type*) [Field K] [NumberField K]

open IntermediateField Cox.Chebotarev in
/-- Source: Janusz, Algebraic Number Fields (1973), V.5.6, printed162–164/PDF173–175. -/
theorem cyclic_artin_ker_le_normRay
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [IsGalois K L] [IsCyclic Gal(L/K)]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hU : IsUnramifiedAway K m L)
    (φ : coprimeIdeals K m →* Gal(L/K)) (hφ : IsArtinMap K m L φ) :
    φ.ker ≤ normRaySubgroup K m L := by
  classical
  intro A hA
  obtain ⟨r, p, e, hpm, hfactor⟩ := CyclicReciprocity.prime_factor_family K m A
  let q : Fin r → Ideal (𝓞 K) := fun i => (p i).asIdeal
  have hq0 : ∀ i, q i ≠ ⊥ := fun i => (p i).ne_bot
  letI : ∀ i, (q i).IsPrime := fun i => (p i).isPrime
  have hqU (i : Fin r) : UnramifiedIn K L (q i) :=
    ArtinAuxiliary.unramifiedIn_of_ramificationIdx_eq_one K L (q i) (hq0 i)
      (hU (q i) inferInstance (hq0 i) (hpm i))
  obtain ⟨σ, hσ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Gal(L/K))
  obtain ⟨n, ξ, Fi, hn, hξ, hcross, hFi, hsplit, hjoin, hinter⟩ :=
    CyclicReciprocity.selected_root_field_family K L r σ hσ q hq0 hqU
  let M := L ⊔ ⨆ i, adjoin K {ξ i}
  have hM := CyclicReciprocity.common_ambient K L r n ξ hn hξ
  letI : NumberField M := hM.1
  letI : IsAbelianGalois K M := hM.2
  have hL : L ≤ M := le_sup_left
  have hξM (i : Fin r) : ξ i ∈ M :=
    (le_sup_of_le_right (le_iSup (fun j => adjoin K {ξ j}) i))
      (subset_adjoin K {ξ i} (Set.mem_singleton _))
  let ξ' : Fin r → M := fun i => ⟨ξ i, hξM i⟩
  let Fi' : Fin r → IntermediateField K M := fun i => (Fi i).restrict (hFi i)
  let L' : IntermediateField K M := L.restrict hL
  let F' : IntermediateField K M := ⨆ i, Fi' i
  obtain ⟨hξ', hsplit', hjoin', hinter'⟩ := CyclicReciprocity.restrict_selected_family
    K (AlgebraicClosure K) M L hL r Fi hFi n ξ hξM hξ q hsplit hjoin hinter
  let eqL : L ≃ₐ[K] L' := restrict_algEquiv hL
  let φ' : coprimeIdeals K m →* Gal(L'/K) := eqL.autCongr.toMonoidHom.comp φ
  have hφ' : IsArtinMap K m L' φ' := CyclicReciprocity.artin_transport K m L L' eqL φ hφ
  have hU' : IsUnramifiedAway K m L' := CyclicReciprocity.unramified_transport K m L L' eqL hU
  have hA' : A ∈ φ'.ker := by
    change eqL.autCongr (φ A) = 1
    change φ A = 1 at hA
    rw [hA, map_one]
  let σ' : Gal(L'/K) := eqL.autCongr σ
  have hσ' : Subgroup.zpowers σ' = ⊤ := by
    change Subgroup.zpowers (eqL.autCongr.toMonoidHom σ) = ⊤
    rw [← MonoidHom.map_zpowers, hσ,
      Subgroup.map_top_of_surjective _ eqL.autCongr.surjective]
  obtain ⟨t, ht0, htm, htn, hqt⟩ :=
    CyclicReciprocity.exists_common_modulus m hm n hn q hpm hcross
  have htn' (i : Fin r) : t ≤ Ideal.span ({(n i : 𝓞 K)} : Set (𝓞 K)) :=
    (htn i).trans Ideal.mul_le_right
  choose u hu using fun i => exists_coprimeIdealUnit K t (q i) (hq0 i) (hqt i)
  have hAt : A = Subgroup.inclusion (coprimeIdeals_mono K htm) (∏ i, u i ^ e i) :=
    CyclicReciprocity.reconstruct_factor_family K m t htm A r p e hfactor u hu
  have hmem : A ∈ normRaySubgroup K m L' :=
    cyclic_kernel_element_mem_normRay K M L' F' Fi' rfl hinter' n hn ξ' hξ' hjoin' q hsplit'
      m t ht0 htm htn' hqt u hu e A hAt φ' hφ' hU' hA' σ' hσ'
  have hnorm : normImage K m L = normImage K m L' :=
    CyclicReciprocity.normImage_transport K m L L' eqL
  have hnormRay : normRaySubgroup K m L = normRaySubgroup K m L' :=
    congrArg (fun N : Subgroup (coprimeIdeals K m) => N ⊔ raySubgroup K m) hnorm
  rw [hnormRay]
  exact hmem

namespace CyclicReciprocity

theorem reciprocity_of_embedded
    (K : Type*) [Field K] [NumberField K]
    (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hU : IsUnramifiedAway K m L)
    (hindex : (normRaySubgroup K m L).index = Module.finrank K L)
    (embedded : ∀ (L0 : IntermediateField K (AlgebraicClosure K))
      [NumberField L0] [IsGalois K L0] [IsCyclic (L0 ≃ₐ[K] L0)],
      m ≠ ⊥ → IsUnramifiedAway K m L0 →
      (normRaySubgroup K m L0).index = Module.finrank K L0 →
      IsReciprocityLaw K m L0) :
    IsReciprocityLaw K m L := by
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L0 : IntermediateField K (AlgebraicClosure K) := ι.fieldRange
  let e : L ≃ₐ[K] L0 := AlgEquiv.ofInjectiveField ι
  letI : NumberField L0 := NumberField.of_ringEquiv L L0 e.toRingEquiv
  letI : IsGalois K L0 := IsGalois.of_algEquiv e
  letI : IsCyclic (L0 ≃ₐ[K] L0) :=
    isCyclic_of_surjective e.autCongr e.autCongr.surjective
  have hU0 : IsUnramifiedAway K m L0 := unramified_transport K m L L0 e hU
  have hnorm : normImage K m L = normImage K m L0 :=
    normImage_transport K m L L0 e
  have hnormRay : normRaySubgroup K m L = normRaySubgroup K m L0 :=
    congrArg (fun N : Subgroup (coprimeIdeals K m) => N ⊔ raySubgroup K m) hnorm
  have hindex0 : (normRaySubgroup K m L0).index = Module.finrank K L0 := by
    rw [← hnormRay, hindex]
    exact e.toLinearEquiv.finrank_eq
  obtain ⟨φ0, hφ0, hs0, hray0⟩ := embedded L0 hm hU0 hindex0
  refine ⟨e.symm.autCongr.toMonoidHom.comp φ0,
    artin_transport K m L0 L e.symm φ0 hφ0,
    e.symm.autCongr.surjective.comp hs0, ?_⟩
  intro u hu
  have h0 : φ0 u = 1 := hray0 hu
  change e.symm.autCongr (φ0 u) = 1
  rw [h0, map_one]

theorem reciprocity_of_kernel_le (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Module.Finite (𝓞 K) (𝓞 L)] [IsGalois K L]
    (m : Ideal (𝓞 K))
    (φ : coprimeIdeals K m →* (L ≃ₐ[K] L))
    (hφ : IsArtinMap K m L φ) (hsurj : Function.Surjective φ)
    (hker : φ.ker ≤ normRaySubgroup K m L)
    (hindex : (normRaySubgroup K m L).index = Module.finrank K L) :
    IsReciprocityLaw K m L := by
  have hkerIndex : φ.ker.index = Module.finrank K L := by
    rw [Subgroup.index_ker, φ.range_eq_top_of_surjective hsurj,
      Subgroup.card_top, IsGalois.card_aut_eq_finrank K L]
  have hreverse : normRaySubgroup K m L ≤ φ.ker := by
    by_contra hn
    have hlt : φ.ker < normRaySubgroup K m L := lt_of_le_not_ge hker hn
    have hltIndex := Subgroup.index_strictAnti hlt
    rw [hindex, hkerIndex] at hltIndex
    exact (Nat.lt_irrefl _) hltIndex
  exact ⟨φ, hφ, hsurj,
    (show raySubgroup K m ≤ normRaySubgroup K m L from le_sup_right).trans hreverse⟩

end CyclicReciprocity

section Reciprocity

variable (m : Ideal (𝓞 K)) (L : Type*) [Field L] [NumberField L] [Algebra K L]
variable [Module.Finite (𝓞 K) (𝓞 L)]

/-- Janusz V.5.6: the cyclic reciprocity argument under the fundamental equality. -/
theorem cyclic_reciprocity_of_index_eq [IsTotallyComplex K] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (hm : m ≠ ⊥) (hU : IsUnramifiedAway K m L)
    (hindex : (normRaySubgroup K m L).index = Module.finrank K L) :
    IsReciprocityLaw K m L := by
  apply CyclicReciprocity.reciprocity_of_embedded K L m hm hU hindex
  intro L0 hNF0 hGal0 hCyc0 hm0 hU0 hindex0
  letI : IsAbelianGalois K L0 := IsAbelianGalois.of_isCyclic K L0
  obtain ⟨φ, hφ, hsurj⟩ := exists_artinMap K m L0 hm0 hU0
  have hker : φ.ker ≤ normRaySubgroup K m L0 :=
    cyclic_artin_ker_le_normRay K L0 m hm0 hU0 φ hφ
  exact CyclicReciprocity.reciprocity_of_kernel_le K L0 m φ hφ hsurj hker hindex0

/-- Janusz V.4.3: the cyclic norm index reaches the field degree for sufficiently
divisible finite moduli over a totally complex field. -/
theorem cyclic_norm_index_eventually_eq [IsTotallyComplex K] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ IsUnramifiedAway K m₀ L ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ →
        (normRaySubgroup K m L).index = Module.finrank K L := by
  classical
  obtain ⟨r, hr0, hrU⟩ := exists_unramifiedAway_modulus K L
  have hrfin := Ideal.finite_factors (show r ≠ 0 by rwa [Ideal.zero_eq_bot])
  set S := hrfin.toFinset with hS
  have hU1 : IsUnramifiedAway K (supportModulus K S 1) L := by
    intro q hq hq0 hqm P hP
    refine hrU q hq hq0 ?_ P hP
    by_contra hqr
    have hmax : q.IsMaximal := hq.isMaximal hq0
    have hrq : r ≤ q := le_sup_right.trans (hmax.eq_of_le hqr le_sup_left).symm.le
    let qv : HeightOneSpectrum (𝓞 K) := ⟨q, hq, hq0⟩
    have hqS : qv ∈ S := hrfin.mem_toFinset.mpr (Ideal.dvd_iff_le.mpr hrq)
    have hle : supportModulus K S 1 ≤ q := (supportModulus_le_prime_iff K S 1 one_pos qv).mpr hqS
    rw [sup_eq_left.mpr hle] at hqm
    exact hq.ne_top hqm
  obtain ⟨c, hc⟩ := cyclic_norm_index_supported K L S hU1
  refine ⟨supportModulus K S (max 1 c), supportModulus_ne_bot K S _, ?_, fun m hm hmm₀ => ?_⟩
  · intro q hq hq0 hqm P hP
    exact hU1 q hq hq0
      (eq_top_mono (sup_le_sup_left (supportModulus_antitone K S (le_max_left _ _)) q) hqm) P hP
  · apply le_antisymm (normRaySubgroup_index_le K m L hm)
    rw [← hc (max 1 c) (le_max_right _ _)]
    exact normRaySubgroup_index_mono K L m _ hm (supportModulus_ne_bot K S _) hmm₀

/-- Janusz V.5.7: combine cyclic reciprocal subextensions using finite abelian decomposition. -/
theorem artin_reciprocity [IsTotallyComplex K] [IsAbelianGalois K L] :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ IsUnramifiedAway K m₀ L ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ →
        HasArtinKernel K m L (normRaySubgroup K m L) := by
  classical
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨ι, hι, E, hcyc, hbot⟩ := exists_cyclic_subfields_iInf_fixing_eq_bot K L
  haveI : ∀ i, IsAbelianGalois K (E i) := fun i => IsAbelianGalois.tower_bot K (E i) L
  have hthr : ∀ i, ∃ d : Ideal (𝓞 K), d ≠ ⊥ ∧ IsUnramifiedAway K d (E i) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ d →
        (normRaySubgroup K m (E i)).index = Module.finrank K (E i) := by
    intro i
    haveI := hcyc i
    exact cyclic_norm_index_eventually_eq K (E i)
  choose d hd0 hdU hdidx using hthr
  obtain ⟨r, hr0, hrU⟩ := exists_unramifiedAway_modulus K L
  refine ⟨r * ∏ i, d i, ?_, ?_, fun m hm hmm₀ => ?_⟩
  · rw [Ne, ← Ideal.zero_eq_bot, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists]
    refine ⟨by rwa [Ideal.zero_eq_bot], fun i ⟨_, h⟩ => hd0 i ?_⟩
    rwa [Ideal.zero_eq_bot] at h
  · intro q hq hq0 hqm
    exact hrU q hq hq0 (eq_top_mono (sup_le_sup_left Ideal.mul_le_left q) hqm)
  · have hmr : m ≤ r := hmm₀.trans Ideal.mul_le_left
    have hUm : IsUnramifiedAway K m L := fun q hq hq0 hqm =>
      hrU q hq hq0 (eq_top_mono (sup_le_sup_left hmr q) hqm)
    obtain ⟨φ, hφ, hsurj⟩ := exists_artinMap K m L hm hUm
    have hmd : ∀ i, m ≤ d i := fun i => hmm₀.trans
      (Ideal.mul_le_right.trans (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))))
    have hray : raySubgroup K m ≤ φ.ker := by
      intro u hu
      rw [MonoidHom.mem_ker]
      have hall : φ u ∈ ⨅ i, (E i).fixingSubgroup := by
        rw [Subgroup.mem_iInf]
        intro i
        haveI := hcyc i
        have hUEi := isUnramifiedAway_subfield K m L (E i) hUm
        obtain ⟨ψ, hψ, -, hψray⟩ :=
          cyclic_reciprocity_of_index_eq K m (E i) hm hUEi (hdidx i m hm (hmd i))
        have hres := isArtinMap_restrict K m L (E i) φ hφ
        have heq := isArtinMap_unique K m (E i) hUEi hψ hres
        have h1 : ψ u = 1 := hψray hu
        rw [heq, MonoidHom.comp_apply] at h1
        rw [← IntermediateField.restrictNormalHom_ker]
        exact h1
      rw [hbot] at hall
      exact Subgroup.mem_bot.mp hall
    exact ⟨inferInstance, inferInstance, inferInstance, hUm,
      ⟨φ, hφ, hsurj, artin_ker_eq_normRaySubgroup K m L hm hUm φ hφ hsurj hray⟩⟩

end Reciprocity

end Cox.ClassFieldTheory
