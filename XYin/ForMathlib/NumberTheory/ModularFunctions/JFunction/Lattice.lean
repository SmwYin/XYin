/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

public import XYin.ForMathlib.Analysis.SpecialFunctions.Elliptic.Lattice
public import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.Basic

/-!
# The lattice discriminant and its analytic j-invariant

Scaling an arbitrary `ℤ`-submodule of `ℂ` reindexes its Eisenstein sums. These identities use
totalised sums. For discrete submodules the sums converge in weights at least three. For full
lattices the discriminant is nonzero and the invariant agrees with the analytic `j` at a suitable
point of the upper half-plane.

For a chosen period pair with ratio `τ ∈ ℍ`, we compare the lattice sums with the normalised
Eisenstein series, keeping track of the first period. The pair `[1, τ]` gives the formulas
used in the elliptic curve construction and `XYin.PhD.Cox.LatticeJ`.
-/

open EisensteinSeries ModularForm Real UpperHalfPlane
open scoped Pointwise

@[expose] public noncomputable section

/-- The normalized period pair `[1, τ]`. -/
def UpperHalfPlane.periodPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := (LinearIndependent.pair_iff' one_ne_zero).mpr fun a h ↦
    τ.im_ne_zero <| congrArg Complex.im
      (h.symm.trans (Algebra.algebraMap_eq_smul_one (A := ℂ) a).symm)

/-- The period ratio identifies the lattice as a scaling of the normalised lattice. -/
theorem PeriodPair.smul_lattice_eq_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) : L.ω₁ • τ.periodPair.lattice = L.lattice := by
  simp [PeriodPair.lattice, UpperHalfPlane.periodPair, Submodule.smul_span,
    Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, hω, mul_comm]

/-- The Eisenstein series comparison only requires an equality of scaled subgroups. -/
theorem ZLattice.G_eq_E_of_scaled_lattice (A : Submodule ℤ ℂ) (τ : ℍ) (a : ℂ)
    (h : a • τ.periodPair.lattice = A) {k : ℕ} (hk : 3 ≤ k) :
    G A k = (a ^ k)⁻¹ * (2 * riemannZeta k * ModularForm.E hk τ) := by
  rw [← h, G_smul_complex _ _ (by omega)]
  apply congrArg ((a ^ k)⁻¹ * ·)
  have he : 2 * riemannZeta k * ModularForm.E hk τ =
      ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ]
    change 2 * riemannZeta k * ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ) = _
    ring
  rw [he, G, ← (((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans
    τ.periodPair.latticeEquivProd.toEquiv.symm).tsum_eq
    (f := fun l : τ.periodPair.lattice ↦ ((l : ℂ) ^ k)⁻¹)]
  refine tsum_congr fun v ↦ ?_
  change ((τ.periodPair.latticeEquivProd.symm (v 1, v 0)).1 ^ k)⁻¹ = _
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp only [UpperHalfPlane.periodPair, eisSummand, zpow_neg, zpow_natCast, mul_one, add_comm]

/-- The lattice sum for an arbitrary first period in terms of the normalised Eisenstein series. -/
theorem PeriodPair.G_eq_E_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) {k : ℕ} (hk : 3 ≤ k) :
    L.G k = (L.ω₁ ^ k)⁻¹ * (2 * riemannZeta k * ModularForm.E hk τ) :=
  ZLattice.G_eq_E_of_scaled_lattice L.lattice τ L.ω₁ (L.smul_lattice_eq_of_period_ratio τ hω) hk

/-- The weight-4 invariant depends on the scaled lattice, independently of its basis. -/
theorem PeriodPair.g₂_eq_E₄_of_scaled_lattice (L : PeriodPair) (τ : ℍ) (a : ℂ)
    (h : a • τ.periodPair.lattice = L.lattice) :
    L.g₂ = (a ^ 4)⁻¹ * (4 * (π : ℂ) ^ 4 / 3 * E₄ τ) := by
  change 60 * ZLattice.G L.lattice 4 = _
  rw [ZLattice.G_eq_E_of_scaled_lattice L.lattice τ a h (by decide)]
  norm_num [riemannZeta_four, E₄]
  ring

/-- The weight-four comparison for an arbitrary first period. -/
theorem PeriodPair.g₂_eq_E₄_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) :
    L.g₂ = (L.ω₁ ^ 4)⁻¹ * (4 * (π : ℂ) ^ 4 / 3 * E₄ τ) :=
  L.g₂_eq_E₄_of_scaled_lattice τ L.ω₁ (L.smul_lattice_eq_of_period_ratio τ hω)

private lemma riemannZeta_six_aux : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel, Nat.factorial] at h
  rw [h]
  ring

/-- The weight-6 invariant depends on the scaled lattice, independently of its basis. -/
theorem PeriodPair.g₃_eq_E₆_of_scaled_lattice (L : PeriodPair) (τ : ℍ) (a : ℂ)
    (h : a • τ.periodPair.lattice = L.lattice) :
    L.g₃ = (a ^ 6)⁻¹ * (8 * (π : ℂ) ^ 6 / 27 * E₆ τ) := by
  change 140 * ZLattice.G L.lattice 6 = _
  rw [ZLattice.G_eq_E_of_scaled_lattice L.lattice τ a h (by decide)]
  norm_num [riemannZeta_six_aux, E₆]
  ring

/-- The weight-six comparison for an arbitrary first period. -/
theorem PeriodPair.g₃_eq_E₆_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) :
    L.g₃ = (L.ω₁ ^ 6)⁻¹ * (8 * (π : ℂ) ^ 6 / 27 * E₆ τ) :=
  L.g₃_eq_E₆_of_scaled_lattice τ L.ω₁ (L.smul_lattice_eq_of_period_ratio τ hω)

/-- The lattice Eisenstein invariant `g₂([1,τ])` in terms of the normalized `E₄`. -/
theorem periodPair_g₂_eq_E₄ (τ : ℍ) :
    (UpperHalfPlane.periodPair τ).g₂ = 4 * (π : ℂ) ^ 4 / 3 * E₄ τ := by
  simpa using τ.periodPair.g₂_eq_E₄_of_scaled_lattice τ 1 (one_smul _ _)

/-- The lattice Eisenstein invariant `g₃([1,τ])` in terms of the normalized `E₆`. -/
theorem periodPair_g₃_eq_E₆ (τ : ℍ) :
    (UpperHalfPlane.periodPair τ).g₃ = 8 * (π : ℂ) ^ 6 / 27 * E₆ τ := by
  simpa using τ.periodPair.g₃_eq_E₆_of_scaled_lattice τ 1 (one_smul _ _)

/-- The discriminant of any scaling of the normalised lattice, including the zero scaling. -/
theorem ZLattice.discriminant_eq_of_scaled_lattice (A : Submodule ℤ ℂ) (τ : ℍ) (a : ℂ)
    (h : a • τ.periodPair.lattice = A) :
    discriminant A = (2 * (π : ℂ) / a) ^ 12 * ModularForm.discriminant τ := by
  rw [← h, discriminant_smul_complex]
  change _ * τ.periodPair.discriminant = _
  rw [τ.periodPair.discriminant_eq, periodPair_g₂_eq_E₄, periodPair_g₃_eq_E₆,
    discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_mul_inv]
  ring

/-- The discriminant of a period pair in terms of its period ratio and the modular discriminant. -/
theorem PeriodPair.discriminant_eq_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) :
    L.discriminant = (2 * (π : ℂ) / L.ω₁) ^ 12 * ModularForm.discriminant τ :=
  ZLattice.discriminant_eq_of_scaled_lattice L.lattice τ L.ω₁
    (L.smul_lattice_eq_of_period_ratio τ hω)

/-- The discriminant is nonzero throughout the orbit of a normalised period lattice. -/
theorem ZLattice.discriminant_ne_zero_of_mem_orbit {A : Submodule ℤ ℂ} {τ : ℍ}
    (h : A ∈ MulAction.orbit ℂˣ τ.periodPair.lattice) : discriminant A ≠ 0 := by
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp h
  rw [discriminant_eq_of_scaled_lattice A τ a ha]
  exact mul_ne_zero (by simp) (ModularForm.discriminant_ne_zero τ)

/-- The analytic modular `j` agrees with the lattice invariant of `[1,τ]`. -/
theorem j_eq_periodPair_j (τ : ℍ) : j τ = (UpperHalfPlane.periodPair τ).j := by
  have hn : 1728 * τ.periodPair.g₂ ^ 3 = (2 * (π : ℂ)) ^ 12 * E₄ τ ^ 3 := by
    rw [periodPair_g₂_eq_E₄]
    ring
  have hd : τ.periodPair.discriminant = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
    simpa only [PeriodPair.discriminant, div_one] using
      ZLattice.discriminant_eq_of_scaled_lattice τ.periodPair.lattice τ 1 (one_smul _ _)
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 := by simp
  rw [τ.periodPair.j_eq, hn, hd, mul_div_mul_left _ _ hπ]
  rfl

/-- Every subgroup in the orbit of the normalised period lattice has analytic invariant `j τ`. -/
theorem ZLattice.j_eq_of_mem_orbit {A : Submodule ℤ ℂ} {τ : ℍ}
    (h : A ∈ MulAction.orbit ℂˣ τ.periodPair.lattice) : j A = _root_.j τ :=
  (j_eq_of_orbitRel (MulAction.orbitRel_apply.mpr h)).trans (j_eq_periodPair_j τ).symm

/-- The invariant of any period pair with ratio `τ ∈ ℍ` is the analytic modular invariant. -/
theorem PeriodPair.j_eq_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) : L.j = _root_.j τ := by
  have h₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  exact ZLattice.j_eq_of_mem_orbit (A := L.lattice) (τ := τ)
    (MulAction.mem_orbit_iff.mpr ⟨Units.mk0 _ h₁, L.smul_lattice_eq_of_period_ratio τ hω⟩)

/-- Every full lattice in the complex plane scales to the span of `1` and some `τ ∈ ℍ`. -/
theorem IsZLattice.exists_smul_eq_span_one (M : Submodule ℤ ℂ)
    [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ τ : ℍ, ∃ a : ℂˣ, a • M = Submodule.span ℤ {1, (τ : ℂ)} := by
  let b := Module.finBasisOfFinrankEq ℤ M (n := 2) (by rw [ZLattice.rank ℝ]; simp)
  let v := b.ofZLatticeBasis ℝ
  have e : (v : Fin 2 → ℂ) = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have h : LinearIndependent ℝ ![v 0, v 1] := e ▸ v.linearIndependent
  have hM : Submodule.span ℤ {v 0, v 1} = M := by
    have r : Set.range v = {v 0, v 1} := by
      rw [← Set.image_univ, ← Finset.coe_univ, show (Finset.univ : Finset (Fin 2)) = {0, 1} by rfl]
      simp
    rw [← r]
    exact b.ofZLatticeBasis_span ℝ
  have h₀ := v.ne_zero 0
  have h₁ := v.ne_zero 1
  have him : (v 1 / v 0).im ≠ 0 := by
    intro h0
    apply (LinearIndependent.pair_iff' h₀).mp h (v 1 / v 0).re
    rw [Complex.real_smul, Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h0),
      div_mul_cancel₀ _ h₀]
  rcases lt_or_gt_of_ne him with hneg | hpos
  · refine ⟨⟨v 0 / v 1, ?_⟩, Units.mk0 (v 1)⁻¹ (inv_ne_zero h₁), ?_⟩
    · rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr hneg) (Complex.normSq_pos.mpr (div_ne_zero h₁ h₀))
    · rw [← hM, Units.smul_def, Submodule.smul_span]
      simp [Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, inv_mul_cancel₀ h₁,
        inv_mul_eq_div, Set.pair_comm]
  · refine ⟨⟨v 1 / v 0, hpos⟩, Units.mk0 (v 0)⁻¹ (inv_ne_zero h₀), ?_⟩
    rw [← hM, Units.smul_def, Submodule.smul_span]
    simp [Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, inv_mul_cancel₀ h₀,
      inv_mul_eq_div]

/-- A single parameter normalises a full lattice and realises its analytic j-invariant. -/
theorem ZLattice.exists_smul_eq_span_one_and_j_eq (A : Submodule ℤ ℂ)
    [DiscreteTopology A] [IsZLattice ℝ A] :
    ∃ τ : ℍ, ∃ a : ℂˣ,
      a • A = Submodule.span ℤ {1, (τ : ℂ)} ∧ ZLattice.j A = _root_.j τ := by
  obtain ⟨τ, a, ha⟩ := IsZLattice.exists_smul_eq_span_one A
  exact ⟨τ, a, ha, ZLattice.j_eq_of_mem_orbit (τ := τ)
    (MulAction.mem_orbit_symm.mpr (MulAction.mem_orbit_iff.mpr ⟨a, ha⟩))⟩

/-- The normalised period pair is homothetic to the original pair and has the same j-value. -/
theorem exists_homothetic_periodPair_and_j_eq (L : PeriodPair) :
    ∃ τ : ℍ, L.Homothetic τ.periodPair ∧ L.j = j τ := by
  obtain ⟨τ, a, ha, hj⟩ := ZLattice.exists_smul_eq_span_one_and_j_eq L.lattice
  exact ⟨τ, PeriodPair.homothetic_iff_mem_orbit.mpr (MulAction.mem_orbit_iff.mpr ⟨a, ha⟩), hj⟩

/-- Every full complex lattice has nonzero discriminant. -/
theorem ZLattice.discriminant_ne_zero (A : Submodule ℤ ℂ) [DiscreteTopology A] [IsZLattice ℝ A] :
    ZLattice.discriminant A ≠ 0 := by
  obtain ⟨τ, a, ha⟩ := IsZLattice.exists_smul_eq_span_one A
  exact ZLattice.discriminant_ne_zero_of_mem_orbit (τ := τ)
    (MulAction.mem_orbit_symm.mpr (MulAction.mem_orbit_iff.mpr ⟨a, ha⟩))

/-- The invariant of a full complex lattice is an analytic modular invariant. -/
theorem ZLattice.exists_j_eq (A : Submodule ℤ ℂ) [DiscreteTopology A] [IsZLattice ℝ A] :
    ∃ τ : ℍ, ZLattice.j A = _root_.j τ := by
  obtain ⟨τ, _, _, hj⟩ := ZLattice.exists_smul_eq_span_one_and_j_eq A
  exact ⟨τ, hj⟩

/-- Cox Proposition 10.7: the discriminant of a complex lattice never vanishes. -/
theorem PeriodPair.discriminant_ne_zero (L : PeriodPair) : L.discriminant ≠ 0 :=
  ZLattice.discriminant_ne_zero L.lattice
