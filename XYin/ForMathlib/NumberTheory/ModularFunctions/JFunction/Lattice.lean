/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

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

namespace ZLattice

variable {A B : Submodule ℤ ℂ}

/-- The Eisenstein sum of weight `n` over a complex additive subgroup. -/
def G (A : Submodule ℤ ℂ) (n : ℕ) : ℂ := ∑' w : A, ((w : ℂ) ^ n)⁻¹

/-- The Eisenstein sum of a discrete complex subgroup converges in weights at least three. -/
theorem hasSum_G (A : Submodule ℤ ℂ) [DiscreteTopology A] {n : ℕ} (hn : 3 ≤ n) :
    HasSum (fun w : A ↦ ((w : ℂ) ^ n)⁻¹) (G A n) := by
  have hd : DiscreteTopology (Submodule.span ℤ (A : Set ℂ)) := by
    rw [Submodule.span_eq]
    infer_instance
  have hr := Real.finrank_eq_int_finrank_of_discrete hd
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at hr
  have hle : Module.finrank ℤ A ≤ 2 := by
    rw [← hr, ← Complex.finrank_real_complex]
    exact Submodule.finrank_le _
  apply Summable.hasSum
  apply Summable.of_norm
  simpa [norm_inv, norm_pow, inv_pow] using ZLattice.summable_norm_pow_inv A n (by omega)

/-- Scaling the subgroup and the centre reindexes the inverse power sum. -/
theorem tsum_inv_pow_sub_smul (a : ℂˣ) (h : a • A = B) (x : ℂ) (n : ℕ) :
    (∑' w : B, (((w : ℂ) - a * x) ^ n)⁻¹) =
      ((a : ℂ) ^ n)⁻¹ * ∑' w : A, (((w : ℂ) - x) ^ n)⁻¹ := by
  let e := ((a.mulLeftLinearEquiv ℤ ℂ).ofSubmodules A B h).toEquiv
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  change (((a : ℂ) * (l : ℂ) - a * x) ^ n)⁻¹ = _
  rw [← mul_sub, mul_pow, mul_inv]

/-- The weight-`n` Eisenstein sum depends only on the subgroup, independently of a basis. -/
theorem G_smul (a : ℂˣ) (h : a • A = B) (n : ℕ) : G B n = ((a : ℂ) ^ n)⁻¹ * G A n := by
  simpa [G] using tsum_inv_pow_sub_smul a h 0 n

/-- The lattice discriminant in Cox's normalisation. -/
def discriminant (A : Submodule ℤ ℂ) : ℂ := (60 * G A 4) ^ 3 - 27 * (140 * G A 6) ^ 2

/-- The lattice invariant, with totalised division when the discriminant vanishes. -/
def j (A : Submodule ℤ ℂ) : ℂ := 1728 * (60 * G A 4) ^ 3 / discriminant A

/-- The lattice discriminant has weight twelve, even if the basis changes. -/
lemma discriminant_smul (a : ℂˣ) (h : a • A = B) :
    discriminant B = ((a : ℂ) ^ 12)⁻¹ * discriminant A := by
  rw [discriminant, discriminant, G_smul a h, G_smul a h]
  ring

/-- Nonzero scaling of the subgroup leaves its invariant unchanged. -/
lemma j_smul (a : ℂˣ) (h : a • A = B) : j B = j A := by
  rw [j, j, discriminant_smul a h, G_smul a h,
    show 1728 * (60 * (((a : ℂ) ^ 4)⁻¹ * G A 4)) ^ 3 =
      ((a : ℂ) ^ 12)⁻¹ * (1728 * (60 * G A 4) ^ 3) by ring]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ a.ne_zero))

end ZLattice

namespace PeriodPair

/-- A monoid acting by injective real-linear maps acts on both coordinates of a period pair. -/
abbrev mulActionOfDistribMulAction (G : Type*) [Monoid G] [DistribMulAction G ℂ]
    [SMulCommClass G ℝ ℂ] [IsLeftCancelSMul G ℂ] : MulAction G PeriodPair :=
  letI : SMul G PeriodPair := ⟨fun a L ↦ ⟨a • L.ω₁, a • L.ω₂, by
    let e := DistribMulAction.toModuleEnd ℝ ℂ a
    convert L.indep.map' e (LinearMap.ker_eq_bot.mpr (IsSMulRegular.all a)) using 1
    ext i
    fin_cases i <;> rfl⟩⟩
  Function.Injective.mulAction (fun L : PeriodPair ↦ (L.ω₁, L.ω₂))
    (fun {x y} h ↦ Eq.mpr (PeriodPair.mk.injEq _ _ x.indep _ _ y.indep) (Prod.mk.inj h))
    (fun _ _ ↦ rfl)

/-- Nonzero complex numbers act on period pairs by scaling both periods. -/
instance : MulAction ℂˣ PeriodPair := mulActionOfDistribMulAction ℂˣ

/-- Scaling a period pair multiplies its first period by the same unit. -/
@[simp] theorem smul_ω₁ (a : ℂˣ) (L : PeriodPair) : (a • L).ω₁ = a * L.ω₁ := rfl

/-- Scaling a period pair multiplies its second period by the same unit. -/
@[simp] theorem smul_ω₂ (a : ℂˣ) (L : PeriodPair) : (a • L).ω₂ = a * L.ω₂ := rfl

/-- Two period pairs are homothetic when one period lattice becomes the other after a
nonzero complex scaling. -/
def Homothetic (L M : PeriodPair) : Prop :=
  ∃ a : ℂˣ, (a • L).lattice = M.lattice

/-- Cox's lattice discriminant `g₂³ - 27 g₃²`. -/
def discriminant (L : PeriodPair) : ℂ := ZLattice.discriminant L.lattice

/-- Cox's lattice invariant `1728 g₂³ / Δ`. -/
def j (L : PeriodPair) : ℂ := ZLattice.j L.lattice

/-- The discriminant in terms of the period pair's Eisenstein invariants. -/
theorem discriminant_eq (L : PeriodPair) : L.discriminant = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := rfl

/-- The lattice invariant in terms of the period pair's invariants. -/
theorem j_eq (L : PeriodPair) : L.j = 1728 * L.g₂ ^ 3 / L.discriminant := rfl

/-- Multiplication by a unit maps a period lattice onto the scaled period lattice. -/
theorem map_lattice_mulLeftLinearEquiv (a : ℂˣ) (L : PeriodPair) :
    L.lattice.map (a.mulLeftLinearEquiv ℤ ℂ : ℂ →ₗ[ℤ] ℂ) = (a • L).lattice := by
  simp [lattice, Submodule.map_span]

/-- Scaling carries the period lattice to its scalar multiple. -/
theorem mem_smul_lattice (L : PeriodPair) {a : ℂˣ} {x : ℂ} :
    x ∈ (a • L).lattice ↔ ∃ y ∈ L.lattice, x = (a : ℂ) * y := by
  rw [← map_lattice_mulLeftLinearEquiv]
  simp [Submodule.mem_map, eq_comm]

/-- Scaling by a unit, restricted to the corresponding period lattices. -/
def smulLatticeEquiv (a : ℂˣ) (L : PeriodPair) : L.lattice ≃ₗ[ℤ] (a • L).lattice :=
  (a.mulLeftLinearEquiv ℤ ℂ).ofSubmodules L.lattice (a • L).lattice
    (map_lattice_mulLeftLinearEquiv a L)

/-- The lattice equivalence acts by multiplication by the scaling factor. -/
@[simp] theorem coe_smulLatticeEquiv_apply (a : ℂˣ) (L : PeriodPair) (x : L.lattice) :
    ((smulLatticeEquiv a L x : (a • L).lattice) : ℂ) = (a : ℂ) * x :=
  rfl

/-- The inverse lattice equivalence acts by multiplication by the reciprocal. -/
@[simp] theorem coe_smulLatticeEquiv_symm_apply
    (a : ℂˣ) (L : PeriodPair) (x : (a • L).lattice) :
    (((smulLatticeEquiv a L).symm x : L.lattice) : ℂ) =
      (a : ℂ)⁻¹ * x := by
  rw [smulLatticeEquiv, LinearEquiv.ofSubmodules_symm_apply]
  simpa using Units.symm_mulLeftLinearEquiv_apply ℤ a (x : ℂ)

/-- Eisenstein sums have weight `n` under scaling. -/
theorem G_smul (L : PeriodPair) (a : ℂˣ) (n : ℕ) : (a • L).G n = ((a : ℂ) ^ n)⁻¹ * L.G n :=
  ZLattice.G_smul a (map_lattice_mulLeftLinearEquiv a L) n

/-- Weight four scaling allows an arbitrary basis of the target lattice. -/
theorem g₂_eq_of_smul_lattice_eq {L M : PeriodPair} (a : ℂˣ) (h : a • L.lattice = M.lattice) :
    M.g₂ = ((a : ℂ) ^ 4)⁻¹ * L.g₂ :=
  (congrArg (60 * ·) (ZLattice.G_smul a h 4)).trans (mul_left_comm _ _ _)

/-- Weight six scaling allows an arbitrary basis of the target lattice. -/
theorem g₃_eq_of_smul_lattice_eq {L M : PeriodPair} (a : ℂˣ) (h : a • L.lattice = M.lattice) :
    M.g₃ = ((a : ℂ) ^ 6)⁻¹ * L.g₃ :=
  (congrArg (140 * ·) (ZLattice.G_smul a h 6)).trans (mul_left_comm _ _ _)

/-- The invariant `g₂` has weight four under scaling. -/
theorem g₂_smul (L : PeriodPair) (a : ℂˣ) : (a • L).g₂ = ((a : ℂ) ^ 4)⁻¹ * L.g₂ :=
  g₂_eq_of_smul_lattice_eq a (map_lattice_mulLeftLinearEquiv a L)

/-- The invariant `g₃` has weight six under scaling. -/
theorem g₃_smul (L : PeriodPair) (a : ℂˣ) : (a • L).g₃ = ((a : ℂ) ^ 6)⁻¹ * L.g₃ :=
  g₃_eq_of_smul_lattice_eq a (map_lattice_mulLeftLinearEquiv a L)

/-- The lattice discriminant has weight twelve under scaling. -/
theorem discriminant_smul (L : PeriodPair) (a : ℂˣ) :
    (a • L).discriminant = ((a : ℂ) ^ 12)⁻¹ * L.discriminant :=
  ZLattice.discriminant_smul a (map_lattice_mulLeftLinearEquiv a L)

/-- Cox Theorem 10.9, easy direction. -/
theorem j_eq_of_homothetic {L M : PeriodPair} (h : L.Homothetic M) : L.j = M.j := by
  obtain ⟨a, ha⟩ := h
  exact (ZLattice.j_smul a ((map_lattice_mulLeftLinearEquiv a L).trans ha)).symm

/-- The lattice `j`-invariant is homothety-invariant. -/
theorem j_smul (L : PeriodPair) (a : ℂˣ) : (a • L).j = L.j :=
  ZLattice.j_smul a (map_lattice_mulLeftLinearEquiv a L)

/-- The lattice `j`-invariant is independent of the chosen ordered period basis. -/
theorem j_congr {L M : PeriodPair} (h : L.lattice = M.lattice) : L.j = M.j :=
  congrArg ZLattice.j h

end PeriodPair

/-- The normalized period pair `[1, τ]`. -/
def UpperHalfPlane.periodPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := (LinearIndependent.pair_iff' one_ne_zero).mpr fun a h ↦
    τ.im_ne_zero <| congrArg Complex.im
      (h.symm.trans (Algebra.algebraMap_eq_smul_one (A := ℂ) a).symm)

/-- The lattice sum for an arbitrary first period in terms of the normalised Eisenstein series. -/
theorem PeriodPair.G_eq_E_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) {k : ℕ} (hk : 3 ≤ k) :
    L.G k = (L.ω₁ ^ k)⁻¹ * (2 * riemannZeta k * ModularForm.E hk τ) := by
  have he : 2 * riemannZeta k * ModularForm.E hk τ =
      ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ]
    change 2 * riemannZeta k * ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ) = _
    ring
  rw [he, ← tsum_mul_left, PeriodPair.G,
    ← (((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans
    L.latticeEquivProd.toEquiv.symm).tsum_eq
    (f := fun l : L.lattice ↦ ((l : ℂ) ^ k)⁻¹)]
  refine tsum_congr fun v ↦ ?_
  change ((L.latticeEquivProd.symm (v 1, v 0)).1 ^ k)⁻¹ = _
  rw [PeriodPair.latticeEquiv_symm_apply, hω]
  simp only [eisSummand, zpow_neg, zpow_natCast]
  rw [← mul_inv, ← mul_pow]
  congr 2
  ring

/-- The weight-four comparison for an arbitrary first period. -/
theorem PeriodPair.g₂_eq_E₄_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) :
    L.g₂ = (L.ω₁ ^ 4)⁻¹ * (4 * (π : ℂ) ^ 4 / 3 * E₄ τ) := by
  rw [PeriodPair.g₂, L.G_eq_E_of_period_ratio τ hω (by decide)]
  norm_num [riemannZeta_four, E₄]
  ring

private lemma riemannZeta_six_aux : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel, Nat.factorial] at h
  rw [h]
  ring

/-- The weight-six comparison for an arbitrary first period. -/
theorem PeriodPair.g₃_eq_E₆_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) :
    L.g₃ = (L.ω₁ ^ 6)⁻¹ * (8 * (π : ℂ) ^ 6 / 27 * E₆ τ) := by
  rw [PeriodPair.g₃, L.G_eq_E_of_period_ratio τ hω (by decide)]
  norm_num [riemannZeta_six_aux, E₆]
  ring

/-- The discriminant of a period pair in terms of its period ratio and the modular discriminant. -/
theorem PeriodPair.discriminant_eq_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) :
    L.discriminant = (2 * (π : ℂ) / L.ω₁) ^ 12 * ModularForm.discriminant τ := by
  rw [L.discriminant_eq, L.g₂_eq_E₄_of_period_ratio τ hω, L.g₃_eq_E₆_of_period_ratio τ hω,
    discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_mul_inv (2 * (π : ℂ))]
  ring

private lemma period_scale_ne_zero (L : PeriodPair) : (2 * (π : ℂ) / L.ω₁) ^ 12 ≠ 0 := by
  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  exact pow_ne_zero _ (div_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hω)

/-- The invariant of any period pair with ratio `τ ∈ ℍ` is the analytic modular invariant. -/
theorem PeriodPair.j_eq_of_period_ratio (L : PeriodPair) (τ : ℍ)
    (hω : L.ω₂ = τ * L.ω₁) : L.j = _root_.j τ := by
  have hn : 1728 * L.g₂ ^ 3 = (2 * (π : ℂ) / L.ω₁) ^ 12 * E₄ τ ^ 3 := by
    rw [L.g₂_eq_E₄_of_period_ratio τ hω, div_eq_mul_inv (2 * (π : ℂ))]
    ring
  rw [L.j_eq, L.discriminant_eq_of_period_ratio τ hω, hn,
    mul_div_mul_left _ _ (period_scale_ne_zero L)]
  rfl

/-- The lattice Eisenstein invariant `g₂([1,τ])` in terms of the normalized `E₄`. -/
theorem periodPair_g₂_eq_E₄ (τ : ℍ) :
    (UpperHalfPlane.periodPair τ).g₂ = 4 * (π : ℂ) ^ 4 / 3 * E₄ τ := by
  simpa [UpperHalfPlane.periodPair] using
    τ.periodPair.g₂_eq_E₄_of_period_ratio τ (mul_one (τ : ℂ)).symm

/-- The lattice Eisenstein invariant `g₃([1,τ])` in terms of the normalized `E₆`. -/
theorem periodPair_g₃_eq_E₆ (τ : ℍ) :
    (UpperHalfPlane.periodPair τ).g₃ = 8 * (π : ℂ) ^ 6 / 27 * E₆ τ := by
  simpa [UpperHalfPlane.periodPair] using
    τ.periodPair.g₃_eq_E₆_of_period_ratio τ (mul_one (τ : ℂ)).symm

/-- The analytic modular `j` agrees with the lattice invariant of `[1,τ]`. -/
theorem j_eq_periodPair_j (τ : ℍ) : j τ = (UpperHalfPlane.periodPair τ).j :=
  (τ.periodPair.j_eq_of_period_ratio τ (mul_one (τ : ℂ)).symm).symm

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
  exact ⟨τ, a, ha, (ZLattice.j_smul a ha).symm.trans (j_eq_periodPair_j τ).symm⟩

/-- The normalised period pair is homothetic to the original pair and has the same j-value. -/
theorem exists_homothetic_periodPair_and_j_eq (L : PeriodPair) :
    ∃ τ : ℍ, L.Homothetic τ.periodPair ∧ L.j = j τ := by
  obtain ⟨τ, a, ha, hj⟩ := ZLattice.exists_smul_eq_span_one_and_j_eq L.lattice
  exact ⟨τ, ⟨a, (PeriodPair.map_lattice_mulLeftLinearEquiv a L).symm.trans ha⟩, hj⟩

/-- Every full complex lattice has nonzero discriminant. -/
theorem ZLattice.discriminant_ne_zero (A : Submodule ℤ ℂ) [DiscreteTopology A] [IsZLattice ℝ A] :
    ZLattice.discriminant A ≠ 0 := by
  obtain ⟨τ, a, ha⟩ := IsZLattice.exists_smul_eq_span_one A
  change a • A = τ.periodPair.lattice at ha
  apply right_ne_zero_of_mul (a := ((a : ℂ) ^ 12)⁻¹)
  rw [← ZLattice.discriminant_smul a ha]
  change τ.periodPair.discriminant ≠ 0
  rw [τ.periodPair.discriminant_eq_of_period_ratio τ (mul_one (τ : ℂ)).symm]
  exact mul_ne_zero (period_scale_ne_zero _) (ModularForm.discriminant_ne_zero τ)

/-- The invariant of a full complex lattice is an analytic modular invariant. -/
theorem ZLattice.exists_j_eq (A : Submodule ℤ ℂ) [DiscreteTopology A] [IsZLattice ℝ A] :
    ∃ τ : ℍ, ZLattice.j A = _root_.j τ := by
  obtain ⟨τ, _, _, hj⟩ := ZLattice.exists_smul_eq_span_one_and_j_eq A
  exact ⟨τ, hj⟩

/-- Cox Proposition 10.7: the discriminant of a complex lattice never vanishes. -/
theorem PeriodPair.discriminant_ne_zero (L : PeriodPair) : L.discriminant ≠ 0 :=
  ZLattice.discriminant_ne_zero L.lattice
