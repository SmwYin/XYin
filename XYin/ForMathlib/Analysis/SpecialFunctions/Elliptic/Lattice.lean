/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.GroupTheory.GroupAction.Defs

public import XYin.ForMathlib.Algebra.Module.ZLattice.Summable
public import XYin.ForMathlib.Topology.Algebra.InfiniteSum.Scaling

/-!
# Eisenstein sums and invariants of complex lattices

The discriminant and the `j`-invariant are defined on additive subgroups of the complex
plane. Scaling laws for the totalised sums hold without any discreteness assumption.
The corresponding formulas for period pairs depend only on the underlying subgroup.
-/

open scoped Pointwise

@[expose] public noncomputable section

namespace ZLattice

variable {A B : Submodule ℤ ℂ}

/-- The Eisenstein sum of weight `n` over a complex additive subgroup. -/
def G (A : Submodule ℤ ℂ) (n : ℕ) : ℂ := ∑' w : A, ((w : ℂ) ^ n)⁻¹

/-- The Eisenstein sum of a discrete complex subgroup converges in weights at least three. -/
theorem hasSum_G (A : Submodule ℤ ℂ) [DiscreteTopology A] {n : ℕ} (hn : 3 ≤ n) :
    HasSum (fun w : A ↦ ((w : ℂ) ^ n)⁻¹) (G A n) := by
  have h := finrank_le_real_finrank A
  rw [Complex.finrank_real_complex] at h
  apply Summable.hasSum
  simpa using summable_inv_pow_sub A (n := n) (by omega) 0

/-- Scaling the subgroup and the centre reindexes the inverse power sum. -/
theorem tsum_inv_pow_sub_smul (a : ℂˣ) (h : a • A = B) (x : ℂ) (n : ℕ) :
    (∑' w : B, (((w : ℂ) - a * x) ^ n)⁻¹) =
      ((a : ℂ) ^ n)⁻¹ * ∑' w : A, (((w : ℂ) - x) ^ n)⁻¹ := by
  subst B
  simpa only [zpow_neg, zpow_natCast] using! tsum_zpow_sub_smul (A : Set ℂ) a x (-(n : ℤ))

/-- The weight-`n` Eisenstein sum depends only on the subgroup, independently of a basis. -/
theorem G_smul (a : ℂˣ) (h : a • A = B) (n : ℕ) : G B n = ((a : ℂ) ^ n)⁻¹ * G A n :=
  Submodule.tsum_inv_pow_smul a h n

/-- Scaling by zero also gives the weight formula in strictly positive weights. -/
theorem G_smul_complex (a : ℂ) (A : Submodule ℤ ℂ) {n : ℕ} (hn : n ≠ 0) :
    G (a • A) n = (a ^ n)⁻¹ * G A n := by
  by_cases ha : a = 0
  · subst a
    have h : ∀ w : ↥((0 : ℂ) • A), (w : ℂ) = 0 := by
      intro w
      obtain ⟨t, _, ht⟩ := w.property
      exact ht.symm.trans (zero_mul _)
    simp [G, h, zero_pow hn]
  exact G_smul (Units.mk0 a ha) (A := A) rfl n

/-- Multiplying a weight-`n` sum by a fixed normalising factor preserves its weight. -/
theorem mul_G_smul (a : ℂˣ) (h : a • A = B) (n : ℕ) (c : ℂ) :
    c * G B n = ((a : ℂ) ^ n)⁻¹ * (c * G A n) := by
  rw [G_smul a h, mul_left_comm]

/-- The lattice discriminant in Cox's normalisation. -/
def discriminant (A : Submodule ℤ ℂ) : ℂ := (60 * G A 4) ^ 3 - 27 * (140 * G A 6) ^ 2

/-- The lattice invariant, with totalised division when the discriminant vanishes. -/
def j (A : Submodule ℤ ℂ) : ℂ := 1728 * (60 * G A 4) ^ 3 / discriminant A

/-- The lattice discriminant has weight twelve for all complex scalars, including zero. -/
lemma discriminant_smul_complex (a : ℂ) (A : Submodule ℤ ℂ) :
    discriminant (a • A) = (a ^ 12)⁻¹ * discriminant A := by
  rw [discriminant, discriminant, G_smul_complex a A (by decide), G_smul_complex a A (by decide)]
  ring

/-- The lattice discriminant has weight twelve, even if the basis changes. -/
lemma discriminant_smul (a : ℂˣ) (h : a • A = B) :
    discriminant B = ((a : ℂ) ^ 12)⁻¹ * discriminant A := by
  subst B
  exact discriminant_smul_complex (a : ℂ) A

/-- Nonzero scaling of the subgroup leaves its invariant unchanged. -/
lemma j_smul (a : ℂˣ) (h : a • A = B) : j B = j A := by
  rw [j, j, discriminant_smul a h, G_smul a h,
    show 1728 * (60 * (((a : ℂ) ^ 4)⁻¹ * G A 4)) ^ 3 =
      ((a : ℂ) ^ 12)⁻¹ * (1728 * (60 * G A 4) ^ 3) by ring]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ a.ne_zero))

/-- The lattice invariant is constant on each orbit of nonzero complex scalings. -/
theorem j_eq_of_orbitRel (h : MulAction.orbitRel ℂˣ (Submodule ℤ ℂ) A B) : j A = j B := by
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  exact j_smul a ha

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

/-- Homothety of period pairs is orbit membership for the underlying lattices. -/
theorem homothetic_iff_mem_orbit {L M : PeriodPair} :
    L.Homothetic M ↔ M.lattice ∈ MulAction.orbit ℂˣ L.lattice := by
  rw [Homothetic, MulAction.mem_orbit_iff]
  exact exists_congr fun a ↦ by rw [← map_lattice_mulLeftLinearEquiv]; rfl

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
  ZLattice.mul_G_smul a h 4 60

/-- Weight six scaling allows an arbitrary basis of the target lattice. -/
theorem g₃_eq_of_smul_lattice_eq {L M : PeriodPair} (a : ℂˣ) (h : a • L.lattice = M.lattice) :
    M.g₃ = ((a : ℂ) ^ 6)⁻¹ * L.g₃ :=
  ZLattice.mul_G_smul a h 6 140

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
theorem j_eq_of_homothetic {L M : PeriodPair} (h : L.Homothetic M) : L.j = M.j :=
  (ZLattice.j_eq_of_orbitRel (MulAction.orbitRel_apply.mpr (homothetic_iff_mem_orbit.mp h))).symm

/-- The lattice `j`-invariant is homothety-invariant. -/
theorem j_smul (L : PeriodPair) (a : ℂˣ) : (a • L).j = L.j :=
  ZLattice.j_smul a (map_lattice_mulLeftLinearEquiv a L)

/-- The lattice `j`-invariant is independent of the chosen ordered period basis. -/
theorem j_congr {L M : PeriodPair} (h : L.lattice = M.lattice) : L.j = M.j :=
  congrArg ZLattice.j h

end PeriodPair
