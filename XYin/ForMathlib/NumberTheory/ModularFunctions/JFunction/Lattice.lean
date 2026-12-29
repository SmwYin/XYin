/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

public import XYin.ForMathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass.Uniqueness
public import XYin.ForMathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.Basic

/-!
# The lattice discriminant and its analytic j-invariant

We compute the effect of scaling on Eisenstein sums, normalize the periods to `[1, τ]`,
prove that the discriminant never vanishes, and identify the lattice invariant with `j τ`.
The lattice invariant is unchanged by scaling or by a change of basis.
These results underlie the elliptic curve construction and `XYin.PhD.Cox.LatticeJ`.
-/

open EisensteinSeries ModularForm Real UpperHalfPlane

@[expose] public noncomputable section

namespace PeriodPair

/-- Scale both periods by a nonzero complex number. -/
protected def smul (a : ℂˣ) (L : PeriodPair) : PeriodPair where
  ω₁ := a * L.ω₁
  ω₂ := a * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦
      LinearIndependent.pair_iff.mp L.indep s t ?_
    have h : (a : ℂ) * (s • L.ω₁ + t • L.ω₂) = 0 := by
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact hst
    exact (mul_eq_zero.mp h).resolve_left a.ne_zero

/-- Nonzero complex numbers act on period pairs by scaling both periods. -/
instance instSMulUnitsComplex : SMul ℂˣ PeriodPair := ⟨PeriodPair.smul⟩

/-- Scaling a period pair multiplies its first period by the same unit. -/
@[simp] theorem smul_ω₁ (a : ℂˣ) (L : PeriodPair) : (a • L).ω₁ = a * L.ω₁ := rfl

/-- Scaling a period pair multiplies its second period by the same unit. -/
@[simp] theorem smul_ω₂ (a : ℂˣ) (L : PeriodPair) : (a • L).ω₂ = a * L.ω₂ := rfl

/-- Two period pairs are homothetic when one period lattice becomes the other after a
nonzero complex scaling. -/
def Homothetic (L M : PeriodPair) : Prop :=
  ∃ a : ℂˣ, (a • L).lattice = M.lattice

/-- Cox's lattice discriminant `g₂³ - 27 g₃²`. -/
def discriminant (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

/-- Cox's lattice invariant `1728 g₂³ / Δ`. -/
def j (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / L.discriminant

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
theorem G_smul (L : PeriodPair) (a : ℂˣ) (n : ℕ) : (a • L).G n = ((a : ℂ) ^ n)⁻¹ * L.G n := by
  let e := (smulLatticeEquiv a L).toEquiv
  unfold G
  rw [← e.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun l ↦ by simp [e, mul_pow, mul_comm]

/-- The invariant `g₂` has weight four under scaling. -/
theorem g₂_smul (L : PeriodPair) (a : ℂˣ) : (a • L).g₂ = ((a : ℂ) ^ 4)⁻¹ * L.g₂ := by
  rw [g₂, g₂, G_smul, mul_left_comm]

/-- The invariant `g₃` has weight six under scaling. -/
theorem g₃_smul (L : PeriodPair) (a : ℂˣ) : (a • L).g₃ = ((a : ℂ) ^ 6)⁻¹ * L.g₃ := by
  rw [g₃, g₃, G_smul, mul_left_comm]

/-- The lattice discriminant has weight twelve under scaling. -/
theorem discriminant_smul (L : PeriodPair) (a : ℂˣ) :
    (a • L).discriminant = ((a : ℂ) ^ 12)⁻¹ * L.discriminant := by
  simp only [discriminant, g₂_smul, g₃_smul]
  ring

/-- The lattice `j`-invariant is homothety-invariant. -/
theorem j_smul (L : PeriodPair) (a : ℂˣ) : (a • L).j = L.j := by
  have ha : ((a : ℂ) ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ a.ne_zero)
  simp only [j, g₂_smul, discriminant_smul]
  rw [show 1728 * (((a : ℂ) ^ 4)⁻¹ * L.g₂) ^ 3
        = ((a : ℂ) ^ 12)⁻¹ * (1728 * L.g₂ ^ 3) by ring,
    mul_div_mul_left _ _ ha]

/-- The lattice `j`-invariant is independent of the chosen ordered period basis. -/
theorem j_congr {L M : PeriodPair} (h : L.lattice = M.lattice) : L.j = M.j := by
  simp [j, discriminant, g₂_congr h, g₃_congr h]

end PeriodPair

namespace UpperHalfPlane

/-- The normalized period pair `[1, τ]`. -/
noncomputable def periodPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
    have hb_im : b * τ.im = 0 := by
      simpa [Complex.real_smul] using congrArg Complex.im hab
    have hb : b = 0 := (mul_eq_zero.mp hb_im).resolve_right τ.im_ne_zero
    have ha : a = 0 := by
      simpa [Complex.real_smul, hb] using congrArg Complex.re hab
    exact ⟨ha, hb⟩

end UpperHalfPlane

private lemma periodPair_G_eq_aux (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (UpperHalfPlane.periodPair τ).G k = riemannZeta k * eisensteinSeries (N := 1) 0 k τ := by
  rw [← tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ, PeriodPair.G,
    ← (((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans
    (UpperHalfPlane.periodPair τ).latticeEquivProd.toEquiv.symm).tsum_eq
    (f := fun l : (UpperHalfPlane.periodPair τ).lattice ↦ ((l : ℂ) ^ k)⁻¹)]
  refine tsum_congr fun v ↦ ?_
  change (((UpperHalfPlane.periodPair τ).latticeEquivProd.symm (v 1, v 0)).1 ^ k)⁻¹ = _
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp [UpperHalfPlane.periodPair, eisSummand, add_comm]

private lemma riemannZeta_six_aux : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [bernoulli_eq_bernoulli'_of_ne_one, Nat.factorial] at h
  rw [h]
  ring

/-- The lattice Eisenstein invariant `g₂([1,τ])` in terms of the normalized `E₄`. -/
theorem periodPair_g₂_eq_E₄ (τ : ℍ) :
    (UpperHalfPlane.periodPair τ).g₂ = 4 * (π : ℂ) ^ 4 / 3 * E₄ τ := by
  rw [PeriodPair.g₂, periodPair_G_eq_aux τ (by decide)]
  norm_num [riemannZeta_four]
  change _ = 4 * (π : ℂ) ^ 4 / 3 * ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 4 τ)
  ring

/-- The lattice Eisenstein invariant `g₃([1,τ])` in terms of the normalized `E₆`. -/
theorem periodPair_g₃_eq_E₆ (τ : ℍ) :
    (UpperHalfPlane.periodPair τ).g₃ = 8 * (π : ℂ) ^ 6 / 27 * E₆ τ := by
  rw [PeriodPair.g₃, periodPair_G_eq_aux τ (by decide)]
  norm_num [riemannZeta_six_aux]
  change _ = 8 * (π : ℂ) ^ 6 / 27 * ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 6 τ)
  ring

private lemma periodPair_discriminant_eq_aux (τ : ℍ) : (UpperHalfPlane.periodPair τ).discriminant =
      64 * (π : ℂ) ^ 12 / 27 * (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  rw [PeriodPair.discriminant, periodPair_g₂_eq_E₄, periodPair_g₃_eq_E₆]
  ring

/-- The analytic modular `j` agrees with the lattice invariant of `[1,τ]`. -/
theorem j_eq_periodPair_j (τ : ℍ) : j τ = (UpperHalfPlane.periodPair τ).j := by
  rw [j, PeriodPair.j, periodPair_discriminant_eq_aux, periodPair_g₂_eq_E₄,
    discriminant_eq_E₄_cube_sub_E₆_sq]
  have hK : (64 * (π : ℂ) ^ 12 / 27) ≠ 0 := by
    norm_num [Complex.ofReal_ne_zero, Real.pi_ne_zero]
  rw [show 1728 * (4 * (π : ℂ) ^ 4 / 3 * E₄ τ) ^ 3 =
      (64 * (π : ℂ) ^ 12 / 27) * (1728 * E₄ τ ^ 3) by ring,
    mul_div_mul_left _ _ hK, div_div_eq_mul_div]
  ring

/-- Every complex period lattice is homothetic to `[1,τ]` for some `τ ∈ ℍ`. -/
theorem exists_homothetic_periodPair (L : PeriodPair) :
    ∃ τ : ℍ, L.Homothetic (UpperHalfPlane.periodPair τ) := by
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hω₂ : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
  have him : (L.ω₂ / L.ω₁).im ≠ 0 := by
    intro h0
    apply (LinearIndependent.pair_iff' hω₁).mp L.indep (L.ω₂ / L.ω₁).re
    rw [Complex.real_smul, Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h0),
      div_mul_cancel₀ _ hω₁]
  rcases lt_or_gt_of_ne him with hneg | hpos
  · refine ⟨⟨L.ω₁ / L.ω₂, ?_⟩, Units.mk0 L.ω₂⁻¹ (inv_ne_zero hω₂), ?_⟩
    · rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr hneg) (Complex.normSq_pos.mpr (div_ne_zero hω₂ hω₁))
    · simp [PeriodPair.lattice, UpperHalfPlane.periodPair, inv_mul_cancel₀ hω₂,
        div_eq_mul_inv, mul_comm, Set.pair_comm]
  · refine ⟨⟨L.ω₂ / L.ω₁, hpos⟩, Units.mk0 L.ω₁⁻¹ (inv_ne_zero hω₁), ?_⟩
    simp [PeriodPair.lattice, UpperHalfPlane.periodPair, inv_mul_cancel₀ hω₁,
      div_eq_mul_inv, mul_comm]

private lemma E₄_cube_sub_E₆_sq_ne_zero_aux (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h ↦
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

namespace PeriodPair

/-- Cox Proposition 10.7: the discriminant of a complex lattice never vanishes. -/
theorem discriminant_ne_zero (L : PeriodPair) : L.discriminant ≠ 0 := by
  obtain ⟨τ, a, ha⟩ := exists_homothetic_periodPair L
  have hcongr : (a • L).discriminant = (UpperHalfPlane.periodPair τ).discriminant := by
    rw [discriminant, discriminant, g₂_congr ha, g₃_congr ha]
  apply right_ne_zero_of_mul (a := ((a : ℂ) ^ 12)⁻¹)
  rw [← L.discriminant_smul, hcongr, periodPair_discriminant_eq_aux]
  exact mul_ne_zero (by norm_num [Real.pi_ne_zero]) (E₄_cube_sub_E₆_sq_ne_zero_aux τ)

end PeriodPair
