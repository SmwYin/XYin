/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

import XYin.ForMathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass.Uniqueness
import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.EllipticCurve
import XYin.ForMathlib.NumberTheory.ModularForms.EllipticPoints

/-! # Signed orders at elliptic points and normalisation of period lattices -/

open ModularForm
open UpperHalfPlane ModularGroup
open scoped MatrixGroups Topology

-- Pointwise invariance suffices, even for a denominator of order other than four or six.
example {f : ℍ → ℂ} {γ : GL (Fin 2) ℝ} {z : ℍ} (hγ : γ.det = 1)
    (hz : γ • z = z) (hr : IsPrimitiveRoot (denom γ z) 5) (hf : (f ∣[(2 : ℤ)] γ) z = f z) :
    f z = 0 :=
  apply_eq_zero_of_isPrimitiveRoot_denom hγ hz hr hf (by decide)

-- At a simple pole the determinant contributes an inverse, independently of the value at z.
open Filter in
example {f : ℍ → ℂ} {k : ℤ} {γ : GL (Fin 2) ℝ} {z : ℍ} {c : ℂ}
    (hc : c ≠ 0) (hp : 0 < γ.val.det) (hz : γ • z = z)
    (hf : ∀ᶠ w in 𝓝[≠] z, f (γ • w) = c * denom γ w ^ k * f w)
    (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) = ((-1 : ℤ) : WithTop ℤ)) :
    c * denom γ z ^ (k - 2) = (γ.val.det : ℂ)⁻¹ := by
  have h := factor_zpow_order_of_eventually_transform hc hp hf hz hm (by rw [ho]; simp)
  rw [ho, WithTop.untop₀_coe, show k + 2 * (-1 : ℤ) = k - 2 by lia, zpow_neg_one] at h
  exact h

-- An infinite-order denominator gives an equality without any finite root certificate.
open Filter in
example {f : ℍ → ℂ} {k : ℤ} {γ : GL (Fin 2) ℝ} {z : ℍ} (hγ : γ.det = 1)
    (hz : γ • z = z) (hr : orderOf (denom γ z) = 0) (hf : (f ∣[k] γ) =ᶠ[𝓝[≠] z] f)
    (hm : MeromorphicAt (f ∘ ofComplex) (z : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    k + 2 * (meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)).untop₀ = 0 := by
  simpa [hr] using orderOf_denom_dvd_weight_add_two_mul_order hγ hz hf hm ho

example {f : ℍ → ℂ} {k : ℤ} (hf : f ∣[k] S = f)
    (hm : MeromorphicAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ) = ((-1 : ℤ) : WithTop ℤ)) :
    4 ∣ k - 2 := by
  have h := four_dvd_weight_add_two_mul_order_I hf hm (by rw [ho]; simp)
  rw [ho, WithTop.untop₀_coe] at h
  lia

example {f : ℍ → ℂ} {k : ℤ} (hf : f ∣[k] (S * T : SL(2, ℤ)) = f)
    (hm : MeromorphicAt (f ∘ ofComplex) (ρ : ℂ))
    (ho : meromorphicOrderAt (f ∘ ofComplex) (ρ : ℂ) = ((-1 : ℤ) : WithTop ℤ)) :
    6 ∣ k - 2 := by
  have h := six_dvd_weight_add_two_mul_order_rho hf hm (by rw [ho]; simp)
  rw [ho, WithTop.untop₀_coe] at h
  lia

-- The order-two correction determines the second derivative, even when g₂ vanishes.
open PeriodPair in
example (L : PeriodPair) :
    (10 : ℂ) * iteratedDeriv 2 ℘[L - (0 : ℂ)] 0 = L.g₂ := by
  have h := L.iteratedDeriv_weierstrassPExcept_recurrence 2
  norm_num at h
  exact h

-- The normalised model inherits both instances and simplifies directly to analytic j.
example (τ : ℍ) : τ.ellipticCurve.IsShortNF := inferInstance
example (τ : ℍ) : τ.ellipticCurve.IsElliptic := inferInstance
example (τ : ℍ) : τ.ellipticCurve.j = j τ := by simp

-- A submonoid of the complex units need not contain inverses.
example (S : Submonoid ℂˣ) : MulAction S PeriodPair :=
  PeriodPair.mulActionOfDistribMulAction S

open scoped Pointwise

-- Rank one permits exponent two, even at a centre in the subgroup.
example (A : Submodule ℤ ℝ) [DiscreteTopology A] (x : A) :
    Summable fun y : A ↦ (((y : ℝ) - x) ^ 2)⁻¹ := by
  have h := ZLattice.finrank_le_real_finrank A
  rw [Module.finrank_self] at h
  exact ZLattice.summable_inv_pow_sub A (by omega) x

-- The translated identity covers positive as well as negative integer powers.
example (s : Set ℝ) (a : ℝˣ) (x : ℝ) :
    (∑' y : ↥(a • s : Set ℝ), ((y : ℝ) - a * x) ^ (3 : ℤ)) =
      (a : ℝ) ^ (3 : ℤ) * ∑' y : s, ((y : ℝ) - x) ^ (3 : ℤ) :=
  tsum_zpow_sub_smul s a x 3

example {L M : PeriodPair} (a : ℂˣ) (h : a • L.lattice = M.lattice) (x : ℂ) (n : ℕ) :
    M.sumInvPow (a * x) n = ((a : ℂ) ^ n)⁻¹ * L.sumInvPow x n :=
  ZLattice.tsum_inv_pow_sub_smul a h x n

-- The zero scaling collapses the lattice and its discriminant.
example (A : Submodule ℤ ℂ) : ZLattice.discriminant ((0 : ℂ) • A) = 0 := by
  rw [ZLattice.discriminant_smul_complex]
  simp

-- Reversing the generators does not require a new period ratio.
example (τ : ℍ) (a : ℂˣ) (L : PeriodPair)
    (h : L.lattice = Submodule.span ℤ {a * (τ : ℂ), (a : ℂ)}) :
    L.discriminant ≠ 0 ∧ L.j = j τ := by
  have ho : L.lattice ∈ MulAction.orbit ℂˣ τ.periodPair.lattice := by
    refine MulAction.mem_orbit_iff.mpr ⟨a, ?_⟩
    rw [h, Units.smul_def, PeriodPair.lattice, Submodule.smul_span]
    simp [UpperHalfPlane.periodPair, Set.smul_set_insert, Set.smul_set_singleton, Set.pair_comm]
  exact ⟨ZLattice.discriminant_ne_zero_of_mem_orbit ho, ZLattice.j_eq_of_mem_orbit ho⟩

-- The centred factor gives a derivative even though the absolute value has a corner at zero.
example : deriv (fun z : ℝ ↦ z * |z|) 0 = 0 := by
  have hg : ContDiffAt ℝ 0 (fun z : ℝ ↦ |z|) 0 :=
    (contDiff_zero.mpr continuous_abs).contDiffAt
  simpa using iteratedDeriv_sub_pow_smul (n := 1) (m := 1) (g := fun z : ℝ ↦ |z|) (x := 0) hg

-- At order one the quadratic term drops out, even with an arbitrary forcing term.
open Filter Topology in
example {f d : ℝ → ℝ} {A B x : ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hd : ContDiffAt ℝ 1 (deriv (deriv f)) x)
    (h : (fun z ↦ (z - x) ^ 2 * deriv (deriv f) z) =ᶠ[𝓝 x]
      fun z ↦ A * ((z - x) ^ 2 * (f z * f z)) + B * f z - d z) :
    B * deriv f x = deriv d x := by
  simpa using iteratedDeriv_of_regularized_quadratic_ode_at (n := 1) hf hd h

-- For f(x) = x² the first integral (f')² = 4f still determines f'' at the critical point.
open Filter Topology in
example : 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) 0 = 4 := by
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℝ), deriv (fun x : ℝ ↦ x ^ 2) z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    simp [hz]
  refine (ContDiffAt.two_mul_deriv_deriv_of_sq_eq (g := fun y ↦ 4 * y)
    (by fun_prop) (by fun_prop) (hne.frequently.filter_mono nhdsWithin_le_nhds) ?_).trans ?_
  · filter_upwards with z
    simp
    ring
  · simp
