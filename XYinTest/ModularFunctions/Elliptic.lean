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
open scoped MatrixGroups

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

open scoped Pointwise in
example {L M : PeriodPair} (a : ℂˣ) (h : a • L.lattice = M.lattice) (x : ℂ) (n : ℕ) :
    M.sumInvPow (a * x) n = ((a : ℂ) ^ n)⁻¹ * L.sumInvPow x n :=
  ZLattice.tsum_inv_pow_sub_smul a h x n
