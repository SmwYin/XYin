/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

public import XYin.ForMathlib.NumberTheory.ModularForms.Discriminant.QExpansion
public import XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.Basic
public import XYin.ForMathlib.NumberTheory.ModularFunctions.LaurentQExpansion.Convergence
public import XYin.ForMathlib.RingTheory.PowerSeries.HasCoeffsIn

/-!
# The integral Laurent q-expansion of the modular j-function

This file constructs the regularization `qj = q · j`, proves integrality of its q-expansion,
and identifies the pole and convergent Laurent q-expansion of `j` at infinity.

## Main definitions

* `deltaOverQ`, `qOverDelta`: the unit `Δ / q = ∏ (1 - qⁿ)²⁴` and its inverse.
* `qj`: the regularized function obtained by multiplying `j` by the q-parameter.
* `qjCoeffs`: the integral coefficients of the q-expansion of `qj`.

## Main results

* `qExpansion_discriminant_eq_X_mul`: the q-expansion of `Δ` is `X` times that of `Δ / q`.
* `qj_isIntegralPowerSeries`: the q-expansion of `qj` has integral coefficients.
* `j_poleOrder`: the function `j` has a simple pole at infinity.
* `j_laurentQExpansion_coeff`, `j_laurentQExpansion_isIntegral`: the Laurent coefficients of
  `j` have explicit integer witnesses.
* `hasSum_j_laurentQExpansion`, `j_eq_qjCoeffs_tsum`: the convergent reconstruction of `j`.
* `j_laurentQExpansion_eq_of_hasSum`: the Laurent q-expansion is uniquely determined by its sum.
-/

open Complex Filter ModularForm ModularFormClass UpperHalfPlane MatrixGroups PowerSeries
  SlashInvariantFormClass Real Function IntegralPowerSeries
open scoped Manifold Topology

local notation "𝕢" => Periodic.qParam

@[expose] public noncomputable section

/-- If `f` tends to `a` at `i∞`, then its cusp function takes the value `a` at `q = 0`. -/
lemma cuspFunction_apply_zero_of_tendsto {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {a : ℂ}
    (hf : Tendsto f atImInfty (𝓝 a)) : cuspFunction h f 0 = a := by
  simpa [cuspFunction, Periodic.cuspFunction, comp_def] using
    (hf.comp (tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh))).limUnder_eq

private lemma mdifferentiable_cexp_aux : MDiff (fun τ : ℍ ↦ cexp (2 * π * Complex.I * τ)) :=
  Complex.differentiable_exp.mdifferentiable.comp
    (mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe)

private lemma discriminant_vadd_one_aux (τ : ℍ) : discriminant ((1 : ℝ) +ᵥ τ) = discriminant τ :=
  SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL

/-! ### The unit `Δ / q` -/

/-- The discriminant divided by the q-parameter, expressed as its infinite product. -/
def deltaOverQ : ℍ → ℂ :=
  fun z ↦ ∏' (n : ℕ), (1 - cexp (2 * π * Complex.I * (n + 1) * z)) ^ 24

/-- The infinite product `deltaOverQ` is the discriminant divided by the q-parameter. -/
lemma deltaOverQ_eq_qParam_inv_mul_discriminant :
    deltaOverQ = (fun z ↦ 1 / cexp (2 * π * Complex.I * z) : ℍ → ℂ) * discriminant := by
  funext z
  simp [deltaOverQ, discriminant_eq_q_prod, eta_q_eq_cexp, Periodic.qParam]

/-- The function `deltaOverQ` does not vanish on the upper half-plane. -/
lemma deltaOverQ_ne_zero (z : ℍ) : deltaOverQ z ≠ 0 := by
  simp [deltaOverQ_eq_qParam_inv_mul_discriminant, discriminant_ne_zero]

private lemma deltaOverQ_periodic_aux : Periodic (deltaOverQ ∘ UpperHalfPlane.ofComplex) 1 := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  simp [deltaOverQ_eq_qParam_inv_mul_discriminant, mul_add, Complex.exp_add,
    discriminant_vadd_one_aux]

private lemma deltaOverQ_mdifferentiable_aux : MDiff deltaOverQ := by
  rw [deltaOverQ_eq_qParam_inv_mul_discriminant]
  exact (mdifferentiable_const.div mdifferentiable_cexp_aux fun _ ↦ Complex.exp_ne_zero _).mul
    (ModularFormClass.holo CuspForm.discriminant)

/-- The product `Δ / q` tends to one at infinity. -/
lemma deltaOverQ_tendsto_atImInfty : Tendsto deltaOverQ atImInfty (𝓝 (1 : ℂ)) := by
  simpa only [eta_q_eq_cexp] using! tendsto_atImInfty_tprod_one_sub_eta_q_pow

/-- The cusp function of `deltaOverQ` is analytic at `q = 0`. -/
lemma deltaOverQ_cuspFunction_analyticAt : AnalyticAt ℂ (cuspFunction 1 deltaOverQ) 0 :=
  analyticAt_cuspFunction_zero one_pos deltaOverQ_periodic_aux deltaOverQ_mdifferentiable_aux
    (deltaOverQ_tendsto_atImInfty.isBigO_one ℝ)

/-- The q-expansion of `Δ` is `X` times the q-expansion of `deltaOverQ = Δ / q`. -/
lemma qExpansion_discriminant_eq_X_mul :
    qExpansion 1 discriminant = X * qExpansion 1 deltaOverQ := by
  simpa [deltaOverQ_eq_qParam_inv_mul_discriminant, Periodic.qParam] using
    qExpansion_qpow_mul one_pos deltaOverQ_cuspFunction_analyticAt 1

/-- The q-expansion coefficients of `deltaOverQ` are the shifted coefficients of `Δ`. -/
lemma deltaOverQ_qExpansion_coeff (n : ℕ) :
    (qExpansion 1 deltaOverQ).coeff n = (qExpansion 1 discriminant).coeff (n + 1) := by
  rw [qExpansion_discriminant_eq_X_mul, coeff_succ_X_mul]

/-- The q-expansion of `Δ` with its vanishing constant coefficient removed. -/
def deltaShiftedQSeries : ℍ → ℂ :=
  fun z ↦ ∑' n : ℕ, (qExpansion 1 discriminant).coeff (n + 1) * cexp (2 * π * Complex.I * z) ^ n

/-- The shifted q-series of `Δ` converges to `deltaOverQ` on the upper half-plane. -/
lemma deltaShiftedQSeries_eq_deltaOverQ : deltaShiftedQSeries = deltaOverQ := by
  funext z
  simpa [deltaShiftedQSeries, deltaOverQ_qExpansion_coeff, Periodic.qParam] using
    (hasSum_qExpansion one_pos deltaOverQ_periodic_aux deltaOverQ_mdifferentiable_aux
      (deltaOverQ_tendsto_atImInfty.isBigO_one ℝ) z).tsum_eq

/-- The q-expansion of `deltaOverQ` has integral coefficients (the shifted Ramanujan tau
values). -/
lemma deltaOverQ_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 deltaOverQ) :=
  (isIntegralPowerSeries_iff_coeff _).mpr fun n ↦
    ⟨_, (deltaOverQ_qExpansion_coeff n).trans (ramanujanTau_cast _).symm⟩

/-- The integral power series whose complexification is the q-expansion of `deltaOverQ`. -/
def integralDeltaOverQ : PowerSeries ℤ := toIntegralPowerSeries deltaOverQ_isIntegralPowerSeries

/-- The complexification of `integralDeltaOverQ` recovers the q-expansion of `deltaOverQ`. -/
lemma coeTo_integralDeltaOverQ :
    PowerSeries.map (algebraMap ℤ ℂ) integralDeltaOverQ = qExpansion 1 deltaOverQ :=
  map_toIntegralPowerSeries deltaOverQ_isIntegralPowerSeries

private lemma integralDeltaOverQ_isUnit_aux : IsUnit integralDeltaOverQ := by
  have h := (deltaOverQ_qExpansion_coeff 0).trans discriminant_qExpansion_coeff_one
  have hZ : integralDeltaOverQ.coeff 0 = 1 := by
    exact_mod_cast (coeff_toIntegralPowerSeries_cast deltaOverQ_isIntegralPowerSeries 0).trans h
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hZ]
  exact isUnit_one

/-! ### The regularization `qj = q · j` -/

/-- The reciprocal of `deltaOverQ`, equivalently the q-parameter divided by `Δ`. -/
def qOverDelta : ℍ → ℂ := fun z ↦ 1 / deltaOverQ z

/-- The holomorphic regularization of `j` obtained by multiplying it by the q-parameter. -/
def qj : ℍ → ℂ := (fun z ↦ cexp (2 * π * Complex.I * z) : ℍ → ℂ) * j

/-- `qj τ = q · j τ`, with `q = 𝕢 1 τ = exp (2πiτ)` the q-parameter. -/
lemma qj_apply (τ : ℍ) : qj τ = 𝕢 1 τ * j τ := by
  simp [qj, Periodic.qParam]

/-- The factorization `qj = E₄ ^ 3 * (q / Δ)` of the regularized modular invariant. -/
lemma E₄_pow_three_mul_qOverDelta_eq_qj : E₄ ^ 3 * qOverDelta = qj := by
  funext z
  simp [qOverDelta, deltaOverQ_eq_qParam_inv_mul_discriminant, qj, j, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

/-- The function `qOverDelta` tends to `1` at infinity. -/
lemma qOverDelta_tendsto_atImInfty : Tendsto qOverDelta atImInfty (𝓝 (1 : ℂ)) := by
  simpa only [div_one] using!
    (tendsto_const_nhds (x := (1 : ℂ))).div deltaOverQ_tendsto_atImInfty one_ne_zero

/-- The cusp function of `qOverDelta` is analytic at `q = 0`. -/
lemma qOverDelta_cuspFunction_analyticAt : AnalyticAt ℂ (cuspFunction 1 qOverDelta) 0 :=
  analyticAt_cuspFunction_zero one_pos (deltaOverQ_periodic_aux.comp fun z ↦ 1 / z)
    (mdifferentiable_const.div deltaOverQ_mdifferentiable_aux deltaOverQ_ne_zero)
    (qOverDelta_tendsto_atImInfty.isBigO_one ℝ)

/-- The cusp function of `E₄ ^ 3` is analytic at `q = 0`. -/
lemma E₄_pow_three_cuspFunction_analyticAt : AnalyticAt ℂ (cuspFunction 1 (E₄ ^ 3)) 0 := by
  simpa only [ModularForm.coe_pow] using
    ModularFormClass.analyticAt_cuspFunction_zero (E₄.pow 3) one_pos one_mem_strictPeriods_SL

/-- The q-expansions of `deltaOverQ` and `qOverDelta` are multiplicative inverses. -/
lemma integralDeltaOverQ_mul_qExpansion_qOverDelta :
    PowerSeries.map (algebraMap ℤ ℂ) integralDeltaOverQ * qExpansion 1 qOverDelta = 1 := by
  rw [coeTo_integralDeltaOverQ,
    ← qExpansion_mul deltaOverQ_cuspFunction_analyticAt qOverDelta_cuspFunction_analyticAt]
  have h : deltaOverQ * qOverDelta = 1 := by
    ext z
    simp [qOverDelta, deltaOverQ_ne_zero]
  rw [h, qExpansion_one]

private lemma qOverDelta_isIntegralPowerSeries_aux :
    IsIntegralPowerSeries (qExpansion 1 qOverDelta) := by
  obtain ⟨u, hu⟩ := integralDeltaOverQ_isUnit_aux.exists_left_inv
  refine ⟨u, left_inv_eq_right_inv ?_ integralDeltaOverQ_mul_qExpansion_qOverDelta⟩
  change PowerSeries.map (algebraMap ℤ ℂ) u * _ = 1
  rw [← map_mul, hu, map_one]

/-- The q-expansion of the regularized modular invariant `qj` has integral coefficients. -/
theorem qj_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 qj) := by
  rw [← E₄_pow_three_mul_qOverDelta_eq_qj,
    qExpansion_mul E₄_pow_three_cuspFunction_analyticAt qOverDelta_cuspFunction_analyticAt]
  exact hasCoeffsIn_mul ℤ ℂ E₄_pow_three_isIntegralPowerSeries
    qOverDelta_isIntegralPowerSeries_aux

/-- The integral coefficients of the q-expansion of `qj`. -/
def qjCoeffs : ℕ → ℤ := fun n ↦ (toIntegralPowerSeries qj_isIntegralPowerSeries).coeff n

/-- The integers `qjCoeffs n` are the q-expansion coefficients of `qj`. -/
lemma qjCoeffs_cast (n : ℕ) : ((qjCoeffs n : ℤ) : ℂ) = (qExpansion 1 qj).coeff n :=
  coeff_toIntegralPowerSeries_cast qj_isIntegralPowerSeries n

/-- The complex extension of `qj` is one-periodic. -/
lemma qj_periodic : Periodic (qj ∘ UpperHalfPlane.ofComplex) 1 := by
  simpa [qj, Periodic.qParam] using periodic_comp_ofComplex_qpow_mul j_periodic 1

/-- The regularized modular invariant `qj` is differentiable on the upper half-plane. -/
lemma qj_mdifferentiable : MDiff qj :=
  mdifferentiable_cexp_aux.mul j_mdifferentiable

/-- The complex extension of `qj` is holomorphic on the open upper half-plane. -/
lemma qj_differentiableAt_of_im_pos : ∀ z : ℂ, 0 < Complex.im z →
      DifferentiableAt ℂ (qj ∘ UpperHalfPlane.ofComplex) z := fun z hz ↦
  UpperHalfPlane.mdifferentiableAt_iff.mp (qj_mdifferentiable ⟨z, hz⟩)

/-- Multiplying `j` by the q-parameter removes its simple pole and gives limit one. -/
lemma qj_tendsto_atImInfty : Tendsto qj atImInfty (𝓝 (1 : ℂ)) := by
  rw [← E₄_pow_three_mul_qOverDelta_eq_qj]
  simpa using!
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 3).mul qOverDelta_tendsto_atImInfty

/-- The regularized modular invariant `qj` is bounded at infinity. -/
lemma qj_isBoundedAtImInfty : IsBoundedAtImInfty qj :=
  qj_tendsto_atImInfty.isBigO_one ℝ

/-- The q-expansion of `qj` converges to `qj` at every point of the upper half-plane. -/
lemma hasSum_qExpansion_qj {τ : ℍ} :
    HasSum (fun m : ℕ ↦ (qExpansion 1 qj).coeff m • 𝕢 1 τ ^ m) (qj τ) :=
  UpperHalfPlane.hasSum_qExpansion one_pos qj_periodic qj_mdifferentiable qj_isBoundedAtImInfty τ

/-- The analytic regularization of `j` takes the value one at the cusp. -/
@[simp] lemma qj_cuspFunction_zero : cuspFunction 1 qj 0 = 1 :=
  cuspFunction_apply_zero_of_tendsto one_pos qj_tendsto_atImInfty

/-- The regularized modular invariant `qj` has constant coefficient one. -/
lemma qj_qExpansion_coeff_zero : (qExpansion 1 qj).coeff 0 = 1 := by
  simp [qExpansion_coeff]

/-- The regularized `j`-function `qj` has constant coefficient `1`: at the cusp, `j` has a
simple pole with leading coefficient `1`. -/
lemma qjCoeffs_zero : qjCoeffs 0 = 1 := by
  exact_mod_cast (qjCoeffs_cast 0).trans qj_qExpansion_coeff_zero

/-- The cusp function of `qj` is analytic at `q = 0`. -/
lemma qj_cuspFunction_analyticAt : AnalyticAt ℂ (cuspFunction 1 qj) 0 :=
  analyticAt_cuspFunction_zero one_pos qj_periodic qj_mdifferentiable qj_isBoundedAtImInfty

/-! ### The pole of `j` at infinity -/

/-- The modular invariant `j` has a simple pole at infinity. -/
lemma j_poleOrder : poleOrder 1 j = 1 :=
  poleOrder_eq_of_regularization one_pos (g := qj)
    (funext fun τ ↦ by simp [qj_apply]) qj_cuspFunction_analyticAt (by simp)

/-- The cusp function of `j` is meromorphic at `q = 0`. -/
lemma j_cuspFunction_meromorphicAt : MeromorphicAt (cuspFunction 1 j) (0 : ℂ) :=
  meromorphicAt_cuspFunction_of_poleOrder_ne_zero (by simp [j_poleOrder])

/-- The pole of `j` at infinity is not a removable singularity. -/
lemma j_cuspFunction_not_analyticAt : ¬ AnalyticAt ℂ (cuspFunction 1 j) 0 :=
  fun h ↦ one_ne_zero (j_poleOrder.symm.trans (poleOrder_eq_zero_of_analyticAt h))

/-- Removing the pole of `j` at infinity yields the regularized modular invariant `qj`. -/
lemma j_poleRemoved : poleRemoved 1 j = qj :=
  funext fun τ ↦ by simp [j_poleOrder, qj_apply]

/-- The regularized q-expansion of `j` is the q-expansion of `qj`. -/
lemma j_toQExpansion : toQExpansion 1 j = qExpansion 1 qj :=
  congrArg (qExpansion 1) j_poleRemoved

/-! ### The Laurent q-expansion of `j` -/

/-- The Laurent q-expansion of `j` has no coefficients below degree `-1`. -/
theorem j_laurentQExpansion_coeff_eq_zero_of_lt_neg_one {n : ℤ} (hn : n < -1) :
    (laurentqExpansion 1 j).coeff n = 0 :=
  laurentqExpansion.coeff_eq_zero_of_lt' j_poleOrder hn

/-- From degree `-1` on, the Laurent q-expansion coefficients of `j` are the q-expansion
coefficients of `qj`, shifted by the order `1` of the pole of `j` at infinity. -/
theorem j_laurentQExpansion_coeff_of_neg_one_le {n : ℤ} (hn : -1 ≤ n) :
    (laurentqExpansion 1 j).coeff n = (qExpansion 1 qj).coeff (n + 1).toNat := by
  rw [laurentqExpansion.coeff_of_geq' j_poleOrder hn, j_toQExpansion, Nat.cast_one]

/-- The Laurent q-expansion coefficient of `j` at `n - 1` is the `n`-th q-expansion coefficient
of `qj`. -/
theorem j_laurentQExpansion_coeff_sub_one (n : ℕ) :
    (laurentqExpansion 1 j).coeff ((n : ℤ) - 1) = (qExpansion 1 qj).coeff n := by
  simpa [sub_eq_neg_add, j_toQExpansion] using
    laurentqExpansion.coeff_neg_poleOrder_add' j_poleOrder n

/-- The Laurent q-expansion coefficients of `j`, with explicit integer witnesses: they vanish
below the simple pole at `-1`, and from there on they are the coefficients `qjCoeffs` of the
regularization `qj`, shifted by one. -/
theorem j_laurentQExpansion_coeff (n : ℤ) : (laurentqExpansion 1 j).coeff n =
      ((if n < -1 then 0 else qjCoeffs (n + 1).toNat : ℤ) : ℂ) := by
  rw [laurentqExpansion.coeff_of_qExpansion, j_poleOrder, j_toQExpansion, Nat.cast_one,
    Int.cast_ite, Int.cast_zero, qjCoeffs_cast]

/-- Every Laurent q-expansion coefficient of the modular invariant `j` is an integer. -/
theorem j_laurentQExpansion_isIntegral {n : ℤ} : ∃ m : ℤ, (laurentqExpansion 1 j).coeff n = m :=
  ⟨_, j_laurentQExpansion_coeff n⟩

/-- The Laurent q-expansion of `j`, summed over all integer exponents, converges to `j`. -/
theorem hasSum_j_laurentQExpansion (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (laurentqExpansion 1 j).coeff n * 𝕢 1 τ ^ n) (j τ) :=
  hasSum_laurentqExpansion one_pos j_periodic j_mdifferentiable
    j_cuspFunction_meromorphicAt τ

/-- The integral coefficients of the regularization give the convergent Laurent series of `j`. -/
theorem hasSum_j_qjCoeffs (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (qjCoeffs n : ℂ) * 𝕢 1 τ ^ ((n : ℤ) - 1)) (j τ) := by
  simpa only [j_poleOrder, Nat.cast_one, j_laurentQExpansion_coeff_sub_one, qjCoeffs_cast] using
    hasSum_laurentqExpansion_natCast_sub one_pos j_periodic j_mdifferentiable
      j_cuspFunction_meromorphicAt τ

/-- A convergent Laurent series for `j` is its canonical Laurent q-expansion. -/
theorem j_laurentQExpansion_eq_of_hasSum {L : LaurentSeries ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℤ ↦ L.coeff n * 𝕢 1 τ ^ n) (j τ)) :
    laurentqExpansion 1 j = L :=
  laurentqExpansion_eq_of_hasSum one_pos j_cuspFunction_meromorphicAt hsum

/-- The convergent q-series reconstruction of the modular invariant `j`. -/
theorem j_eq_qjCoeffs_tsum (z : ℍ) : j z = qjCoeffs 0 / cexp (2 * π * Complex.I * z) +
      ∑' n, qjCoeffs (n + 1) * cexp (2 * π * Complex.I * z) ^ n := by
  have hs := hasSum_j_qjCoeffs z
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp [Periodic.qParam, div_eq_mul_inv]

end
