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

* `deltaOverQ`, `deltaOverQ⁻¹`: the unit `Δ / q = ∏ (1 - qⁿ)²⁴` and its inverse.
* `qj`: the regularized function obtained by multiplying `j` by the q-parameter.
* `integralJ`: the integral Laurent series of `j`, obtained by shifting the integral lift of `qj`.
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

private lemma discriminant_vadd_one_aux (τ : ℍ) : discriminant ((1 : ℝ) +ᵥ τ) = discriminant τ :=
  SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL

/-! ### The unit `Δ / q` -/

/-- The discriminant divided by the q-parameter, expressed as its infinite product. -/
def deltaOverQ : ℍ → ℂ :=
  fun z ↦ ∏' n : ℕ, (1 - eta_q n z) ^ 24

/-- The infinite product `deltaOverQ` is the discriminant divided by the q-parameter. -/
lemma deltaOverQ_eq_qParam_inv_mul_discriminant :
    deltaOverQ = (fun z ↦ 1 / 𝕢 1 z : ℍ → ℂ) * discriminant := by
  funext z
  simp [deltaOverQ, discriminant_eq_q_prod, eta_q_eq_cexp, Periodic.qParam]

/-- The function `deltaOverQ` does not vanish on the upper half-plane. -/
lemma deltaOverQ_ne_zero (z : ℍ) : deltaOverQ z ≠ 0 := by
  simp [deltaOverQ_eq_qParam_inv_mul_discriminant, discriminant_ne_zero, Periodic.qParam_ne_zero]

private lemma deltaOverQ_periodic_aux : Periodic (deltaOverQ ∘ UpperHalfPlane.ofComplex) 1 := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  simp [deltaOverQ_eq_qParam_inv_mul_discriminant, Periodic.qParam, mul_add, Complex.exp_add,
    discriminant_vadd_one_aux]

private lemma deltaOverQ_mdifferentiable_aux : MDiff deltaOverQ := by
  rw [deltaOverQ_eq_qParam_inv_mul_discriminant]
  exact (mdifferentiable_const.div
    (Periodic.differentiable_qParam.mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe)
    (fun _ ↦ Periodic.qParam_ne_zero _)).mul
    (ModularFormClass.holo CuspForm.discriminant)

/-- The product `Δ / q` tends to one at infinity. -/
lemma deltaOverQ_tendsto_atImInfty : Tendsto deltaOverQ atImInfty (𝓝 (1 : ℂ)) := by
  exact tendsto_atImInfty_tprod_one_sub_eta_q_pow

/-- The cusp function of `deltaOverQ` is analytic at `q = 0`. -/
lemma deltaOverQ_cuspFunction_analyticAt : AnalyticAt ℂ (cuspFunction 1 deltaOverQ) 0 :=
  analyticAt_cuspFunction_zero one_pos deltaOverQ_periodic_aux deltaOverQ_mdifferentiable_aux
    (deltaOverQ_tendsto_atImInfty.isBigO_one ℝ)

/-- The limit of `Δ / q` gives the same cusp value for every positive width. -/
lemma deltaOverQ_cuspFunction_zero_of_pos {h : ℝ} (hh : 0 < h) :
    cuspFunction h deltaOverQ 0 = 1 :=
  cuspFunction_apply_zero_of_tendsto hh deltaOverQ_tendsto_atImInfty

/-- The unit `Δ / q` has value one at the cusp. -/
@[simp] lemma deltaOverQ_cuspFunction_zero : cuspFunction 1 deltaOverQ 0 = 1 :=
  deltaOverQ_cuspFunction_zero_of_pos one_pos

/-- Composing `Δ / q` with a function analytic at one gives an analytic cusp germ. -/
lemma comp_deltaOverQ_cuspFunction_analyticAt {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 1) :
    AnalyticAt ℂ (cuspFunction 1 (φ ∘ deltaOverQ)) 0 := by
  have h : AnalyticAt ℂ φ (cuspFunction 1 deltaOverQ 0) := by simpa using hφ
  exact analyticAt_cuspFunction_comp (h.comp deltaOverQ_cuspFunction_analyticAt)

/-- Every integer power of `Δ / q` is analytic at the cusp. -/
lemma zpow_deltaOverQ_cuspFunction_analyticAt (n : ℤ) :
    AnalyticAt ℂ (cuspFunction 1 (deltaOverQ ^ n)) 0 :=
  comp_deltaOverQ_cuspFunction_analyticAt (φ := fun z ↦ z ^ n)
    (AnalyticAt.zpow (n := n) analyticAt_id one_ne_zero)

/-- The reciprocal of `Δ / q` is analytic at the cusp. -/
lemma inv_deltaOverQ_cuspFunction_analyticAt : AnalyticAt ℂ (cuspFunction 1 deltaOverQ⁻¹) 0 := by
  simpa only [zpow_neg_one] using zpow_deltaOverQ_cuspFunction_analyticAt (-1)

/-- The q-expansion of `Δ` is `X` times the q-expansion of `deltaOverQ = Δ / q`. -/
lemma qExpansion_discriminant_eq_X_mul :
    qExpansion 1 discriminant = X * qExpansion 1 deltaOverQ := by
  simpa [deltaOverQ_eq_qParam_inv_mul_discriminant, Periodic.qParam_ne_zero] using
    qExpansion_qpow_mul one_pos deltaOverQ_cuspFunction_analyticAt 1

/-- The q-expansion coefficients of `deltaOverQ` are the shifted coefficients of `Δ`. -/
lemma deltaOverQ_qExpansion_coeff (n : ℕ) :
    (qExpansion 1 deltaOverQ).coeff n = (qExpansion 1 discriminant).coeff (n + 1) := by
  rw [qExpansion_discriminant_eq_X_mul, coeff_succ_X_mul]

/-- The shifted q-series of `Δ` converges to `deltaOverQ` on the upper half-plane. -/
lemma hasSum_deltaOverQ (z : ℍ) :
    HasSum (fun n : ℕ ↦ (qExpansion 1 discriminant).coeff (n + 1) * 𝕢 1 z ^ n) (deltaOverQ z) := by
  simpa [deltaOverQ_qExpansion_coeff] using
    hasSum_qExpansion one_pos deltaOverQ_periodic_aux deltaOverQ_mdifferentiable_aux
      (deltaOverQ_tendsto_atImInfty.isBigO_one ℝ) z

/-- The q-expansion of `deltaOverQ` has integral coefficients (the shifted Ramanujan tau
values). -/
lemma deltaOverQ_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 deltaOverQ) :=
  (isIntegralPowerSeries_iff_coeff _).mpr fun n ↦
    ⟨_, (deltaOverQ_qExpansion_coeff n).trans (ramanujanTau_cast _).symm⟩

/-- The integral power series whose complexification is the q-expansion of `deltaOverQ`. -/
def integralDeltaOverQ : PowerSeries ℤ := toIntegralPowerSeries deltaOverQ_isIntegralPowerSeries

/-- The complexification of `integralDeltaOverQ` recovers the q-expansion of `deltaOverQ`. -/
lemma map_integralDeltaOverQ :
    PowerSeries.map (algebraMap ℤ ℂ) integralDeltaOverQ = qExpansion 1 deltaOverQ :=
  map_toIntegralPowerSeries deltaOverQ_isIntegralPowerSeries

private lemma integralDeltaOverQ_isUnit_aux : IsUnit integralDeltaOverQ := by
  have h := (deltaOverQ_qExpansion_coeff 0).trans discriminant_qExpansion_coeff_one
  have hZ : integralDeltaOverQ.coeff 0 = 1 := by
    exact_mod_cast (coeff_toIntegralPowerSeries_cast deltaOverQ_isIntegralPowerSeries 0).trans h
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hZ]
  exact isUnit_one

/-! ### The regularization `qj = q · j` -/

/-- The holomorphic regularization of `j` obtained by multiplying it by the q-parameter. -/
def qj : ℍ → ℂ := fun z ↦ 𝕢 1 z * j z

/-- Multiplying by the reciprocal of `Δ / q` cancels the leading q in the denominator. -/
lemma mul_inv_deltaOverQ (f : ℍ → ℂ) :
    f * deltaOverQ⁻¹ = fun z : ℍ ↦ 𝕢 1 z * (f z / discriminant z) := by
  funext z
  simp [deltaOverQ_eq_qParam_inv_mul_discriminant, div_eq_mul_inv, mul_comm, mul_assoc]

/-- The factorization `qj = E₄ ^ 3 * (q / Δ)` of the regularized modular invariant. -/
lemma qj_eq_E₄_pow_three_mul_inv_deltaOverQ : qj = E₄ ^ 3 * deltaOverQ⁻¹ :=
  (mul_inv_deltaOverQ ((E₄ : ℍ → ℂ) ^ 3)).symm

/-- The cusp function of `E₄ ^ n` is analytic at `q = 0`. -/
lemma E₄_pow_cuspFunction_analyticAt (n : ℕ) : AnalyticAt ℂ (cuspFunction 1 (E₄ ^ n)) 0 := by
  simpa only [ModularForm.coe_pow] using
    ModularFormClass.analyticAt_cuspFunction_zero (E₄.pow n) one_pos one_mem_strictPeriods_SL

private lemma inv_deltaOverQ_isIntegralPowerSeries_aux :
    IsIntegralPowerSeries (qExpansion 1 deltaOverQ⁻¹) := by
  obtain ⟨u, hu⟩ := integralDeltaOverQ_isUnit_aux.exists_left_inv
  refine ⟨u, left_inv_eq_right_inv ?_ (qExpansion_mul_inv deltaOverQ_cuspFunction_analyticAt
    (by simp))⟩
  change PowerSeries.map (algebraMap ℤ ℂ) u * _ = 1
  rw [← map_integralDeltaOverQ, ← map_mul, hu, map_one]

/-- The q-expansion of the regularized modular invariant `qj` has integral coefficients. -/
theorem qj_isIntegralPowerSeries : IsIntegralPowerSeries (qExpansion 1 qj) := by
  rw [qj_eq_E₄_pow_three_mul_inv_deltaOverQ,
    qExpansion_mul (E₄_pow_cuspFunction_analyticAt 3) inv_deltaOverQ_cuspFunction_analyticAt,
    ← ModularForm.coe_pow, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  exact PowerSeries.HasCoeffsIn.mul (PowerSeries.HasCoeffsIn.pow E₄_isIntegralPowerSeries 3)
    inv_deltaOverQ_isIntegralPowerSeries_aux

/-- The integral coefficients of the q-expansion of `qj`. -/
def qjCoeffs : ℕ → ℤ := fun n ↦ (toIntegralPowerSeries qj_isIntegralPowerSeries).coeff n

/-- The integers `qjCoeffs n` are the q-expansion coefficients of `qj`. -/
lemma qjCoeffs_cast (n : ℕ) : ((qjCoeffs n : ℤ) : ℂ) = (qExpansion 1 qj).coeff n :=
  coeff_toIntegralPowerSeries_cast qj_isIntegralPowerSeries n

/-- The complex extension of `qj` is one-periodic. -/
lemma qj_periodic : Periodic (qj ∘ UpperHalfPlane.ofComplex) 1 := by
  simpa [qj] using periodic_comp_ofComplex_qpow_mul j_periodic 1

/-- The regularized modular invariant `qj` is differentiable on the upper half-plane. -/
lemma qj_mdifferentiable : MDiff qj :=
  (Periodic.differentiable_qParam.mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe).mul
    j_mdifferentiable

/-- The complex extension of `qj` is holomorphic on the open upper half-plane. -/
lemma qj_differentiableAt_of_im_pos : ∀ z : ℂ, 0 < Complex.im z →
      DifferentiableAt ℂ (qj ∘ UpperHalfPlane.ofComplex) z := fun z hz ↦
  UpperHalfPlane.mdifferentiableAt_iff.mp (qj_mdifferentiable ⟨z, hz⟩)

/-- Multiplying `j` by the q-parameter removes its simple pole and gives limit one. -/
lemma qj_tendsto_atImInfty : Tendsto qj atImInfty (𝓝 (1 : ℂ)) := by
  rw [qj_eq_E₄_pow_three_mul_inv_deltaOverQ]
  simpa using!
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 3).mul
      (deltaOverQ_tendsto_atImInfty.inv₀ one_ne_zero)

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
    (funext fun τ ↦ by simp [qj]) qj_cuspFunction_analyticAt (by simp)

/-- The signed meromorphic order of `j` at the cusp is `-1`. -/
lemma j_cuspFunction_order : meromorphicOrderAt (cuspFunction 1 j) 0 = (-1 : WithTop ℤ) := by
  simpa using (poleOrder_eq_iff one_ne_zero).mp j_poleOrder

/-- The cusp function of `j` is meromorphic at `q = 0`. -/
lemma j_cuspFunction_meromorphicAt : MeromorphicAt (cuspFunction 1 j) (0 : ℂ) :=
  meromorphicAt_cuspFunction_of_poleOrder_ne_zero (by simp [j_poleOrder])

/-- The pole of `j` at infinity is not a removable singularity. -/
lemma j_cuspFunction_not_analyticAt : ¬ AnalyticAt ℂ (cuspFunction 1 j) 0 :=
  fun h ↦ one_ne_zero (j_poleOrder.symm.trans (poleOrder_eq_zero_of_analyticAt h))

/-- Removing the pole of `j` at infinity yields the regularized modular invariant `qj`. -/
lemma j_poleRemoved : poleRemoved 1 j = qj :=
  funext fun τ ↦ by simp [j_poleOrder, qj]

/-- The regularized q-expansion of `j` is the q-expansion of `qj`. -/
lemma j_toQExpansion : toQExpansion 1 j = qExpansion 1 qj :=
  congrArg (qExpansion 1) j_poleRemoved

/-! ### The Laurent q-expansion of `j` -/

/-- The integral Laurent series of `j` is the integral lift of `qj` shifted down by one. -/
def integralJ : LaurentSeries ℤ :=
  HahnSeries.single (-1) 1 * (toIntegralPowerSeries qj_isIntegralPowerSeries : LaurentSeries ℤ)

/-- All coefficients of the integral series, including those below the simple pole. -/
theorem integralJ_coeff (n : ℤ) :
    integralJ.coeff n = if n < -1 then 0 else qjCoeffs (n + 1).toNat := by
  rw [integralJ, HahnSeries.coeff_single_mul_powerSeries, one_mul, sub_neg_eq_add]
  rfl

/-- Extending scalars recovers the entire analytic Laurent expansion at width one. -/
theorem map_integralJ : integralJ.map (Int.castRingHom ℂ) = laurentqExpansion 1 j := by
  have hp : PowerSeries.map (Int.castRingHom ℂ) (toIntegralPowerSeries qj_isIntegralPowerSeries) =
      toQExpansion 1 j := by
    rw [j_toQExpansion]
    exact map_toIntegralPowerSeries qj_isIntegralPowerSeries
  simpa only [integralJ, j_poleOrder, Nat.cast_one] using
    laurentqExpansion.map_of_toQExpansion (Int.castRingHom ℂ) hp

/-- The Laurent q-expansion of `j` has no coefficients below degree `-1`. -/
theorem j_laurentQExpansion_coeff_eq_zero_of_lt_neg_one {n : ℤ} (hn : n < -1) :
    (laurentqExpansion 1 j).coeff n = 0 :=
  laurentqExpansion.coeff_eq_zero_of_lt' j_poleOrder hn

/-- From degree `-1` on, the Laurent q-expansion coefficients of `j` are the q-expansion
coefficients of `qj`, shifted by the order `1` of the pole of `j` at infinity. -/
theorem j_laurentQExpansion_coeff_of_neg_one_le {n : ℤ} (hn : -1 ≤ n) :
    (laurentqExpansion 1 j).coeff n = (qExpansion 1 qj).coeff (n + 1).toNat := by
  rw [laurentqExpansion.coeff_of_neg_poleOrder_le' j_poleOrder hn, j_toQExpansion, Nat.cast_one]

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
  rw [← map_integralJ, HahnSeries.map_coeff, integralJ_coeff]
  rfl

/-- Every Laurent coefficient at positive integral width belongs to any subring of ℂ. -/
theorem j_laurentQExpansion_coeff_mem_of_width {m : ℕ} (hm : m ≠ 0)
    {A : Type*} [SetLike A ℂ] [SubringClass A ℂ] (S : A) (n : ℤ) :
    (laurentqExpansion m j).coeff n ∈ S := by
  have base (k : ℤ) : (laurentqExpansion 1 j).coeff k ∈ S := by
    rw [j_laurentQExpansion_coeff]
    exact intCast_mem S _
  simpa only [mul_one] using
    (laurentqExpansion_nat_mul_coeff_iff hm j_cuspFunction_meromorphicAt j_periodic
      (P := (· ∈ S)) (zero_mem S)).mpr base n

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
  simp only [qjCoeffs_cast]
  have hs : HasSum (fun n ↦ (qExpansion 1 qj).coeff n * 𝕢 1 τ ^ n) (qj τ) := hasSum_qExpansion_qj
  exact hs.mul_zpow_sub (Periodic.qParam_ne_zero τ) 1 (by simp [qj])

/-- A convergent Laurent series for `j` is its canonical Laurent q-expansion. -/
theorem j_laurentQExpansion_eq_of_hasSum {L : LaurentSeries ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℤ ↦ L.coeff n * 𝕢 1 τ ^ n) (j τ)) :
    laurentqExpansion 1 j = L :=
  laurentqExpansion_eq_of_hasSum one_pos hsum

/-- The convergent q-series reconstruction of the modular invariant `j`. -/
theorem j_eq_qjCoeffs_tsum (z : ℍ) : j z = qjCoeffs 0 / cexp (2 * π * Complex.I * z) +
      ∑' n, qjCoeffs (n + 1) * cexp (2 * π * Complex.I * z) ^ n := by
  have hs := hasSum_j_qjCoeffs z
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp [Periodic.qParam, div_eq_mul_inv]

end
