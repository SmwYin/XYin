/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand

public import XYin.ForMathlib.Algebra.Group.Hom
public import XYin.ForMathlib.NumberTheory.ModularFunctions.LaurentQExpansion.Basic

/-!
# Algebra of Laurent q-expansions

This file proves that the analytic Laurent q-expansion respects the ring operations on
cusp-meromorphic functions. It also compares the expansions obtained from a period `h` with
those obtained from the enlarged period `m * h`.

## Main results

* `UpperHalfPlane.laurentqExpansionAlgHom` bundles expansion at width `h` as a complex
  algebra homomorphism on `UpperHalfPlane.cuspMeromorphicSubalgebra h`.
* `laurentqExpansion_add`, `laurentqExpansion_mul`: the Laurent q-expansion respects pointwise
  addition and multiplication of cusp-meromorphic functions; together with
  `laurentqExpansion_zero`, `_one`, `_const`, `_const_mul`, `_smul`, `_neg`, `_sub`, `_pow`,
  `_finset_sum` and `_finset_prod` it behaves like a ring homomorphism.
* `laurentqExpansion_inv`, `laurentqExpansion_div`, `laurentqExpansion_zpow`: no nonzero
  constant coefficient or nonzero germ is required.
* `laurentqExpansion_polynomial_eval₂_of_cuspMeromorphic` allows polynomial coefficients
  that are meromorphic at the cusp. The constant case gives `laurentqExpansion_polynomial_eval`.
* `toQExpansion_nat_mul`, `laurentqExpansion_nat_mul`: enlarging the period from `h` to `m * h`
  substitutes `q ↦ q ^ m` in the expansion, i.e. extends the domain of the Laurent series along
  `k ↦ m * k` (`HahnSeries.embDomain`); `laurentqExpansion_nat_mul_coeff` and
  `laurentqExpansion_nat_mul_coeff_of_not_dvd` are its coefficientwise forms.
-/

open Complex Function Filter LaurentSeries ModularForm Set UpperHalfPlane
open scoped Topology

@[expose] public noncomputable section

local notation "𝕢" => Periodic.qParam

/-! ### Multiplication by powers of `𝕢` -/

/-- Multiplying by `𝕢 h τ ^ n` preserves analyticity of the cusp function at `0`. -/
lemma analyticAt_cuspFunction_qpow_mul {h : ℝ} {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (n : ℕ) :
    AnalyticAt ℂ (cuspFunction h (fun τ ↦ (𝕢 h τ) ^ n * f τ)) 0 := by
  rcases lt_or_ge 0 h with hh | hh
  · exact analyticAt_cuspFunction_of_eventuallyEq ((analyticAt_id.pow n).mul hf)
      (cuspFunction_qpow_mul_eventuallyEq hh f n)
  exact analyticAt_cuspFunction_of_nonpos hh

/-- The cusp function of `τ ↦ 𝕢 h τ ^ n` is analytic at `0`. -/
lemma analyticAt_cuspFunction_qParam_pow {h : ℝ} (n : ℕ) :
    AnalyticAt ℂ (cuspFunction h (fun τ : ℍ ↦ (𝕢 h τ) ^ n)) 0 := by
  simpa using analyticAt_cuspFunction_qpow_mul (analyticAt_cuspFunction_const h 1) n

/-- The q-expansion of `τ ↦ 𝕢 h τ ^ n` is the monomial `X ^ n`. -/
lemma qExpansion_qParam_pow {h : ℝ} (hh : 0 < h) (n : ℕ) :
    qExpansion h (fun τ : ℍ ↦ (𝕢 h τ) ^ n) = (PowerSeries.X : PowerSeries ℂ) ^ n := by
  have hEq : cuspFunction h (fun τ : ℍ ↦ (𝕢 h τ) ^ n) =ᶠ[𝓝[≠] 0] fun q : ℂ ↦ q ^ n := by
    simpa [cuspFunction_const] using cuspFunction_qpow_mul_eventuallyEq hh (fun _ ↦ (1 : ℂ)) n
  ext k
  have he := cuspFunction_eventuallyEq_of_continuousAt hEq (continuous_pow n).continuousAt
  rw [qExpansion_coeff, he.iteratedDeriv_eq k, iteratedDeriv_fun_pow_zero]
  by_cases hk : k = n <;> simp [PowerSeries.coeff_X_pow, hk, Nat.factorial_ne_zero]

/-- Multiplying by `𝕢 h τ ^ n` on functions is multiplying by `X ^ n` on q-expansions. -/
lemma qExpansion_qpow_mul {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (n : ℕ) : qExpansion h (fun τ ↦ (𝕢 h τ) ^ n * f τ) =
      (PowerSeries.X : PowerSeries ℂ) ^ n * qExpansion h f := by
  simpa only [Pi.mul_def, qExpansion_qParam_pow hh n] using
    qExpansion_mul (analyticAt_cuspFunction_qParam_pow (h := h) n) hf

/-- The Laurent q-expansion of `τ ↦ 𝕢 h τ ^ n` is the monomial `q ^ n`. -/
lemma laurentqExpansion_qParam_pow {h : ℝ} (hh : 0 < h) (n : ℕ) :
    laurentqExpansion h (fun τ : ℍ ↦ (𝕢 h τ) ^ n) = HahnSeries.single (n : ℤ) 1 := by
  rw [laurentqExpansion.eq_qExpansion_of_analyticAt (analyticAt_cuspFunction_qParam_pow (h := h) n),
    qExpansion_qParam_pow hh n, HahnSeries.ofPowerSeries_X_pow]

/-! ### The shifted presentation -/

/-- The "shift by `N`" presentation of a Laurent expansion:
`q ^ (-N)` times the power series of `𝕢 h τ ^ N * f τ`. For `0 < h` and a meromorphic cusp
function this recovers the Laurent q-expansion whenever `poleOrder h f ≤ N`
(`laurentqExpansion_eq_shiftedLaurent`). -/
def shiftedLaurent (h : ℝ) (N : ℕ) (f : ℍ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (-(N : ℤ)) 1 *
    (HahnSeries.ofPowerSeries ℤ ℂ)
      (qExpansion h (fun τ ↦ (𝕢 h τ) ^ N * f τ))

/- For `N` at least the pole order, `𝕢 h τ ^ N * f τ` factors through the pole-removed
function. -/
private lemma qpow_mul_eq_qpow_sub_mul_poleRemoved {h : ℝ} {f : ℍ → ℂ} {N : ℕ}
    (hN : poleOrder h f ≤ N) : (fun τ : ℍ ↦ (𝕢 h τ) ^ N * f τ) =
      fun τ : ℍ ↦ (𝕢 h τ) ^ (N - poleOrder h f) * poleRemoved h f τ := by
  funext τ
  rw [poleRemoved_apply, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]

/-- The Laurent q-expansion is independent of the chosen denominator exponent: any
`poleOrder h f ≤ N` gives the same series via the shifted presentation. -/
lemma laurentqExpansion_eq_shiftedLaurent {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) {N : ℕ} (hN : poleOrder h f ≤ N) :
    laurentqExpansion h f = shiftedLaurent h N f := by
  rw [shiftedLaurent, qpow_mul_eq_qpow_sub_mul_poleRemoved hN,
    qExpansion_qpow_mul hh (analyticAt_cuspFunction_poleRemoved hf), map_mul,
    HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
    Nat.cast_sub hN, ← add_sub_assoc, neg_add_cancel, zero_sub, UpperHalfPlane.laurentqExpansion,
    toQExpansion]

/-- Every exponent at least the pole order gives an analytic regularization at the cusp. -/
lemma analyticAt_cuspFunction_qpow_of_poleOrder_le {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) {N : ℕ} (hN : poleOrder h f ≤ N) :
    AnalyticAt ℂ (cuspFunction h (fun τ ↦ (𝕢 h τ) ^ N * f τ)) 0 := by
  rw [qpow_mul_eq_qpow_sub_mul_poleRemoved hN]
  exact analyticAt_cuspFunction_qpow_mul (analyticAt_cuspFunction_poleRemoved hf) _

/- The shifted presentation is additive at a common shift `N`. -/
private lemma shiftedLaurent_add {h : ℝ} {f g : ℍ → ℂ} {N : ℕ}
    (hfN : AnalyticAt ℂ (cuspFunction h (fun τ ↦ (𝕢 h τ) ^ N * f τ)) 0)
    (hgN : AnalyticAt ℂ (cuspFunction h (fun τ ↦ (𝕢 h τ) ^ N * g τ)) 0) :
    shiftedLaurent h N (fun τ ↦ f τ + g τ) = shiftedLaurent h N f + shiftedLaurent h N g := by
  simp only [shiftedLaurent, mul_add]
  rw [← mul_add, ← map_add, ← qExpansion_add hfN hgN, Pi.add_def]

/- The shifted presentation is multiplicative, with the shifts adding up. -/
private lemma shiftedLaurent_mul {h : ℝ} {f g : ℍ → ℂ} {A B : ℕ}
    (hfA : AnalyticAt ℂ (cuspFunction h (fun τ ↦ (𝕢 h τ) ^ A * f τ)) 0)
    (hgB : AnalyticAt ℂ (cuspFunction h (fun τ ↦ (𝕢 h τ) ^ B * g τ)) 0) :
    shiftedLaurent h (A + B) (fun τ ↦ f τ * g τ) = shiftedLaurent h A f * shiftedLaurent h B g := by
  simp only [shiftedLaurent, Nat.cast_add, neg_add]
  rw [mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul, ← map_mul, ← qExpansion_mul hfA hgB]
  simp [Pi.mul_def, pow_add, mul_mul_mul_comm]

/-! ### Ring operations -/

/-- Laurent q-expansion respects pointwise addition of cusp-meromorphic functions. -/
lemma laurentqExpansion_add {h : ℝ} {f g : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentqExpansion h (fun τ ↦ f τ + g τ) = laurentqExpansion h f + laurentqExpansion h g := by
  rcases le_or_gt h 0 with hh | hh
  · have ha (F : ℍ → ℂ) := analyticAt_cuspFunction_of_nonpos (f := F) hh
    rw [laurentqExpansion.eq_qExpansion_of_analyticAt (ha _),
      laurentqExpansion.eq_qExpansion_of_analyticAt (ha f),
      laurentqExpansion.eq_qExpansion_of_analyticAt (ha g), ← map_add,
      ← qExpansion_add (ha f) (ha g), Pi.add_def]
  -- rewrite all three expansions with a common shift dominating all three pole orders
  set N := poleOrder h f + poleOrder h g + poleOrder h (fun τ ↦ f τ + g τ)
  have hfN : poleOrder h f ≤ N := by lia
  have hgN : poleOrder h g ≤ N := by lia
  rw [laurentqExpansion_eq_shiftedLaurent hh (meromorphicAt_cuspFunction_add hf hg)
      (N := N) (by lia),
    laurentqExpansion_eq_shiftedLaurent hh hf hfN, laurentqExpansion_eq_shiftedLaurent hh hg hgN]
  exact shiftedLaurent_add (analyticAt_cuspFunction_qpow_of_poleOrder_le hf hfN)
    (analyticAt_cuspFunction_qpow_of_poleOrder_le hg hgN)

/-- Laurent q-expansion respects pointwise multiplication of cusp-meromorphic functions. -/
lemma laurentqExpansion_mul {h : ℝ} {f g : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentqExpansion h (fun τ ↦ f τ * g τ) = laurentqExpansion h f * laurentqExpansion h g := by
  rcases le_or_gt h 0 with hh | hh
  · have ha (F : ℍ → ℂ) := analyticAt_cuspFunction_of_nonpos (f := F) hh
    rw [laurentqExpansion.eq_qExpansion_of_analyticAt (ha _),
      laurentqExpansion.eq_qExpansion_of_analyticAt (ha f),
      laurentqExpansion.eq_qExpansion_of_analyticAt (ha g), ← map_mul,
      ← qExpansion_mul (ha f) (ha g), Pi.mul_def]
  -- split the total shift so that it also dominates the product's pole order
  set A := poleOrder h f + poleOrder h (fun τ ↦ f τ * g τ)
  have hfA : poleOrder h f ≤ A := Nat.le_add_right _ _
  rw [laurentqExpansion_eq_shiftedLaurent hh (meromorphicAt_cuspFunction_mul hf hg)
      (N := A + poleOrder h g) (by lia),
    laurentqExpansion_eq_shiftedLaurent hh hf hfA, laurentqExpansion_eq_shiftedLaurent hh hg le_rfl]
  exact shiftedLaurent_mul (analyticAt_cuspFunction_qpow_of_poleOrder_le hf hfA)
    (analyticAt_cuspFunction_qpow_of_poleOrder_le hg le_rfl)

/-- The Laurent q-expansion of a constant function is the corresponding constant series. -/
@[simp] lemma laurentqExpansion_const (h : ℝ) (a : ℂ) :
    laurentqExpansion h (fun _ : ℍ ↦ a) = HahnSeries.C a := by
  rw [laurentqExpansion.eq_qExpansion_of_analyticAt (analyticAt_cuspFunction_const h a),
    qExpansion_const, HahnSeries.ofPowerSeries_C]

/-- The Laurent q-expansion of the zero function is zero. -/
@[simp] lemma laurentqExpansion_zero (h : ℝ) : laurentqExpansion h (0 : ℍ → ℂ) = 0 := by
  rw [Pi.zero_def, laurentqExpansion_const, map_zero]

/-- The Laurent q-expansion of the constant-one function is one. -/
@[simp] lemma laurentqExpansion_one (h : ℝ) : laurentqExpansion h (1 : ℍ → ℂ) = 1 := by
  rw [Pi.one_def, laurentqExpansion_const, map_one]

namespace UpperHalfPlane

/-- Laurent expansion of functions meromorphic at the width-`h` cusp, as a complex algebra map. -/
def laurentqExpansionAlgHom (h : ℝ) : cuspMeromorphicSubalgebra h →ₐ[ℂ] LaurentSeries ℂ where
  toFun f := laurentqExpansion h f
  map_add' f g := laurentqExpansion_add f.property g.property
  map_mul' f g := laurentqExpansion_mul f.property g.property
  map_zero' := laurentqExpansion_zero h
  map_one' := laurentqExpansion_one h
  commutes' a := by
    change laurentqExpansion h (fun _ : ℍ ↦ a) = _
    rw [laurentqExpansion_const, ← LaurentSeries.algebraMap_apply ℂ]

@[simp] lemma laurentqExpansionAlgHom_apply {h : ℝ} (f : cuspMeromorphicSubalgebra h) :
    laurentqExpansionAlgHom h f = laurentqExpansion h f := rfl

end UpperHalfPlane

/-- Laurent q-expansion commutes with multiplication by a constant. -/
lemma laurentqExpansion_const_mul {h : ℝ} (a : ℂ) {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentqExpansion h (fun τ ↦ a * f τ) = HahnSeries.C a * laurentqExpansion h f := by
  rw [laurentqExpansion_mul (meromorphicAt_cuspFunction_const h a) hf,
    laurentqExpansion_const]

/-- Laurent q-expansion commutes with scalar multiplication. -/
lemma laurentqExpansion_smul {R : Type*} [SMulZeroClass R ℂ] [IsScalarTower R ℂ ℂ]
    {h : ℝ} (a : R) {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentqExpansion h (a • f) = a • laurentqExpansion h f := by
  have hmul := (laurentqExpansion_const_mul (a • (1 : ℂ)) hf).trans HahnSeries.C_mul_eq_smul
  ext n
  simpa only [Pi.smul_def, smul_mul_assoc, one_mul, HahnSeries.coeff_smul, smul_eq_mul] using
    congrArg (fun L : LaurentSeries ℂ ↦ L.coeff n) hmul

/-- Laurent q-expansion respects pointwise negation. -/
lemma laurentqExpansion_neg {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentqExpansion h (fun τ ↦ -f τ) = -laurentqExpansion h f := by
  simpa only [laurentqExpansionAlgHom_apply, Subalgebra.coe_neg, Pi.neg_def] using
    map_neg (laurentqExpansionAlgHom h) ⟨f, hf⟩

/-- Laurent q-expansion respects pointwise subtraction. -/
lemma laurentqExpansion_sub {h : ℝ} {f g : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentqExpansion h (fun τ ↦ f τ - g τ) = laurentqExpansion h f - laurentqExpansion h g := by
  simpa only [laurentqExpansionAlgHom_apply, Subalgebra.coe_sub, Pi.sub_def] using
    map_sub (laurentqExpansionAlgHom h) ⟨f, hf⟩ ⟨g, hg⟩

/-- Laurent q-expansion respects pointwise powers. -/
lemma laurentqExpansion_pow {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (n : ℕ) :
    laurentqExpansion h (fun τ ↦ f τ ^ n) = laurentqExpansion h f ^ n := by
  simpa only [laurentqExpansionAlgHom_apply, Subalgebra.coe_pow, Pi.pow_def] using
    map_pow (laurentqExpansionAlgHom h) ⟨f, hf⟩ n

/-- The pointwise reciprocal expands to the reciprocal Laurent series, including when
the germ vanishes identically. Both sides use the convention `0⁻¹ = 0`. -/
lemma laurentqExpansion_inv {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentqExpansion h f⁻¹ = (laurentqExpansion h f)⁻¹ := by
  have H := map_eq_inv_of_mul_mul_eq_self (laurentqExpansionAlgHom h)
    (x := ⟨f, hf⟩) (y := ⟨f⁻¹, meromorphicAt_cuspFunction_inv hf⟩)
    (by apply Subtype.ext; funext z; exact mul_inv_mul_cancel (f z))
    (by
      apply Subtype.ext
      funext z
      change (f z)⁻¹ * f z * (f z)⁻¹ = (f z)⁻¹
      simpa only [inv_inv] using mul_inv_mul_cancel ((f z)⁻¹))
  simpa only [laurentqExpansionAlgHom_apply] using H

/-- Laurent expansion preserves pointwise division, with no nonvanishing hypothesis. -/
lemma laurentqExpansion_div {h : ℝ} {f g : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentqExpansion h (f / g) = laurentqExpansion h f / laurentqExpansion h g := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← laurentqExpansion_inv hg]
  exact laurentqExpansion_mul hf (meromorphicAt_cuspFunction_inv hg)

/-- Laurent expansion respects pointwise integral powers. -/
lemma laurentqExpansion_zpow {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (k : ℤ) :
    laurentqExpansion h (fun τ ↦ f τ ^ k) = laurentqExpansion h f ^ k :=
  map_zpow_of_map_pow_inv (laurentqExpansion h) f (laurentqExpansion_pow hf)
    (fun n ↦ laurentqExpansion_inv (meromorphicAt_cuspFunction_pow hf (n + 1))) k

/-- If the expansion of `u` is a single monomial of degree `d` with coefficient one,
multiplying by its `k`-th power shifts an expansion by `d * k`. -/
theorem laurentqExpansion_zpow_mul_of_eq_single {h : ℝ} {u f : ℍ → ℂ} {d : ℤ}
    (hu : MeromorphicAt (cuspFunction h u) 0)
    (he : laurentqExpansion h u = HahnSeries.single d 1)
    (hf : MeromorphicAt (cuspFunction h f) 0) (k : ℤ) :
    laurentqExpansion h (fun τ ↦ u τ ^ k * f τ) =
      HahnSeries.single (d * k) 1 * laurentqExpansion h f := by
  have hk : MeromorphicAt (cuspFunction h (fun τ ↦ u τ ^ k)) 0 :=
    (hu.zpow k).congr (cuspFunction_comp_eventuallyEq h (· ^ k) u).symm
  rw [laurentqExpansion_mul hk hf, laurentqExpansion_zpow hu, he, RatFunc.single_zpow d,
    RatFunc.single_zpow (d * k), zpow_mul]

/-- The coefficient at `n` after multiplication by a monomial power comes from `n - d * k`. -/
theorem laurentqExpansion_zpow_mul_coeff_of_eq_single {h : ℝ} {u f : ℍ → ℂ} {d : ℤ}
    (hu : MeromorphicAt (cuspFunction h u) 0)
    (he : laurentqExpansion h u = HahnSeries.single d 1)
    (hf : MeromorphicAt (cuspFunction h f) 0) (k n : ℤ) :
    (laurentqExpansion h (fun τ ↦ u τ ^ k * f τ)).coeff n =
      (laurentqExpansion h f).coeff (n - d * k) := by
  rw [laurentqExpansion_zpow_mul_of_eq_single hu he hf, HahnSeries.coeff_single_mul, one_mul]

/-- Every integral power of the local parameter expands to a single monomial. -/
lemma laurentqExpansion_qParam_zpow {h : ℝ} (hh : 0 < h) (k : ℤ) :
    laurentqExpansion h (fun τ ↦ 𝕢 h τ ^ k) = HahnSeries.single k 1 := by
  have hu : MeromorphicAt (cuspFunction h (fun τ : ℍ ↦ 𝕢 h τ)) 0 := by
    simpa only [pow_one] using (analyticAt_cuspFunction_qParam_pow (h := h) 1).meromorphicAt
  have he : laurentqExpansion h (fun τ : ℍ ↦ 𝕢 h τ) = HahnSeries.single 1 1 := by
    simpa only [pow_one, Nat.cast_one] using laurentqExpansion_qParam_pow hh 1
  have ho : MeromorphicAt (cuspFunction h (1 : ℍ → ℂ)) 0 := meromorphicAt_cuspFunction_const h 1
  simpa only [Pi.one_apply, one_mul, mul_one, laurentqExpansion_one] using
    laurentqExpansion_zpow_mul_of_eq_single hu he ho k

/-- Laurent q-expansion commutes with a finite pointwise sum. -/
lemma laurentqExpansion_finset_sum {h : ℝ} {I : Type*} (s : Finset I) {f : I → ℍ → ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) :
    laurentqExpansion h (∑ i ∈ s, f i) = ∑ i ∈ s, laurentqExpansion h (f i) := by
  let F (i : s) : cuspMeromorphicSubalgebra h := ⟨f i, hf i i.property⟩
  have H := map_sum (laurentqExpansionAlgHom h) F s.attach
  have he := map_sum (cuspMeromorphicSubalgebra h).val F s.attach
  change _ = ∑ i ∈ s.attach, f i at he
  rw [Finset.sum_attach] at he
  rw [← he]
  simpa only [laurentqExpansionAlgHom_apply, F,
    Finset.sum_attach s (fun i ↦ laurentqExpansion h (f i))] using! H

/-- Laurent q-expansion commutes with a finite pointwise product. -/
lemma laurentqExpansion_finset_prod {h : ℝ} {I : Type*} (s : Finset I) {f : I → ℍ → ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) :
    laurentqExpansion h (∏ i ∈ s, f i) = ∏ i ∈ s, laurentqExpansion h (f i) := by
  let F (i : s) : cuspMeromorphicSubalgebra h := ⟨f i, hf i i.property⟩
  have H := map_prod (laurentqExpansionAlgHom h) F s.attach
  have he := map_prod (cuspMeromorphicSubalgebra h).val F s.attach
  change _ = ∏ i ∈ s.attach, f i at he
  rw [Finset.prod_attach] at he
  rw [← he]
  simpa only [laurentqExpansionAlgHom_apply, F,
    Finset.prod_attach s (fun i ↦ laurentqExpansion h (f i))] using! H

/-- Laurent expansion commutes with polynomial evaluation even when the coefficients
vary with the argument and are meromorphic at the cusp. -/
theorem laurentqExpansion_polynomial_eval₂_of_cuspMeromorphic {R : Type*} [Semiring R] {h : ℝ}
    (σ : R →+* cuspMeromorphicSubalgebra h) {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (P : Polynomial R) :
    laurentqExpansion h (fun τ ↦ P.eval₂
      (((Pi.evalRingHom (fun _ : ℍ ↦ ℂ) τ).comp
        (cuspMeromorphicSubalgebra h).val.toRingHom).comp σ) (f τ)) =
      P.eval₂ ((laurentqExpansionAlgHom h).toRingHom.comp σ) (laurentqExpansion h f) := by
  let F : cuspMeromorphicSubalgebra h := ⟨f, hf⟩
  let e := (cuspMeromorphicSubalgebra h).val.toRingHom
  have he : e (P.eval₂ σ F) =
      fun τ ↦ P.eval₂ (((Pi.evalRingHom (fun _ : ℍ ↦ ℂ) τ).comp e).comp σ) (f τ) := by
    funext τ
    exact Polynomial.hom_eval₂ P σ ((Pi.evalRingHom (fun _ : ℍ ↦ ℂ) τ).comp e) F
  rw [← he]
  exact Polynomial.hom_eval₂ P σ (laurentqExpansionAlgHom h).toRingHom F

/-- Laurent expansion commutes with evaluation after mapping coefficients to the complex numbers. -/
theorem laurentqExpansion_polynomial_eval₂ {R : Type*} [Semiring R] (σ : R →+* ℂ)
    {h : ℝ} {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) (P : Polynomial R) :
    laurentqExpansion h (fun τ ↦ P.eval₂ σ (f τ)) =
      P.eval₂ ((HahnSeries.C : ℂ →+* LaurentSeries ℂ).comp σ) (laurentqExpansion h f) := by
  let ρ := (algebraMap ℂ (cuspMeromorphicSubalgebra h)).comp σ
  have hs : (laurentqExpansionAlgHom h).toRingHom.comp ρ =
      (HahnSeries.C : ℂ →+* LaurentSeries ℂ).comp σ := by
    ext a : 1
    exact laurentqExpansion_const h (σ a)
  have ht := laurentqExpansion_polynomial_eval₂_of_cuspMeromorphic ρ hf P
  rw [hs] at ht
  exact ht

/-- Laurent q-expansion commutes with evaluating a polynomial: the Laurent q-expansion of
`τ ↦ P.eval (f τ)` is `P` evaluated at the Laurent q-expansion of `f`. -/
theorem laurentqExpansion_polynomial_eval {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (P : Polynomial ℂ) :
    laurentqExpansion h (fun τ ↦ P.eval (f τ)) =
      P.eval₂ (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (laurentqExpansion h f) :=
  laurentqExpansion_polynomial_eval₂ (RingHom.id ℂ) hf P

/-! ### Enlarging the period -/

section Taylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/- The formal Taylor series `∑ (F⁽ⁿ⁾(0)/n!) Xⁿ` of a function at `0`; for cusp functions
this is definitionally `qExpansion`. -/
private def analyticTaylor (F : 𝕜 → 𝕜) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n ↦ (n.factorial : 𝕜)⁻¹ * iteratedDeriv n F 0

variable [CompleteSpace 𝕜] [CharZero 𝕜]

/- If `F` agrees near `0` with `G ∘ (· ^ m)`, then `F` is represented at `0` by the `m`-fold
expansion of the Taylor series of `G`. -/
private lemma hasFPowerSeriesAt_expand_analyticTaylor {G : 𝕜 → 𝕜} {m : ℕ} (hm : m ≠ 0)
    (hG : AnalyticAt 𝕜 G 0) {F : 𝕜 → 𝕜} (hEq : F =ᶠ[𝓝 (0 : 𝕜)] G ∘ fun q : 𝕜 ↦ q ^ m) :
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars 𝕜
      (fun n ↦ ((analyticTaylor G).expand m hm).coeff n)) 0 := by
  have hpow : Tendsto (fun q : 𝕜 ↦ q ^ m) (𝓝 0) (𝓝 0) := by
    simpa [hm] using ((continuous_pow m).continuousAt (x := (0 : 𝕜))).tendsto
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hpow.eventually (hasFPowerSeriesAt_iff.mp hG.hasFPowerSeriesAt), hEq]
    with q hq hqEq
  simp only [zero_add, hqEq, Function.comp_apply, FormalMultilinearSeries.coeff_ofScalars]
  -- Reindex the Taylor sum of `G` at `q ^ m` along the injection `n ↦ m * n`.
  apply ((mul_right_injective₀ hm).hasSum_iff ?_).mp
  · simpa [Function.comp_def, pow_mul, analyticTaylor, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul] using hq
  · intro n hn
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩), smul_zero]

/- If `F(q) = G(q ^ m)` near `0`, the Taylor series of `F` is the `m`-fold expansion
(`X ↦ X ^ m` substitution) of the Taylor series of `G`. -/
private lemma analyticTaylor_comp_pow {F G : 𝕜 → 𝕜} {m : ℕ} (hm : m ≠ 0)
    (hG : AnalyticAt 𝕜 G 0) (hEq : F =ᶠ[𝓝 (0 : 𝕜)] G ∘ fun q : 𝕜 ↦ q ^ m) :
    analyticTaylor F = (analyticTaylor G).expand m hm := by
  have h := hasFPowerSeriesAt_expand_analyticTaylor hm hG hEq
  ext n
  simpa [analyticTaylor, FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul] using
    congrArg (fun p ↦ p.coeff n) (h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h)

end Taylor

/- On a punctured neighborhood of `0`, the pole-removed cusp function for the enlarged
period `m * h` is the pole-removed cusp function for period `h` composed with `q ↦ q ^ m`. -/
private lemma cuspFunction_poleRemoved_nat_mul_eventuallyEq {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    cuspFunction ((m : ℝ) * h) (poleRemoved ((m : ℝ) * h) f) =ᶠ[𝓝[≠] (0 : ℂ)]
      (cuspFunction h (poleRemoved h f)) ∘ fun q : ℂ ↦ q ^ m := by
  filter_upwards [eventually_ne_zero_and_norm_lt_one] with q ⟨hq0, hqnorm⟩
  rw [Function.comp_apply, cuspFunction_poleRemoved_eq _ _ hq0 hqnorm,
    cuspFunction_poleRemoved_eq _ _ (pow_ne_zero _ hq0)
      (by simpa using pow_lt_one₀ (norm_nonneg q) hqnorm hm),
    poleOrder_nat_mul (m := m) hfper, cuspFunction_nat_mul_eq_cuspFunction_pow hfper hq0,
    pow_mul]

/-- Enlarging a period by `m` expands the pole-removed q-expansion by `X ↦ X^m`. -/
lemma toQExpansion_nat_mul {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) 0)
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) :
    toQExpansion ((m : ℝ) * h) f = (toQExpansion h f).expand m hm := by
  have hGan := analyticAt_cuspFunction_poleRemoved hmero
  have hGcomp : ContinuousAt ((cuspFunction h (poleRemoved h f)) ∘ fun q : ℂ ↦ q ^ m) 0 :=
    ContinuousAt.comp (by simpa [hm] using hGan.continuousAt) (continuous_pow m).continuousAt
  have he := cuspFunction_poleRemoved_nat_mul_eventuallyEq hm hfper
  exact analyticTaylor_comp_pow hm hGan (cuspFunction_eventuallyEq_of_continuousAt he hGcomp)

/-- For `m ≠ 0`, multiplication by `m` as an order embedding of `ℤ`. Extending the domain of a
Laurent series along it (`HahnSeries.embDomain`) substitutes `q ↦ q ^ m`. -/
def natMulOrderEmbedding (m : ℕ) (hm : m ≠ 0) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun k ↦ (m : ℤ) * k) fun _ _ hab ↦
    Int.mul_lt_mul_of_pos_left hab (by omega)

/-- The embedding acts on Laurent exponents by multiplication by `m`. -/
@[simp] lemma natMulOrderEmbedding_apply (m : ℕ) (hm : m ≠ 0) (k : ℤ) :
    natMulOrderEmbedding m hm k = m * k :=
  rfl

/-- Substituting `X ↦ X ^ m` in a power series corresponds, on Laurent series, to extending the
domain along `k ↦ m * k`. -/
theorem HahnSeries.ofPowerSeries_expand {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0)
    (F : PowerSeries R) : HahnSeries.ofPowerSeries ℤ R (F.expand m hm) =
      HahnSeries.embDomain (natMulOrderEmbedding m hm) (HahnSeries.ofPowerSeries ℤ R F) := by
  ext k
  rcases em ((m : ℤ) ∣ k) with ⟨j, rfl⟩ | hk
  · have hneg : (m : ℤ) * j < 0 ↔ j < 0 := by
      simpa using (natMulOrderEmbedding m hm).lt_iff_lt (a := j) (b := 0)
    rw [← natMulOrderEmbedding_apply m hm, HahnSeries.embDomain_coeff, natMulOrderEmbedding_apply]
    simp [PowerSeries.coeff_coe, hneg, Int.natAbs_mul]
  · have hn : ¬m ∣ k.natAbs := by simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using hk
    rw [HahnSeries.embDomain_of_notMem_range fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩, PowerSeries.coeff_coe,
      PowerSeries.coeff_expand_of_not_dvd _ _ _ hn, ite_self]

/-- Enlarging the period from `h` to `m * h` substitutes `q ↦ q ^ m` in the Laurent
q-expansion: the Laurent series is extended along `k ↦ m * k`. -/
theorem laurentqExpansion_nat_mul {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) 0)
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) : laurentqExpansion ((m : ℝ) * h) f =
      HahnSeries.embDomain (natMulOrderEmbedding m hm) (laurentqExpansion h f) := by
  rw [UpperHalfPlane.laurentqExpansion, UpperHalfPlane.laurentqExpansion,
    HahnSeries.embDomain_mul _ (fun _ _ ↦ by simp [mul_add]), HahnSeries.embDomain_single,
    ← HahnSeries.ofPowerSeries_expand, ← toQExpansion_nat_mul hm hmero hfper,
    poleOrder_nat_mul (m := m) hfper, natMulOrderEmbedding_apply, Nat.cast_mul, mul_neg]

/-- A property satisfied by zero holds for every Laurent coefficient exactly when it
holds for every coefficient after enlarging the period by a positive integer. -/
theorem laurentqExpansion_nat_mul_coeff_iff {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) 0)
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h) {P : ℂ → Prop} (h0 : P 0) :
    (∀ n, P ((laurentqExpansion ((m : ℝ) * h) f).coeff n)) ↔
      ∀ n, P ((laurentqExpansion h f).coeff n) := by
  rw [laurentqExpansion_nat_mul hm hmero hfper]
  exact HahnSeries.forall_coeff_embDomain_iff _ _ h0

/-- The coefficient at `m * k` for period `m * h` is the coefficient at `k` for period `h`. -/
lemma laurentqExpansion_nat_mul_coeff {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) 0) (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h)
    (k : ℤ) :
    (laurentqExpansion ((m : ℝ) * h) f).coeff ((m : ℤ) * k) = (laurentqExpansion h f).coeff k := by
  rw [laurentqExpansion_nat_mul hm hmero hfper, ← natMulOrderEmbedding_apply m hm,
    HahnSeries.embDomain_coeff]

/-- A Laurent coefficient at an enlarged period vanishes unless its exponent is divisible by
the enlargement factor. -/
lemma laurentqExpansion_nat_mul_coeff_of_not_dvd {h : ℝ} {m : ℕ} (hm : m ≠ 0) {f : ℍ → ℂ}
    (hmero : MeromorphicAt (cuspFunction h f) 0) (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h)
    {k : ℤ} (hk : ¬(m : ℤ) ∣ k) : (laurentqExpansion ((m : ℝ) * h) f).coeff k = 0 := by
  rw [laurentqExpansion_nat_mul hm hmero hfper]
  exact HahnSeries.embDomain_of_notMem_range fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩
