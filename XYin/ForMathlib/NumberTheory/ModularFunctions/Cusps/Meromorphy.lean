/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Tactic.TFAE

public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.GrowthAtInfinity

import XYin.ForMathlib.NumberTheory.ModularForms.SlashActions

/-!
# Meromorphy at a cusp via at most exponential growth

A meromorphic function on the upper half-plane which is periodic descends to a function `G` on a
punctured disc via the parameter `q = exp (2 * π * I * τ / h)`.  The following growth conditions
characterize meromorphy of `G` at `q = 0` independently of the chosen period.

* `UpperHalfPlane.HasAtMostExpGrowthAtImInfty`: `g` is holomorphic on a half-plane `Y ≤ im τ`
  (for a function in meromorphic normal form, this excludes poles high up) and satisfies
  `‖g τ‖ ≤ C * exp (ρ * im τ)` there, for some `0 ≤ ρ`, `0 < C`, `0 < Y`.

* `UpperHalfPlane.meromorphicAt_cuspFunction_iff_hasAtMostExpGrowthAtImInfty`: for `h`-periodic
  `g`, the cusp function of `g` is meromorphic at `q = 0` iff `g` has at most exponential growth
  at `∞`.  The intermediate condition combines eventual holomorphy and boundedness of
  `τ ↦ 𝕢 h τ ^ N * g τ` for some natural `N`. It appears in
  `meromorphicAt_cuspFunction_iff_exists_isBoundedAtImInfty` and
  `hasAtMostExpGrowthAtImInfty_iff_exists_isBoundedAtImInfty`.

* `UpperHalfPlane.HasAtMostExpGrowthAtCusp`: a weakly modular function `f` has at most
  exponential growth at the cusp represented by `γ` if `f ∣[k] γ` has at most exponential growth
  at `∞`. This is independent of the representative `γ` of the cusp
  (`hasAtMostExpGrowthAtCusp_congr`), so it characterizes meromorphy at the cusp without
  reference to the cusp width (`meromorphicAt_cuspFunction_slash_iff_hasAtMostExpGrowthAtCusp`).

For arbitrary functions `g : ℍ → ℂ`, `HasAtMostExpGrowthAtImInfty` includes holomorphy near
`∞` in addition to `IsOfExponentialGrowth`. Without normal form, a removable singularity
can have an assigned value different from its holomorphic extension. The equivalences need
no global meromorphy on `ℍ`.
-/

@[expose] public section

open Complex Filter Function Asymptotics ModularForm
open scoped Real Topology Manifold MatrixGroups

noncomputable section

local notation "𝕢" => Function.Periodic.qParam

namespace UpperHalfPlane

/-- A function is holomorphic and satisfies a uniform exponential bound on some
sufficiently high half-plane. -/
def HasAtMostExpGrowthAtImInfty (g : ℍ → ℂ) : Prop :=
  ∃ ρ C Y : ℝ, 0 ≤ ρ ∧ 0 < C ∧ 0 < Y ∧ (∀ τ : ℍ, Y ≤ τ.im → MDiffAt g τ) ∧
    ∀ τ : ℍ, Y ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (ρ * τ.im)

/-- The big-O estimate is uniform in the real part since `atImInfty` only constrains the
imaginary part. Both the estimate and holomorphy may be checked on smaller half-planes. -/
lemma hasAtMostExpGrowthAtImInfty_iff {g : ℍ → ℂ} :
    HasAtMostExpGrowthAtImInfty g ↔
      (∀ᶠ τ in atImInfty, MDiffAt g τ) ∧
        ∃ ρ : ℝ, 0 ≤ ρ ∧ g =O[atImInfty] fun τ ↦ Real.exp (ρ * τ.im) := by
  constructor
  · rintro ⟨ρ, C, Y, hρ, -, -, hd, hb⟩
    refine ⟨(atImInfty_mem _).mpr ⟨Y, hd⟩, ρ, hρ, isBigO_iff.mpr ⟨C, ?_⟩⟩
    refine (atImInfty_mem _).mpr ⟨Y, fun τ hτ ↦ ?_⟩
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hb τ hτ
  · rintro ⟨hev, ρ, hρ, hO⟩
    obtain ⟨C, hC, hb⟩ := hO.exists_pos
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hev.and hb.bound)
    refine ⟨ρ, C, max Y 1, hρ, hC, one_pos.trans_le (le_max_right _ _),
      fun τ hτ ↦ (hY τ ((le_max_left _ _).trans hτ)).1, fun τ hτ ↦ ?_⟩
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using
      (hY τ ((le_max_left _ _).trans hτ)).2

variable {h : ℝ} {g : ℍ → ℂ}

/-- The growth condition with holomorphy separates into an analytic and an asymptotic part. -/
lemma hasAtMostExpGrowthAtImInfty_iff_isOfExponentialGrowth :
    HasAtMostExpGrowthAtImInfty g ↔
      (∀ᶠ τ in atImInfty, MDiffAt g τ) ∧ IsOfExponentialGrowth g := by
  rw [hasAtMostExpGrowthAtImInfty_iff, isOfExponentialGrowth_iff_isBigO]

/-- On a sufficiently high half-plane, holomorphy and boundedness after multiplication by
a power of the q-parameter characterize growth without any periodicity assumption. -/
theorem hasAtMostExpGrowthAtImInfty_iff_exists_isBoundedAtImInfty (hh : 0 < h) :
    HasAtMostExpGrowthAtImInfty g ↔
      (∀ᶠ τ in atImInfty, MDiffAt g τ) ∧
        ∃ N : ℕ, IsBoundedAtImInfty fun τ : ℍ ↦ 𝕢 h τ ^ N * g τ := by
  rw [hasAtMostExpGrowthAtImInfty_iff_isOfExponentialGrowth,
    isOfExponentialGrowth_iff_exists_isBoundedAtImInfty hh]

/-- If the cusp function is meromorphic at zero, its pullback is holomorphic near infinity. -/
lemma eventually_mdifferentiableAt_of_meromorphicAt_cuspFunction (hh : 0 < h)
    (hper : Periodic (g ∘ ofComplex) h) (hg : MeromorphicAt (cuspFunction h g) 0) :
    ∀ᶠ τ in atImInfty, MDiffAt g τ := by
  filter_upwards [((Periodic.qParam_tendsto hh).comp tendsto_coe_atImInfty).eventually
    hg.eventually_analyticAt] with τ hτ
  rw [mdifferentiableAt_iff]
  exact (hτ.differentiableAt.comp (τ : ℂ) Periodic.differentiable_qParam.differentiableAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      (Periodic.eq_cuspFunction hh.ne' hper z).symm)

/-- The cusp expansion of a periodic function is meromorphic at zero precisely when
the function is holomorphic near infinity and grows at most exponentially there. -/
theorem meromorphicAt_cuspFunction_iff_hasAtMostExpGrowthAtImInfty (hh : 0 < h)
    (hper : Periodic (g ∘ ofComplex) h) :
    MeromorphicAt (cuspFunction h g) 0 ↔ HasAtMostExpGrowthAtImInfty g := by
  rw [hasAtMostExpGrowthAtImInfty_iff_isOfExponentialGrowth]
  exact ⟨fun hg ↦ ⟨eventually_mdifferentiableAt_of_meromorphicAt_cuspFunction hh hper hg,
    isOfExponentialGrowth_of_meromorphicAt_cuspFunction hh hper hg⟩,
    fun ⟨hd, hb⟩ ↦ (isOfExponentialGrowth_iff_meromorphicAt_cuspFunction hh hper hd).mp hb⟩

/-- A periodic function is meromorphic in the q-coordinate if and only if it is holomorphic
near infinity and multiplying it by some power of the q-parameter makes it bounded there. -/
theorem meromorphicAt_cuspFunction_iff_exists_isBoundedAtImInfty (hh : 0 < h)
    (hper : Periodic (g ∘ ofComplex) h) :
    MeromorphicAt (cuspFunction h g) 0 ↔
      (∀ᶠ τ in atImInfty, MDiffAt g τ) ∧
        ∃ N : ℕ, IsBoundedAtImInfty fun τ : ℍ ↦ 𝕢 h τ ^ N * g τ :=
  (meromorphicAt_cuspFunction_iff_hasAtMostExpGrowthAtImInfty hh hper).trans
    (hasAtMostExpGrowthAtImInfty_iff_exists_isBoundedAtImInfty hh)

/-- For a periodic function, use `List.TFAE.out` to pass between meromorphy at zero, boundedness
after multiplication by a power of the q-parameter, and the period-free growth condition. -/
theorem meromorphicAt_cuspFunction_tfae (hh : 0 < h) (hper : Periodic (g ∘ ofComplex) h) :
    [MeromorphicAt (cuspFunction h g) 0,
      (∀ᶠ τ in atImInfty, MDiffAt g τ) ∧
        ∃ N : ℕ, IsBoundedAtImInfty fun τ : ℍ ↦ 𝕢 h τ ^ N * g τ,
      HasAtMostExpGrowthAtImInfty g].TFAE := by
  tfae_have 1 ↔ 2 := meromorphicAt_cuspFunction_iff_exists_isBoundedAtImInfty hh hper
  tfae_have 3 ↔ 2 := hasAtMostExpGrowthAtImInfty_iff_exists_isBoundedAtImInfty hh
  tfae_finish

/-- Holomorphy and exponential growth near the cusp represented by `γ` are tested on the
weight-`k` slash transform. See `hasAtMostExpGrowthAtCusp_congr` for changes of representative. -/
def HasAtMostExpGrowthAtCusp (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  HasAtMostExpGrowthAtImInfty (f ∣[k] γ)

/-- Any positive period of the slash transform can be used to detect meromorphy at a cusp.
For a weakly modular function, the width of the cusp supplies such a period. -/
theorem meromorphicAt_cuspFunction_slash_iff_hasAtMostExpGrowthAtCusp {k : ℤ} {f : ℍ → ℂ}
    {γ : SL(2, ℤ)} (hh : 0 < h) (hper : Periodic ((f ∣[k] γ) ∘ ofComplex) h) :
    MeromorphicAt (cuspFunction h (f ∣[k] γ)) 0 ↔ HasAtMostExpGrowthAtCusp k γ f :=
  meromorphicAt_cuspFunction_iff_hasAtMostExpGrowthAtImInfty hh hper

/-- The equivalent conditions for meromorphy at a cusp, applied to a weight-`k` transform. -/
theorem meromorphicAt_cusp_tfae {k : ℤ} {f : ℍ → ℂ} {γ : SL(2, ℤ)} (hh : 0 < h)
    (hper : Periodic ((f ∣[k] γ) ∘ ofComplex) h) :
    [MeromorphicAt (cuspFunction h (f ∣[k] γ)) 0,
      (∀ᶠ τ in atImInfty, MDiffAt (f ∣[k] γ) τ) ∧
        ∃ N : ℕ, IsBoundedAtImInfty fun τ : ℍ ↦ 𝕢 h τ ^ N * (f ∣[k] γ) τ,
      HasAtMostExpGrowthAtCusp k γ f].TFAE :=
  meromorphicAt_cuspFunction_tfae hh hper

section RepresentativeIndependence

/-- The automorphy factor for `T ^ n` is trivial, so slashing translates horizontally by `n`. -/
lemma slash_T_zpow (g : ℍ → ℂ) (k n : ℤ) :
    g ∣[k] (ModularGroup.T ^ n : SL(2, ℤ)) = fun τ ↦ g (ModularGroup.T ^ n • τ) := by
  simpa only [modular_T_zpow_smul] using SL_slash_T_zpow g k n

/-- Slashing by `-T ^ n` is horizontal translation by `n` up to the nonzero constant
`(-1) ^ k`. -/
lemma slash_neg_T_zpow (g : ℍ → ℂ) (k n : ℤ) :
    g ∣[k] (-ModularGroup.T ^ n : SL(2, ℤ)) = fun τ ↦ (-1) ^ k * g (ModularGroup.T ^ n • τ) := by
  rw [SL_slash_neg_matrix, slash_T_zpow]
  rfl

/-- At most exponential growth at `∞` is preserved by multiplication by a constant. -/
lemma HasAtMostExpGrowthAtImInfty.const_mul {g : ℍ → ℂ} (hg : HasAtMostExpGrowthAtImInfty g)
    (c : ℂ) : HasAtMostExpGrowthAtImInfty fun τ ↦ c * g τ := by
  rw [hasAtMostExpGrowthAtImInfty_iff_isOfExponentialGrowth] at hg ⊢
  exact ⟨hg.1.mono fun _ hτ ↦ hτ.const_smul c, hg.2.const_mul c⟩

/-- At most exponential growth at `∞` is invariant under multiplication by a nonzero
constant. -/
lemma hasAtMostExpGrowthAtImInfty_const_mul_iff {g : ℍ → ℂ} {c : ℂ} (hc : c ≠ 0) :
    HasAtMostExpGrowthAtImInfty (fun τ ↦ c * g τ) ↔ HasAtMostExpGrowthAtImInfty g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.const_mul c⟩
  simpa only [inv_mul_cancel_left₀ hc] using hg.const_mul c⁻¹

/-- The growth condition with eventual holomorphy is preserved by any real translation. -/
lemma HasAtMostExpGrowthAtImInfty.comp_vadd (hg : HasAtMostExpGrowthAtImInfty g)
    (x : ℝ) : HasAtMostExpGrowthAtImInfty fun τ ↦ g (x +ᵥ τ) := by
  obtain ⟨ρ, C, Y, hρ, hC, hY, hd, hb⟩ := hg
  refine ⟨ρ, C, Y, hρ, hC, hY, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · refine (hd (x +ᵥ τ) (by simpa using hτ)).comp τ ?_
    have h : MDiff (fun z : ℍ ↦ (↑(x +ᵥ z) : ℂ)) :=
      mdifferentiable_const.add mdifferentiable_coe
    simpa only [Function.comp_def, ofComplex_apply] using
      (mdifferentiableAt_ofComplex (x +ᵥ τ).im_pos).comp τ (h τ)
  · simpa only [vadd_im] using hb (x +ᵥ τ) (by simpa using hτ)

/-- Translating a function horizontally preserves and reflects exponential growth. -/
lemma hasAtMostExpGrowthAtImInfty_comp_vadd_iff (g : ℍ → ℂ) (x : ℝ) :
    HasAtMostExpGrowthAtImInfty (fun τ ↦ g (x +ᵥ τ)) ↔ HasAtMostExpGrowthAtImInfty g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.comp_vadd x⟩
  simpa using hg.comp_vadd (-x)

/-- Translation by an integral number preserves growth. -/
lemma HasAtMostExpGrowthAtImInfty.comp_T_zpow {g : ℍ → ℂ} (hg : HasAtMostExpGrowthAtImInfty g)
    (n : ℤ) : HasAtMostExpGrowthAtImInfty fun τ ↦ g (ModularGroup.T ^ n • τ) := by
  simpa only [modular_T_zpow_smul] using hg.comp_vadd n

/-- Translation by a power of `T` preserves and reflects the growth condition at infinity. -/
lemma hasAtMostExpGrowthAtImInfty_comp_T_zpow_iff (g : ℍ → ℂ) (n : ℤ) :
    HasAtMostExpGrowthAtImInfty (fun τ ↦ g (ModularGroup.T ^ n • τ)) ↔
      HasAtMostExpGrowthAtImInfty g := by
  simpa only [modular_T_zpow_smul] using hasAtMostExpGrowthAtImInfty_comp_vadd_iff g n

/-- Changing the cusp representative by an element fixing the form on the left and
a signed translation on the right preserves exponential growth. -/
theorem hasAtMostExpGrowthAtCusp_congr {k : ℤ} {f : ℍ → ℂ} {γ γ' δ η : SL(2, ℤ)}
    (hδ : f ∣[k] δ = f) {n : ℤ}
    (hη : η = ModularGroup.T ^ n ∨ η = -ModularGroup.T ^ n) (hγ' : γ' = δ * γ * η) :
    HasAtMostExpGrowthAtCusp k γ' f ↔ HasAtMostExpGrowthAtCusp k γ f := by
  unfold HasAtMostExpGrowthAtCusp
  rw [hγ', SlashAction.slash_mul, SlashAction.slash_mul, hδ]
  rcases hη with rfl | rfl
  · rw [slash_T_zpow, hasAtMostExpGrowthAtImInfty_comp_T_zpow_iff]
  · rw [slash_neg_T_zpow, hasAtMostExpGrowthAtImInfty_const_mul_iff (zpow_ne_zero _ (by norm_num)),
      hasAtMostExpGrowthAtImInfty_comp_T_zpow_iff]

end RepresentativeIndependence

end UpperHalfPlane
