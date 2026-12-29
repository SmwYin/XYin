/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Tactic.TFAE

public import XYin.ForMathlib.NumberTheory.ModularFunctions.Cusps.GrowthAtInfinity

/-!
# Meromorphy at a cusp via at most exponential growth

A meromorphic function on the upper half-plane which is periodic descends to a function `G` on a
punctured disc via the parameter `q = exp (2 * π * I * τ / h)`.  The following growth conditions
characterize meromorphy of `G` at `q = 0` independently of the chosen period.

* `UpperHalfPlane.HasAtMostExpGrowthAtImInfty`: `g` is holomorphic on a half-plane `Y ≤ im τ`
  (for a function in meromorphic normal form, this excludes poles high up) and satisfies
  `‖g τ‖ ≤ C * exp (ρ * im τ)` there, for some `ρ ≥ 0`, `C > 0`, `Y > 0`.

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
`∞` in addition to `IsOfExponentialGrowth`. The equivalences need no global meromorphy on `ℍ`.
-/

@[expose] public section

open Complex Filter Function Asymptotics ModularForm
open scoped Real Topology Manifold MatrixGroups

noncomputable section

local notation "𝕢" => Function.Periodic.qParam

namespace UpperHalfPlane

/-- A function `g : ℍ → ℂ` has **at most exponential growth at `∞`** if there are constants
`ρ ≥ 0`, `C > 0` and `Y > 0` such that `g` is holomorphic on the half-plane `Y ≤ im τ` and
satisfies `‖g τ‖ ≤ C * Real.exp (ρ * im τ)` there.

For a meromorphic function in normal form, the holomorphy clause means there are no poles
on a sufficiently high half-plane. Without normal form, even a removable singularity can have
an assigned value different from its holomorphic extension. -/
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

/-- For a periodic function the cusp function extends meromorphically to zero exactly when
the original function is holomorphic near infinity and has at most exponential growth there.
The growth condition is independent of the period `h`. -/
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

/-- The growth condition at the cusp represented by `γ` is imposed on the weight-`k` transform.
For a weakly modular function, `hasAtMostExpGrowthAtCusp_congr` gives independence of the
representative. The definition itself requires no global meromorphy assumption. -/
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
  funext τ
  rw [SL_slash_apply, ModularGroup.denom_apply]
  simp [ModularGroup.coe_T_zpow]

/-- Slashing by `-T ^ n` is horizontal translation by `n` up to the nonzero constant
`(-1) ^ k`. -/
lemma slash_neg_T_zpow (g : ℍ → ℂ) (k n : ℤ) :
    g ∣[k] (-ModularGroup.T ^ n : SL(2, ℤ)) = fun τ ↦ (-1) ^ k * g (ModularGroup.T ^ n • τ) := by
  funext τ
  rw [SL_slash_apply, ModularGroup.SL_neg_smul, ModularGroup.denom_apply, mul_comm, zpow_neg,
    ← inv_zpow]
  simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ModularGroup.coe_T_zpow]

/-- At most exponential growth at `∞` is preserved by multiplication by a constant. -/
lemma HasAtMostExpGrowthAtImInfty.const_mul {g : ℍ → ℂ} (hg : HasAtMostExpGrowthAtImInfty g)
    (c : ℂ) : HasAtMostExpGrowthAtImInfty fun τ ↦ c * g τ := by
  rw [hasAtMostExpGrowthAtImInfty_iff_isOfExponentialGrowth] at hg ⊢
  refine ⟨hg.1.mono fun τ hτ ↦ ?_, hg.2.const_mul c⟩
  exact mdifferentiableAt_iff.mpr ((mdifferentiableAt_iff.mp hτ).const_mul c)

/-- At most exponential growth at `∞` is invariant under multiplication by a nonzero
constant. -/
lemma hasAtMostExpGrowthAtImInfty_const_mul_iff {g : ℍ → ℂ} {c : ℂ} (hc : c ≠ 0) :
    HasAtMostExpGrowthAtImInfty (fun τ ↦ c * g τ) ↔ HasAtMostExpGrowthAtImInfty g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.const_mul c⟩
  simpa only [inv_mul_cancel_left₀ hc] using hg.const_mul c⁻¹

/-- At most exponential growth at `∞` is preserved by horizontal translation, in the form of
precomposition with the action of `T ^ n`. -/
lemma HasAtMostExpGrowthAtImInfty.comp_T_zpow {g : ℍ → ℂ} (hg : HasAtMostExpGrowthAtImInfty g)
    (n : ℤ) : HasAtMostExpGrowthAtImInfty fun τ ↦ g (ModularGroup.T ^ n • τ) := by
  obtain ⟨ρ, C, Y, hρ, hC, hY, hd, hb⟩ := hg
  have him : ∀ τ : ℍ, (ModularGroup.T ^ n • τ).im = τ.im := fun τ ↦ by
    rw [modular_T_zpow_smul, vadd_im]
  refine ⟨ρ, C, Y, hρ, hC, hY, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · refine (hd (ModularGroup.T ^ n • τ) (by rwa [him])).comp τ ?_
    simpa only [← ModularGroup.sl_moeb] using
      mdifferentiable_smul (g := ((ModularGroup.T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ)) (by simp) τ
  · simpa only [him] using hb (ModularGroup.T ^ n • τ) (by rwa [him])

/-- At most exponential growth at `∞` is invariant under horizontal translation. -/
lemma hasAtMostExpGrowthAtImInfty_comp_T_zpow_iff (g : ℍ → ℂ) (n : ℤ) :
    HasAtMostExpGrowthAtImInfty (fun τ ↦ g (ModularGroup.T ^ n • τ)) ↔
      HasAtMostExpGrowthAtImInfty g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.comp_T_zpow n⟩
  simpa only [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul] using hg.comp_T_zpow (-n)

/-- **Well-definedness at the cusp.**  Let `f` be weakly modular of weight `k` for a subgroup
`Γ ≤ SL(2, ℤ)`.  If `γ' = δ * γ * η` with `δ ∈ Γ` and `η = ± T ^ n` (so that `γ'` and `γ`
represent the same cusp `[γ ∞]` of `Γ`), then `f` has at most exponential growth at the cusp
represented by `γ'` iff it has at most exponential growth at the cusp represented by `γ`.
Hence at most exponential growth at a cusp is independent of the chosen representative. -/
theorem hasAtMostExpGrowthAtCusp_congr {k : ℤ} {f : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hf : ∀ δ ∈ Γ, f ∣[k] δ = f) {γ γ' δ η : SL(2, ℤ)} (hδ : δ ∈ Γ) {n : ℤ}
    (hη : η = ModularGroup.T ^ n ∨ η = -ModularGroup.T ^ n) (hγ' : γ' = δ * γ * η) :
    HasAtMostExpGrowthAtCusp k γ' f ↔ HasAtMostExpGrowthAtCusp k γ f := by
  unfold HasAtMostExpGrowthAtCusp
  rw [hγ', SlashAction.slash_mul, SlashAction.slash_mul, hf δ hδ]
  rcases hη with rfl | rfl
  · rw [slash_T_zpow, hasAtMostExpGrowthAtImInfty_comp_T_zpow_iff]
  · rw [slash_neg_T_zpow, hasAtMostExpGrowthAtImInfty_const_mul_iff (zpow_ne_zero _ (by norm_num)),
      hasAtMostExpGrowthAtImInfty_comp_T_zpow_iff]

end RepresentativeIndependence

end UpperHalfPlane
