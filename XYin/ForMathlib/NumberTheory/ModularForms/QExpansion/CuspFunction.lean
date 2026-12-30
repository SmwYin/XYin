/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import XYin.ForMathlib.Analysis.Meromorphic.Basic

/-!
# Cusp functions, changes of parameter and limits at infinity

For a positive period, the q-parameter tends to zero at `i∞`. Continuity of the cusp
function at zero therefore determines the limit of the original periodic function.
On the punctured unit disc the change of parameter `qₖ(T τ) = φ(qₕ(τ))` gives the corresponding
change of cusp functions. If `φ` is analytic and fixes zero, meromorphy is preserved.

* `cuspFunction_comp_eventuallyEq`, `cuspFunction_comp₂_eventuallyEq`:
  away from `q = 0` the cusp function is computed pointwise,
  so it commutes with every pointwise operation on a punctured neighborhood of `0`.
* `meromorphicAt_cuspFunction_add`, `_mul`, `_neg`, `_sub`, `_const_mul`, `_pow`, `_inv`,
  `_div`, `_polynomial_eval`, `_finset_sum`, `_finset_prod`: meromorphy at the cusp is closed
  under pointwise operations.
-/

public section

open Filter Function UpperHalfPlane
open scoped Topology

local notation "𝕢" => Periodic.qParam

/-- A periodic function whose cusp function is continuous at `0` tends at `i∞` to the value of
its cusp function at `0`. -/
theorem UpperHalfPlane.tendsto_atImInfty_of_continuousAt_cuspFunction {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h)
    (hf : ContinuousAt (cuspFunction h f) 0) : Tendsto f atImInfty (𝓝 (cuspFunction h f 0)) := by
  simpa only [Function.comp_def, eq_cuspFunction _ hh.ne' hper] using
    hf.tendsto.comp (qParam_tendsto_atImInfty hh)

/-- If `f` tends to `a` at `i∞`, then its cusp function takes the value `a` at `q = 0`. -/
lemma cuspFunction_apply_zero_of_tendsto {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {a : ℂ}
    (hf : Tendsto f atImInfty (𝓝 a)) : cuspFunction h f 0 = a := by
  simpa [cuspFunction, Periodic.cuspFunction, comp_def] using
    (hf.comp (tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh))).limUnder_eq

/-! ### The punctured unit disc and the transport lemmas -/

/-- The open unit ball belongs to the punctured neighborhood filter at zero. -/
lemma norm_lt_one_mem_nhdsNE_zero {E : Type*} [SeminormedAddCommGroup E] :
    {q : E | ‖q‖ < 1} ∈ 𝓝[≠] (0 : E) :=
  nhdsWithin_le_nhds <| by
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : E) zero_lt_one

/-- Points sufficiently close to zero in the punctured neighborhood lie in the unit ball. -/
lemma eventually_ne_zero_and_norm_lt_one {E : Type*} [SeminormedAddCommGroup E] :
    ∀ᶠ q : E in 𝓝[≠] 0, q ≠ 0 ∧ ‖q‖ < 1 :=
  eventually_mem_nhdsWithin.and norm_lt_one_mem_nhdsNE_zero

/-- Away from `q = 0` the cusp function is computed pointwise. -/
lemma cuspFunction_apply_of_ne_zero (h : ℝ) (f : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspFunction h f q = f (ofComplex (Periodic.invQParam h q)) :=
  Periodic.cuspFunction_eq_of_nonzero _ _ hq

/-- **Transport lemma**: on a punctured neighborhood of `0`, the cusp function of `f` is
`f ∘ ofComplex ∘ invQParam h`. -/
lemma cuspFunction_eventuallyEq_comp (h : ℝ) (f : ℍ → ℂ) :
    cuspFunction h f =ᶠ[𝓝[≠] 0] f ∘ ofComplex ∘ Periodic.invQParam h := by
  filter_upwards [self_mem_nhdsWithin] with q hq using cuspFunction_apply_of_ne_zero h f hq

/-- If the cusp function of `f` agrees with `G` on a punctured neighborhood of `0` and `G` is
continuous at `0`, then the (`limUnder`-defined) value of the cusp function at `0` is `G 0`. -/
lemma cuspFunction_apply_zero_eq {h : ℝ} {f : ℍ → ℂ} {G : ℂ → ℂ}
    (hEq : cuspFunction h f =ᶠ[𝓝[≠] (0 : ℂ)] G) (hG : ContinuousAt G 0) :
    cuspFunction h f 0 = G 0 := by
  rw [cuspFunction, Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact ((tendsto_nhdsWithin_of_tendsto_nhds hG.tendsto).congr' hEq.symm).limUnder_eq

/-- If the cusp function of `f` agrees on a punctured neighborhood of `0` with a function `G`
analytic at `0`, then the cusp function is itself analytic at `0`. -/
lemma analyticAt_cuspFunction_of_eventuallyEq {h : ℝ} {f : ℍ → ℂ} {G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) (hEq : cuspFunction h f =ᶠ[𝓝[≠] (0 : ℂ)] G) :
    AnalyticAt ℂ (cuspFunction h f) 0 :=
  hG.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hEq
    (cuspFunction_apply_zero_eq hEq hG.continuousAt)).symm

namespace UpperHalfPlane

/-- For a nonpositive period, the cusp function is locally the value at the fallback point. -/
lemma cuspFunction_eventuallyEq_const_of_nonpos {h : ℝ} (hh : h ≤ 0) (f : ℍ → ℂ) :
    cuspFunction h f =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ f (ofComplex 0) := by
  have hEq : cuspFunction h f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ f (ofComplex 0) := by
    filter_upwards [eventually_ne_zero_and_norm_lt_one] with q ⟨hq, hqn⟩
    have him : (Periodic.invQParam h q).im ≤ 0 := by
      rw [Periodic.im_invQParam]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (neg_nonneg.mpr hh) (by positivity))
        (Real.log_nonpos (norm_nonneg _) hqn.le)
    rw [cuspFunction_apply_of_ne_zero _ _ hq,
      ofComplex_apply_eq_of_im_nonpos (w' := (0 : ℂ)) him (by simp)]
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hEq (cuspFunction_apply_zero_eq hEq
    continuousAt_const)

section ChangeParameter

variable {h k : ℝ} {f : ℍ → ℂ} {T : ℍ → ℍ} {φ : ℂ → ℂ}

/-- A change of q-parameter gives a pointwise identity on the punctured unit disc. -/
theorem cuspFunction_comp_eq_of_qParam (hh : 0 < h) (hk : k ≠ 0)
    (hf : Periodic (f ∘ ofComplex) k) (hT : ∀ τ : ℍ, 𝕢 k (T τ) = φ (𝕢 h τ))
    {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    cuspFunction h (f ∘ T) q = cuspFunction k f (φ q) := by
  have hi := Periodic.im_invQParam_pos_of_norm_lt_one hh hq' hq
  let τ : ℍ := ⟨Periodic.invQParam h q, hi⟩
  have hτ : 𝕢 h τ = q := Periodic.qParam_right_inv hh.ne' hq
  have hw := hT τ
  rw [hτ] at hw
  rw [← hw, eq_cuspFunction (T τ) hk hf, cuspFunction_apply_of_ne_zero _ _ hq,
    ofComplex_apply_of_im_pos hi]
  rfl

/-- The punctured germs of cusp functions transform by composition with `φ`. -/
theorem cuspFunction_comp_eventuallyEq_of_qParam (hh : 0 < h) (hk : k ≠ 0)
    (hf : Periodic (f ∘ ofComplex) k) (hT : ∀ τ : ℍ, 𝕢 k (T τ) = φ (𝕢 h τ)) :
    cuspFunction h (f ∘ T) =ᶠ[𝓝[≠] 0] cuspFunction k f ∘ φ :=
  eventually_ne_zero_and_norm_lt_one.mono fun _ hq ↦
    cuspFunction_comp_eq_of_qParam hh hk hf hT hq.1 hq.2

/-- An analytic change of q-parameter fixing zero preserves meromorphy at the cusp. -/
theorem meromorphicAt_cuspFunction_comp_of_qParam (hh : 0 < h) (hk : k ≠ 0)
    (hf : Periodic (f ∘ ofComplex) k) (hT : ∀ τ : ℍ, 𝕢 k (T τ) = φ (𝕢 h τ))
    (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0 = 0) (hm : MeromorphicAt (cuspFunction k f) 0) :
    MeromorphicAt (cuspFunction h (f ∘ T)) 0 := by
  have hm' : MeromorphicAt (cuspFunction k f) (φ 0) := h0.symm ▸ hm
  exact (hm'.comp_analyticAt hφ).congr (cuspFunction_comp_eventuallyEq_of_qParam hh hk hf hT).symm

end ChangeParameter

end UpperHalfPlane

/-- For a nonpositive period the cusp function is constant (a junk value) near `0`, hence
analytic there. -/
lemma analyticAt_cuspFunction_of_nonpos {h : ℝ} {f : ℍ → ℂ} (hh : h ≤ 0) :
    AnalyticAt ℂ (cuspFunction h f) 0 :=
  analyticAt_const.congr (UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos hh f).symm

/-- The cusp function commutes with post-composition, on a punctured neighborhood of `0`. -/
lemma cuspFunction_comp_eventuallyEq (h : ℝ) (φ : ℂ → ℂ) (f : ℍ → ℂ) :
    cuspFunction h (fun τ ↦ φ (f τ)) =ᶠ[𝓝[≠] 0] fun q ↦ φ (cuspFunction h f q) := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [cuspFunction_apply_of_ne_zero h _ hq]

/-- The cusp function commutes with binary pointwise operations, on a punctured neighborhood
of `0`. -/
lemma cuspFunction_comp₂_eventuallyEq (h : ℝ) (op : ℂ → ℂ → ℂ) (f g : ℍ → ℂ) :
    cuspFunction h (fun τ ↦ op (f τ) (g τ)) =ᶠ[𝓝[≠] 0]
      fun q ↦ op (cuspFunction h f q) (cuspFunction h g q) := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [cuspFunction_apply_of_ne_zero h _ hq]

/-- The cusp function of a constant function is that constant. (Not `@[simp]`: it would turn
`meromorphicAt_cuspFunction_const` into `True` under `simpa`, while goals stated with
`(1 : ℍ → ℂ)` or `(0 : ℍ → ℂ)` keep their form.) -/
lemma cuspFunction_const (h : ℝ) (a : ℂ) : cuspFunction h (fun _ : ℍ ↦ a) = fun _ ↦ a := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [cuspFunction, Periodic.cuspFunction, Function.comp_def] using
      tendsto_const_nhds.limUnder_eq
  · exact cuspFunction_apply_of_ne_zero h _ hq

/-- The cusp function of a constant function is analytic at `0`. -/
lemma analyticAt_cuspFunction_const (h : ℝ) (a : ℂ) :
    AnalyticAt ℂ (cuspFunction h (fun _ : ℍ ↦ a)) 0 := by
  simp [cuspFunction_const, analyticAt_const]

/-- The q-expansion of a constant function is the corresponding constant power series. -/
@[simp] lemma qExpansion_const (h : ℝ) (a : ℂ) :
    qExpansion h (fun _ : ℍ ↦ a) = PowerSeries.C a := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm <;>
    simp [qExpansion_coeff, cuspFunction_const, iteratedDeriv_const, PowerSeries.coeff_C, *]

/-! ### Meromorphy at the cusp is closed under pointwise operations -/

/-- Cusp meromorphicity is preserved by pointwise addition. -/
lemma meromorphicAt_cuspFunction_add {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ + g τ)) 0 :=
  (hf.add hg).congr (cuspFunction_comp₂_eventuallyEq h (· + ·) f g).symm

/-- Cusp meromorphicity is preserved by pointwise multiplication. -/
lemma meromorphicAt_cuspFunction_mul {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ * g τ)) 0 :=
  (hf.mul hg).congr (cuspFunction_comp₂_eventuallyEq h (· * ·) f g).symm

/-- A constant function is meromorphic in every cusp parameter. -/
lemma meromorphicAt_cuspFunction_const (h : ℝ) (a : ℂ) :
    MeromorphicAt (cuspFunction h (fun _ : ℍ ↦ a)) 0 :=
  (analyticAt_cuspFunction_const h a).meromorphicAt

/-- Cusp meromorphicity is preserved by pointwise negation. -/
lemma meromorphicAt_cuspFunction_neg {h : ℝ} {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ -f τ)) 0 :=
  hf.neg.congr (cuspFunction_comp_eventuallyEq h (-·) f).symm

/-- Cusp meromorphicity is preserved by pointwise subtraction. -/
lemma meromorphicAt_cuspFunction_sub {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ - g τ)) 0 :=
  (hf.sub hg).congr (cuspFunction_comp₂_eventuallyEq h (· - ·) f g).symm

/-- Cusp meromorphicity is preserved by multiplication with a constant. -/
lemma meromorphicAt_cuspFunction_const_mul {h : ℝ} (a : ℂ) {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ a * f τ)) 0 :=
  meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const h a) hf

/-- Cusp meromorphicity is preserved by scalar multiplication. -/
lemma meromorphicAt_cuspFunction_smul {R : Type*} [SMul R ℂ] [IsScalarTower R ℂ ℂ]
    {h : ℝ} (a : R) {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) : MeromorphicAt (cuspFunction h (a • f)) 0 := by
  simpa only [Pi.smul_def, smul_mul_assoc, one_mul] using
    meromorphicAt_cuspFunction_const_mul (a • (1 : ℂ)) hf

/-- Cusp meromorphicity is preserved by pointwise powers. -/
lemma meromorphicAt_cuspFunction_pow {h : ℝ} {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (n : ℕ) : MeromorphicAt (cuspFunction h (fun τ ↦ f τ ^ n)) 0 :=
  (hf.pow n).congr (cuspFunction_comp_eventuallyEq h (· ^ n) f).symm

/-- Cusp meromorphicity is preserved by pointwise inversion. -/
lemma meromorphicAt_cuspFunction_inv {h : ℝ} {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ (f τ)⁻¹)) 0 :=
  hf.inv.congr (cuspFunction_comp_eventuallyEq h (·⁻¹) f).symm

/-- Cusp meromorphicity is preserved by pointwise division. -/
lemma meromorphicAt_cuspFunction_div {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ / g τ)) 0 :=
  (hf.div hg).congr (cuspFunction_comp₂_eventuallyEq h (· / ·) f g).symm

/-- Cusp meromorphicity is preserved by evaluating a polynomial. -/
lemma meromorphicAt_cuspFunction_polynomial_eval {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (P : Polynomial ℂ) :
    MeromorphicAt (cuspFunction h (fun τ ↦ P.eval (f τ))) 0 :=
  (hf.polynomial_eval P).congr (cuspFunction_comp_eventuallyEq h (fun x ↦ P.eval x) f).symm

/-- A finite pointwise sum of cusp-meromorphic functions is cusp-meromorphic. -/
lemma meromorphicAt_cuspFunction_finset_sum {ι : Type*} {h : ℝ} {s : Finset ι} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) :
    MeromorphicAt (cuspFunction h (∑ i ∈ s, f i)) 0 :=
  Finset.sum_induction _ (fun F ↦ MeromorphicAt (cuspFunction h F) 0)
    (fun _ _ ↦ meromorphicAt_cuspFunction_add) (meromorphicAt_cuspFunction_const h 0) hf

/-- A finite pointwise product of cusp-meromorphic functions is cusp-meromorphic. -/
lemma meromorphicAt_cuspFunction_finset_prod {ι : Type*} {h : ℝ} {s : Finset ι} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) :
    MeromorphicAt (cuspFunction h (∏ i ∈ s, f i)) 0 :=
  Finset.prod_induction _ (fun F ↦ MeromorphicAt (cuspFunction h F) 0)
    (fun _ _ ↦ meromorphicAt_cuspFunction_mul) (meromorphicAt_cuspFunction_const h 1) hf

/-- On the punctured unit disc, the cusp function of `𝕢 h τ ^ n * f τ` is `q ^ n` times the
cusp function of `f`. -/
lemma cuspFunction_qpow_mul_eq {h : ℝ} (hh : 0 < h) (f : ℍ → ℂ) {n : ℕ} {q : ℂ} (hq0 : q ≠ 0)
    (hqnorm : ‖q‖ < 1) :
    cuspFunction h (fun τ ↦ (𝕢 h τ) ^ n * f τ) q = q ^ n * cuspFunction h f q := by
  simp [cuspFunction_apply_of_ne_zero h _ hq0,
    ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hh hqnorm hq0),
    Periodic.qParam_right_inv hh.ne' hq0]

/-- On a punctured neighborhood of `0`, the cusp function of `𝕢 h τ ^ n * f τ` is `q ^ n`
times the cusp function of `f`. -/
lemma cuspFunction_qpow_mul_eventuallyEq {h : ℝ} (hh : 0 < h) (f : ℍ → ℂ) (n : ℕ) :
    cuspFunction h (fun τ ↦ (𝕢 h τ) ^ n * f τ) =ᶠ[𝓝[≠] 0] fun q ↦ q ^ n * cuspFunction h f q :=
  eventually_ne_zero_and_norm_lt_one.mono fun _ hq ↦ cuspFunction_qpow_mul_eq hh f hq.1 hq.2
