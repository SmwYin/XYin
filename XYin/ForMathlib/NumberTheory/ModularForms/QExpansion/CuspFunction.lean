/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Inverse
public import XYin.ForMathlib.Algebra.Group.Hom
public import XYin.ForMathlib.Analysis.Complex.Periodic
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

/-- Points sufficiently close to zero in the punctured neighborhood lie in the unit ball. -/
lemma eventually_ne_zero_and_norm_lt_one {E : Type*} [SeminormedAddCommGroup E] :
    ∀ᶠ q : E in 𝓝[≠] 0, q ≠ 0 ∧ ‖q‖ < 1 :=
  Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun _ h ↦ ⟨h.2, mem_ball_zero_iff.mp h.1⟩⟩

/-- The inverse parameter gives a preimage in the upper half-plane on the punctured disc. -/
lemma UpperHalfPlane.qParam_ofComplex_invQParam {h : ℝ} (hh : 0 < h) {q : ℂ}
    (hq : q ≠ 0) (hn : ‖q‖ < 1) : 𝕢 h (ofComplex (Periodic.invQParam h q)) = q := by
  rw [ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hh hn hq),
    Periodic.qParam_right_inv hh.ne' hq]

/-- The positive-width q-parameter maps the filter at infinity onto the punctured
neighbourhood filter of zero. -/
theorem UpperHalfPlane.map_qParam_atImInfty {h : ℝ} (hh : 0 < h) :
    Filter.map (fun τ : ℍ ↦ 𝕢 h τ) atImInfty = 𝓝[≠] (0 : ℂ) := by
  have ht := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh)
  refine le_antisymm ((Periodic.qParam_tendsto hh).comp tendsto_coe_atImInfty)
    (le_trans ?_ (map_mono ht))
  have he : (fun τ : ℍ ↦ 𝕢 h τ) ∘ (ofComplex ∘ Periodic.invQParam h) =ᶠ[𝓝[≠] 0] id :=
    eventually_ne_zero_and_norm_lt_one.mono fun _ hq ↦ qParam_ofComplex_invQParam hh hq.1 hq.2
  rw [map_map, map_congr he, map_id]

/-- If a function factors through the q-parameter near infinity, its limits are exactly
the punctured limits of the factor. No topology on the codomain is required. -/
theorem UpperHalfPlane.tendsto_iff_of_eventuallyEq_comp_qParam {α : Type*} {h : ℝ}
    {f : ℍ → α} {G : ℂ → α} {l : Filter α} (hh : 0 < h)
    (he : f =ᶠ[atImInfty] fun τ ↦ G (𝕢 h τ)) :
    Tendsto G (𝓝[≠] 0) l ↔ Tendsto f atImInfty l := by
  rw [← map_qParam_atImInfty hh, tendsto_map'_iff]
  exact tendsto_congr' he.symm

/-- Away from `q = 0` the cusp function is computed pointwise. -/
lemma cuspFunction_apply_of_ne_zero (h : ℝ) (f : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspFunction h f q = f (ofComplex (Periodic.invQParam h q)) :=
  Periodic.cuspFunction_eq_of_nonzero _ _ hq

/-- **Transport lemma**: on a punctured neighborhood of `0`, the cusp function of `f` is
`f ∘ ofComplex ∘ invQParam h`. -/
lemma cuspFunction_eventuallyEq_comp (h : ℝ) (f : ℍ → ℂ) :
    cuspFunction h f =ᶠ[𝓝[≠] 0] f ∘ ofComplex ∘ Periodic.invQParam h :=
  Function.update_eventuallyEq_nhdsNE _ _ _ _

/-- A limit at infinity gives a punctured limit for the cusp function, even without periodicity. -/
theorem UpperHalfPlane.tendsto_cuspFunction {h : ℝ} {f : ℍ → ℂ} {l : Filter ℂ} (hh : 0 < h)
    (hf : Tendsto f atImInfty l) : Tendsto (cuspFunction h f) (𝓝[≠] 0) l :=
  Periodic.tendsto_cuspFunction hh (hf.comp tendsto_comap_im_ofComplex)

/-- For a periodic function, limits at infinity and punctured limits at the cusp are equivalent.
The target filter can describe either a finite limit or escape to infinity. -/
theorem UpperHalfPlane.tendsto_cuspFunction_iff {h : ℝ} {f : ℍ → ℂ} {l : Filter ℂ}
    (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h) :
    Tendsto (cuspFunction h f) (𝓝[≠] 0) l ↔ Tendsto f atImInfty l :=
  tendsto_iff_of_eventuallyEq_comp_qParam hh
    (Eventually.of_forall fun τ ↦ (eq_cuspFunction τ hh.ne' hper).symm)

/-- A periodic function whose cusp function is continuous at `0` tends at `i∞` to the value of
its cusp function at `0`. -/
theorem UpperHalfPlane.tendsto_atImInfty_of_continuousAt_cuspFunction {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h)
    (hf : ContinuousAt (cuspFunction h f) 0) : Tendsto f atImInfty (𝓝 (cuspFunction h f 0)) :=
  (tendsto_cuspFunction_iff hh hper).mp (hf.tendsto.mono_left nhdsWithin_le_nhds)

/-- If `f` tends to `a` at `i∞`, then its cusp function takes the value `a` at `q = 0`. -/
lemma cuspFunction_apply_zero_of_tendsto {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {a : ℂ}
    (hf : Tendsto f atImInfty (𝓝 a)) : cuspFunction h f 0 = a :=
  (Periodic.cuspFunction_zero_eq_limUnder_nhds_ne h (f ∘ ofComplex)).trans
    (tendsto_cuspFunction hh hf).limUnder_eq

/-! ### Extending punctured germs across zero -/

/-- If both functions are assigned their punctured `limUnder` value at `x`, agreement
away from `x` extends across `x`, even when there is no limit. -/
theorem Filter.EventuallyEq.nhds_of_both_eq_limUnder {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {F G : X → Y} (he : F =ᶠ[𝓝[≠] x] G)
    (hF : F x = @limUnder _ _ _ ⟨F x⟩ (𝓝[≠] x) F)
    (hG : G x = @limUnder _ _ _ ⟨G x⟩ (𝓝[≠] x) G) : F =ᶠ[𝓝 x] G :=
  eventuallyEq_nhds_of_eventuallyEq_nhdsNE he <| hF.trans
    ((congrArg (@Filter.lim Y _ ⟨F x⟩) (map_congr he)).trans hG.symm)

/-- At a non-isolated point, a function assigned its punctured limit agrees locally with
any continuous extension of its punctured germ. -/
theorem Filter.EventuallyEq.nhds_of_eq_limUnder {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {x : X} [(𝓝[≠] x).NeBot] {F G : X → Y}
    (he : F =ᶠ[𝓝[≠] x] G) (hF : F x = @limUnder _ _ _ ⟨F x⟩ (𝓝[≠] x) F)
    (hG : ContinuousAt G x) : F =ᶠ[𝓝 x] G :=
  he.nhds_of_both_eq_limUnder hF (hG.continuousWithinAt.tendsto.limUnder_eq.symm)

/-- A continuous extension of the punctured cusp function agrees with it near zero. -/
lemma cuspFunction_eventuallyEq_of_continuousAt {h : ℝ} {f : ℍ → ℂ} {G : ℂ → ℂ}
    (hEq : cuspFunction h f =ᶠ[𝓝[≠] (0 : ℂ)] G) (hG : ContinuousAt G 0) :
    cuspFunction h f =ᶠ[𝓝 (0 : ℂ)] G :=
  hEq.nhds_of_eq_limUnder (Periodic.cuspFunction_zero_eq_limUnder_nhds_ne h (f ∘ ofComplex)) hG

/-- If the cusp function of `f` agrees on a punctured neighborhood of `0` with a function `G`
analytic at `0`, then the cusp function is itself analytic at `0`. -/
lemma analyticAt_cuspFunction_of_eventuallyEq {h : ℝ} {f : ℍ → ℂ} {G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) (hEq : cuspFunction h f =ᶠ[𝓝[≠] (0 : ℂ)] G) :
    AnalyticAt ℂ (cuspFunction h f) 0 :=
  hG.congr (cuspFunction_eventuallyEq_of_continuousAt hEq hG.continuousAt).symm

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
  exact cuspFunction_eventuallyEq_of_continuousAt hEq continuousAt_const

section ChangeParameter

variable {h k : ℝ} {f : ℍ → ℂ} {T : ℍ → ℍ} {φ : ℂ → ℂ}

/-- A relation among the q-parameter and two function values near infinity descends
to the corresponding relation on the punctured neighborhood of zero. -/
theorem eventually_cuspFunction_of_qParam (hh : 0 < h) {g : ℍ → ℂ} {P : ℂ → ℂ → ℂ → Prop}
    (he : ∀ᶠ τ : ℍ in atImInfty, P (𝕢 h τ) (f τ) (g τ)) :
    ∀ᶠ q in 𝓝[≠] 0, P q (cuspFunction h f q) (cuspFunction h g q) := by
  have ht := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh)
  filter_upwards [ht.eventually he, eventually_ne_zero_and_norm_lt_one] with q hq ⟨hq0, hqn⟩
  simpa only [comp_apply, cuspFunction_apply_of_ne_zero _ _ hq0,
    qParam_ofComplex_invQParam hh hq0 hqn] using hq

/-- Near the cusp, a relation between `f`, the q-parameter and `g` need only hold for
sufficiently large imaginary parts. No periodicity is required. -/
theorem cuspFunction_eventuallyEq_of_qParam (hh : 0 < h) {g : ℍ → ℂ} {Φ : ℂ → ℂ → ℂ}
    (he : f =ᶠ[atImInfty] fun τ ↦ Φ (𝕢 h τ) (g τ)) :
    cuspFunction h f =ᶠ[𝓝[≠] 0] fun q ↦ Φ q (cuspFunction h g q) :=
  eventually_cuspFunction_of_qParam hh (f := f) (g := g) (P := fun q a b ↦ a = Φ q b) he

/-- A local factorisation through the q-parameter determines the punctured cusp germ. -/
theorem cuspFunction_eventuallyEq_of_eventuallyEq_comp_qParam (hh : 0 < h) {G : ℂ → ℂ}
    (he : ∀ᶠ τ in atImInfty, f τ = G (𝕢 h τ)) : cuspFunction h f =ᶠ[𝓝[≠] 0] G :=
  eventually_cuspFunction_of_qParam hh (f := f) (g := f) (P := fun q a _ ↦ a = G q) he

/-- A change of q-parameter gives a pointwise identity on the punctured unit disc. -/
theorem cuspFunction_comp_eq_of_qParam (hh : 0 < h) (hk : k ≠ 0)
    (hf : Periodic (f ∘ ofComplex) k) (hT : ∀ τ : ℍ, 𝕢 k (T τ) = φ (𝕢 h τ))
    {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    cuspFunction h (f ∘ T) q = cuspFunction k f (φ q) := by
  rw [cuspFunction_apply_of_ne_zero _ _ hq, comp_apply, ← eq_cuspFunction _ hk hf, hT,
    qParam_ofComplex_invQParam hh hq hq']

/-- For punctured germs, the change of parameter need only hold near infinity. -/
theorem cuspFunction_comp_eventuallyEq_of_eventually_qParam (hh : 0 < h) (hk : k ≠ 0)
    (hf : Periodic (f ∘ ofComplex) k) (hT : ∀ᶠ τ in atImInfty, 𝕢 k (T τ) = φ (𝕢 h τ)) :
    cuspFunction h (f ∘ T) =ᶠ[𝓝[≠] 0] cuspFunction k f ∘ φ :=
  cuspFunction_eventuallyEq_of_eventuallyEq_comp_qParam hh (hT.mono fun τ hτ ↦
    (eq_cuspFunction (T τ) hk hf).symm.trans (congrArg (cuspFunction k f) hτ))

/-- The punctured germs of cusp functions transform by composition with `φ`. -/
theorem cuspFunction_comp_eventuallyEq_of_qParam (hh : 0 < h) (hk : k ≠ 0)
    (hf : Periodic (f ∘ ofComplex) k) (hT : ∀ τ : ℍ, 𝕢 k (T τ) = φ (𝕢 h τ)) :
    cuspFunction h (f ∘ T) =ᶠ[𝓝[≠] 0] cuspFunction k f ∘ φ :=
  cuspFunction_comp_eventuallyEq_of_eventually_qParam hh hk hf (Eventually.of_forall hT)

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

/-! ### Inversion at a nonzero cusp value -/

namespace UpperHalfPlane

variable {h : ℝ} {f : ℍ → ℂ}

/-- Analyticity of a post-composition of the cusp function suffices for analyticity
of the cusp function of the composite. -/
theorem analyticAt_cuspFunction_comp {φ : ℂ → ℂ} (hc : AnalyticAt ℂ (φ ∘ cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h (φ ∘ f)) 0 :=
  analyticAt_cuspFunction_of_eventuallyEq hc (cuspFunction_comp_eventuallyEq h φ f)

/-- A nonzero analytic cusp germ has an analytic inverse at the cusp. -/
theorem analyticAt_cuspFunction_inv (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hn : cuspFunction h f 0 ≠ 0) : AnalyticAt ℂ (cuspFunction h f⁻¹) 0 :=
  analyticAt_cuspFunction_comp (φ := (·⁻¹)) (f := f) (hf.inv hn)

/-- A punctured inverse of an analytic cusp germ with nonzero constant term gives an
inverse of the q-expansion. -/
theorem qExpansion_mul_eq_one_of_eventuallyEq_inv {g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hn : cuspFunction h f 0 ≠ 0)
    (he : cuspFunction h g =ᶠ[𝓝[≠] (0 : ℂ)] (cuspFunction h f)⁻¹) :
    qExpansion h f * qExpansion h g = 1 := by
  have hg := analyticAt_cuspFunction_of_eventuallyEq (hf.inv hn) he
  have hfg : cuspFunction h (f * g) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    refine cuspFunction_eventuallyEq_of_continuousAt ?_ continuousAt_const
    refine (cuspFunction_comp₂_eventuallyEq h (· * ·) f g).trans ?_
    filter_upwards [he, (hf.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with z hz hnz
    rw [hz, Pi.inv_apply, mul_inv_cancel₀ hnz]
  rw [← qExpansion_mul hf hg, ← qExpansion_one h]
  ext n
  rw [qExpansion_coeff, qExpansion_coeff, Pi.one_def, cuspFunction_const, hfg.iteratedDeriv_eq n]

/-- The q-expansions of a function and its inverse multiply to one whenever the cusp
function is analytic and nonzero at zero. Zeros away from the cusp are allowed. -/
theorem qExpansion_mul_inv (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hn : cuspFunction h f 0 ≠ 0) :
    qExpansion h f * qExpansion h f⁻¹ = 1 :=
  qExpansion_mul_eq_one_of_eventuallyEq_inv hf hn (cuspFunction_comp_eventuallyEq h (·⁻¹) f)

/-- Inversion commutes with q-expansion if both cusp functions are analytic.
This includes the identically zero germ. -/
theorem qExpansion_inv_of_analyticAt_inv
    (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hi : AnalyticAt ℂ (cuspFunction h f⁻¹) 0) :
    qExpansion h f⁻¹ = (qExpansion h f)⁻¹ := by
  have aux {g : ℍ → ℂ} (hg : AnalyticAt ℂ (cuspFunction h g) 0)
      (hg' : AnalyticAt ℂ (cuspFunction h g⁻¹) 0) :
      qExpansion h g * qExpansion h g⁻¹ * qExpansion h g = qExpansion h g := by
    have hgg : AnalyticAt ℂ (cuspFunction h (g * g⁻¹)) 0 := by
      rw [cuspFunction_mul hg.continuousAt hg'.continuousAt]
      exact hg.mul hg'
    rw [← qExpansion_mul hg hg', ← qExpansion_mul hgg hg]
    congr 1
    ext z
    simp [mul_inv_mul_cancel]
  rcases eq_zero_or_mul_eq_one_of_mul_mul_eq_self (aux hf hi)
      (by simpa only [inv_inv] using aux hi (by simpa only [inv_inv] using hf)) with ⟨ha, hb⟩ | hm
  · rw [hb, ha]
    exact (PowerSeries.inv_eq_zero.mpr (map_zero _)).symm
  have hc := congrArg (PowerSeries.constantCoeff (R := ℂ)) hm
  rw [map_mul, map_one] at hc
  exact (PowerSeries.eq_inv_iff_mul_eq_one (right_ne_zero_of_mul_eq_one hc)).mpr hm

/-- For an analytic cusp germ with nonzero value, inversion commutes with q-expansion. -/
theorem qExpansion_inv (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hn : cuspFunction h f 0 ≠ 0) :
    qExpansion h f⁻¹ = (qExpansion h f)⁻¹ :=
  qExpansion_inv_of_analyticAt_inv hf (analyticAt_cuspFunction_inv hf hn)

end UpperHalfPlane

/-! ### Meromorphy at the cusp is closed under pointwise operations -/

/-- Functions whose width-`h` cusp function is meromorphic at the origin. -/
@[expose] noncomputable def UpperHalfPlane.cuspMeromorphicSubalgebra (h : ℝ) :
    Subalgebra ℂ (ℍ → ℂ) :=
  ((MeromorphicAt.subalgebra ℂ (0 : ℂ)).comap
    (AlgHom.pi fun q ↦ Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) (ofComplex (Periodic.invQParam h q)))).copy
    {f | MeromorphicAt (cuspFunction h f) 0} (Set.ext fun _ ↦ MeromorphicAt.update_iff)

/-- Cusp meromorphicity is preserved by pointwise addition. -/
lemma meromorphicAt_cuspFunction_add {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ + g τ)) 0 :=
  (cuspMeromorphicSubalgebra h).add_mem (x := f) (y := g) hf hg

/-- Cusp meromorphicity is preserved by pointwise multiplication. -/
lemma meromorphicAt_cuspFunction_mul {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ * g τ)) 0 :=
  (cuspMeromorphicSubalgebra h).mul_mem (x := f) (y := g) hf hg

/-- A constant function is meromorphic in every cusp parameter. -/
lemma meromorphicAt_cuspFunction_const (h : ℝ) (a : ℂ) :
    MeromorphicAt (cuspFunction h (fun _ : ℍ ↦ a)) 0 :=
  (analyticAt_cuspFunction_const h a).meromorphicAt

/-- Cusp meromorphicity is preserved by pointwise negation. -/
lemma meromorphicAt_cuspFunction_neg {h : ℝ} {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ -f τ)) 0 :=
  (cuspMeromorphicSubalgebra h).neg_mem (x := f) hf

/-- Cusp meromorphicity is preserved by pointwise subtraction. -/
lemma meromorphicAt_cuspFunction_sub {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ - g τ)) 0 :=
  (cuspMeromorphicSubalgebra h).sub_mem (x := f) (y := g) hf hg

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
  (cuspMeromorphicSubalgebra h).pow_mem (x := f) hf n

/-- Cusp meromorphicity is preserved by pointwise inversion. -/
lemma meromorphicAt_cuspFunction_inv {h : ℝ} {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ (f τ)⁻¹)) 0 := by
  simp only [cuspFunction, Periodic.cuspFunction, MeromorphicAt.update_iff] at hf ⊢
  exact hf.inv

/-- Cusp meromorphicity is preserved by pointwise division. -/
lemma meromorphicAt_cuspFunction_div {h : ℝ} {f g : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    MeromorphicAt (cuspFunction h (fun τ ↦ f τ / g τ)) 0 := by
  simp only [cuspFunction, Periodic.cuspFunction, MeromorphicAt.update_iff] at hf hg ⊢
  exact hf.div hg

/-- Cusp meromorphicity is preserved by evaluating a polynomial. -/
lemma meromorphicAt_cuspFunction_polynomial_eval {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (P : Polynomial ℂ) :
    MeromorphicAt (cuspFunction h (fun τ ↦ P.eval (f τ))) 0 := by
  simp only [cuspFunction, Periodic.cuspFunction, MeromorphicAt.update_iff] at hf ⊢
  exact hf.polynomial_eval P

/-- A finite pointwise sum of cusp-meromorphic functions is cusp-meromorphic. -/
lemma meromorphicAt_cuspFunction_finset_sum {ι : Type*} {h : ℝ} {s : Finset ι} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) :
    MeromorphicAt (cuspFunction h (∑ i ∈ s, f i)) 0 :=
  (cuspMeromorphicSubalgebra h).sum_mem (f := f) hf

/-- A finite pointwise product of cusp-meromorphic functions is cusp-meromorphic. -/
lemma meromorphicAt_cuspFunction_finset_prod {ι : Type*} {h : ℝ} {s : Finset ι} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) :
    MeromorphicAt (cuspFunction h (∏ i ∈ s, f i)) 0 :=
  (cuspMeromorphicSubalgebra h).prod_mem (f := f) hf

/-- On the punctured unit disc, the cusp function of `𝕢 h τ ^ n * f τ` is `q ^ n` times the
cusp function of `f`. -/
lemma cuspFunction_qpow_mul_eq {h : ℝ} (hh : 0 < h) (f : ℍ → ℂ) {n : ℕ} {q : ℂ} (hq0 : q ≠ 0)
    (hqnorm : ‖q‖ < 1) :
    cuspFunction h (fun τ ↦ (𝕢 h τ) ^ n * f τ) q = q ^ n * cuspFunction h f q := by
  rw [cuspFunction_apply_of_ne_zero h _ hq0, cuspFunction_apply_of_ne_zero h _ hq0,
    qParam_ofComplex_invQParam hh hq0 hqnorm]

/-- On a punctured neighborhood of `0`, the cusp function of `𝕢 h τ ^ n * f τ` is `q ^ n`
times the cusp function of `f`. -/
lemma cuspFunction_qpow_mul_eventuallyEq {h : ℝ} (hh : 0 < h) (f : ℍ → ℂ) (n : ℕ) :
    cuspFunction h (fun τ ↦ (𝕢 h τ) ^ n * f τ) =ᶠ[𝓝[≠] 0] fun q ↦ q ^ n * cuspFunction h f q :=
  cuspFunction_eventuallyEq_of_qParam hh (Φ := fun q z ↦ q ^ n * z) (g := f) .rfl
