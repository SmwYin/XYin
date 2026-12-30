/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions

public import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic
public import XYin.ForMathlib.Analysis.Meromorphic.Complex

/-!
# Normal forms and the slash action

The weight-zero slash action preserves meromorphic functions in normal form, including for
matrices of negative determinant, whose action conjugates both the source and target.

This file also collects small facts about the slash action used throughout the modular-function
development: the weight-zero slash action of `SL₂(ℤ)` is composition
(`ModularForm.SL_slash_zero_eq`), integral matrices act holomorphically
(`UpperHalfPlane.sl2_mdifferentiable`), and the slash action preserves agreement on punctured
neighborhoods (`UpperHalfPlane.slash_eventuallyEq_nhdsNE`).
-/

@[expose] public section

open Filter Complex UpperHalfPlane ModularForm

open scoped Topology UpperHalfPlane Manifold MatrixGroups ComplexConjugate

/-- The weight-zero slash action of `SL₂(ℤ)` is composition with the Möbius action. -/
theorem ModularForm.SL_slash_zero_eq (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    f ∣[(0 : ℤ)] γ = fun τ ↦ f (γ • τ) := by
  funext τ
  simp [SL_slash_apply]

/-- A function is invariant under the weight-zero slash action of `γ ∈ SL₂(ℤ)` iff it is
invariant under the Möbius action of `γ`. -/
theorem ModularForm.SL_slash_zero_eq_iff {f : ℍ → ℂ} {γ : SL(2, ℤ)} :
    f ∣[(0 : ℤ)] γ = f ↔ ∀ τ, f (γ • τ) = f τ := by
  rw [SL_slash_zero_eq, funext_iff]

/-- Pointwise inversion negates the slash weight and contributes a determinant factor. -/
theorem ModularForm.inv_slash (k : ℤ) (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) :
    f⁻¹ ∣[-k] g = (g.det.val ^ 2)⁻¹ • (f ∣[k] g)⁻¹ := by
  have hd : ((|g.det.val| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr g.det_ne_zero
  have he : ((|g.det.val| : ℝ) : ℂ) ^ (-k - 1) =
      (((|g.det.val| : ℝ) : ℂ) ^ 2)⁻¹ * (((|g.det.val| : ℝ) : ℂ) ^ (k - 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hd]
    congr 1
    omega
  funext τ
  rw [← sq_abs g.det.val]
  simp only [slash_apply, Pi.inv_apply, map_inv₀, Pi.smul_apply, neg_neg, mul_inv,
    Complex.real_smul, he, Complex.ofReal_inv, Complex.ofReal_pow, zpow_neg, inv_inv]
  ring

/-- The weight-zero slash action of the pointwise inverse. -/
theorem ModularForm.inv_slash_zero (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) :
    f⁻¹ ∣[(0 : ℤ)] g = (g.det.val ^ 2)⁻¹ • (f ∣[(0 : ℤ)] g)⁻¹ := by
  simpa only [neg_zero] using ModularForm.inv_slash 0 f g

namespace UpperHalfPlane

/-- Integral matrices of determinant one have positive determinant in `GL₂(ℝ)`. -/
theorem sl2_det_pos (δ : SL(2, ℤ)) : 0 < (δ : GL (Fin 2) ℝ).det.val := by
  simp

/-- The action of an integral determinant-one matrix is holomorphic. -/
lemma sl2_mdifferentiable (delta : SL(2, ℤ)) : MDiff (fun τ : ℍ ↦ delta • τ) :=
  mdifferentiable_smul (sl2_det_pos delta)

/-- The slash action preserves agreement on punctured neighborhoods. -/
theorem slash_eventuallyEq_nhdsNE {f g : ℍ → ℂ} (k : ℤ) (γ : GL (Fin 2) ℝ) {τ : ℍ}
    (h : ∀ᶠ w in 𝓝[≠] (γ • τ), f w = g w) : ∀ᶠ w in 𝓝[≠] τ, (f ∣[k] γ) w = (g ∣[k] γ) w := by
  filter_upwards [((Homeomorph.smul γ).map_punctured_nhds_eq τ).le h]
    with w (hw : f (γ • w) = g (γ • w))
  simp only [slash_apply, hw]

/-- The slash action preserves agreement away from discrete subsets of `ℍ`. -/
theorem slash_eventuallyEq_codiscrete {f g : ℍ → ℂ} (k : ℤ) (γ : GL (Fin 2) ℝ)
    (h : f =ᶠ[codiscrete ℍ] g) : f ∣[k] γ =ᶠ[codiscrete ℍ] g ∣[k] γ := by
  rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE] at h ⊢
  exact fun τ ↦ slash_eventuallyEq_nhdsNE k γ (h (γ • τ))

private lemma mmeromorphicNF_slash_zero_of_pos {f : ℍ → ℂ} (hf : MMeromorphicNF ℂ f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) : MMeromorphicNF ℂ (f ∣[(0 : ℤ)] g) := by
  have he : f ∣[(0 : ℤ)] g =
      ((|g.det.val| : ℝ) : ℂ) ^ (-1 : ℤ) • (fun τ : ℍ ↦ f (g • τ)) := by
    funext τ
    simp only [slash_apply, σ, hg, ↓reduceIte, ContinuousAlgEquiv.refl_apply, zero_sub,
      neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [he]
  exact (hf.comp_smul hg).const_smul _

private lemma meromorphicNFOn_slash_zero_J {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) {z : ℂ | 0 < z.im}) :
    MeromorphicNFOn ((f ∣[(0 : ℤ)] J) ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hpos : 0 < (-conj z).im := by simpa using hz
  have hneg : MeromorphicNFAt ((f ∘ ofComplex) ∘ Neg.neg) (conj z) :=
    (hf hpos).comp_analyticAt (by fun_prop)
  apply (meromorphicNFAt_congr ?_).mpr hneg.conj_conj
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  norm_num [Function.comp_def, slash_apply, σ, J_smul, ofComplex_apply_of_im_pos hw]

/-- The weight-zero slash action preserves normal form for either sign of the determinant. -/
theorem _root_.MMeromorphicNF.slash_zero {f : ℍ → ℂ} (hf : MMeromorphicNF ℂ f) (g : GL (Fin 2) ℝ) :
    MMeromorphicNF ℂ (f ∣[(0 : ℤ)] g) := by
  rcases g.det_ne_zero.lt_or_gt with hg | hg
  · rw [show g = J * (J * g) by simp [← mul_assoc, ← sq], SlashAction.slash_mul]
    have hJ := mmeromorphicNF_iff.mpr (meromorphicNFOn_slash_zero_J (mmeromorphicNF_iff.mp hf))
    exact mmeromorphicNF_slash_zero_of_pos hJ (by simpa using hg)
  · exact mmeromorphicNF_slash_zero_of_pos hf hg

/-- The coordinate form of `MMeromorphicNF.slash_zero`. -/
lemma meromorphicNFOn_slash_zero {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) (g : GL (Fin 2) ℝ) :
    MeromorphicNFOn ((f ∣[(0 : ℤ)] g) ∘ ofComplex) upperHalfPlaneSet :=
  mmeromorphicNF_iff.mp ((mmeromorphicNF_iff.mpr hf).slash_zero g)

end UpperHalfPlane
