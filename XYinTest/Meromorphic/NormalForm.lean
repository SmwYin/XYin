/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Normalization
public import XYin.ForMathlib.Geometry.Manifold.Meromorphic.Arithmetic
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! # Normalisation and the limitations of pointwise operations -/

public section

open Filter Topology Set

namespace NormalFormExamples

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace 𝕜 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

-- A scalar multiple of a vector-valued map restricts to any subset.
example {f : M → E} {s t : Set M} (hf : MMeromorphicNFOn 𝕜 f s) (hts : t ⊆ s) (c : 𝕜) :
    MMeromorphicNFOn 𝕜 (-(c • f)) t :=
  ((hf.mono hts).const_smul c).neg

-- The pole at the left endpoint does not require shrinking the closed interval.
example (n : ℕ) :
    MMeromorphicNFOn ℝ (fun x : ℝ ↦ (x⁻¹) ^ n) (Icc 0 1) ∧
    MMeromorphicNFOn ℝ (fun x : ℝ ↦ x ^ (-(n : ℤ))) (Icc 0 1) := by
  have h : MMeromorphicNFOn ℝ (id : ℝ → ℝ) (Icc 0 1) :=
    fun _ _ ↦ analyticAt_id.meromorphicNFAt
  exact ⟨h.inv.pow n, h.zpow (-(n : ℤ))⟩

-- Codiscrete agreement determines the value even at the endpoint of a closed interval.
example {f g : ℝ → ℝ × ℝ} (hf : MeromorphicNFOn f (Icc 0 1))
    (hg : MeromorphicNFOn g (Icc 0 1)) (he : f =ᶠ[codiscreteWithin (Icc 0 1)] g) :
    f 0 = g 0 := by
  have h : (Icc (0 : ℝ) 1).Nontrivial := ⟨0, by simp, 1, by simp, zero_ne_one⟩
  exact hf.eqOn_of_eventuallyEq_codiscreteWithin hg (isPreconnected_Icc.preperfect_of_nontrivial h)
    he ⟨le_rfl, zero_le_one⟩

-- The bound need not include the centre or have a constant right-hand side.
example {f : 𝕜 → E} (hf : MeromorphicNFAt f 0)
    (hb : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), ‖f z‖ ≤ ‖z‖) : AnalyticAt 𝕜 f 0 :=
  hf.analyticAt_of_eventually_norm_le_continuousAt (g := norm) (by fun_prop) hb

-- Boundedness from the right alone excludes a pole.
example {f : ℝ → ℝ} (hf : MeromorphicNFAt f 0) {C : ℝ}
    (hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖f x‖ ≤ C) : AnalyticAt ℝ f 0 :=
  (hf.analyticAt_iff_isBoundedUnder_norm (nhdsGT_le_nhdsNE 0)).2 ⟨C, hb⟩

-- The full neighbourhood frequently avoids the centre, although it also contains it.
example {f : 𝕜 → E} {x : 𝕜} (hf : MeromorphicNFAt f x) :
    AnalyticAt 𝕜 f x ↔ (𝓝 x).IsBoundedUnder (· ≤ ·) (fun z ↦ ‖f z‖) := by
  apply hf.analyticAt_iff_isBoundedUnder_norm_of_frequently_ne le_rfl
  rw [frequently_iff_neBot]
  change (𝓝[≠] x).NeBot
  infer_instance

-- Boundedness of the original function gives analyticity of its normal representative.
example {f : 𝕜 → E} {x : 𝕜} (hf : MeromorphicAt f x)
    {l : Filter 𝕜} (hl : l ≤ 𝓝 x) (hne : ∃ᶠ z in l, z ≠ x) :
    AnalyticAt 𝕜 (toMeromorphicNFAt f x) x ↔ l.IsBoundedUnder (· ≤ ·) (fun z ↦ ‖f z‖) :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.symm.trans
    (hf.meromorphicOrderAt_nonneg_iff_isBoundedUnder_norm hl hne)

-- Agreement arbitrarily close to the centre determines the vector value at the centre.
example {f g : 𝕜 → E} (hf : MeromorphicNFAt f 0) (hg : MeromorphicNFAt g 0)
    (he : ∃ᶠ z in 𝓝[≠] (0 : 𝕜), f z = g z) : f 0 = g 0 :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp
    ((hf.meromorphicAt.frequently_eq_iff_eventuallyEq hg.meromorphicAt).mp he)).eq_of_nhds

example (f : M → E) (hf : MMeromorphic 𝕜 f) :
    ∃! g : M → E, MMeromorphicNF 𝕜 g ∧ f =ᶠ[codiscrete M] g :=
  (mmeromorphic_iff_existsUnique_mmeromorphicNF 𝕜 f).mp hf

example (f : M → E) (hf : MMeromorphic 𝕜 f) (x : M) :
    mmeromorphicOrderAt 𝕜 (toMMeromorphicNF 𝕜 f) x = mmeromorphicOrderAt 𝕜 f x :=
  hf.mmeromorphicOrderAt_toMMeromorphicNF x

example : MMeromorphic 𝕜 (fun z : 𝕜 ↦ z / z) :=
  fun _ ↦ MeromorphicAt.div analyticAt_id.meromorphicAt analyticAt_id.meromorphicAt

example : ¬ MMeromorphicNFAt 𝕜 (fun z : 𝕜 ↦ z / z) 0 := by
  intro h
  have he : (fun _ : 𝕜 ↦ (1 : 𝕜)) =ᶠ[𝓝[≠] (0 : 𝕜)] fun z ↦ z / z :=
    eventually_nhdsWithin_of_forall fun _ hz ↦ (div_self (show _ ≠ 0 from hz)).symm
  have := ((MMeromorphicNFAt.const 𝕜 1 0).apply_eq_iff_mmeromorphicNFAt he).mpr h
  simp at this

example : ¬ MMeromorphicNFAt 𝕜 (fun z : 𝕜 ↦ z⁻¹ + 1) 0 := by
  intro h
  have hn : MMeromorphicNFAt 𝕜 (fun z : 𝕜 ↦ z⁻¹ * (z + 1)) 0 :=
    (meromorphicNFAt_mul_iff_left (f := fun z : 𝕜 ↦ z⁻¹) (g := fun z ↦ z + 1)
      (x := 0) (by fun_prop) (by simp)).mpr analyticAt_id.meromorphicNFAt.inv
  have he : (fun z : 𝕜 ↦ z⁻¹ * (z + 1)) =ᶠ[𝓝[≠] (0 : 𝕜)] fun z ↦ z⁻¹ + 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mul_add, inv_mul_cancel₀ (show z ≠ 0 from hz), mul_one, add_comm]
  have := (hn.apply_eq_iff_mmeromorphicNFAt he).mpr h
  simp at this

variable (𝕜)

/-- A vector with components 1/z and 1 off the origin. -/
noncomputable def pole (z : 𝕜) : 𝕜 × 𝕜 := z⁻¹ • ((1 : 𝕜), z)

theorem pole_nf : MMeromorphicNFAt 𝕜 (pole 𝕜) 0 := by
  rw [mmeromorphicNFAt_iff_meromorphicNFAt]
  refine Or.inr ⟨-1, fun z ↦ (1, z), analyticAt_const.prod analyticAt_id, ?_, ?_⟩
  · simp
  · filter_upwards with z
    simp [pole]

example : ¬ MMeromorphicNFAt 𝕜 (Prod.snd ∘ pole 𝕜) 0 := by
  intro h
  have he : Prod.snd ∘ pole 𝕜 =ᶠ[𝓝[≠] (0 : 𝕜)] fun _ ↦ (1 : 𝕜) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [pole, show z ≠ 0 from hz]
  have := (h.apply_eq_iff_mmeromorphicNFAt he).mpr (MMeromorphicNFAt.const 𝕜 1 0)
  simp [pole] at this

example : ¬ MMeromorphicNFAt 𝕜 (fun z : 𝕜 ↦ (z⁻¹, (1 : 𝕜))) 0 := by
  intro h
  have he : (fun z : 𝕜 ↦ (z⁻¹, (1 : 𝕜))) =ᶠ[𝓝[≠] (0 : 𝕜)] pole 𝕜 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    apply Prod.ext <;> simp [pole, show z ≠ 0 from hz]
  have := (h.apply_eq_iff_mmeromorphicNFAt he).mpr (pole_nf 𝕜)
  simpa [pole] using congrArg Prod.snd this

end NormalFormExamples
