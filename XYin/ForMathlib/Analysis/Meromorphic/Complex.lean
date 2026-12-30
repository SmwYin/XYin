/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.NormalForm

/-! # Simultaneous conjugation of source and target -/

@[expose] public section

open Filter Complex
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]

/-- Conjugating the source and applying the star operation preserves complex analyticity. -/
lemma AnalyticAt.star_conj {f : ℂ → E} {x : ℂ} (hf : AnalyticAt ℂ f (conj x)) :
    AnalyticAt ℂ (fun z ↦ star (f (conj z))) x := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [continuous_conj.continuousAt.eventually hf.eventually_analyticAt] with z hz
  simpa using! hz.differentiableAt.star_star

/-- Conjugating the source and applying the star operation preserves meromorphic normal form. -/
lemma MeromorphicNFAt.star_conj {f : ℂ → E} {x : ℂ} (hf : MeromorphicNFAt f (conj x)) :
    MeromorphicNFAt (fun z ↦ star (f (conj z))) x := by
  rcases hf with hf | ⟨n, g, hg, hgzero, heq⟩
  · left
    simpa [Function.comp_def] using! (hf.comp_tendsto continuous_conj.continuousAt).fun_comp star
  · refine .inr ⟨n, fun z ↦ star (g (conj z)), hg.star_conj, by simpa using hgzero, ?_⟩
    simpa [Function.comp_def] using! (heq.comp_tendsto continuous_conj.continuousAt).fun_comp star

/-- Conjugating the source and target preserves complex analyticity. -/
lemma AnalyticAt.conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f (conj x)) :
    AnalyticAt ℂ (fun z ↦ conj (f (conj z))) x := hf.star_conj

/-- Conjugating the source and target preserves meromorphic normal form. -/
lemma MeromorphicNFAt.conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicNFAt f (conj x)) :
    MeromorphicNFAt (fun z ↦ conj (f (conj z))) x := hf.star_conj
