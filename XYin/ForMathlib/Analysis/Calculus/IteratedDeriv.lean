/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sayeb Salam, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local uniqueness and derivatives of centred powers

For analytic functions on a set with unique differentials, the diagonal evaluations
of the iterated derivatives at one point determine the germ within that set.
The product rule for a centred monomial needs only finite differentiability.
-/

public section

open Filter Topology Set
open scoped ContDiff

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section Uniqueness

variable [CharZero 𝕜]

/-- Agreement on every diagonal derivative determines the germ within a set. Both
analyticity and uniqueness of differentials are local, and the centre can be an endpoint
outside the set. -/
theorem ContDiffWithinAt.eventuallyEq_of_iteratedFDerivWithin_diag {s : Set E} {x : E} {f g : E → F}
    (hf : ContDiffWithinAt 𝕜 ω f s x) (hg : ContDiffWithinAt 𝕜 ω g s x)
    (hs : ∀ᶠ y in 𝓝[insert x s] x, UniqueDiffWithinAt 𝕜 (insert x s) y)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDerivWithin 𝕜 n f s x (fun _ ↦ v) = iteratedFDerivWithin 𝕜 n g s x (fun _ ↦ v)) :
    f =ᶠ[𝓝[s] x] g := by
  obtain ⟨u, hu, hfu⟩ := hf.analyticOn
  obtain ⟨v, hv, hgv⟩ := hg.analyticOn
  obtain ⟨t, ho, hx, hS⟩ := mem_nhdsWithin.mp (inter_mem (inter_mem hu hv) hs)
  rw [inter_comm] at hS
  let S := insert x s ∩ t
  have hf' : AnalyticOn 𝕜 f S := hfu.mono fun _ hy ↦ (hS hy).1.1
  have hg' : AnalyticOn 𝕜 g S := hgv.mono fun _ hy ↦ (hS hy).1.2
  have hs' : UniqueDiffOn 𝕜 S := fun _ hy ↦ (hS hy).2.inter (ho.mem_nhds hy.2)
  have hx' : x ∈ S := ⟨mem_insert x s, hx⟩
  obtain ⟨p, r, hp⟩ := hf' x hx'
  obtain ⟨q, r', hq⟩ := hg' x hx'
  have hdiag (n : ℕ) (v : E) :
      iteratedFDerivWithin 𝕜 n f S x (fun _ ↦ v) = iteratedFDerivWithin 𝕜 n g S x (fun _ ↦ v) := by
    simpa only [S, iteratedFDerivWithin_inter_open ho hx, iteratedFDerivWithin_insert] using h n v
  have hmem : S ∈ 𝓝[s] x :=
    nhdsWithin_mono x (subset_insert x s) (inter_mem_nhdsWithin _ (ho.mem_nhds hx))
  filter_upwards [hmem, mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds x hp.r_pos),
    mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds x hq.r_pos)] with y hy hyr hyt
  apply (hp.hasSum_sub (y := y) ⟨mem_insert_of_mem _ hy, hyr⟩).unique
  convert hq.hasSum_sub (y := y) ⟨mem_insert_of_mem _ hy, hyt⟩ using 1
  funext n
  apply smul_right_injective F (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : 𝕜) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul, hp.iteratedFDerivWithin_eq_sum hf' hs' hx',
    hq.iteratedFDerivWithin_eq_sum hg' hs' hx', Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] using hdiag n (y - x)

/-- Within a set with unique differentials, agreeing on the diagonal of each iterated
derivative at a point is enough to identify two analytic germs. -/
theorem AnalyticOn.eventuallyEq_of_iteratedFDerivWithin_diag {s : Set E} {x : E} {f g : E → F}
    (hf : AnalyticOn 𝕜 f s) (hg : AnalyticOn 𝕜 g s) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDerivWithin 𝕜 n f s x (fun _ ↦ v) = iteratedFDerivWithin 𝕜 n g s x (fun _ ↦ v)) :
    f =ᶠ[𝓝[s] x] g := by
  refine (hf.contDiffOn hs x hx).eventuallyEq_of_iteratedFDerivWithin_diag
    (hg.contDiffOn hs x hx) ?_ h
  rw [insert_eq_of_mem hx]
  exact eventually_mem_nhdsWithin.mono fun _ hy ↦ hs _ hy

/-- An analytic germ with all diagonal derivatives zero vanishes near its centre. -/
theorem ContDiffAt.eventuallyEq_zero_of_iteratedFDeriv_diag {x : E} {f : E → F}
    (hf : ContDiffAt 𝕜 ω f x)
    (h : ∀ (n : ℕ) (v : E), iteratedFDeriv 𝕜 n f x (fun _ ↦ v) = 0) : f =ᶠ[𝓝 x] 0 := by
  rw [← nhdsWithin_univ]
  refine hf.contDiffWithinAt.eventuallyEq_of_iteratedFDerivWithin_diag
    contDiffWithinAt_const ?_ ?_
  · rw [insert_eq_of_mem (mem_univ x)]
    exact eventually_mem_nhdsWithin.mono fun _ hy ↦ uniqueDiffOn_univ _ hy
  · intro n v
    simp [iteratedFDerivWithin_univ, h]

/-- The difference of the two functions may be analytic even when the individual
functions are only smooth. In that case agreement of all diagonal derivatives suffices. -/
theorem ContDiffAt.eventuallyEq_of_iteratedFDeriv_diag_of_sub {x : E} {f g : E → F}
    (hf : ContDiffAt 𝕜 ∞ f x) (hd : ContDiffAt 𝕜 ω (f - g) x)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDeriv 𝕜 n f x (fun _ ↦ v) = iteratedFDeriv 𝕜 n g x (fun _ ↦ v)) :
    f =ᶠ[𝓝 x] g := by
  have hg : ContDiffAt 𝕜 ∞ g x := by
    simpa only [Pi.sub_apply, sub_sub_cancel] using hf.sub (hd.of_le le_top)
  apply eventuallyEq_iff_sub.mpr
  refine hd.eventuallyEq_zero_of_iteratedFDeriv_diag fun n v ↦ ?_
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  simp only [sub_apply, h n v, sub_self]

/-- Two locally analytic functions coincide near a point if all their iterated derivatives
agree there on the diagonal. The target need not be complete. -/
theorem ContDiffAt.eventuallyEq_of_iteratedFDeriv_diag {x : E} {f g : E → F}
    (hf : ContDiffAt 𝕜 ω f x) (hg : ContDiffAt 𝕜 ω g x)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDeriv 𝕜 n f x (fun _ ↦ v) = iteratedFDeriv 𝕜 n g x (fun _ ↦ v)) :
    f =ᶠ[𝓝 x] g :=
  (hf.of_le le_top).eventuallyEq_of_iteratedFDeriv_diag_of_sub (hf.sub hg) h

/-- Two functions analytic at `x` whose iterated derivatives at `x` all agree coincide on a
neighborhood of `x`. -/
theorem AnalyticAt.eventuallyEq_of_iteratedDeriv_eq [CompleteSpace F] {f g : 𝕜 → F} {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (h : ∀ n, iteratedDeriv n f x = iteratedDeriv n g x) : f =ᶠ[𝓝 x] g :=
  hf.contDiffAt.eventuallyEq_of_iteratedFDeriv_diag hg.contDiffAt fun n _ ↦ by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h n]

end Uniqueness

/-- In the Leibniz rule for `(z - x)^m • g z` at `x` within `s`, only the term differentiating
the centred power exactly `m` times can contribute. -/
theorem iteratedDerivWithin_sub_pow_smul {s : Set 𝕜} {x : 𝕜} {n m : ℕ} {g : 𝕜 → E}
    (hs : UniqueDiffOn 𝕜 (insert x s)) (hg : ContDiffWithinAt 𝕜 n g s x) :
    iteratedDerivWithin n (fun z ↦ (z - x) ^ m • g z) s x =
      (n.descFactorial m : 𝕜) • iteratedDerivWithin (n - m) g s x := by
  suffices iteratedDerivWithin n (fun z ↦ (z - x) ^ m • g z) (insert x s) x =
      (n.descFactorial m : 𝕜) • iteratedDerivWithin (n - m) g (insert x s) x by
    simpa only [iteratedDerivWithin, iteratedFDerivWithin_insert] using this
  have hx := mem_insert x s
  have hp (i : ℕ) : iteratedDerivWithin i (fun z ↦ (z - x) ^ m) (insert x s) x =
      ((if i = m then m.factorial else 0 : ℕ) : 𝕜) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs (by fun_prop) hx,
      iteratedDeriv_comp_sub_const i (· ^ m) x]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
  refine (iteratedDerivWithin_smul (f := fun z ↦ (z - x) ^ m) hx hs (by fun_prop)
    hg.insert).trans ?_
  rw [Finset.sum_eq_single m]
  · rw [hp, ite_eq_left rfl, ← Nat.cast_smul_eq_nsmul 𝕜, ← mul_smul, ← Nat.cast_mul,
      mul_comm (n.choose m), Nat.descFactorial_eq_factorial_mul_choose]
  · intro i _ hi
    simp [hp, hi]
  · intro hm
    rw [Finset.mem_range] at hm
    simp [Nat.choose_eq_zero_of_lt (show n < m by lia)]

/-- At the centre, the factor `z - x` allows one more derivative than is assumed of `g`. -/
theorem hasDerivAt_iteratedDeriv_sub_smul {x : 𝕜} {n : ℕ} {g : 𝕜 → E}
    (hg : ContDiffAt 𝕜 n g x) :
    HasDerivAt (iteratedDeriv n (fun z ↦ (z - x) • g z))
      (((n + 1 : ℕ) : 𝕜) • iteratedDeriv n g x) x := by
  induction n generalizing g with
  | zero =>
    simp only [iteratedDeriv_zero, zero_add, Nat.cast_one, one_smul]
    rw [hasDerivAt_iff_tendsto_slope]
    refine (tendsto_congr' ?_).mpr (hg.continuousAt.continuousWithinAt (s := {x}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    simp [slope_def_module, inv_smul_smul₀ (sub_ne_zero.mpr hy)]
  | succ n ih =>
    have hd : ContDiffAt 𝕜 n (deriv g) x := hg.derivWithin (by simp)
    have hdg : DifferentiableAt 𝕜 (iteratedDeriv n g) x := by
      rw [iteratedDeriv_eq_equiv_comp, LinearIsometryEquiv.comp_differentiableAt_iff]
      exact hg.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr n.lt_succ_self)
    have h := (ih hd).add hdg.hasDerivAt
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ] at h
    rw [iteratedDeriv_succ', Nat.cast_succ (n + 1), add_smul, one_smul]
    apply h.congr_of_eventuallyEq
    have he : deriv (fun z ↦ (z - x) • g z) =ᶠ[𝓝 x] fun z ↦ (z - x) • deriv g z + g z := by
      filter_upwards [hg.eventually (by simp)] with z hz
      rw [deriv_fun_smul (by fun_prop) (hz.differentiableAt (by simp))]
      simp
    refine (he.iteratedDeriv n).trans ?_
    filter_upwards [hd.eventually (by simp), hg.eventually (by simp)] with y hy hy'
    exact iteratedDeriv_fun_add (by fun_prop) (hy'.of_le (by simp))

/-- The derivative of order `n` of `(z - x)^m • g z` at the centre. For `n < m` the
descending factorial is zero. -/
theorem iteratedDeriv_sub_pow_smul {x : 𝕜} {n m : ℕ} {g : 𝕜 → E}
    (hg : ContDiffAt 𝕜 (↑(n - 1 : ℕ)) g x) :
    iteratedDeriv n (fun z ↦ (z - x) ^ m • g z) x =
      (n.descFactorial m : 𝕜) • iteratedDeriv (n - m) g x := by
  cases n with
  | zero => cases m <;> simp
  | succ n =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one] at hg
      have hg' : ContDiffAt 𝕜 n (fun z ↦ (z - x) ^ m • g z) x := by fun_prop
      have h := iteratedDerivWithin_sub_pow_smul (s := univ) (m := m)
        (by rw [insert_eq_of_mem (mem_univ x)]; exact uniqueDiffOn_univ) hg.contDiffWithinAt
      simp only [iteratedDerivWithin_univ] at h
      simp_rw [pow_succ', mul_smul]
      rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_sub_smul hg').deriv, h,
        Nat.succ_descFactorial_succ, Nat.cast_mul, mul_smul, Nat.succ_sub_succ_eq_sub]
