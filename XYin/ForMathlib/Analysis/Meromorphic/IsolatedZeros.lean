/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sayeb Salam, Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Identity and isolated zeros for meromorphic germs

The identity principle applies to a meromorphic difference, with no restrictions on
the values assigned to the two functions at singularities.
-/

public section

open Filter Topology

namespace MeromorphicOn

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : 𝕜 → E} {U : Set 𝕜} {x y : 𝕜}

/-- If `f - g` is meromorphic and `f` and `g` frequently agree near `x` away from `x`,
their punctured germs agree at every point in the same connected component. -/
theorem eventuallyEq_nhdsNE_of_frequently_eq (hm : MeromorphicOn (f - g) U)
    (hy : y ∈ connectedComponentIn U x) (h : ∃ᶠ z in 𝓝[≠] x, f z = g z) :
    f =ᶠ[𝓝[≠] y] g := by
  have hx := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩)
  have hm' := hm.mono_set (connectedComponentIn_subset U x)
  apply eventuallyEq_iff_sub.mpr
  apply meromorphicOrderAt_eq_top_iff.mp
  apply hm'.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_connectedComponentIn hx hy
  apply meromorphicOrderAt_eq_top_iff.mpr
  exact (hm' x hx).frequently_zero_iff_eventuallyEq_zero.mp
    (h.mono fun _ hz ↦ sub_eq_zero.mpr hz)

/-- A meromorphic germ which is frequently nonzero near `x` has no zeros sufficiently
close to any point of the same component, apart from the point itself. -/
theorem eventually_ne_zero_of_frequently_ne_zero
    (hf : MeromorphicOn f (connectedComponentIn U x)) (hy : y ∈ connectedComponentIn U x)
    (h : ∃ᶠ z in 𝓝[≠] x, f z ≠ 0) : ∀ᶠ z in 𝓝[≠] y, f z ≠ 0 := by
  have hx := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩)
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf y hy)).mp
  apply hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_connectedComponentIn hx hy
  exact mt meromorphicOrderAt_eq_top_iff.mp (not_eventually.mpr h)

/-- If the order at one point is finite and nonzero in the base field, the derivative is
nonzero in a punctured neighbourhood of every point in the same connected component. -/
theorem eventually_deriv_ne_zero_of_order [CompleteSpace E]
    (hd : MeromorphicOn (deriv f) (connectedComponentIn U x))
    (hy : y ∈ connectedComponentIn U x) {n : ℤ} (hn : (n : 𝕜) ≠ 0)
    (h : meromorphicOrderAt f x = ↑n) : ∀ᶠ z in 𝓝[≠] y, deriv f z ≠ 0 := by
  apply hd.eventually_ne_zero_of_frequently_ne_zero hy
  simp_rw [Ne, ← not_eventually, ← meromorphicOrderAt_eq_top_iff,
    meromorphicOrderAt_deriv_eq_sub_one hn h]
  exact WithTop.coe_ne_top

end MeromorphicOn
