/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Analysis.Complex.Periodic

/-! # The value of a cusp function at zero in the absence of a finite limit -/

public section

open Filter
open scoped Topology

namespace Function.Periodic

/-- If the cusp function has no finite limit on the punctured neighbourhood of zero,
`limUnder` assigns it an arbitrary complex value at zero. -/
lemma cuspFunction_zero_eq_choice_of_no_limit {h : ℝ} {g : ℂ → ℂ}
    (hn : ¬ ∃ c, Tendsto (cuspFunction h g) (𝓝[≠] (0 : ℂ)) (𝓝 c)) :
    cuspFunction h g 0 = Classical.choice (inferInstance : Nonempty ℂ) := by
  rw [cuspFunction_zero_eq_limUnder_nhds_ne]
  exact limUnder_of_not_tendsto hn

end Function.Periodic
