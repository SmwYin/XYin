/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.ForMathlib.LinearAlgebra.Matrix.HermiteNormalForm.Basic

/-! # Additional lemmas on pivots and row restrictions in Hermite normal form -/

namespace Matrix

variable {m n : Type*}

section LT

variable [LT m] [LT n] {A : Matrix m n ℤ}

/-- Entries below a pivot vanish by the echelon condition. -/
theorem IsHermiteNormalForm.eq_zero_of_lt_of_isLeadingEntry {i₁ i₂ : m} {c : n}
    (h : A.IsHermiteNormalForm) (hlt : i₁ < i₂) (hc : A.IsLeadingEntry i₁ c) :
    A i₂ c = 0 :=
  h.isRowEchelon hlt hc.1

/-- An entry above a pivot is already its remainder modulo that pivot. -/
theorem IsHermiteNormalForm.emod_eq {i₁ i₂ : m} {c : n}
    (h : A.IsHermiteNormalForm) (hlt : i₁ < i₂) (hc : A.IsLeadingEntry i₂ c) :
    A i₁ c % A i₂ c = A i₁ c :=
  Int.emod_eq_of_lt (h.mem_Ico hlt hc).1 (h.mem_Ico hlt hc).2

/-- A Hermite normal form with unit pivots is reduced row echelon form. -/
theorem IsHermiteNormalForm.isReducedRowEchelon (h : A.IsHermiteNormalForm)
    (hp : ∀ i c, A.IsLeadingEntry i c → A i c = 1) : A.IsReducedRowEchelon where
  isRowEchelon := h.isRowEchelon
  eq_one := fun i c hc ↦ hp i c hc
  eq_zero := by
    intro i₁ i₂ c hlt hc
    have hr := h.mem_Ico hlt hc
    rw [hp _ _ hc] at hr
    obtain ⟨h0, h1⟩ := hr
    omega

end LT

section LinearOrder

variable [LinearOrder m] [LT n] {A : Matrix m n ℤ}

/-- Selecting rows in their original order preserves Hermite normal form. -/
theorem IsHermiteNormalForm.submatrix_rows {m' : Type*} [LinearOrder m']
    (h : A.IsHermiteNormalForm) (f : m' ↪o m) :
    (A.submatrix f id).IsHermiteNormalForm where
  isRowEchelon := fun _ _ hlt _ hz ↦ h.isRowEchelon (f.strictMono hlt) hz
  pos := fun _ _ hc ↦ h.pos hc
  mem_Ico := fun _ _ _ hlt hc ↦ h.mem_Ico (f.strictMono hlt) hc

end LinearOrder

end Matrix
