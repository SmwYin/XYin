/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import XYin.ForMathlib.LinearAlgebra.Matrix.HermiteNormalForm.Existence

import Mathlib.Data.Finset.Sort

/-!
# Uniqueness of the Hermite normal form

Two row equivalent integer matrices in Hermite normal form are equal. Hence the Hermite normal form
is a complete invariant of row equivalence over `ℤ`.

## Main results

* `Matrix.IsRowEchelon.eq_zero_of_vecMul_eq_zero`: a left kernel vector vanishes on the
  nonzero rows when there are no zero divisors. No unit or associativity is required.
* `Matrix.IsHermiteNormalForm.eq_of_rowEquivalent`: row equivalent matrices in Hermite normal form
  are equal.
* `Matrix.existsUnique_rowEquivalent_isHermiteNormalForm`: every integer matrix is row equivalent
  to a unique matrix in Hermite normal form.
* `Matrix.rowEquivalent_iff_hermiteNormalForm_H_eq`: two integer matrices are row equivalent if and
  only if they have the same Hermite normal form.

## Implementation notes

The proof of uniqueness is by induction on the number of columns. If `U * A = B` and `A` and `B`
agree on the first `l` columns, each row of `U - 1` vanishes at the indices of the nonzero rows of
this common submatrix. It follows that the last columns of `A` and `B`
differ by a multiple of the entry of `A` in the first row vanishing on the first `l` columns.

## Tags

matrix, echelon form, Hermite normal form, unimodular
-/

public section

namespace Matrix

variable {m n : Type*}

/-- A left kernel vector vanishes on every nonzero row when each has a leading entry
with trivial left annihilator. -/
theorem IsRowEchelon.eq_zero_of_vecMul_eq_zero_of_pivots {R : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype m] [LinearOrder m] [LT n] {A : Matrix m n R} (hA : A.IsRowEchelon)
    (hp : ∀ i, A i ≠ 0 → ∃ c, A.IsLeadingEntry i c ∧ ∀ a, a * A i c = 0 → a = 0)
    {x : m → R} (hx : x ᵥ* A = 0) {i : m} (hi : A i ≠ 0) : x i = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨c, hc, hreg⟩ := hp i hi
    have hsum : ∑ k, x k * A k c = 0 := congrFun hx c
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hsum
    · exact hreg _ hsum
    · intro k _ hk
      obtain hlt | hlt := hk.lt_or_gt
      · rw [ih k hlt fun h ↦ hi (hA.row_eq_zero_of_lt hlt h), zero_mul]
      · rw [hA hlt hc.1, mul_zero]

/-- If `x ᵥ* A = 0` and `A` is in row echelon form over a non-unital non-associative semiring
without zero divisors, then `x` vanishes on the nonzero rows of `A`. -/
theorem IsRowEchelon.eq_zero_of_vecMul_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    [NoZeroDivisors R]
    [Fintype m] [LinearOrder m] [LT n] [WellFoundedLT n] {A : Matrix m n R} (hA : A.IsRowEchelon)
    {x : m → R} (hx : x ᵥ* A = 0) {i : m} (hi : A i ≠ 0) : x i = 0 := by
  refine hA.eq_zero_of_vecMul_eq_zero_of_pivots (fun k hk ↦ ?_) hx hi
  obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.1 hk
  exact ⟨c, hc, fun _ h ↦ (mul_eq_zero.1 h).resolve_right hc.2⟩

section Fin

variable {l : ℕ}

private theorem IsHermiteNormalForm.submatrix_castSucc [LT m] {A : Matrix m (Fin (l + 1)) ℤ}
    (h : A.IsHermiteNormalForm) : (A.submatrix id Fin.castSucc).IsHermiteNormalForm := by
  have hzero {i : m} {j : Fin l} (hz : ∀ j₁ < j, A i j₁.castSucc = 0) :
      ∀ j₁ < j.castSucc, A i j₁ = 0 := fun j₁ hj₁ ↦ by
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (hj₁.trans j.castSucc_lt_last).ne
    exact hz j' (Fin.castSucc_lt_castSucc_iff.1 hj₁)
  exact ⟨fun _ _ hlt _ hz ↦ h.isRowEchelon hlt (hzero hz), fun _ _ hc ↦ h.pos ⟨hzero hc.1, hc.2⟩,
    fun _ _ _ hlt hc ↦ h.mem_Ico hlt ⟨hzero hc.1, hc.2⟩⟩

/- If a row vanishes on the first `l` columns, then it vanishes to the left of the last column. -/
private theorem forall_lt_last {X : Matrix m (Fin (l + 1)) ℤ} {i : m}
    (hs : ∀ j : Fin l, X i j.castSucc = 0) : ∀ j < Fin.last l, X i j = 0 := fun j hj ↦ by
  simpa using hs (j.castLT hj)

/- The last entry of a row of `X` vanishing on the first `l` columns is nonnegative. -/
private theorem IsHermiteNormalForm.nonneg_last [LT m] {X : Matrix m (Fin (l + 1)) ℤ}
    (hX : X.IsHermiteNormalForm) {i : m} (hs : ∀ j : Fin l, X i j.castSucc = 0) :
    0 ≤ X i (Fin.last l) := by
  by_cases hc : X i (Fin.last l) = 0
  · exact hc.ge
  · exact (hX.pos ⟨forall_lt_last hs, hc⟩).le

variable [LinearOrder m]

/- The last entry of any row of `X` vanishing on the first `l` columns is divisible by the last
entry of the first such row `i₀`. -/
private theorem dvd_last_of_forall_le {X : Matrix m (Fin (l + 1)) ℤ} (hX : X.IsRowEchelon) {i₀ : m}
    (hi₀ : ∀ j : Fin l, X i₀ j.castSucc = 0)
    (hmin : ∀ k, (∀ j : Fin l, X k j.castSucc = 0) → i₀ ≤ k) (k : m)
    (hk : ∀ j : Fin l, X k j.castSucc = 0) : X i₀ (Fin.last l) ∣ X k (Fin.last l) := by
  obtain rfl | hlt := (hmin k hk).eq_or_lt
  · exact dvd_rfl
  · simp [hX hlt (forall_lt_last hi₀)]

/- Every other entry of the last column is its own remainder modulo the pivot.
This also covers a zero pivot since `a % 0 = a`. -/
private theorem IsHermiteNormalForm.emod_last_eq_self {X : Matrix m (Fin (l + 1)) ℤ}
    (hX : X.IsHermiteNormalForm) {i i₀ : m} (hs : ∀ j : Fin l, X i₀ j.castSucc = 0) (hne : i ≠ i₀) :
    X i (Fin.last l) % X i₀ (Fin.last l) = X i (Fin.last l) := by
  by_cases hc : X i₀ (Fin.last l) = 0
  · simp [hc]
  have hmem := hX.mem_Ico_of_ne_of_isLeadingEntry hne ⟨forall_lt_last hs, hc⟩
  exact Int.emod_eq_of_lt hmem.1 hmem.2

variable [Fintype m]

/- Suppose `U * A = B`, where `A` and `B` agree on the first `l` columns and `A` is in row echelon
form. If `g` divides the last entry of each row of `A` vanishing on the first `l` columns, then `g`
divides the difference of the last columns of `A` and `B`. -/
private theorem dvd_sub_last {A B : Matrix m (Fin (l + 1)) ℤ}
    (hA : (A.submatrix id Fin.castSucc).IsRowEchelon) (U : GL m ℤ) (hU : U • A = B)
    (hsub : A.submatrix id Fin.castSucc = B.submatrix id Fin.castSucc) {g : ℤ}
    (hg : ∀ k, (∀ j : Fin l, A k j.castSucc = 0) → g ∣ A k (Fin.last l)) (i : m) :
    g ∣ B i (Fin.last l) - A i (Fin.last l) := by
  let W : Matrix m m ℤ := (U : Matrix m m ℤ) - 1
  have hW : W * A = B - A := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact congrArg (· - A) hU
  have hx : W i ᵥ* A.submatrix id Fin.castSucc = 0 := by
    ext j
    change (W * A) i j.castSucc = 0
    rw [hW, Matrix.sub_apply, sub_eq_zero]
    exact (congrFun₂ hsub i j).symm
  rw [← Matrix.sub_apply, ← hW, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ ↦ ?_
  by_cases hk : ∀ j : Fin l, A k j.castSucc = 0
  · exact (hg k hk).mul_left _
  · have hne : (A.submatrix id Fin.castSucc) k ≠ 0 := fun h ↦ hk fun j ↦ congrFun h j
    rw [hA.eq_zero_of_vecMul_eq_zero hx hne, zero_mul]
    exact dvd_zero _

/- The first row vanishing on the common submatrix determines the last pivot by mutual
divisibility. The other entries then agree by uniqueness of remainders. -/
private theorem IsHermiteNormalForm.last_eq_of_submatrix_eq {A B : Matrix m (Fin (l + 1)) ℤ}
    (hA : A.IsHermiteNormalForm) (hB : B.IsHermiteNormalForm) (U : GL m ℤ) (hU : U • A = B)
    (hsub : A.submatrix id Fin.castSucc = B.submatrix id Fin.castSucc) (i : m) :
    A i (Fin.last l) = B i (Fin.last l) := by
  have hsame {k : m} (j : Fin l) : A k j.castSucc = B k j.castSucc := congrFun₂ hsub k j
  let S : Finset m := {k | ∀ j : Fin l, A k j.castSucc = 0}
  have hS {k : m} : k ∈ S ↔ ∀ j : Fin l, A k j.castSucc = 0 := by simp [S]
  -- If every row has a nonzero prefix, the common prefix determines the last column.
  obtain hemp | hne := S.eq_empty_or_nonempty
  · have hd := dvd_sub_last hA.submatrix_castSucc.isRowEchelon U hU hsub (g := 0)
      (fun k hk ↦ by simpa [hemp] using hS.2 hk) i
    exact (sub_eq_zero.mp (zero_dvd_iff.mp hd)).symm
  let i₀ := S.min' hne
  have hi₀ : ∀ j : Fin l, A i₀ j.castSucc = 0 := hS.1 (S.min'_mem hne)
  have hi₀' : ∀ j : Fin l, B i₀ j.castSucc = 0 := fun j ↦ hsame j ▸ hi₀ j
  have hminA (k : m) (hk : ∀ j : Fin l, A k j.castSucc = 0) : i₀ ≤ k := S.min'_le _ (hS.2 hk)
  have hminB (k : m) (hk : ∀ j : Fin l, B k j.castSucc = 0) : i₀ ≤ k :=
    hminA k fun j ↦ (hsame j).trans (hk j)
  -- At the first vanishing prefix, mutual divisibility identifies the two pivots.
  have hdA := dvd_sub_last hA.submatrix_castSucc.isRowEchelon U hU hsub
    (dvd_last_of_forall_le hA.isRowEchelon hi₀ hminA)
  have hdB := dvd_sub_last hB.submatrix_castSucc.isRowEchelon U⁻¹ (inv_smul_eq_iff.mpr hU.symm)
    hsub.symm (dvd_last_of_forall_le hB.isRowEchelon hi₀' hminB)
  have hab : A i₀ (Fin.last l) = B i₀ (Fin.last l) :=
    Int.dvd_antisymm (hA.nonneg_last hi₀) (hB.nonneg_last hi₀') (dvd_sub_self_right.1 (hdA i₀))
      (dvd_sub_self_right.1 (hdB i₀))
  obtain rfl | hne := eq_or_ne i i₀
  · exact hab
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hdA i))
  rw [hA.emod_last_eq_self hi₀ hne, hab, hB.emod_last_eq_self hi₀' hne] at hmod
  exact hmod.symm

private theorem IsHermiteNormalForm.eq_of_smul_fin {A B : Matrix m (Fin l) ℤ}
    (hA : A.IsHermiteNormalForm) (hB : B.IsHermiteNormalForm) (U : GL m ℤ) (hU : U • A = B) :
    A = B := by
  induction l with
  | zero => exact Subsingleton.elim _ _
  | succ l ih =>
    have hsub := ih hA.submatrix_castSucc hB.submatrix_castSucc
      (congrArg (·.submatrix id Fin.castSucc) hU)
    ext i j
    induction j using Fin.lastCases with
    | last => exact hA.last_eq_of_submatrix_eq hB U hU hsub i
    | cast j => exact congrFun₂ hsub i j

end Fin

variable [Fintype m] [LinearOrder m] [Finite n] [LinearOrder n]

/-- Two row equivalent integer matrices in Hermite normal form are equal. -/
theorem IsHermiteNormalForm.eq_of_rowEquivalent {A B : Matrix m n ℤ} (hA : A.IsHermiteNormalForm)
    (hB : B.IsHermiteNormalForm) (h : RowEquivalent A B) : A = B := by
  cases nonempty_fintype n
  obtain ⟨U, rfl⟩ := h
  let e := Fintype.orderIsoFinOfCardEq n rfl
  have hsub := (hA.submatrix_orderIso (OrderIso.refl m) e).eq_of_smul_fin
    (hB.submatrix_orderIso (OrderIso.refl m) e) U rfl
  ext i j
  simpa using congrFun₂ hsub i (e.symm j)

/-- Every integer matrix is row equivalent to a unique matrix in Hermite normal form. -/
theorem existsUnique_rowEquivalent_isHermiteNormalForm (A : Matrix m n ℤ) :
    ∃! H, RowEquivalent A H ∧ H.IsHermiteNormalForm := by
  obtain ⟨H, hAH, hH⟩ := exists_rowEquivalent_isHermiteNormalForm A
  exact ⟨H, ⟨hAH, hH⟩, fun H' ⟨hAH', hH'⟩ ↦ hH'.eq_of_rowEquivalent hH (hAH'.symm.trans hAH)⟩

/-- Any two Hermite normal forms of a matrix have the same matrix `H`. -/
theorem HermiteNormalForm.Decomposition.H_unique {A : Matrix m n ℤ}
    (h₁ h₂ : HermiteNormalForm.Decomposition A) : h₁.H = h₂.H :=
  h₁.isHermiteNormalForm.eq_of_rowEquivalent h₂.isHermiteNormalForm
    (h₁.rowEquivalent.symm.trans h₂.rowEquivalent)

/-- A matrix in Hermite normal form is equal to its Hermite normal form. -/
theorem IsHermiteNormalForm.hermiteNormalForm_H {A : Matrix m n ℤ} (hA : A.IsHermiteNormalForm) :
    A.hermiteNormalForm.H = A :=
  HermiteNormalForm.Decomposition.H_unique _ hA.hermiteNormalForm

/-- Two integer matrices are row equivalent if and only if they have the same Hermite normal
form. -/
theorem rowEquivalent_iff_hermiteNormalForm_H_eq {A B : Matrix m n ℤ} :
    RowEquivalent A B ↔ A.hermiteNormalForm.H = B.hermiteNormalForm.H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact A.hermiteNormalForm.isHermiteNormalForm.eq_of_rowEquivalent
      B.hermiteNormalForm.isHermiteNormalForm
      (A.hermiteNormalForm.rowEquivalent.symm.trans (h.trans B.hermiteNormalForm.rowEquivalent))
  · exact A.hermiteNormalForm.rowEquivalent.trans
      (h ▸ B.hermiteNormalForm.rowEquivalent.symm)

end Matrix
