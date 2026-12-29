/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import XYin.PhD.HermiteNormalForm

/-!
# Tests for integer Hermite normal forms

These examples exercise rectangular and empty shapes, canonical remainder conventions,
the distinction from RREF, and a unimodular reduction preserving an integer row lattice.
-/

namespace HermiteNormalFormTests

open Matrix

-- Selecting the same row twice preserves its leading entry.
example {R : Type*} [Zero R] (A : Matrix Unit ℕ R) (i : Bool) (c : ℕ) :
    (A.submatrix (fun _ : Bool ↦ ()) id).IsLeadingEntry i c ↔ A.IsLeadingEntry () c :=
  Matrix.isLeadingEntry_submatrix_orderIso (fun _ ↦ ()) (OrderIso.refl ℕ)

-- A rational multiple of the first row can be added to all other rows simultaneously.
example (A : Matrix (Fin 3) ℕ ℚ) :
    RowEquivalent A (Matrix.of fun i j ↦ A i j + (if i = 0 then 0 else 1 / 2) * A 0 j) :=
  rowEquivalent_add_mul_row A 0 (fun i ↦ if i = 0 then 0 else 1 / 2) (by simp)

-- Negative entries are allowed in nonpivot columns, and zero rows are allowed at the bottom.
private def rectangular : Matrix (Fin 3) (Fin 4) ℤ :=
  !![2, -3, 1, 7; 0, 0, 4, -5; 0, 0, 0, 0]

private theorem rectangular_hnf : rectangular.IsHermiteNormalForm := by decide

example : rectangular.rank = 2 := by
  rw [rectangular_hnf.rank_eq_card_nonzero_rows]
  change Nat.card {i : Fin 3 // (fun j : Fin 4 ↦ rectangular i j) ≠ 0} = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

example : rectangular.IsPivotedBy ![↑(0 : Fin 4), ↑(2 : Fin 4), ⊤] := by
  refine ⟨rectangular_hnf.isRowEchelon, ?_⟩
  norm_num [Fin.forall_fin_succ, rectangular]

-- Negative pivots, unreduced entries, and misplaced zero rows are rejected.
example : ¬ (!![-2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  decide

example : ¬ (!![2, 3; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  decide

example : ¬ (!![2, -1; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  decide

example : ¬ (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  decide

example : ¬ (!![0, 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  decide

-- Both kinds of empty rectangular matrix satisfy the definition.
example (A : Matrix (Fin 0) (Fin 4) ℤ) : A.IsHermiteNormalForm := by
  have hA : A = 0 := Subsingleton.elim _ _
  rw [hA]
  exact isHermiteNormalForm_zero

example (A : Matrix (Fin 3) (Fin 0) ℤ) : A.IsHermiteNormalForm := by
  have hA : A = 0 := Subsingleton.elim _ _
  rw [hA]
  exact isHermiteNormalForm_zero

-- RREF permits arbitrary nonpivot columns, but requires all pivots to be one.
example : (!![1, -3, 0, 7; 0, 0, 1, -5; 0, 0, 0, 0] :
    Matrix (Fin 3) (Fin 4) ℤ).IsReducedRowEchelon := by
  apply IsHermiteNormalForm.isReducedRowEchelon
  · decide
  · norm_num [IsLeadingEntry, Fin.forall_fin_succ]

private def input : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 1, 4]
private def transform : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 2]
private def normal : Matrix (Fin 2) (Fin 2) ℤ := !![1, 4; 0, 5]

example : ¬ input.IsHermiteNormalForm := by decide

private theorem normal_hnf : normal.IsHermiteNormalForm := by decide

example : ¬ normal.IsReducedRowEchelon := by
  intro h
  have hp : normal.IsLeadingEntry 1 1 := by decide
  have hunit := h.eq_one hp
  norm_num [normal] at hunit

private theorem sample_rowEquivalent : RowEquivalent input normal := by
  refine rowEquivalent_iff_exists_isUnit_det.mpr ⟨transform, ?_, ?_⟩
  · norm_num [transform, Matrix.det_fin_two]
  · decide

-- The row span is over ℤ, so this asserts equality of lattices, not merely rational spans.
example : Submodule.span ℤ (Set.range input) = Submodule.span ℤ (Set.range normal) :=
  sample_rowEquivalent.span_row_eq

example : ∃ w : Fin 2 → ℤ, w ᵥ* normal = ![3, 7] := by
  apply (sample_rowEquivalent.exists_vecMul_eq_iff ![3, 7]).mp
  exact ⟨![1, 1], by decide⟩

example : input.rank = 2 := by
  rw [sample_rowEquivalent.rank_eq, normal_hnf.rank_eq_card_nonzero_rows]
  change Nat.card {i : Fin 2 // (fun j : Fin 2 ↦ normal i j) ≠ 0} = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

example : input.det.natAbs = normal.det.natAbs := sample_rowEquivalent.natAbs_det_eq

-- The abstract uniqueness theorem identifies the computed representative.
example (K : Matrix (Fin 2) (Fin 2) ℤ) (hK : K.IsHermiteNormalForm)
    (hAK : RowEquivalent input K) : K = normal :=
  (existsUnique_rowEquivalent_isHermiteNormalForm input).unique
    ⟨hAK, hK⟩ ⟨sample_rowEquivalent, normal_hnf⟩

-- Negative determinant requires an orientation-reversing unimodular row operation.
example (K : Matrix (Fin 2) (Fin 2) ℤ) (hK : K.IsHermiteNormalForm)
    (hAK : RowEquivalent !![-2, -3; 1, 4] K) : K = normal := by
  have hAN : RowEquivalent !![-2, -3; 1, 4] normal := by
    refine rowEquivalent_iff_exists_isUnit_det.mpr ⟨!![0, 1; 1, 2], ?_, ?_⟩
    · norm_num [det_fin_two]
    · decide
  exact hK.eq_of_rowEquivalent normal_hnf (hAK.symm.trans hAN)

private def zeroTopLeft : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 3, 1]

-- A zero first entry still permits a determinant-one Bézout reduction.
example : ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
    (U * zeroTopLeft) 1 0 = 0 ∧ 0 < (U * zeroTopLeft) 0 0 :=
  exists_det_one_mul_upperTriangular_fin_two zeroTopLeft (by norm_num [zeroTopLeft, det_fin_two])

-- The shared existence theorem also covers singular and rectangular matrices.
example : ∃ U : Matrix (Fin 3) (Fin 3) ℤ,
    IsUnit U.det ∧ (U * rectangular).IsHermiteNormalForm :=
  exists_isUnit_det_mul_isHermiteNormalForm rectangular

example (K : Matrix (Fin 3) (Fin 4) ℤ) (hK : K.IsHermiteNormalForm)
    (h : RowEquivalent rectangular K) : K = rectangular :=
  hK.eq_of_rowEquivalent rectangular_hnf h.symm

example : ∃ U : Matrix (Fin 2) (Fin 2) ℤ,
    IsUnit U.det ∧ (U * zeroTopLeft).IsHermiteNormalForm :=
  exists_isUnit_det_mul_isHermiteNormalForm zeroTopLeft

-- Content is defined on rectangular matrices, independently of normal-form conditions.
example : (!![6, -10, 14; 0, 22, 4] : Matrix (Fin 2) (Fin 3) ℤ).content = 2 := by
  decide

example : input.content = normal.content := by
  have hm : transform * input = normal := by decide
  rw [← hm, content_isUnit_det_mul (show IsUnit transform.det by
    norm_num [transform, det_fin_two])]

-- Cyclicity concerns the inclusion, regardless of whether its chosen matrix is in HNF.
example {M : Type*} [AddCommGroup M] (bM : Module.Basis (Fin 2) ℤ M)
    (N : Submodule ℤ M) (bN : Module.Basis (Fin 2) ℤ N)
    (h : LinearMap.toMatrix bN bM N.subtype = !![2, 1; 0, 2]) : IsAddCyclic (M ⧸ N) := by
  rw [Module.Basis.quotient_isAddCyclic_iff_content_toMatrix_eq_one bM N bN, h]
  norm_num [content_fin_two]

example {M : Type*} [AddCommGroup M] (bM : Module.Basis (Fin 2) ℤ M)
    (N : Submodule ℤ M) (bN : Module.Basis (Fin 2) ℤ N)
    (h : LinearMap.toMatrix bN bM N.subtype = !![2, 0; 0, 2]) : ¬IsAddCyclic (M ⧸ N) := by
  rw [Module.Basis.quotient_isAddCyclic_iff_content_toMatrix_eq_one bM N bN, h]
  norm_num [content_fin_two]

end HermiteNormalFormTests
