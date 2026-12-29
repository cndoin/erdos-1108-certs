import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Choose

/-!
The finite determinant step of docs/TWO_INDEX_DETERMINANT.md.
Place the columns to be approximated on the right, and all other
columns on the left. The approximants use only left columns.
-/

namespace Erdos1108

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem auxiliary_columns_dvd {R : Type*} [CommRing R]
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (C : Matrix ι κ R) (d : R)
    (h : ∀ i j, d ∣ M i (.inr j) - ∑ k : ι, M i (.inl k) * C k j) :
    d ^ Fintype.card κ ∣ M.det := by
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
    Matrix.fromBlocks (1 : Matrix ι ι R) (-C) 0 (1 : Matrix κ κ R)
  have hdet : (M * U).det = M.det := by
    rw [Matrix.det_mul]
    simp [U, Matrix.det_fromBlocks_zero₂₁]
  have hem (i : ι ⊕ κ) (j : κ) :
      (M * U) i (.inr j) = M i (.inr j) - ∑ k : ι, M i (.inl k) * C k j := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.one_apply, sub_eq_neg_add]
  let v : ι ⊕ κ → R := Sum.elim (fun _ => 1) (fun _ => d)
  have div (i j : ι ⊕ κ) : v j ∣ (M * U) i j := by
    cases j with
    | inl k => exact one_dvd _
    | inr k =>
      rw [hem]
      exact h i k
  choose B hB using div
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.of B
  have hM : M * U = Matrix.of (fun i j => v j * T i j) := by
    ext i j
    exact hB i j
  have hv : (∏ i, v i) = d ^ Fintype.card κ := by
    simp [v, Fintype.prod_sum_type]
  refine ⟨T.det, ?_⟩
  rw [← hdet, hM, Matrix.det_mul_row v T, hv]

/-- The strict height inequality forces the original integer determinant
to vanish. Its two hypotheses are proved analytically in the note. -/
theorem auxiliary_det_zero (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    (C : Matrix ι κ ℤ) (p : ℤ) (e : ℕ)
    (h : ∀ i j, p ^ e ∣ M i (.inr j) - ∑ k : ι, M i (.inl k) * C k j)
    (small : M.det.natAbs < p.natAbs ^ (e * Fintype.card κ)) :
    M.det = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (auxiliary_columns_dvd M C (p^e) h)
  simpa [Int.natAbs_pow, pow_mul] using small

#print axioms auxiliary_columns_dvd
#print axioms auxiliary_det_zero

end Erdos1108
