import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The determinant divisibility behind the alternative last-index argument. -/
namespace Erdos1108

open Matrix Polynomial Finset

/-- Simultaneous divisibility of monic polynomial values gives divisibility
of a full product of differences. No separability or unit assumption. -/
theorem monic_differences_dvd {n d : ℕ} (x : Fin n → ℤ)
    (P : ℤ[X]) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (D : ℤ) (h : ∀ i, D ∣ P.eval (x i)) :
    D ^ (∑ j ∈ range n, j / d) ∣ ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i) := by
  let f : Fin n → ℤ[X] := fun j => X ^ (j.val % d) * P ^ (j.val / d)
  have hm (j : Fin n) : (f j).Monic :=
    (monic_X_pow _).mul (hmon.pow _)
  have hd (j : Fin n) : (f j).natDegree = j.val := by
    dsimp [f]
    rw [(monic_X_pow _).natDegree_mul (hmon.pow _), natDegree_X_pow,
      hmon.natDegree_pow, hdeg, Nat.mod_add_div' _ _]
  choose z hz using h
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => x i ^ (j.val % d) * z i ^ (j.val / d)
  let w : Fin n → ℤ := fun j => D ^ (j.val / d)
  have he : Matrix.of (fun i j => (f j).eval (x i)) =
      Matrix.of (fun i j => w j * M i j) := by
    ext i j
    simp only [Matrix.of_apply, f, eval_mul, eval_pow, eval_X, hz, mul_pow, w, M]
    ring
  have hw : (∏ j, w j) = D ^ (∑ j ∈ range n, j / d) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Fin.prod_univ_eq_prod_range (fun i => D ^ (i / d)) n
  refine ⟨M.det, ?_⟩
  rw [← Matrix.det_vandermonde, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
     x f hd hm, he, Matrix.det_mul_row w M, hw]

/-- Exact remainder term after replacing the floor sum by a quadratic. -/
theorem difference_floor_remainder (n d : ℕ) (hd : 0 < d) :
    2*d*(∑ j ∈ range n, j/d) + n*d =
      n^2 + (n%d) * (d - n%d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have modlt := Nat.mod_lt n hd
    have hdiv := Nat.mod_add_div n d
    have step : (n+1)%d = (n%d+1)%d := by
      rw [Nat.mod_add_mod]
    rw [step]
    have he : d - n%d + n%d = d := Nat.sub_add_cancel modlt.le
    by_cases h : n%d + 1 = d
    · rw [h, Nat.mod_self]
      have hone : d - n%d = 1 := by omega
      rw [hone] at ih
      nlinarith
    · have hlt : n%d + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hs : d - (n%d + 1) + 1 = d - n%d := by omega
      rw [← hs] at ih
      nlinarith [congrArg (fun x => x * 1) he]

#print axioms monic_differences_dvd
#print axioms difference_floor_remainder

end Erdos1108
