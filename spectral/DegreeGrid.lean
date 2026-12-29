module
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Finset Polynomial

/-- Remove the highest degree first. The lower partial sums must be
strictly smaller in absolute value than the corresponding divisors. -/
theorem split_degrees (F G : ℕ → ℤ) (m : ℕ)
    (hd : ∀ j < m, G j ∣ F j)
    (hb : ∀ j < m, (∑ i ∈ range j, F i).natAbs < (G j).natAbs)
    (he : ∑ i ∈ range m, F i = 0) :
    ∀ i < m, F i = 0 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ] at he
    have h := eq_neg_of_add_eq_zero_left he
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show G j ∣ ∑ i ∈ range j, F i by rw [h]; exact dvd_neg.mpr (hd j (by omega)))
      (hb j (by omega))
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij|rfl
    · exact ih (fun n hn => hd n (by omega)) (fun n hn => hb n (by omega)) hz i hij
    · rwa [hz,zero_add] at he

/-- An evaluation at 1 detects equality of polynomials under the separation
bounds on the coefficients of their difference. -/
theorem separated_identity (f g : ℤ[X]) (G : ℕ → ℤ)
    (hd : ∀ j ≤ (f-g).natDegree, G j ∣ (f-g).coeff j)
    (hb : ∀ j ≤ (f-g).natDegree,
      (∑ i ∈ range j, (f-g).coeff i).natAbs < (G j).natAbs)
    (he : f.eval 1 = g.eval 1) : f = g := by
  have he' : (f-g).eval 1 = 0 := by rw [eval_sub,he,sub_self]
  rw [eval_eq_sum_range] at he'
  simp only [one_pow,mul_one] at he'
  apply sub_eq_zero.mp
  ext i
  rw [coeff_zero]
  by_cases hi : (f-g).natDegree < i
  · exact coeff_eq_zero_of_natDegree_lt hi
  · exact split_degrees (f-g).coeff G ((f-g).natDegree+1)
      (fun j hj => hd j (by omega)) (fun j hj => hb j (by omega)) he' i (by omega)

private theorem grid_difference {N Q a b x : ℕ} (hn : 0 < N) (hab : a < b)
    (he : a*x%N*Q/N = b*x%N*Q/N) :
    ∃ d : ℕ, (b-a)*x*Q < d*N*Q + N ∧ d*N*Q < (b-a)*x*Q + N := by
  have hle := Nat.mul_le_mul_right x hab.le
  have hd := Nat.div_le_div_right (c := N) hle
  have ha := Nat.div_mul_le_self (a*x%N*Q) N
  have hb := Nat.div_mul_le_self (b*x%N*Q) N
  have hla := Nat.lt_div_mul_add (a := a*x%N*Q) hn
  have hlb := Nat.lt_div_mul_add (a := b*x%N*Q) hn
  rw [he] at ha hla
  have hma := congrArg (· * Q) (Nat.mod_add_div (a*x) N)
  have hmb := congrArg (· * Q) (Nat.mod_add_div (b*x) N)
  simp only [Nat.add_mul] at hma hmb
  rw [Nat.mul_comm N (a*x/N)] at hma
  rw [Nat.mul_comm N (b*x/N)] at hmb
  refine ⟨b*x/N-a*x/N,?_⟩
  rw [Nat.sub_mul, Nat.sub_mul, Nat.sub_mul, Nat.sub_mul]
  have hl := Nat.mul_le_mul_right Q hle
  have hdl := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right N hd)
  omega

/-- Simultaneous approximation on an integral grid. Both inequalities encode
|q*x i - d i*N| < N/Q, using natural numbers only. -/
theorem degree_grid {r N Q : ℕ} (hn : 0 < N) (hq : 0 < Q) (x : Fin r → ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^r ∧ ∃ d : Fin r → ℕ,
      ∀ i, q*x i*Q < d i*N*Q + N ∧ d i*N*Q < q*x i*Q + N := by
  let box : Fin (Q^r+1) → Fin r → Fin Q := fun a i =>
    ⟨a.val*x i%N*Q/N, (Nat.div_lt_iff_lt_mul hn).mpr (by
      rw [Nat.mul_comm Q N]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hn) hq)⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simp)
  have ordered : ∀ a b : Fin (Q^r+1), a < b → box a = box b →
      ∃ q : ℕ, 0 < q ∧ q ≤ Q^r ∧ ∃ d : Fin r → ℕ,
        ∀ i, q*x i*Q < d i*N*Q + N ∧ d i*N*Q < q*x i*Q + N := by
    intro u v huv huv'
    have each := fun i => grid_difference (x := x i) (Q := Q) hn
      (show u.val < v.val from huv) (congrArg Fin.val (congrFun huv' i))
    exact ⟨v.val-u.val, by omega, by omega, fun i => Classical.choose (each i),
      fun i => Classical.choose_spec (each i)⟩
  rcases lt_or_gt_of_ne hab with h|h
  · exact ordered a b h he
  · exact ordered b a h he.symm

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.split_degrees
#print axioms Erdos1108.Spectral.separated_identity
#print axioms Erdos1108.Spectral.degree_grid
