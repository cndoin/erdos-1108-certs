module
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith

public section
namespace Erdos1108.Spectral
open Finset

/-- A comparison of first ratios suffices to compare the entire
Legendre sums, at possibly different prime bases and endpoints. -/
theorem legendre_compare {m n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (h : n*p ≤ m*q) :
    n.factorial.factorization q ≤ m.factorial.factorization p := by
  let b := Nat.log q n + Nat.log p m + 1
  rw [Nat.factorization_factorial hq (show Nat.log q n < b by unfold b; omega),
      Nat.factorization_factorial hp (show Nat.log p m < b by unfold b; omega)]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Ico.mp hi).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi'
  have hx : n*p^(1+j) ≤ m*q^(1+j) := by
    rw [pow_add, pow_add, pow_one, pow_one, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left hpq j)
  apply (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq.pos (1+j))
  rw [mul_right_comm]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self n _)) hx

/-- In a band of length D, a fixed order u at least D cannot be
crossed at two primes differing by at least two. -/
theorem unique_crossing {m D p q u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p+2 ≤ q) (hu : D ≤ u)
    (h1 : m.factorial.factorization p ≤ u)
    (h2 : u < (m+D).factorial.factorization q) : False := by
  have hab := Nat.mul_le_mul_left (q-1) (show D ≤ (m+D).factorial.factorization q by omega)
  rw [Nat.sub_one_mul_factorization_factorial hq] at hab
  have hb : (q-1)*D ≤ m+D := le_trans hab (Nat.sub_le _ _)
  have he : (m+D)*p ≤ m*q := by
    have hq' : q = q-1+1 := by omega
    have ht : D*q ≤ 2*(m+D) := by
      have ha : (q-1+1)*D ≤ m+D+D := by rw [add_mul, one_mul]; omega
      rw [← hq', mul_comm] at ha
      omega
    nlinarith [Nat.mul_le_mul_left (m+D) hpq]
  exact h2.not_ge ((legendre_compare hp hq (by omega) he).trans h1)

/-- The shifted prime is a divisor of a positive integer close to m/k.
Both endpoints allow the full digit sum error. -/
theorem crossing_divisor {m D p k u : ℕ} (hp : p.Prime)
    (hu : 0 < u) (hk : k ∣ u)
    (h1 : m.factorial.factorization p ≤ u)
    (h2 : u < (m+D).factorial.factorization p) :
    ∃ b : ℕ, 0 < b ∧ p-1 ∣ b ∧
      m ≤ k*b + (Nat.digits p m).sum ∧ k*b < m+D := by
  obtain ⟨r,rfl⟩ := hk
  have hr : 0 < r := Nat.pos_of_mul_pos_left hu
  have hp' : 0 < p-1 := by have := hp.two_le; omega
  refine ⟨(p-1)*r, Nat.mul_pos hp' hr, dvd_mul_right _ _, ?_⟩
  have hl := Nat.mul_le_mul_left (p-1) h1
  have hh := Nat.mul_lt_mul_of_pos_left h2 hp'
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.mul_left_comm (p-1) k] at hl
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.mul_left_comm (p-1) k] at hh
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.legendre_compare
#print axioms Erdos1108.Spectral.unique_crossing
#print axioms Erdos1108.Spectral.crossing_divisor
