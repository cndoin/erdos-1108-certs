import Mathlib

/-!
Finite parts of the above-index collision method.
A is the number of admissible choices for the new prime factors.
The estimates on the number of such choices, the asymptotic sieve and
the analytic error bounds are not assumed as axioms or proved in this file.
-/

namespace Erdos1108

open Finset

/-- Convolution by a probability measure on a finite additive group
cannot increase collision probability. Applied to the extra digits
in a nested interval, this is P_{l+1}(d) ≤ P_l(d). -/
theorem collision_translate_le {G : Type*} [Fintype G] [AddCommGroup G]
    (f g : G → ℝ) (hg : ∀ a, 0 ≤ g a) (hs : ∑ a, g a = 1) :
    (∑ x, (∑ a, g a * f (x - a)) ^ 2) ≤ ∑ x, f x ^ 2 := by
  have point (x : G) :
      (∑ a, g a * f (x - a)) ^ 2 ≤ ∑ a, g a * f (x - a) ^ 2 := by
    let m := ∑ a, g a * f (x - a)
    have h : 0 ≤ ∑ a, g a * (f (x-a) - m) ^ 2 :=
      sum_nonneg fun a _ => mul_nonneg (hg a) (sq_nonneg _)
    have expand (a : G) : g a * (f (x-a) - m) ^ 2 =
        g a * f (x-a) ^ 2 - g a * f (x-a) * (2*m) + g a*m^2 := by ring
    simp_rw [expand] at h
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hs] at h
    change 0 ≤ (∑ a, g a * f (x-a) ^ 2) - m * (2*m) + 1*m^2 at h
    change m^2 ≤ _
    nlinarith
  have shift (a : G) : ∑ x, f (x-a)^2 = ∑ x, f x^2 := by
    exact Equiv.sum_comp (Equiv.subRight a) (fun x => f x ^ 2)
  calc
    _ ≤ ∑ x, ∑ a, g a * f (x-a)^2 := sum_le_sum fun x _ => point x
    _ = ∑ x, f x ^ 2 := by
      rw [sum_comm]
      simp_rw [← mul_sum, shift]
      rw [← sum_mul, hs, one_mul]

/-- Sum of the new moduli's collision probabilities, with the
diagonal contribution charged once. The nonzero-difference bound
is pointwise, not a probabilistic independence hypothesis. -/
theorem nested_collision_step {Ω D E : Type*}
    [Fintype Ω] [Fintype D] [Fintype E]
    (mass : Ω → ℝ) (diagonal : Ω → ℝ)
    (hits : Ω → D → ℝ) (prev : Ω → E → ℝ) (short : E → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ w, 0 ≤ mass w)
    (hd : (∑ w, mass w * diagonal w) ≤ 1)
    (hbound : ∀ w, (∑ d, hits w d) ≤ diagonal w + A * ∑ e, prev w e)
    (hshort : ∀ e, (∑ w, mass w * prev w e) ≤ short e) :
    (∑ d, ∑ w, mass w * hits w d) ≤ 1 + A * ∑ e, short e := by
  calc
    _ = ∑ w, mass w * ∑ d, hits w d := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ w, mass w * (diagonal w + A * ∑ e, prev w e) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbound w) (hm w)
    _ = (∑ w, mass w * diagonal w) + A * ∑ e, ∑ w, mass w * prev w e := by
      simp_rw [mul_add, sum_add_distrib, mul_left_comm (mass _) A, ← mul_sum]
      congr 1
      rw [sum_comm (f := fun e w => mass w * prev w e)]
      simp_rw [mul_sum]
    _ ≤ _ := add_le_add hd (mul_le_mul_of_nonneg_left
      (sum_le_sum fun e _ => hshort e) hA)

/-- Iterate only over the nonempty classes, in increasing order. -/
theorem nested_collision_iterate (S A : ℕ → ℝ) (init : S 0 ≤ 1)
    (ha : ∀ j, 1 ≤ A j) (step : ∀ j, S (j+1) ≤ 1 + A j*S j) (n : ℕ) :
    S n ≤ ((n:ℝ)+1) * ∏ j ∈ range n, A j := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    have hprod : 1 ≤ ∏ j ∈ range (n+1), A j := by
      have aux (k : ℕ) : 1 ≤ ∏ j ∈ range k, A j := by
        induction k with
        | zero => simp
        | succ k hk =>
          rw [prod_range_succ]
          exact one_le_mul_of_one_le_of_one_le hk (ha k)
      exact aux (n+1)
    rw [prod_range_succ] at hprod ⊢
    push_cast
    have hm := mul_le_mul_of_nonneg_left ih (zero_le_one.trans (ha n))
    apply (step n).trans
    linarith

/-- The carry from smaller prime classes is summable. The stronger
invariant retains the last discounted class as well. Apply with
w i = W_i / 2^i and n i the i-th count. -/
theorem nested_profile_cost (w n : ℕ → ℝ) (h0 : w 0 = n 0)
    (hw : ∀ j, w (j+1) = n (j+1) + w j / 2)
    (hpos : ∀ j, 0 ≤ w j) (J : ℕ) :
    (∑ i ∈ range (J+1), 73 * w i) ≤ 146 * ∑ i ∈ range (J+1), n i := by
  have invariant (t : ℕ) :
      (∑ i ∈ range (t+1), w i) + w t = 2 * ∑ i ∈ range (t+1), n i := by
    induction t with
    | zero => simp [h0]; ring
    | succ t ih =>
      rw [sum_range_succ _ (t+1), sum_range_succ n (t+1), hw]
      linarith
  rw [← mul_sum]
  linarith [invariant J, hpos J]

/-- Total probability of full strings agreeing in an alphabet of R
when each new profile has at most N^(2W) moduli. -/
theorem nested_diagonal_bound {R N W c : ℕ} (hR : 0 < R)
    (hc : c ≤ N^(2*W)) (h : N^2 ≤ R^36) :
    (c:ℝ) / (R:ℝ)^(36*W) ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (R:ℝ)^(36*W))).mpr
  have hnat : c ≤ R^(36*W) := by
    apply le_trans hc
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left h W
  exact_mod_cast hnat

#print axioms nested_profile_cost
#print axioms nested_diagonal_bound

#print axioms collision_translate_le
#print axioms nested_collision_step
#print axioms nested_collision_iterate

end Erdos1108
