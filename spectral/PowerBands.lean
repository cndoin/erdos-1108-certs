module
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- The first multiple of p above m lies within the block. -/
theorem crossing_prime {p m D : ℕ} (hp : p.Prime)
    (h : m/p < (m+D)/p) : p ∣ (m+1).ascFactorial D := by
  have hu := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
  have ht := hu.trans (Nat.div_mul_le_self (m+D) p)
  have hl := Nat.lt_div_mul_add (a := m) hp.pos
  rw [Nat.succ_mul] at ht
  apply hp.dvd_ascFactorial_iff.mpr
  refine ⟨m/p*p+p-(m+1),by omega,?_⟩
  rw [show m+1+(m/p*p+p-(m+1)) = m/p*p+p by omega]
  exact dvd_add (dvd_mul_left _ _) dvd_rfl

/-- If the total is b times a q-th power, each crossing prime whose
initial order is inadmissible divides the multiplier or the prefix. -/
theorem crossing_product {m P D R b y q : ℕ} (T : Finset ℕ)
    (hp : ∀ p ∈ T, Nat.Prime p) (hc : ∀ p ∈ T, m/p < (m+D)/p)
    (hn : ∀ p ∈ T, ¬ q ∣ m.factorial.factorization p)
    (he : m.factorial * (P + (m+1).ascFactorial D * R) = b*y^q) :
    (∏ p ∈ T, p) ∣ P*b := by
  apply prod_primes_dvd _ (fun p h => (hp p h).prime)
  intro p h
  by_contra hpb
  have hP : ¬p ∣ P := fun hh => hpb (dvd_mul_of_dvd_left hh b)
  have hb : ¬p ∣ b := fun hh => hpb (dvd_mul_of_dvd_right hh P)
  have hR := dvd_mul_of_dvd_left (crossing_prime (hp p h) (hc p h)) R
  have hS : ¬p ∣ P + (m+1).ascFactorial D*R := fun hh =>
    hP ((Nat.dvd_add_iff_left hR).mpr hh)
  have h0 : P + (m+1).ascFactorial D*R ≠ 0 := fun hh => hS (by rw [hh]; exact dvd_zero _)
  have hb0 : b ≠ 0 := fun hh => hb (by rw [hh]; exact dvd_zero _)
  have hy0 : y^q ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact (mul_ne_zero (Nat.factorial_ne_zero m) h0) he
  have hf := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero m) h0,
    Nat.factorization_mul hb0 hy0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hS, Nat.factorization_eq_zero_of_not_dvd hb,
    Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,add_zero,zero_add] at hf
  exact hn p h ⟨_, hf⟩

/-- Finite band test for positive factorial sums. All terms below the
cut are in [m,m+l]. The later set may have any cardinality, even zero. -/
theorem power_band {m l D b y q : ℕ} {P S : Finset ℕ} (T : Finset ℕ)
    (hp : ∀ p ∈ T, Nat.Prime p) (hc : ∀ p ∈ T, m/p < (m+D)/p)
    (hn : ∀ p ∈ T, ¬ q ∣ m.factorial.factorization p)
    (hb : 0 < b) (hl : l < D) (hP : P.Nonempty)
    (hlo : ∀ i ∈ P, m ≤ i ∧ i ≤ m+l) (hhi : ∀ i ∈ S, m+D ≤ i)
    (he : ∑ i ∈ P ∪ S, i.factorial = b*y^q) :
    (∏ p ∈ T, p) ≤ P.card * (m+l)^l * b := by
  have hd : Disjoint P S := by
    apply disjoint_left.mpr
    intro i hi hj
    have := (hlo i hi).2
    have := hhi i hj
    omega
  obtain ⟨A,hA⟩ := show m.factorial ∣ ∑ i ∈ P, i.factorial from
    dvd_sum fun i hi => Nat.factorial_dvd_factorial (hlo i hi).1
  obtain ⟨R,hR⟩ := show (m+D).factorial ∣ ∑ i ∈ S, i.factorial from
    dvd_sum fun i hi => Nat.factorial_dvd_factorial (hhi i hi)
  have ha : 0 < A := by
    have hpos : 0 < ∑ i ∈ P, i.factorial := sum_pos (fun i _ => Nat.factorial_pos i) hP
    rw [hA] at hpos
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
  have hu : A ≤ P.card * (m+l)^l := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
    rw [← hA]
    calc
      _ ≤ ∑ _i ∈ P, (m+l).factorial :=
        sum_le_sum (fun i hi => Nat.factorial_le (hlo i hi).2)
      _ = m.factorial * (P.card * (m+1).ascFactorial l) := by
        rw [sum_const,smul_eq_mul,← Nat.factorial_mul_ascFactorial m l]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add m l))
  rw [sum_union hd,hA,hR,← Nat.factorial_mul_ascFactorial m D,mul_assoc,← mul_add] at he
  exact (Nat.le_of_dvd (Nat.mul_pos ha hb) (crossing_product T hp hc hn he)).trans
    (Nat.mul_le_mul_right b hu)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.crossing_prime
#print axioms Erdos1108.Spectral.crossing_product
#print axioms Erdos1108.Spectral.power_band
