module
public import FreshSimple
import all FreshSimple
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- The least extra order at a prime is represented by f. -/
structure NextOrder (q : ℕ) (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  bound : ∀ i, f i ≤ q - 1
  first : ∀ i, 0 < i → q ≤ i + f i
  next : ∀ i j, i ≤ j → i + f i ≤ j + f j

def orderMultiplier (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ f (n.factorization p)

variable {q : ℕ} {f : ℕ → ℕ}

/-- All orders are either zero or at least q. -/
theorem full_next : NextOrder q (fun i => if i = 0 then 0 else q-i) := by
  constructor
  · simp
  · intro i
    split <;> omega
  · intro i hi
    split <;> omega
  · intro i j hij
    split_ifs <;> omega

private theorem round_dvd (hq : 0 < q) (i : ℕ) :
    q ∣ i + (q-i%q)%q := by
  have hl := Nat.mod_lt i hq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod,
    Nat.add_mod_mod, Nat.add_sub_of_le hl.le, Nat.mod_self]

/-- All orders are multiples of q. -/
theorem power_next (hq : 0 < q) : NextOrder q (fun i => (q-i%q)%q) := by
  constructor
  · simp
  · intro i
    have := Nat.mod_lt (q-i%q) hq
    omega
  · intro i hi
    exact Nat.le_of_dvd (by omega) (round_dvd hq i)
  · intro i j hij
    by_contra! h
    have hd := Nat.dvd_sub (round_dvd hq i) (round_dvd hq j)
    have hv := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    have := Nat.mod_lt (q-i%q) hq
    omega

private theorem mult_ne (f : ℕ → ℕ) (n : ℕ) : orderMultiplier f n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem mult_order (hf : NextOrder q f) (a p : ℕ) :
    (orderMultiplier f a).factorization p = f (a.factorization p) := by
  unfold orderMultiplier
  rw [Nat.factorization_prod_apply
    (fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  have he : ∀ r ∈ a.primeFactors, (r ^ f (a.factorization r)).factorization p =
      if r = p then f (a.factorization r) else 0 := by
    intro r hr
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
    split <;> simp
  rw [sum_congr rfl he]
  by_cases hp : p ∈ a.primeFactors
  · simp [hp]
  · have hz : a.factorization p = 0 := by
      by_contra hn
      exact hp (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    simp [hp,hz,hf.zero]

/-- For a divisor g of M, loss of a prime power can be paid for by
at most q-1 copies of the quotient. -/
theorem multiplier_dvd (hf : NextOrder q f) {g M : ℕ} (hm : M ≠ 0) (h : g ∣ M) :
    orderMultiplier f M ∣ (M/g)^(q-1) * orderMultiplier f g := by
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hm h
  have hn := pow_ne_zero (q-1) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h)
    (Nat.pos_of_ne_zero hg)).ne'
  apply (Nat.factorization_le_iff_dvd (mult_ne _ _) (mul_ne_zero hn (mult_ne _ _))).mp
  intro p
  rw [Nat.factorization_mul hn (mult_ne _ _), Nat.factorization_pow, Nat.factorization_div h,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply,
    mult_order hf, mult_order hf]
  have hl := (Nat.factorization_le_iff_dvd hg hm).mpr h p
  rcases eq_or_lt_of_le hl with he|he
  · rw [he]
    omega
  · have hv : 1 ≤ M.factorization p - g.factorization p := by omega
    have hu := Nat.mul_le_mul_left (q-1) hv
    rw [mul_one] at hu
    exact (hf.bound _).trans (hu.trans (Nat.le_add_right _ _))

/-- Each prime outside M costs q copies in the completed value,
in addition to the completed common divisor. -/
theorem completed_radical (hf : NextOrder q f) {a M : ℕ} (ha : a ≠ 0) (hm : M ≠ 0) :
    (freshRadical M.primeFactors a)^q * (Nat.gcd a M * orderMultiplier f (Nat.gcd a M)) ∣
      a * orderMultiplier f a := by
  have hg : Nat.gcd a M ≠ 0 := Nat.gcd_ne_zero_left ha
  have hr : freshRadical M.primeFactors a ≠ 0 := prod_ne_zero_iff.mpr fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1).ne_zero
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (pow_ne_zero _ hr) (mul_ne_zero hg (mult_ne _ _)))
    (mul_ne_zero ha (mult_ne _ _))).mp
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ hr) (mul_ne_zero hg (mult_ne _ _)),
    Nat.factorization_pow, Nat.factorization_mul hg (mult_ne _ _),
    Nat.factorization_mul ha (mult_ne _ _)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mult_order hf]
  unfold freshRadical
  rw [order_subset _ (fun r h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1)]
  split
  · rename_i h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    have hz : M.factorization p = 0 := by
      by_contra h0
      exact hn (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    rw [Nat.factorization_gcd ha hm, Finsupp.inf_apply, hz]
    simpa [hf.zero] using hf.first _ ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      ha (Nat.dvd_of_mem_primeFactors hp))
  · rw [mul_zero, zero_add]
    exact hf.next _ _ ((Nat.factorization_le_iff_dvd hg ha).mpr (Nat.gcd_dvd_left a M) p)

end Erdos1108.Spectral

#print axioms Erdos1108.Spectral.full_next
#print axioms Erdos1108.Spectral.power_next
#print axioms Erdos1108.Spectral.multiplier_dvd
#print axioms Erdos1108.Spectral.completed_radical
