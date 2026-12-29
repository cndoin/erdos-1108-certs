module
public import Cut
public import Mathlib.NumberTheory.Bertrand
import all ShiftEndpoint

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

/-- For every powerful sum with a nonempty lower block. -/
theorem penultimate_effective {m N : ℕ} {P : Finset ℕ}
    (hm : 1 ≤ m) (hmN : m < N) (hn : 10^18 ≤ N)
    (hP : P.Nonempty) (hlo : ∀ i ∈ P, i ≤ m)
    (hp : ∀ p ∈ (∑ i ∈ P ∪ {N}, i.factorial).primeFactors,
      p^2 ∣ ∑ i ∈ P ∪ {N}, i.factorial) : N < 1000*m := by
  have hb := cut_bound (N:=N) hm hmN (by omega) hP hlo (singleton_nonempty N)
    (by simp) hp
  rw [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero] at hb
  have h3 : (1000000:ℝ)^3 ≤ N := by exact_mod_cast (show 1000000^3 ≤ N by omega)
  have h4 := Real.log_le_log (by norm_num) h3
  rw [Real.log_pow] at h4
  norm_num at h4
  have hl : 41.4 ≤ log N := by linarith only [h4,log_million.1]
  by_contra! h
  have hv : 1000 * (m:ℝ) ≤ N := by exact_mod_cast h
  have hlow := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg N)
  have hhigh := mul_le_mul_of_nonneg_right hv (by linarith only [hl] : 0 ≤ log N)
  have hN : (1000000:ℝ) ≤ N := by exact_mod_cast (show 1000000 ≤ N by omega)
  linarith only [hb,hlow,hhigh,Real.log_two_lt_d9,hN]

private theorem order_one {p m : ℕ} (hp : p.Prime) (hle : p ≤ m) (hlt : m < 2*p) :
    m.factorial.factorization p = 1 := by
  have hsq : m < p^2 := by
    rw [sq]
    exact hlt.trans_le (Nat.mul_le_mul_right p hp.two_le)
  have hm : m ≠ 0 := (hp.pos.trans_le hle).ne'
  have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow hm hsq
  rw [Nat.factorization_factorial hp hlog,show Ico 1 2 = ({1}:Finset ℕ) by decide,
    sum_singleton,pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hle) (by simpa using hlt)

private theorem first_gap {a b T : ℕ} (ha : 2 ≤ a) (ht : b.factorial ∣ T)
    (hp : ∀ p ∈ (a.factorial+T).primeFactors, p^2 ∣ a.factorial+T) : b < 2*a := by
  obtain ⟨p,hpr,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (a/2) (by omega)
  by_contra! h
  have hv := order_one (m:=a) hpr (by omega) (by omega)
  have hd : p ∣ a.factorial := hpr.dvd_factorial.mpr (by omega)
  have hs : p^2 ∣ T := by
    have h1 : p ∣ p.factorial := Nat.dvd_factorial hpr.pos le_rfl
    rw [sq]
    exact ((mul_dvd_mul h1 h1).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add p p)).trans
      ((Nat.factorial_dvd_factorial (by omega)).trans ht)
  have hsum := hp p (Nat.mem_primeFactors.mpr
    ⟨hpr,dvd_add hd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hs),
      by have := Nat.factorial_pos a; omega⟩)
  have hj := (hpr.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero a)).mp
    ((Nat.dvd_add_left hs).mp hsum)
  omega

theorem two_small_min {a b : ℕ} (ha : 2 ≤ a) (hmax : a ≤ 10000000)
    (hp : ∀ p ∈ (a.factorial+b.factorial).primeFactors, p^2 ∣ a.factorial+b.factorial) :
    b < 20000000 := by
  have := first_gap (b:=b) ha (dvd_refl _) hp
  omega

theorem three_small_min {a b N : ℕ} (ha : 2 ≤ a) (hab : a < b) (hbn : b < N)
    (hmax : a ≤ 10000000)
    (hp : ∀ p ∈ (a.factorial+b.factorial+N.factorial).primeFactors,
      p^2 ∣ a.factorial+b.factorial+N.factorial) : N < 10^18 := by
  have hb : b < 2*a := by
    rw [Nat.add_assoc] at hp
    exact first_gap ha (dvd_add (dvd_refl _) (Nat.factorial_dvd_factorial hbn.le)) hp
  by_contra! h
  have ht : ({a,b} : Finset ℕ) ∪ {N} = insert a (insert b {N}) := by ext; simp
  have hf : (∑ i ∈ ({a,b} : Finset ℕ) ∪ {N}, i.factorial) =
      a.factorial + b.factorial + N.factorial := by
    rw [ht,sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton,Nat.add_assoc]
  have := penultimate_effective (P:={a,b}) (by omega) hbn h (by simp)
    (by simp; omega) (by rw [hf]; exact hp)
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.penultimate_effective
#print axioms Erdos1108.Spectral.two_small_min
#print axioms Erdos1108.Spectral.three_small_min
