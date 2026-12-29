module
public import PrimitiveHeight
public import ShiftWidth
import all ShiftEndpoint
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- A covering integer for the prime factors of multiplicity exactly one. -/
def Covers (w F : ℕ) : Prop :=
  ∀ p ∈ F.primeFactors, p^2 ∣ F ∨ p ∣ w

private theorem remove_gcd {N c : ℕ} (hN : 0 < N) (hc : 0 < c) :
    ∃ d A C : ℕ, 0 < d ∧ 0 < A ∧ 0 < C ∧ N = d*A ∧ c = d*C ∧ A.Coprime C := by
  let d := Nat.gcd N c
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c hN
  obtain ⟨A,ha⟩ := Nat.gcd_dvd_left N c
  obtain ⟨C,hc'⟩ := Nat.gcd_dvd_right N c
  change N = d*A at ha
  change c = d*C at hc'
  have hg : d * Nat.gcd A C = d * 1 := by
    rw [← Nat.gcd_mul_left, ← ha, ← hc',mul_one]
  have hp : 0 < A := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at ha; omega)
  have hq : 0 < C := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hc'; omega)
  exact ⟨d,A,C,hd,hp,hq,ha,hc',Nat.eq_of_mul_eq_mul_left hd hg⟩

private theorem support {A n Q d : ℕ} (hq : 0 < Q)
    (he : n.factorial*Q = d*A) (p : Nat.Primes) (h : 0 < A.factorization p.val) :
    1 ≤ (primorial n * Q).factorization p.val := by
  apply p.property.factorization_pos_of_dvd (mul_ne_zero (primorial_ne_zero n) hq.ne')
  have hd : p.val ∣ n.factorial*Q := by
    rw [he]
    exact dvd_mul_of_dvd_right (by_contra (fun nh =>
      (Nat.ne_of_gt h) (Nat.factorization_eq_zero_of_not_dvd nh))) d
  rcases p.property.dvd_mul.mp hd with hf | hq'
  · exact dvd_mul_of_dvd_left
      (p.property.dvd_primorial_iff.mpr ((p.property.dvd_factorial).mp hf)) _
  · exact dvd_mul_of_dvd_right hq' _

private theorem simple_support {A C d w : ℕ} (hd : 0 < d) (ha : 0 < A) (hw : 0 < w)
    (h : Covers w (d*(A+C))) (p : Nat.Primes) (h1 : (A+C).factorization p.val = 1) :
    1 ≤ (d*w).factorization p.val := by
  apply p.property.factorization_pos_of_dvd (mul_ne_zero hd.ne' hw.ne')
  by_cases hp : p.val ∣ d
  · exact dvd_mul_of_dvd_left hp w
  have he : (d*(A+C)).factorization p.val = 1 := by
    rw [Nat.factorization_mul hd.ne' (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp, h1,zero_add]
  have hm : p.val ∣ d*(A+C) := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at he
    omega
  have hn : d*(A+C) ≠ 0 := by positivity
  rcases h _ (Nat.mem_primeFactors.mpr ⟨p.property,hm,hn⟩) with hh | hh
  · have := (p.property.pow_dvd_iff_le_factorization hn).mp hh
    omega
  · exact dvd_mul_of_dvd_right hh d

/-- For every shift, either the shift, the multiplier, or the simple prime
factors must be large. No divisibility relation between c and n! is assumed. -/
theorem arbitrary_shift_of_global (hg : Global Shape.Local) {n c Q w : ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hq : 0 < Q) (hw : 0 < w)
    (hp : Covers w (n.factorial*Q+c)) :
    (0.092 * log n - 3.69) * n < 2.5 * log Q + 2 * log c + 1.5 * log w := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hF : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hwlog := Real.log_nonneg (by exact_mod_cast hw : (1:ℝ) ≤ w)
  have hclog := Real.log_nonneg (by exact_mod_cast hc : (1:ℝ) ≤ c)
  have hqlog := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ Q)
  by_cases hca : n.factorial*Q ≤ c
  · have hl := Real.log_le_log (mul_pos hF (by exact_mod_cast hq : (0:ℝ) < Q))
      (by exact_mod_cast hca : (n.factorial:ℝ)*Q ≤ c)
    rw [Real.log_mul hF.ne' (by positivity)] at hl
    linarith only [hl,hclog,hqlog,hwlog,hn',fact_log n]
  obtain ⟨d,A,C,hd,ha,hC,he,hec,hcop⟩ :=
    remove_gcd (Nat.mul_pos (Nat.factorial_pos n) hq) hc
  have hle : C ≤ A := by
    rw [he,hec] at hca
    exact Nat.le_of_mul_le_mul_left (by omega) hd
  have hprim : PrimitiveSum A (A+C) C :=
    ⟨ha,by omega,hC,Nat.coprime_self_add_right.mpr hcop,
      Nat.coprime_add_self_left.mpr hcop,hcop,Or.inr (Or.inl rfl)⟩
  rw [he, hec, ← Nat.mul_add] at hp
  have hb := primitive_height hg hprim (support hq he) (simple_support hd ha hw hp)
  rw [logHt,max_eq_left (show C ≤ A+C by omega),max_eq_right (show A ≤ A+C by omega)] at hb
  have hj : (0:ℝ) < ((A+C:ℕ):ℝ) := by positivity
  have hl := Real.log_le_log hj (by exact_mod_cast
    (show A+C ≤ 2*A by omega) : ((A+C:ℕ):ℝ) ≤ 2*A)
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have hmax : max (log ((A+C:ℕ):ℝ) / 3) 10 ≤ log ((A+C:ℕ):ℝ) / 3 + 10 := by
    have hpos := Real.log_nonneg (by exact_mod_cast (show 1 ≤ A+C by omega) :
      (1:ℝ) ≤ ((A+C:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hpos])
  have hf := congrArg (fun t : ℕ => log (t:ℝ)) he
  simp only [Nat.cast_mul] at hf
  rw [Real.log_mul hF.ne' (by positivity),Real.log_mul (by positivity) (by positivity)] at hf
  have he' := congrArg (fun t : ℕ => log (t:ℝ)) hec
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at he'
  have hpri : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [Nat.cast_mul,Real.log_mul hpri.ne' (by positivity),
      Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hb
  have hdlog := Real.log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
  linarith only [hb,hf,he',hl,hmax,hdlog,hn',fact_log n,log_primorial n,Real.log_two_lt_d9]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.arbitrary_shift_of_global
