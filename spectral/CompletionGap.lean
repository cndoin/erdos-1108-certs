module
public import TruncatedShift
public import Mathlib.Data.Nat.ModEq
import all TruncatedGap
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real

/-- The same choice of orientation applies to all primes outside the exceptional set. -/
def FullPair (N w U V : ℕ) : Prop :=
  (LargeFull N w 2 U ∧ LargeFull N w 3 V) ∨
  (LargeFull N w 2 V ∧ LargeFull N w 3 U)

private theorem enlarge {N w U k D : ℕ} (h : LargeFull N w k U) :
    LargeFull N (w*D) k U :=
  fun p hp hn hd ht => h p hp hn (fun hw => hd (dvd_mul_of_dvd_left hw D)) ht

private theorem complete_height {N n w U V : ℕ}
    (hn : 2000 ≤ N) (hnN : n ≤ N) (hu : 0 < U) (hlt : U < V) (hv : V ≤ 2*N.factorial)
    (hd : n.factorial ∣ V-U) (hw : 0 < w) (hp : FullPair N w U V) :
    ∃ A : ℕ, 0 < A ∧ n.factorial ∣ A*U ∧
      0.092*log A < 3.598*N + 2.592*log w + 84 + 3.592*((N-n:ℕ):ℝ)*log N := by
  let R := N^(N-n)
  have hN : 0 < N := by omega
  have hr : 0 < R := pow_pos hN _
  have hx : 0 < V-U := Nat.sub_pos_of_lt hlt
  have hnd := Nat.le_of_dvd hx hd
  have hfac := Nat.factorial_mul_descFactorial (Nat.sub_le N n)
  rw [Nat.sub_sub_self hnN] at hfac
  have hsize : V ≤ n.factorial * (2*R) := calc
    _ ≤ 2*N.factorial := hv
    _ = n.factorial * (2*N.descFactorial (N-n)) := by rw [← hfac]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow N (N-n)))
  obtain ⟨D,hD⟩ := hd
  have hd0 : 0 < D := by
    by_contra! h
    rw [show D = 0 by omega, mul_zero] at hD
    omega
  have hdR : D ≤ 2*R := Nat.le_of_mul_le_mul_left
    (by rw [← hD]; omega : n.factorial*D ≤ n.factorial*(2*R)) (Nat.factorial_pos _)
  have hs : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * (w*D) → ¬p.val ∣ V-U := by
    intro p h hy
    rw [hD] at hy
    rcases p.property.dvd_mul.mp hy with hf | h'
    · exact h (dvd_mul_of_dvd_left (p.property.dvd_primorial_iff.mpr
        ((p.property.dvd_factorial.mp hf).trans hnN)) _)
    · exact h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h' _) _)
  have hj : FullPair N (w*D) U (V-U+U) := by
    rw [Nat.sub_add_cancel hlt.le]
    rcases hp with h | h
    · exact Or.inl ⟨enlarge h.1,enlarge h.2⟩
    · exact Or.inr ⟨enlarge h.1,enlarge h.2⟩
  have hle : V-U+U ≤ 2*R*(V-U) := by
    rw [Nat.sub_add_cancel hlt.le, Nat.mul_comm (2*R)]
    exact hsize.trans (Nat.mul_le_mul_right _ hnd)
  obtain ⟨A,ha,hb,hh⟩ := supported_pair hu hx hr hle (Nat.mul_pos hw hd0) hs hj
  refine ⟨A,ha,(show n.factorial ∣ V-U from ⟨D,hD⟩).trans hb,?_⟩
  have hdlog := Real.log_le_log (by positivity : (0:ℝ) < D)
    (by exact_mod_cast hdR : (D:ℝ) ≤ 2*R)
  rw [Real.log_mul (by norm_num) (by positivity)] at hdlog
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hh
  have hR : log (R:ℝ) = ((N-n:ℕ):ℝ)*log N := by
    unfold R
    rw [Nat.cast_pow,Real.log_pow]
  rw [hR] at hdlog hh
  linarith only [hdlog,hh,Real.log_two_lt_d9]

/-- Two distinct completions of the same residue modulo n! must have
a short gap in the common lower digits, or a large exceptional weight. -/
theorem completion_gap {N n m b w U V P T : ℕ}
    (hn : 2000 ≤ N) (hmb : m < b) (hbn : b ≤ n) (hnN : n ≤ N)
    (hP : 0 < P) (hu : P ≤ 2*N^m) (hU : U = P+T) (ht : b.factorial ∣ T)
    (hlt : U < V) (hv : V ≤ 2*N.factorial) (hd : n.factorial ∣ V-U)
    (hw : 0 < w) (hp : FullPair N w U V) :
    ((b-m:ℕ):ℝ)*log N < 41*N + 29*log w + 40*((N-n:ℕ):ℝ)*log N := by
  obtain ⟨A,ha,hdiv,hlog⟩ := complete_height hn hnN (by omega) hlt hv hd hw hp
  have hd' := (Nat.factorial_dvd_factorial hbn).trans hdiv
  rw [hU,Nat.mul_add] at hd'
  have hb := (Nat.dvd_add_left (dvd_mul_of_dvd_right ht A)).mp hd'
  have hpos := Nat.factorial_pos b
  have h1 := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < b.factorial)
    (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos ha hP) hb :
      (b.factorial:ℝ) ≤ (A:ℝ) * P)
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  have h2 := Real.log_le_log (by exact_mod_cast hP : (0:ℝ) < P)
    (by exact_mod_cast hu : (P:ℝ) ≤ 2*(N:ℝ)^m)
  rw [Real.log_mul (by norm_num) (by positivity),log_pow] at h2
  have h3 : (2000:ℝ) ≤ N := by exact_mod_cast hn
  have h4 := Real.log_nonneg (by exact_mod_cast hw : (1:ℝ) ≤ w)
  have h5 := lower_log (b:=b) (N:=N) (by omega) (by omega)
  have h6 := mul_nonneg (Nat.cast_nonneg (N-n)) (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N))
  rw [Nat.cast_sub hmb.le]
  linarith only [h1,h2,h3,h4,h5,h6,hlog,Real.log_two_lt_d9]

/-- A powerful value and a 3-full value agreeing modulo n! must coincide
when the common lower digits have a sufficiently long gap. -/
theorem completion_unique {N n m b U V P : ℕ}
    (hn : 2000 ≤ N) (hmb : m < b) (hbn : b ≤ n) (hnN : n ≤ N)
    (hP : 0 < P) (hu : P ≤ 2*N^m) (hU : P ≤ U) (hV : P ≤ V)
    (ht : P ≡ U [MOD b.factorial]) (hd : U ≡ V [MOD n.factorial])
    (huN : U ≤ 2*N.factorial) (hvN : V ≤ 2*N.factorial)
    (h2 : ∀ p ∈ U.primeFactors, p^2 ∣ U)
    (h3 : ∀ p ∈ V.primeFactors, p^3 ∣ V)
    (hg : 41*N + 40*((N-n:ℕ):ℝ)*log N ≤ ((b-m:ℕ):ℝ)*log N) : U = V := by
  have hU2 : LargeFull N 1 2 U := large_powerful (by omega) h2
  have hV3 : LargeFull N 1 3 V := by
    intro p hp _ _ hdiv
    have hv : V ≠ 0 := by omega
    exact (hp.pow_dvd_iff_le_factorization hv).mp
      (h3 p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,hv⟩))
  rcases lt_trichotomy U V with h | h | h
  · have hf : FullPair N 1 U V := Or.inl ⟨hU2,hV3⟩
    have ha := completion_gap hn hmb hbn hnN hP hu (Nat.add_sub_of_le hU).symm ht.dvd'
      h hvN hd.dvd' (by decide) hf
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero] at ha
    exact (not_lt_of_ge hg ha).elim
  · exact h
  · have hf : FullPair N 1 V U := Or.inr ⟨hU2,hV3⟩
    have htv := ht.trans (hd.of_dvd (Nat.factorial_dvd_factorial hbn))
    have ha := completion_gap hn hmb hbn hnN hP hu (Nat.add_sub_of_le hV).symm htv.dvd'
      h huN hd.symm.dvd' (by decide) hf
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero] at ha
    exact (not_lt_of_ge hg ha).elim

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.completion_gap
#print axioms Erdos1108.Spectral.completion_unique
