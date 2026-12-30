module
public import WeightedPair
public import Mathlib.Data.Nat.ModEq
import all TruncatedGap
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real

/-- Collision bound with no restriction on the prime orders of either member. -/
theorem weighted_gcd {N n U V : ℕ}
    (hn : 2000 ≤ N) (h1 : 1 ≤ n) (hnN : n ≤ N) (hu : 0 < U) (hlt : U < V)
    (hv : V ≤ 2*N.factorial) (he : U ≡ V [MOD n.factorial]) :
    23*(n:ℝ)*log N < 23*log (Nat.gcd U n.factorial) + 943*N +
      648*((N-n:ℕ):ℝ)*log N + 125*(orderCost N U + orderCost N V) := by
  have hd : n.factorial ∣ V-U := he.dvd'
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
  have hs : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * D → ¬p.val ∣ V-U := by
    intro p h hy
    rw [hD] at hy
    rcases p.property.dvd_mul.mp hy with hf | h'
    · exact h (dvd_mul_of_dvd_left (p.property.dvd_primorial_iff.mpr
        ((p.property.dvd_factorial.mp hf).trans hnN)) _)
    · exact h (dvd_mul_of_dvd_right h' _)
  have hle : (V-U+U)*D ≤ 2*R*(V-U) := by
    rw [Nat.sub_add_cancel hlt.le,hD,← Nat.mul_assoc,Nat.mul_comm (2*R) n.factorial]
    exact Nat.mul_le_mul_right _ hsize
  obtain ⟨A,ha,hb,hlog⟩ := weighted_pair hu hx hr hle hd0 hs
  rw [Nat.sub_add_cancel hlt.le] at hlog
  have hdiv := (show n.factorial ∣ V-U from ⟨D,hD⟩).trans hb
  have hdlog := Real.log_le_log (by positivity : (0:ℝ) < D)
    (by exact_mod_cast hdR : (D:ℝ) ≤ 2*R)
  rw [Real.log_mul (by norm_num) (by positivity)] at hdlog
  have hR : log (R:ℝ) = ((N-n:ℕ):ℝ)*log N := by
    unfold R
    rw [Nat.cast_pow,Real.log_pow]
  rw [hR] at hdlog hlog
  have hg : 0 < Nat.gcd U n.factorial := Nat.gcd_pos_of_pos_left _ hu
  have hb : n.factorial ∣ A*Nat.gcd U n.factorial := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hdiv (dvd_mul_left _ _)
  have hpos := Nat.factorial_pos n
  have h2 := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < n.factorial)
    (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos ha hg) hb :
      (n.factorial:ℝ) ≤ (A:ℝ) * Nat.gcd U n.factorial)
  rw [Real.log_mul (by positivity) (by positivity)] at h2
  have h3 : (2000:ℝ) ≤ N := by exact_mod_cast hn
  have h4 := lower_log h1 (by omega : 1 ≤ N)
  linarith only [h2,h3,h4,hlog,hdlog,Real.log_two_lt_d9]

/-- Once the retained length K clears the threshold, the gcd controls
all discarded digits up to n-K. -/
theorem weighted_window {N n K U V : ℕ} {L : ℝ}
    (hn : 2000 ≤ N) (h1 : 1 ≤ n) (hnN : n ≤ N) (hu : 0 < U) (hlt : U < V)
    (hv : V ≤ 2*N.factorial) (hd : U ≡ V [MOD n.factorial])
    (hp : orderCost N U ≤ L) (hw : orderCost N V ≤ L)
    (hk : 648*N*log N + 966*N + 250*L ≤ 671*K*log N)
    (hkn : K < n) :
    2*N^(n-K) < Nat.gcd U n.factorial := by
  have h := weighted_gcd hn h1 hnN hu hlt hv hd
  rw [Nat.cast_sub hnN] at h
  have hN : (2000:ℝ) ≤ N := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hkn.le : (K:ℝ) ≤ n) (Real.log_nonneg (by linarith : (1:ℝ) ≤ N))
  by_contra! he
  have hg : 0 < Nat.gcd U n.factorial := Nat.gcd_pos_of_pos_left _ hu
  have ht := Real.log_le_log (by exact_mod_cast hg : (0:ℝ) < Nat.gcd U n.factorial)
    (by exact_mod_cast he : (Nat.gcd U n.factorial:ℝ) ≤ 2*(N:ℝ)^(n-K))
  rw [Real.log_mul (by norm_num) (by positivity), log_pow,Nat.cast_sub hkn.le] at ht
  linarith only [ht,hN,Real.log_two_lt_d9,h,hmul,hk,hp,hw]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.weighted_gcd
#print axioms Erdos1108.Spectral.weighted_window
