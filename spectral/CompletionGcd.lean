module
public import CompletionGap
public import LowOrders
import all CompletionGap
import all TruncatedGap
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real

/-- A collision modulo n! forces a large factorial gcd. -/
theorem completion_gcd {N n w U V : ℕ}
    (hn : 2000 ≤ N) (h1 : 1 ≤ n) (hnN : n ≤ N) (hu : 0 < U) (hlt : U < V)
    (hv : V ≤ 2*N.factorial) (hd : U ≡ V [MOD n.factorial])
    (hw : 0 < w) (hp : FullPair N w U V) :
    23*(n:ℝ)*log N < 23*log (Nat.gcd U n.factorial) + 943*N +
      898*((N-n:ℕ):ℝ)*log N + 648*log w := by
  obtain ⟨A,ha,hdiv,hlog⟩ := complete_height hn hnN hu hlt hv hd.dvd' hw hp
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
  linarith only [h2,h3,h4,hlog]

/-- Once the retained length K clears the threshold, the gcd controls
all discarded digits up to n-K. The threshold is independent of n. -/
theorem completion_window {N n K U V : ℕ} {L : ℝ}
    (hn : 2000 ≤ N) (h1 : 1 ≤ n) (hnN : n ≤ N) (hu : 0 < U) (hlt : U < V)
    (hv : V ≤ 2*N.factorial) (hd : U ≡ V [MOD n.factorial])
    (hp : LargeFull N 1 2 U) (hw : log (lowOrders N 3 V) ≤ L)
    (hk : 898*N*log N + 966*N + 648*L ≤ 921*K*log N)
    (hkn : K < n) :
    2*N^(n-K) < Nat.gcd U n.factorial := by
  have hf : FullPair N (lowOrders N 3 V) U V := Or.inl
    ⟨fun p hq hr _ ht => hp p hq hr hq.not_dvd_one ht,lowOrders_full (by omega)⟩
  have h := completion_gcd hn h1 hnN hu hlt hv hd (lowOrders_pos ..) hf
  rw [Nat.cast_sub hnN] at h
  have hN : (2000:ℝ) ≤ N := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hkn.le : (K:ℝ) ≤ n) (Real.log_nonneg (by linarith : (1:ℝ) ≤ N))
  by_contra! he
  have hg : 0 < Nat.gcd U n.factorial := Nat.gcd_pos_of_pos_left _ hu
  have ht := Real.log_le_log (by exact_mod_cast hg : (0:ℝ) < Nat.gcd U n.factorial)
    (by exact_mod_cast he : (Nat.gcd U n.factorial:ℝ) ≤ 2*(N:ℝ)^(n-K))
  rw [Real.log_mul (by norm_num) (by positivity), log_pow,Nat.cast_sub hkn.le] at ht
  linarith only [ht,hN,Real.log_two_lt_d9,h,hmul,hk,hw]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.completion_gcd
#print axioms Erdos1108.Spectral.completion_window
