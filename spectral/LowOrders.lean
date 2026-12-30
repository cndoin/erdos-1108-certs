module
public import TruncatedSpan
import all TruncatedGap
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

/-- Squarefree product of prime divisors above N with order strictly less than k. -/
def lowOrders (N k U : ℕ) : ℕ :=
  ∏ p ∈ U.primeFactors.filter (fun p => N < p ∧ U.factorization p < k), p

theorem lowOrders_pos (N k U : ℕ) : 0 < lowOrders N k U := by
  unfold lowOrders
  apply prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem lowOrders_full {N k U : ℕ} (hu : 0 < U) :
    LargeFull N (lowOrders N k U) k U := by
  intro p hp hn hw hd
  by_contra! h
  apply hw
  unfold lowOrders
  exact dvd_prod_of_mem (fun x => x) (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hu.ne'⟩,hn,h⟩)

private theorem span_weight {N m w : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hw : 0 < w) (hj : JointFull N w (∑ i ∈ S, i.factorial)) :
    (((N-m:ℕ):ℝ)*log N / S.card - 41*N) / 29 < log w := by
  have hh := joint_span hn hm hs ht hw hj
  have hc : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨m,hs⟩)
  have hh' := (div_lt_iff₀ hc).mpr (by rw [mul_comm (41*(N:ℝ)+29*log w)]; exact hh :
    ((N-m:ℕ):ℝ)*log N < (41*N+29*log w)*S.card)
  linarith only [hh']

/-- For a powerful sum, the weight of order-one and order-two primes above N
in the remaining prefix is bounded below with no assumption on the prefix. -/
theorem powerful_prefix_weight {N m : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hp : ∀ p ∈ (N.factorial + ∑ i ∈ S, i.factorial).primeFactors,
      p^2 ∣ N.factorial + ∑ i ∈ S, i.factorial) :
    (((N-m:ℕ):ℝ)*log N / S.card - 41*N) / 29 <
      log (lowOrders N 3 (∑ i ∈ S, i.factorial)) := by
  have hu : 0 < ∑ i ∈ S, i.factorial :=
    sum_pos (fun i _ => Nat.factorial_pos i) ⟨m,hs⟩
  apply span_weight hn hm hs ht (lowOrders_pos ..)
  exact Or.inr ⟨large_powerful (by omega) hp,lowOrders_full hu⟩

/-- For a 3-full sum, the simple primes alone supply the same weight. -/
theorem full_prefix_weight {N m : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hp : ∀ p ∈ (N.factorial + ∑ i ∈ S, i.factorial).primeFactors,
      p^3 ∣ N.factorial + ∑ i ∈ S, i.factorial) :
    (((N-m:ℕ):ℝ)*log N / S.card - 41*N) / 29 <
      log (lowOrders N 2 (∑ i ∈ S, i.factorial)) := by
  have hu : 0 < ∑ i ∈ S, i.factorial :=
    sum_pos (fun i _ => Nat.factorial_pos i) ⟨m,hs⟩
  apply span_weight hn hm hs ht (lowOrders_pos ..)
  refine Or.inl ⟨lowOrders_full hu, ?_⟩
  intro p hpr _ _ hd
  have hne : N.factorial + (∑ i ∈ S, i.factorial) ≠ 0 := by omega
  exact (hpr.pow_dvd_iff_le_factorization hne).mp
    (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,hne⟩))

/-- For any exponent at least three. -/
theorem power_prefix_weight {N m y k : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hk : 3 ≤ k) (he : N.factorial + (∑ i ∈ S, i.factorial) = y^k) :
    (((N-m:ℕ):ℝ)*log N / S.card - 41*N) / 29 <
      log (lowOrders N 2 (∑ i ∈ S, i.factorial)) := by
  apply full_prefix_weight hn hm hs ht
  rw [he]
  intro p h
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact (pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow hd) 3).trans (pow_dvd_pow y hk)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.lowOrders_full
#print axioms Erdos1108.Spectral.powerful_prefix_weight
#print axioms Erdos1108.Spectral.full_prefix_weight
#print axioms Erdos1108.Spectral.power_prefix_weight
