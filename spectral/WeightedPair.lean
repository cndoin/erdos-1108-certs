module
public import LowOrders
import all ArbitraryShift
import all ShiftEndpoint
import BrocardBound
import Mathlib.Tactic.Linarith

noncomputable section
set_option maxHeartbeats 1200000
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- Log weight 7/2 for a simple prime, 1 for a double prime and 0 thereafter. -/
@[expose] public def orderCost (N U : ℕ) : ℝ :=
  2.5*log (lowOrders N 2 U) + log (lowOrders N 3 U)

private def cost (N J C : ℕ) : ℝ :=
  1.5*log (lowOrders N 2 J) + log (lowOrders N 2 C) + log (lowOrders N 3 C)

private theorem present {p d T N k : ℕ} (hT : 0 < T) (hd : 0 < d) (hp : p.Prime)
    (hn : N < p) (hnd : ¬p ∣ d) (ht : p ∣ T) (hk : T.factorization p < k) :
    (1:ℝ) ≤ (lowOrders N k (d*T)).factorization p := by
  have hdiv : p ∣ lowOrders N k (d*T) := by
    by_contra he
    have h := lowOrders_full (Nat.mul_pos hd hT) p hp hn he (dvd_mul_of_dvd_right ht d)
    rw [Nat.factorization_mul hd.ne' hT.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at h
    exact (not_lt_of_ge h hk)
  exact_mod_cast hp.factorization_pos_of_dvd (lowOrders_pos ..).ne' hdiv

private theorem weighted_split {N A J C d D R : ℕ} (h : PrimitiveSum A J C)
    (hD : 0 < D) (hd : 0 < d) (hr : 0 < R)
    (he : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * D → ¬p.val ∣ d*A)
    (ht : max A (max J C) * D ≤ 2*R*A) :
    0.092 * log A < 3.598 * N + 1.592 * log D + 82 + log R + cost N (d*J) (d*C) := by
  let a := lowOrders N 2 (d*J)
  let b := lowOrders N 2 (d*C)
  let c := lowOrders N 3 (d*C)
  have hp := (((HasPrimeSum.factorization a).const_mul (1/2)).add
    ((HasPrimeSum.factorization b).const_mul (1/3))).add
    ((HasPrimeSum.factorization c).const_mul (1/3))
  have hb := weighted_truncated_height brocard_global h (Nat.mul_pos (primorial_pos N) hD)
    hp (by intro p; positivity) (by
      intro p hpm
      have hna : ¬p.val ∣ A := fun ha => he p hpm (dvd_mul_of_dvd_right ha _)
      have hnd : ¬p.val ∣ d := fun hdiv => he p hpm (dvd_mul_of_dvd_left hdiv _)
      have hn : N < p.val := by
        by_contra! hn'
        exact hpm (dvd_mul_of_dvd_left (p.property.dvd_primorial_iff.mpr hn') _)
      have ha : (0:ℝ) ≤ a.factorization p.val := by positivity
      have hh : (0:ℝ) ≤ b.factorization p.val := by positivity
      have hc : (0:ℝ) ≤ c.factorization p.val := by positivity
      refine ⟨hna,?_,?_⟩
      · intro hj
        have hj' : p.val ∣ J := by
          by_contra e
          rw [Nat.factorization_eq_zero_of_not_dvd e] at hj
          omega
        have h1 : (1:ℝ) ≤ a.factorization p.val :=
          present h.b_pos hd p.property hn hnd hj' (by omega : J.factorization p.val < 2)
        linarith only [h1,hh,hc]
      · intro hdv
        have hk := p.property.factorization_pos_of_dvd h.c_pos.ne' hdv
        by_cases h3 : 3 ≤ C.factorization p.val
        · have h3' : (3:ℝ) ≤ C.factorization p.val := by exact_mod_cast h3
          linarith only [h3',ha,hh,hc]
        have h1 : (1:ℝ) ≤ c.factorization p.val :=
          present h.c_pos hd p.property hn hnd hdv (by omega : C.factorization p.val < 3)
        by_cases h2 : 2 ≤ C.factorization p.val
        · have h2' : (2:ℝ) ≤ C.factorization p.val := by exact_mod_cast h2
          linarith only [h2',ha,hh,h1]
        have h2' : (1:ℝ) ≤ b.factorization p.val :=
          present h.c_pos hd p.property hn hnd hdv (by omega : C.factorization p.val < 2)
        have hk' : (1:ℝ) ≤ C.factorization p.val := by exact_mod_cast hk
        linarith only [hk',ha,h1,h2'])
  have ha := h.a_pos
  have hpos : 0 < max A (max J C) := ha.trans_le (le_max_left ..)
  have hu : logHt A J C + log D ≤ log 2 + log R + log A := by
    have hl := Real.log_le_log (by positivity : (0:ℝ) < (max A (max J C):ℕ) * (D:ℝ))
      (by exact_mod_cast ht : ((max A (max J C):ℕ):ℝ) * D ≤ 2*R*(A:ℝ))
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at hl
  have ht0 : 0 ≤ logHt A J C :=
    Real.log_nonneg (by exact_mod_cast hpos : (1:ℝ) ≤ (max A (max J C):ℕ))
  have hu' : max (logHt A J C / 3) 10 ≤ (log A + log 2 + log R - log D) / 3 + 10 :=
    max_le (by linarith only [hu]) (by linarith only [hu,ht0])
  have hpr := primorial_pos N
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hb
  change _ < _ + (1.5*log a + log b + log c)
  linarith only [hb,hu',log_primorial N,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) N]

/-- Average the two orientations. There are no restrictions on the
multiplicities in c and X+c. D supports the primes above N dividing X. -/
public theorem weighted_pair {N c X D R : ℕ} (hc : 0 < c) (hX : 0 < X)
    (hr : 0 < R) (hle : (X+c)*D ≤ 2*R*X) (hD : 0 < D)
    (hs : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * D → ¬p.val ∣ X) :
    ∃ A : ℕ, 0 < A ∧ X ∣ A*c ∧
      0.092*log A < 3.598*N + 1.592*log D + 82 + log R +
        (orderCost N c + orderCost N (X+c))/2 := by
  obtain ⟨d,A,B,hd,ha,hB,he,hc',hcop⟩ := remove_gcd hX hc
  have ht : (A+B)*D ≤ 2*R*A := by
    rw [he,hc',← Nat.mul_add] at hle
    apply Nat.le_of_mul_le_mul_left _ hd
    convert hle using 1 <;> ring
  rw [he] at hs
  refine ⟨A,ha,⟨B,?_⟩,?_⟩
  · rw [hc',he]
    ring
  rw [he,hc',← Nat.mul_add]
  have h1 : PrimitiveSum A B (A+B) :=
    ⟨ha,hB,by omega,hcop,(Nat.coprime_add_self_left.mpr hcop).symm,
      Nat.coprime_self_add_right.mpr hcop,Or.inr (Or.inr rfl)⟩
  have h2 : PrimitiveSum A (A+B) B :=
    ⟨ha,by omega,hB,Nat.coprime_self_add_right.mpr hcop,
      Nat.coprime_add_self_left.mpr hcop,hcop,Or.inr (Or.inl rfl)⟩
  have hb := weighted_split h1 hD hd hr hs (by
    rw [show max A (max B (A+B)) = A+B by omega]; exact ht)
  have hc1 := weighted_split h2 hD hd hr hs (by
    rw [show max A (max (A+B) B) = A+B by omega]; exact ht)
  unfold orderCost
  unfold cost at hb hc1
  linarith only [hb,hc1]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.weighted_pair
