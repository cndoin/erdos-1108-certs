module
public import ShiftOrders
public import ShiftReduction
public import ShiftEndpoint

@[expose] public section

namespace Erdos1108.Spectral
open Real

/-- The only external height estimate required for the square-shift argument. -/
def PairEstimate : Prop :=
  ∀ {n K Q x : ℕ}, 30 ≤ n → 0 < x → 0 < K → 0 < Q →
    K^3 ∣ n.factorial → n.factorial * Q = K * (x*(x+1)) →
    0.464 * (log x + log ((x+1:ℕ):ℝ)) ≤
      2 * (max (log ((x+1:ℕ):ℝ) / 3) 10 + 2.333) +
      0.928 * log ((primorial n * Q:ℕ):ℝ) +
      0.536 * log ((n.choose (n/2) * (n+1) * Q : ℕ):ℝ) + 1.392 * log 3

theorem bound_of_pair (h : PairEstimate) {n c Q y : ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hq : 0 < Q)
    (hd : (4*c)^3 ∣ n.factorial) (he : n.factorial * Q + c = y^2) :
    (0.392 * log n - 5.375) * n < 4 * log Q + 0.392 * log ((4*c:ℕ):ℝ) := by
  obtain ⟨x,hx,hf⟩ := multiple_to_neighbors (Nat.mul_pos (Nat.factorial_pos n) hq)
    (dvd_mul_of_dvd_left hd Q) he
  have hk : 0 < 4*c := by omega
  exact multiplier_bound hn hx hk hq hf (h (by omega) hx hk hq hd hf)

theorem growth_of_pair (h : PairEstimate) {n c Q y : ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hq : 0 < Q)
    (hs : 3*c+8 ≤ n) (he : n.factorial * Q + c = y^2) :
    (0.392 * log n - 5.4) * n < 4 * log Q := by
  have hb := bound_of_pair h hn hc hq (cube_scale_dvd hc hs) he
  linarith only [hb, small_scale hn hc hs, Nat.cast_nonneg (α := ℝ) n]

theorem cutoff_of_pair (h : PairEstimate) {n c y : ℕ} (hc : 0 < c)
    (he : n.factorial + c = y^2) : n < 1000000 ∨ n < 3*c+8 := by
  by_contra! hbig
  have hg := growth_of_pair h hbig.1 hc (by decide : 0 < 1) hbig.2 (by simpa using he : n.factorial * 1 + c = y^2)
  rw [Nat.cast_one, log_one, mul_zero] at hg
  have hr : 0 < 0.392 * log n - 5.4 := by linarith only [log_index hbig.1]
  exact (not_lt_of_ge (mul_nonneg hr.le (Nat.cast_nonneg n))) hg

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.bound_of_pair
#print axioms Erdos1108.Spectral.growth_of_pair
#print axioms Erdos1108.Spectral.cutoff_of_pair
