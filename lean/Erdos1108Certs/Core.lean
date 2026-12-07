import Mathlib

/-!
# Erdős #1108 — core valuation locking

`Erdos1108Certs.Core`

Definitions and the *valuation locking* lemmas for Erdős #1108: finite sums of distinct
positive factorials. The indexing convention matches `problems/Priority/Erdos1108PartI.lean`
and `PartII.lean` exactly: `FactorialSums` ranges over `S : Finset ℕ` with `∀ n ∈ S, 0 < n`.

## The locking idea

`factSum S` is a sum of factorials. The factorial of the *smallest* index `m` in `S` is the
one whose `p`-adic valuation is smallest, provided `p ∣ m + 1`: every larger `n ≥ m + 1` has
`p ^ (v_p(m!) + 1) ∣ n!`, because `n!` contains the factor `m + 1` (and hence `p`) more often
than `m!` does by at least one. So the valuation of the whole sum is pinned to that of `m!`
and cannot move, no matter how many further indices are added.

That is what turns "infinitely many subsets" into a finite, decidable classification.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- A natural number `n` is `k`-full if every prime factor `p` of `n` satisfies `p ^ k ∣ n`.

Matches `Erdos1108.IsFull` in `problems/Priority/Erdos1108PartI.lean`. -/
def IsFull (k : ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- A natural number `n` is powerful (`2`-full) if every prime factor `p` of `n` satisfies
`p ^ 2 ∣ n`.

Matches `Erdos1108.IsPowerful` in `problems/Priority/Erdos1108PartI.lean`. -/
abbrev IsPowerful (n : ℕ) : Prop :=
  IsFull 2 n

/-- The set of all finite sums of distinct positive factorials.

Matches `Erdos1108.FactorialSums` in `problems/Priority/Erdos1108PartI.lean`, including the
`∀ n ∈ S, 0 < n` side condition. -/
def FactorialSums : Set ℕ :=
  {m : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ m = ∑ n ∈ S, n.factorial}

/-- The factorial sum of a finite set of indices. -/
def factSum (S : Finset ℕ) : ℕ := ∑ n ∈ S, n.factorial

/-! ## The arithmetic core -/

/-- **Valuation locking arithmetic.**

If `p ^ a` exactly divides `x` and `p ^ (a + 1)` divides `y`, then `p ^ a` divides `x + y`
while `p ^ (a + 1)` does not. So adding `y` cannot move the `p`-adic valuation off `a`. -/
theorem pow_dvd_add_and_not_of_exact {p a x y : ℕ} (hp : p.Prime)
    (h1 : p ^ a ∣ x) (h2 : ¬ p ^ (a + 1) ∣ x) (h3 : p ^ (a + 1) ∣ y) :
    p ^ a ∣ x + y ∧ ¬ p ^ (a + 1) ∣ x + y := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h3
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  have hpe : p ^ (a + 1) = p ^ a * p := by ring
  have hpu : ¬ p ∣ u := by
    intro hd
    obtain ⟨w, hw⟩ := hd
    apply h2
    refine ⟨w, ?_⟩
    rw [hpe, hw]
    ring
  constructor
  · refine ⟨u + p * v, ?_⟩
    ring
  · rintro ⟨w, hw⟩
    have hsum : u + p * v = p * w := by
      have e1 : p ^ a * (u + p * v) = p ^ a * u + p ^ (a + 1) * v := by
        rw [hpe]; ring
      have e2 : p ^ a * (p * w) = p ^ (a + 1) * w := by
        rw [hpe]; ring
      have h3' : p ^ a * u + p ^ (a + 1) * v = p ^ (a + 1) * w := by
        rw [hpe] at hw ⊢
        exact hw
      have hmul : p ^ a * (u + p * v) = p ^ a * (p * w) := by
        rw [e1, e2]
        exact h3'
      exact Nat.eq_of_mul_eq_mul_left hpa hmul
    have hkey : u = p * (w - v) := by
      have : u = p * w - p * v := by omega
      rw [this, Nat.mul_sub]
    exact hpu ⟨w - v, hkey⟩

/-- **Divisibility transfer through a locked valuation.**

If `p ^ a ∣ x`, `¬ p ^ (a+1) ∣ x` and `p ^ (a+1) ∣ y`, then `p ^ a` has exactly the same
"divides / does not divide at `a + 1`" profile for `x + y` as for `x`. -/
theorem dvd_iff_add_of_locked {p a x y : ℕ} (hp : p.Prime)
    (h1 : p ^ a ∣ x) (h2 : ¬ p ^ (a + 1) ∣ x) (h3 : p ^ (a + 1) ∣ y) :
    (p ^ a ∣ x + y) ∧ (¬ p ^ (a + 1) ∣ x + y) :=
  pow_dvd_add_and_not_of_exact hp h1 h2 h3

/-- **Factorial valuation monotonicity.**

For `0 < p` and `m + 1 ≤ n`, the valuation of `n!` exceeds that of `m!` by at least one
whenever `p ∣ m + 1`. Concretely: `p ^ (v_p (m!) + 1) ∣ n!`. -/
theorem pow_succ_dvd_factorial_of_dvd_succ {p m n : ℕ} (hp : p.Prime)
    (hdiv : p ∣ m + 1) (hmn : m + 1 ≤ n) :
    p ^ (m.factorial.factorization p + 1) ∣ n.factorial := by
  -- `(m+1) ∣ n!` since `0 < m+1 ≤ n`
  have h1 : m + 1 ∣ n.factorial := Nat.dvd_factorial (by omega) hmn
  have hfact : (m + 1).factorial = (m + 1) * m.factorial := by
    rw [Nat.factorial_succ]
  -- `p ^ (v_p(m!) + 1) ∣ m! * (m+1)`: one factor from `m!`, one more from `m + 1`
  have hsplit : p ^ (m.factorial.factorization p + 1) ∣ m.factorial * (m + 1) := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd m.factorial p) hdiv
  have hmid : p ^ (m.factorial.factorization p + 1) ∣ (m + 1).factorial := by
    rw [hfact, Nat.mul_comm]
    exact hsplit
  exact dvd_trans hmid (Nat.factorial_dvd_factorial hmn)

/-- **Factorial sums are positive on nonempty sets.** `factSum ∅ = 0`, so the nonemptiness
hypothesis is essential (and is exactly the `sP > 0` side condition of the bridge). -/
theorem factSum_pos {S : Finset ℕ} (h : S.Nonempty) : 0 < factSum S := by
  rw [factSum]
  exact Finset.sum_pos (fun n _ => Nat.factorial_pos n) h

/-- **Prefix valuation locking** (`factorization_factSum_eq_prefix`).

Let `P Q` be disjoint, `sP = factSum P > 0`, and `M ≤ n` for every `n ∈ Q`. If a prime `p`
satisfies `p ^ (sP.factorization p + 1) ∣ M !`, then adding `Q` to `P` does not change the
`p`-adic valuation of the factorial sum:

  `(factSum (P ∪ Q)).factorization p = sP.factorization p`.

The mechanism is `pow_dvd_add_and_not_of_exact`: every `n!` with `n ∈ Q` carries at least one
more factor `p` than `sP`, so the sum cannot escape valuation `sP.factorization p`. -/
theorem factorization_factSum_eq_prefix {P Q : Finset ℕ} (hdisj : Disjoint P Q)
    (hpos : 0 < factSum P) {M : ℕ} (hM : ∀ n ∈ Q, M ≤ n) {p : ℕ} (hp : p.Prime)
    (hbig : p ^ ((factSum P).factorization p + 1) ∣ M.factorial) :
    (factSum (P ∪ Q)).factorization p = (factSum P).factorization p := by
  set a := (factSum P).factorization p with ha
  set sP := factSum P with hsP
  -- every `n ∈ Q` contributes a multiple of `p^(a+1)`
  have hQ : ∀ n ∈ Q, p ^ (a + 1) ∣ n.factorial := by
    intro n hn
    exact dvd_trans hbig (Nat.factorial_dvd_factorial (hM n hn))
  -- `p^a ∣ sP` and `¬ p^(a+1) ∣ sP`
  have hdvdP : p ^ a ∣ sP := Nat.ordProj_dvd sP p
  have hnotP : ¬ p ^ (a + 1) ∣ sP := by
    rw [hp.pow_dvd_iff_le_factorization (ne_of_gt hpos)]
    omega
  -- the sum over `Q` is a multiple of `p^(a+1)`
  have hdvdQ : p ^ (a + 1) ∣ ∑ n ∈ Q, n.factorial :=
    Finset.dvd_sum (fun n hn => hQ n hn)
  have hunion : factSum (P ∪ Q) = sP + ∑ n ∈ Q, n.factorial := by
    rw [factSum, Finset.sum_union hdisj]
    rfl
  have hsplit : p ^ a ∣ sP + ∑ n ∈ Q, n.factorial ∧
      ¬ p ^ (a + 1) ∣ sP + ∑ n ∈ Q, n.factorial :=
    pow_dvd_add_and_not_of_exact hp hdvdP hnotP hdvdQ
  rw [hunion]
  have hne : sP + ∑ n ∈ Q, n.factorial ≠ 0 := by
    have := hpos; omega
  refine le_antisymm ?_ ?_
  · -- `≤`: valuation is at most `a`, since `p^(a+1)` does not divide
    by_contra hlt
    push Not at hlt
    exact hsplit.2 (hp.pow_dvd_iff_le_factorization hne |>.mpr (by omega))
  · -- `≥`: valuation is at least `a`, since `p^a` divides
    exact hp.pow_dvd_iff_le_factorization hne |>.mp hsplit.1

/-- **Minimal-index valuation locking** (`factorization_factSum_eq_min`).

If the least element of a nonempty `S` is `m` and a prime `p` divides `m + 1`, then every
other index is at least `m + 1`, so it contributes at least one extra factor `p`; hence

  `(factSum S).factorization p = m.factorial.factorization p`. -/
theorem factorization_factSum_eq_min {S : Finset ℕ} {m p : ℕ} (hne : S.Nonempty)
    (hmin : ∀ n ∈ S, m ≤ n) (hmem : m ∈ S) (hp : p.Prime) (hdiv : p ∣ m + 1) :
    (factSum S).factorization p = m.factorial.factorization p := by
  -- split off `{m}`
  have hdisj : Disjoint {m} (S.erase m) := by
    rw [Finset.disjoint_singleton_left]
    simp
  have hu : {m} ∪ S.erase m = S := by
    rw [← Finset.insert_eq]
    exact Finset.insert_erase hmem
  have herase : ∀ n ∈ S.erase m, m + 1 ≤ n := by
    intro n hn
    have h1 : m ≤ n := hmin n (Finset.mem_of_mem_erase hn)
    have h2 : n ≠ m := Finset.ne_of_mem_erase hn
    omega
  have hpP : 0 < factSum {m} := by simpa [factSum] using Nat.factorial_pos m
  have hbig : p ^ ((factSum {m}).factorization p + 1) ∣ (m + 1).factorial := by
    have : factSum {m} = m.factorial := by simp [factSum]
    rw [this]
    exact pow_succ_dvd_factorial_of_dvd_succ hp hdiv le_rfl
  have hkey := factorization_factSum_eq_prefix hdisj hpP herase hp hbig
  rw [hu] at hkey
  rw [hkey]
  simp [factSum]

/-! ## Elimination criteria -/

/-- **Not powerful from a valuation of one.** If some prime occurs to the first power only,
the number is not powerful: a powerful number needs `p ^ 2 ∣ n` for every prime factor. -/
theorem not_powerful_of_factorization_eq_one {n p : ℕ} (hp : p.Prime)
    (h : n.factorization p = 1) : ¬ IsPowerful n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.factorization_zero] at h
    simp at h
  intro hfull
  have hpn : p ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, hp.dvd_iff_one_le_factorization hn0 |>.mpr (by omega), hn0⟩
  have h2 : p ^ 2 ∣ n := hfull p hpn
  rw [hp.pow_dvd_iff_le_factorization hn0] at h2
  omega

/-- **Not a `k`-th power when some prime valuation is not a multiple of `k`.**

In a `k`-th power `m ^ k`, every prime valuation is `k` times the valuation in `m`, hence
divisible by `k`. So a valuation that `k` does not divide rules out being a `k`-th power. -/
theorem not_pow_of_not_dvd_factorization {n p k : ℕ} (kpos : 1 ≤ k)
    (h : ¬ k ∣ n.factorization p) : ∀ m, m ^ k ≠ n := by
  intro m hm
  apply h
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hm] at *
    simp at h
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : k ≠ 0)] at hm
    omega
  have hfac : (m ^ k).factorization p = k * m.factorization p := by
    rw [Nat.factorization_pow]
    simp [Finsupp.smul_apply, mul_comm]
  rw [← hm, hfac]
  exact dvd_mul_right k _

/-- **Not a `k`-th power for every `k ≥ 2`, from a valuation of exactly one.** -/
theorem not_pow_of_factorization_eq_one {n p : ℕ} (h : n.factorization p = 1) :
    ∀ k, 2 ≤ k → ∀ m, m ^ k ≠ n := by
  intro k hk m hm
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.factorization_zero] at h
    simp at h
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : k ≠ 0)] at hm
    omega
  have hfac : (m ^ k).factorization p = k * m.factorization p := by
    rw [Nat.factorization_pow]
    simp [Finsupp.smul_apply, mul_comm]
  rw [← hm, hfac] at h
  -- `k * m.factorization p = 1` with `k ≥ 2` is impossible
  have hk1 : k = 1 :=
    Nat.eq_one_of_dvd_one ⟨m.factorization p, h.symm⟩
  omega

end Erdos1108
