import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.GeneralPowerLocking

/-!
# Erdős #1108 — exact $1/4$ density of the 2-adic square exclusion set (Theorem C)

`Erdos1108Certs.TwoAdicDensity`

Proves that the 2-adic valuation-locking exclusion set

$$\mathcal{E}_2 = \{m \ge 1 : 2 \mid (m + 1) \text{ and } v_2(m!) \text{ is odd}\}$$

excludes perfect-square factorial sums for every nonempty $S \subset \mathbb{N}_{\ge 1}$
with $\min S \in \mathcal{E}_2$, and satisfies the exact non-asymptotic counting law

$$|\mathcal{E}_2 \cap [1, 4Q]| = Q \quad (\forall Q \in \mathbb{N}),$$

giving the sharp bounds $\lfloor X/4 \rfloor \le |\mathcal{E}_2 \cap [1, X]| \le \lfloor X/4 \rfloor + 1$
and hence exact natural density $1/4$.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **The 2-adic square exclusion set $\mathcal{E}_2$.**

An index `m` belongs to `InTwoAdicExclusion` if `1 ≤ m`, `2 ∣ m + 1` (so `m` is odd),
and the `2`-adic valuation `(m.factorial).factorization 2` is odd. -/
def InTwoAdicExclusion (m : ℕ) : Prop :=
  1 ≤ m ∧ 2 ∣ (m + 1) ∧ Odd ((m.factorial).factorization 2)

noncomputable instance : DecidablePred InTwoAdicExclusion := fun m =>
  decidable_of_iff (1 ≤ m ∧ 2 ∣ (m + 1) ∧ (m.factorial).factorization 2 % 2 = 1) <| by
    simp [InTwoAdicExclusion, Nat.odd_iff]

/-- **Exclusion theorem for $\mathcal{E}_2$.**

If `S` is nonempty with all elements `≥ 1` and `S.min' hS ∈ E_2`, then `factSum S` is not
a perfect square. -/
theorem not_sq_of_inTwoAdicExclusion {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ n ∈ S, 1 ≤ n) (hE : InTwoAdicExclusion (S.min' hS)) :
    ¬ ∃ x : ℕ, x ^ 2 = factSum S := by
  obtain ⟨_, hdiv, hodd⟩ := hE
  have hndvd : ¬ 2 ∣ (S.min' hS).factorial.factorization 2 := by
    rw [Nat.odd_iff] at hodd
    omega
  exact not_pow_of_not_dvd_val_min hS hpos Nat.prime_two hdiv (le_refl 2) hndvd

/-- **4-block 2-adic valuation parity flip lemma.**

For every `q : ℕ`, since `(4q + 3)! = (4q + 3) * (2 * (2q + 1)) * (4q + 1)!`,
the `2`-adic valuation increases by exactly `1` from `(4q + 1)!` to `(4q + 3)!`. -/
theorem factorization_two_four_mul_add_three (q : ℕ) :
    ((4 * q + 3).factorial).factorization 2 = ((4 * q + 1).factorial).factorization 2 + 1 := by
  have hfact : (4 * q + 3).factorial =
      (4 * q + 3) * ((2 * (2 * q + 1)) * (4 * q + 1).factorial) := by
    have h1 : (4 * q + 3).factorial = (4 * q + 3) * (4 * q + 2).factorial :=
      Nat.factorial_succ (4 * q + 2)
    have h2 : (4 * q + 2).factorial = (4 * q + 2) * (4 * q + 1).factorial :=
      Nat.factorial_succ (4 * q + 1)
    have h3 : 4 * q + 2 = 2 * (2 * q + 1) := by ring
    rw [h1, h2, h3]
  have hne1 : 4 * q + 3 ≠ 0 := by omega
  have hne2 : (2 : ℕ) ≠ 0 := by omega
  have hne3 : 2 * q + 1 ≠ 0 := by omega
  have hne4 : (4 * q + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne23 : 2 * (2 * q + 1) ≠ 0 := Nat.mul_ne_zero hne2 hne3
  have hne234 : (2 * (2 * q + 1)) * (4 * q + 1).factorial ≠ 0 := Nat.mul_ne_zero hne23 hne4
  rw [hfact, Nat.factorization_mul hne1 hne234, Nat.factorization_mul hne23 hne4,
      Nat.factorization_mul hne2 hne3]
  simp only [Finsupp.add_apply]
  have hv1 : (4 * q + 3).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 4 * q + 3)
  have hv3 : (2 * q + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * q + 1)
  have hv2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  rw [hv1, hv2, hv3]
  omega

/-- Every 4-block `{4q + 1, 4q + 2, 4q + 3, 4q + 4}` contains exactly one element of $\mathcal{E}_2$. -/
theorem card_twoAdicExclusion_block (q : ℕ) :
    ((Finset.Icc (4 * q + 1) (4 * q + 4)).filter InTwoAdicExclusion).card = 1 := by
  have hIcc : Finset.Icc (4 * q + 1) (4 * q + 4) =
      ({4 * q + 1, 4 * q + 2, 4 * q + 3, 4 * q + 4} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc]
  have hnot2 : ¬ InTwoAdicExclusion (4 * q + 2) := by
    rintro ⟨_, hdiv, _⟩
    omega
  have hnot4 : ¬ InTwoAdicExclusion (4 * q + 4) := by
    rintro ⟨_, hdiv, _⟩
    omega
  have hflip := factorization_two_four_mul_add_three q
  rcases Nat.even_or_odd (((4 * q + 1).factorial).factorization 2) with hev | hodd
  · -- `(4q + 1)!` has even 2-adic valuation, so `4q + 3` is the unique element in the block.
    have hnot1 : ¬ InTwoAdicExclusion (4 * q + 1) := by
      rintro ⟨_, _, hodd1⟩
      rw [Nat.even_iff] at hev
      rw [Nat.odd_iff] at hodd1
      omega
    have hin3 : InTwoAdicExclusion (4 * q + 3) := by
      refine ⟨by omega, by omega, ?_⟩
      rw [hflip, Nat.odd_iff]
      rw [Nat.even_iff] at hev
      omega
    have hset : ({4 * q + 1, 4 * q + 2, 4 * q + 3, 4 * q + 4} : Finset ℕ).filter
        InTwoAdicExclusion = {4 * q + 3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · exact (hnot1 hx).elim
        · exact (hnot2 hx).elim
        · rfl
        · exact (hnot4 hx).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), hin3⟩
    rw [hset, Finset.card_singleton]
  · -- `(4q + 1)!` has odd 2-adic valuation, so `4q + 1` is the unique element in the block.
    have hin1 : InTwoAdicExclusion (4 * q + 1) :=
      ⟨by omega, by omega, hodd⟩
    have hnot3 : ¬ InTwoAdicExclusion (4 * q + 3) := by
      rintro ⟨_, _, hodd3⟩
      rw [hflip, Nat.odd_iff] at hodd3
      rw [Nat.odd_iff] at hodd
      omega
    have hset : ({4 * q + 1, 4 * q + 2, 4 * q + 3, 4 * q + 4} : Finset ℕ).filter
        InTwoAdicExclusion = {4 * q + 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · rfl
        · exact (hnot2 hx).elim
        · exact (hnot3 hx).elim
        · exact (hnot4 hx).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hin1⟩
    rw [hset, Finset.card_singleton]

/-- **Exact non-asymptotic counting theorem on `[1, 4Q]`.**

For every `Q : ℕ`, `((Finset.Icc 1 (4 * Q)).filter InTwoAdicExclusion).card = Q`. -/
theorem card_twoAdicExclusion_four_mul (Q : ℕ) :
    ((Finset.Icc 1 (4 * Q)).filter InTwoAdicExclusion).card = Q := by
  induction Q with
  | zero =>
    simp
  | succ Q ih =>
    have hunion : Finset.Icc 1 (4 * (Q + 1)) =
        Finset.Icc 1 (4 * Q) ∪ Finset.Icc (4 * Q + 1) (4 * Q + 4) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (4 * Q)) (Finset.Icc (4 * Q + 1) (4 * Q + 4)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, card_twoAdicExclusion_block Q]

/-- **Sharp non-asymptotic bounds on `[1, X]`, establishing exact natural density `1/4`.**

For every `X : ℕ`:
`X / 4 ≤ ((Finset.Icc 1 X).filter InTwoAdicExclusion).card ≤ X / 4 + 1`. -/
theorem card_twoAdicExclusion_bounds (X : ℕ) :
    X / 4 ≤ ((Finset.Icc 1 X).filter InTwoAdicExclusion).card ∧
      ((Finset.Icc 1 X).filter InTwoAdicExclusion).card ≤ X / 4 + 1 := by
  set Q := X / 4
  have hlo : 4 * Q ≤ X := Nat.mul_div_le X 4
  have hhi : X ≤ 4 * (Q + 1) := by omega
  constructor
  · calc Q = ((Finset.Icc 1 (4 * Q)).filter InTwoAdicExclusion).card :=
          (card_twoAdicExclusion_four_mul Q).symm
      _ ≤ ((Finset.Icc 1 X).filter InTwoAdicExclusion).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hlo))
  · calc ((Finset.Icc 1 X).filter InTwoAdicExclusion).card
        ≤ ((Finset.Icc 1 (4 * (Q + 1))).filter InTwoAdicExclusion).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hhi))
      _ = Q + 1 := card_twoAdicExclusion_four_mul (Q + 1)

end Erdos1108
