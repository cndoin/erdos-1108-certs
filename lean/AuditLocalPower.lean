import Erdos1108Certs.Core

/-!
A congruence limitation for Erdős #1108.
Both continuation and exponent can vary with the modulus.
No equality of positive integer powers with factorial sums is asserted.
-/
namespace Erdos1108

private def avoidsThrough (x n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ n → ¬ p ∣ x

private theorem next_avoid {x n : ℕ} (h : avoidsThrough x n) :
    avoidsThrough x (n + 1) ∨ avoidsThrough (x + n.factorial) (n + 1) := by
  by_cases old : avoidsThrough x (n+1)
  · exact Or.inl old
  right
  unfold avoidsThrough at old
  push Not at old
  obtain ⟨q,hq,hql,hqx⟩ := old
  have eq : q = n+1 := by
    by_contra ne
    exact h q hq (by omega) hqx
  subst q
  intro p hp hple hdiv
  by_cases small : p ≤ n
  · have hf := hp.dvd_factorial.mpr small
    apply h p hp small
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hdiv hf
  · have eqp : p = n+1 := by omega
    subst p
    have hd : n+1 ∣ n.factorial := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hdiv hqx
    have := hp.dvd_factorial.mp hd
    omega

private theorem extend_avoid {x n L : ℕ} (h : avoidsThrough x n) (hle : n ≤ L) :
    ∃ T : Finset ℕ, (∀ j ∈ T, n ≤ j ∧ j < L) ∧ avoidsThrough (x + factSum T) L := by
  induction L, hle using Nat.le_induction with
  | base =>
    exact ⟨∅, by simp, by simpa [factSum] using h⟩
  | succ L hL ih =>
    obtain ⟨T,ht,ha⟩ := ih
    rcases next_avoid ha with same | add
    · exact ⟨T, fun j hj => ⟨(ht j hj).1, Nat.lt_succ_of_lt (ht j hj).2⟩, same⟩
    have hn : L ∉ T := fun htL => (Nat.lt_irrefl L) (ht L htL).2
    refine ⟨insert L T, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · exact ⟨hL, by omega⟩
      · exact ⟨(ht j hmem).1, Nat.lt_succ_of_lt (ht j hmem).2⟩
    · rw [show factSum (insert L T) = L.factorial + factSum T from
        Finset.sum_insert hn, add_comm L.factorial, ← add_assoc]
      exact add

/-- If the positive prefix sum is coprime to (N+1)!, every positive
modulus admits a continuation congruent to a power of positive base
and exponent φ(M)+1. All new indices are strictly between N and M. -/
theorem local_power_extension {S : Finset ℕ} {N M : ℕ} (hne : S.Nonempty)
    (hs : ∀ i ∈ S, 0 < i ∧ i ≤ N)
    (h : Nat.Coprime (factSum S) (N+1).factorial) (hm : 0 < M) :
    ∃ T : Finset ℕ, (∀ j ∈ T, N < j ∧ j < M) ∧ Disjoint S T ∧
    ∃ y : ℕ, 0 < y ∧ 2 ≤ Nat.totient M + 1 ∧
      Nat.ModEq M (factSum (S ∪ T)) (y ^ (Nat.totient M + 1)) := by
  have init : avoidsThrough (factSum S) (N+1) := by
    intro p hp hle hd
    have hone : p ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd hd (hp.dvd_factorial.mpr hle)
    exact hp.not_dvd_one hone
  obtain ⟨T,ht,havoid⟩ := extend_avoid init (le_max_left (N+1) M)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i his hit
    have := (hs i his).2
    have := (ht i hit).1
    omega
  have cop : Nat.Coprime (factSum S + factSum T) M := by
    apply Nat.coprime_of_dvd
    intro p hp hdiv hmp
    exact havoid p hp (le_trans (Nat.le_of_dvd hm hmp) (le_max_right _ _)) hdiv
  refine ⟨T, ?_, dis, factSum S + factSum T, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hlo,hhi⟩ := ht j hj
    omega
  · have := factSum_pos hne
    omega
  · have := Nat.totient_pos.mpr hm
    omega
  · rw [show factSum (S ∪ T) = factSum S + factSum T from Finset.sum_union dis, pow_succ]
    simpa only [one_mul] using
      ((Nat.ModEq.pow_totient cop).mul_right (factSum S + factSum T)).symm

#print axioms local_power_extension

end Erdos1108
