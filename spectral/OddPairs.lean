module
public import MinimumTwo

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- A row (M,d) asks whether any prefix through (d-1)! passes
the tests forced by divisibility by M. -/
def oddTests : List (ℕ × ℕ) := [
  (3*5,5), (3^2*7,7), (3^13*11^2,27), (3^25*13^4,54),
  (3^74*17^9,153), (3^45*19^5,95), (5*7,7), (5^2*11,11)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem odd_computation :
    oddTests.all (fun r => !(survives r.1 (r.2-2) 2 2 1)) = true := by
  decide +kernel

/-- Eight joint prime-power obstructions with no restriction on the tail. -/
theorem odd_pair_order (S : Finset ℕ) (h1 : 1 ∈ S) (hs : ∀ i ∈ S, 1 ≤ i)
    (M d : ℕ) (hr : (M,d) ∈ oddTests) :
    ¬ M ∣ ∑ i ∈ S, i.factorial := by
  intro hd
  have hh : ∀ i ∈ S.erase 1, 2 ≤ i := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have := hs i hi
    omega
  rw [← add_sum_erase S Nat.factorial h1] at hd
  have ha := survives_of_dvd M (d-2) 2 1 (S.erase 1) hh hd
  have hb := List.all_eq_true.mp odd_computation (M,d) hr
  change (!survives M (d-2) 2 2 1) = true at hb
  change survives M (d-2) 2 2 1 = true at ha
  rw [ha] at hb
  contradiction

/-- Specialization to an exact power whose base is divisible by a given pair. -/
theorem odd_pair_power (S : Finset ℕ) (h1 : 1 ∈ S) (hs : ∀ i ∈ S, 1 ≤ i)
    {y k M d B a : ℕ} (hy : ∑ i ∈ S, i.factorial = y^k)
    (hr : (M,d) ∈ oddTests) (hb : B ∣ y) (ha : M ∣ B^a) : k < a := by
  by_contra! hk
  apply odd_pair_order S h1 hs M d hr
  rw [hy]
  exact ha.trans ((pow_dvd_pow_of_dvd hb a).trans (pow_dvd_pow y hk))

private theorem realizes {M j a d : ℕ} (hm : M ∣ (j+d).factorial)
    (hv : survives M d j j.factorial a = true) :
    ∃ S : Finset ℕ, (∀ i ∈ S, j ≤ i) ∧ M ∣ a + ∑ i ∈ S, i.factorial := by
  induction d generalizing j a with
  | zero =>
    rw [Nat.add_zero] at hm
    rw [survives, Nat.gcd_eq_left hm, beq_iff_eq] at hv
    exact ⟨∅, by simp, by simpa using Nat.dvd_of_mod_eq_zero hv⟩
  | succ d ih =>
    rw [survives, Nat.mul_comm j.factorial, ← Nat.factorial_succ] at hv
    have hg : M ∣ (j+1+d).factorial := by rwa [show j+1+d = j+d.succ by omega]
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).2 with h|h
    · obtain ⟨S,hS,hd⟩ := ih hg h
      exact ⟨S,fun i hi => Nat.le_of_succ_le (hS i hi),hd⟩
    · obtain ⟨S,hS,hd⟩ := ih hg h
      have hn : j ∉ S := fun h => (Nat.not_succ_le_self j) (hS j h)
      refine ⟨insert j S, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hs
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (hS i hs)
      · rw [sum_insert hn, ← Nat.add_assoc]
        exact hd

/-- Removing either prime once from one of the forbidden moduli. -/
def reducedTests : List (ℕ × ℕ) := [
  (5,5), (3,5), (3*7,7), (3^2,7), (3^12*11^2,27), (3^13*11,27),
  (3^24*13^4,54), (3^25*13^3,54), (3^73*17^9,153), (3^74*17^8,153),
  (3^44*19^5,95), (3^45*19^4,95), (7,7), (5,7), (5*11,11), (5^2,11)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reduced_computation :
    reducedTests.all (fun r => decide (r.1 ∣ (2+(r.2-2)).factorial) &&
      survives r.1 (r.2-2) 2 2 1) = true := by
  decide +kernel

/-- All sixteen weakened tests admit a word with minimum 1. -/
theorem odd_pair_sharp (M d : ℕ) (hr : (M,d) ∈ reducedTests) :
    ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ i ∈ S, 1 ≤ i) ∧ M ∣ ∑ i ∈ S, i.factorial := by
  have hh := List.all_eq_true.mp reduced_computation (M,d) hr
  obtain ⟨hm,hv⟩ := Bool.and_eq_true_iff.mp hh
  have hm' : M ∣ (2+(d-2)).factorial := of_decide_eq_true hm
  obtain ⟨S,hS,hd⟩ := realizes (a := 1) hm' hv
  have hn : 1 ∉ S := fun h => (Nat.not_succ_le_self 1) (hS 1 h)
  refine ⟨insert 1 S, mem_insert_self _ _, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hs
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (hS i hs)
  · rw [sum_insert hn]
    exact hd

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.odd_pair_order
#print axioms Erdos1108.Spectral.odd_pair_power
#print axioms Erdos1108.Spectral.odd_pair_sharp
