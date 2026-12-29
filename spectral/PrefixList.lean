module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- The first and second factorial moments give a lower bound on
the union, using the integral multiplicity at each point. -/
theorem integral_coverage {ι : Type*} (I : Finset ι) (k : ι → ℕ) (j : ℕ) :
    2*j*(∑ i ∈ I, k i) ≤
      j*(j+1)* #(I.filter fun i => 0 < k i) + ∑ i ∈ I, k i * (k i - 1) := by
  classical
  have h : ∀ t : ℕ, 2*j*t ≤ j*(j+1)*(if 0 < t then 1 else 0) + t*(t-1) := by
    intro t
    cases t with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_pos, ite_true, mul_one, Nat.add_sub_cancel]
      rcases Nat.lt_or_ge j (n+1) with h|h
      · have hle : j ≤ n := by omega
        nlinarith
      · nlinarith
  have H := sum_le_sum (s := I) (fun i _ => h (k i))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_boole] at H
  exact H

-- The one-coordinate count also occurs in lean/AuditDifferences.lean
-- on the separate release toolchain.
private theorem bit_bound {α : Type*} (s : Finset α) (b : α → Bool) :
    2 * (∑ p ∈ s ×ˢ s, if b p.1 ≠ b p.2 then 1 else 0) ≤ s.card^2 := by
  let a : α → ℕ := fun x => if b x then 1 else 0
  let c : α → ℕ := fun x => if b x then 0 else 1
  have mass : (∑ x ∈ s, a x) + (∑ x ∈ s, c x) = s.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ s, (1:ℕ) := by
        apply sum_congr rfl
        intro x _
        simp only [a, c]
        split <;> simp
      _ = _ := by simp
  have diff (x y : α) :
      (if b x ≠ b y then 1 else 0) = a x * c y + c x * a y := by
    cases hx : b x <;> cases hy : b y <;> simp [a, c, hx, hy]
  rw [sum_product]
  simp only [diff, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [← mass]
  generalize (∑ x ∈ s, a x) = u
  generalize (∑ x ∈ s, c x) = v
  rcases le_total u v with hv | hu
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
    nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
    nlinarith

/-- A fixed congruence can leave at most d+1 binary strings if
every collision between distinct strings changes more than half the bits. -/
theorem prefix_list {d : ℕ} (s : Finset (Fin d → Bool))
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      d < 2 * (∑ i : Fin d, if x i ≠ y i then 1 else 0)) : #s ≤ d + 1 := by
  classical
  let D (p : (Fin d → Bool) × (Fin d → Bool)) :=
    ∑ i : Fin d, if p.1 i ≠ p.2 i then 1 else 0
  have avg : 2 * (∑ p ∈ s ×ˢ s, D p) ≤ d * s.card^2 := by
    unfold D
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ _i : Fin d, s.card^2 := sum_le_sum fun i _ => bit_bound s (fun x => x i)
      _ = _ := by simp
  have lo : ∑ _p ∈ s ×ˢ s, (d+1) ≤
      ∑ p ∈ s ×ˢ s, (2*D p + (d+1)*(if p.1 = p.2 then 1 else 0)) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    split
    · simp
    · rename_i hne
      simpa [D] using Nat.succ_le_of_lt (h p.1 hx p.2 hy hne)
  have diag : (∑ p ∈ s ×ˢ s, if p.1 = p.2 then (1:ℕ) else 0) = #s := by
    rw [sum_product]
    exact (sum_congr rfl (fun x hx => show (∑ y ∈ s, if x = y then (1:ℕ) else 0) = 1 by
      simp [hx])).trans (by simp)
  rw [sum_const, card_product, sum_add_distrib, ← mul_sum, ← mul_sum, diag] at lo
  change (#s * #s) * (d+1) ≤ _ at lo
  by_contra! hc
  nlinarith

end Erdos1108.Spectral

#print axioms Erdos1108.Spectral.integral_coverage
#print axioms Erdos1108.Spectral.prefix_list
