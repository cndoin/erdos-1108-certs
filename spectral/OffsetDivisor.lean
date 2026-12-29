module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.Divisors

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- If a larger factorial overtakes the order in a power after h steps,
a sufficiently small digit sum forces an explicit divisor. -/
theorem offset_divisor {m p h k v : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hgap : h+1 < p) (hs : (Nat.digits p m).sum ≤ k)
    (hlo : m.factorial.factorization p ≤ v)
    (hhi : v < (m+h).factorial.factorization p) (hd : k ∣ v) :
    p-1 ∣ (m-1)/k := by
  obtain ⟨r,rfl⟩ := hd
  have ha := Nat.mul_le_mul_left (p-1) hlo
  have hb := Nat.mul_le_mul_left (p-1) hhi
  rw [Nat.sub_one_mul_factorization_factorial hp] at ha hb
  rw [Nat.mul_succ] at hb
  have he : (p-1)*(k*r) = k*((p-1)*r) := Nat.mul_left_comm _ _ _
  rw [he] at ha hb
  have hx : (m-1)/k = (p-1)*r := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm, Nat.mul_succ]
      omega
    · rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
      omega
  rw [hx]
  exact dvd_mul_right _ _

/-- Distinct witnesses consume distinct divisors of a single positive integer. -/
theorem offset_divisor_count {N : ℕ} (hN : N ≠ 0) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, p-1 ∣ N) :
    #P ≤ #N.divisors := by
  apply card_le_card_of_injOn (fun p => p-1)
  · exact fun p h => Nat.mem_divisors.mpr ⟨hd p h,hN⟩
  · intro p h q g he
    have := (hp p h).pos
    have := (hp q g).pos
    dsimp at he
    omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.offset_divisor
#print axioms Erdos1108.Spectral.offset_divisor_count
