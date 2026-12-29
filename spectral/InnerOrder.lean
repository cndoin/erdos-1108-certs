module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

public section
namespace Erdos1108.Spectral
open Finset

/-- Equal first quotients give the same valuation. -/
private theorem same_quotient {m n p : ℕ} (hp : p.Prime) (he : m/p = n/p) :
    m.factorial.factorization p = n.factorial.factorization p := by
  let b := Nat.log p m + Nat.log p n + 1
  rw [Nat.factorization_factorial hp (show Nat.log p m < b by unfold b; omega),
    Nat.factorization_factorial hp (show Nat.log p n < b by unfold b; omega)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.mp hi).1
  rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]

/-- Strip the first quotient from Legendre's formula. -/
theorem strip_quotient {m p : ℕ} (hp : p.Prime) :
    m.factorial.factorization p = m/p + (m/p).factorial.factorization p := by
  rw [same_quotient (n := p*(m/p)) hp (Nat.mul_div_cancel_left _ hp.pos).symm,
      Nat.factorization_factorial_mul hp, add_comm]

/-- An order level in the second quotient has width at most p. -/
theorem order_level {m n p : ℕ} (hp : p.Prime)
    (he : m.factorial.factorization p = n.factorial.factorization p) :
    m/p = n/p := by
  have hmono (i j : ℕ) (h : i ≤ j) :
      i.factorial.factorization p ≤ j.factorial.factorization p := by
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero i)
      (Nat.factorial_ne_zero j)).mpr (Nat.factorial_dvd_factorial h) p
  rw [strip_quotient hp, strip_quotient (m := n) hp] at he
  rcases le_total (m/p) (n/p) with h|h <;> have := hmono _ _ h <;> omega

/-- If m+h = p*(a+1), the same exponent controls the residue of
a and the product of p with one minus the second order. -/
theorem inner_residue {a b p k s : ℤ}
    (h : k ∣ a+b) (hr : p*(a+1) ≡ s [ZMOD k]) :
    p*(1-b) ≡ s [ZMOD k] := by
  apply Int.ModEq.trans _ hr
  rw [Int.modEq_iff_dvd, show p*(a+1)-p*(1-b) = p*(a+b) by ring]
  obtain ⟨z,hz⟩ := h
  exact ⟨p*z, by rw [hz]; ring⟩

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.strip_quotient
#print axioms Erdos1108.Spectral.order_level
#print axioms Erdos1108.Spectral.inner_residue
