module
public import Mathlib.Data.Nat.Basic

@[expose] public section
namespace Erdos1108.Spectral

/-- At the first band the pure term can tie only with one mixed term. -/
theorem thin_first_pair {a b J : ℕ} (hw : 2*J < 2*a+3*b)
    (hp : a+2*b ≤ J+1) :
    (a = J+1 ∧ b = 0) ∨ (a+1 = J ∧ b = 1) := by
  omega

/-- The second band has a unique lowest term for ratios through 4/3. -/
theorem thin_second_pair {a b J : ℕ} (hw : 3*J < 3*a+4*b)
    (hp : 2*a+3*b ≤ 2*J+1) : a+1 = J ∧ b = 1 := by
  have hb : b ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> omega

/-- The third band works for ratios above 4/3 and through 3/2. -/
theorem thin_third_pair {a b J : ℕ} (hw : 2*J < 2*a+3*b)
    (hp : 3*a+5*b ≤ 3*J+2) : a+1 = J ∧ b = 1 := by
  have hb : b ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.thin_first_pair
#print axioms Erdos1108.Spectral.thin_second_pair
#print axioms Erdos1108.Spectral.thin_third_pair
