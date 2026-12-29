module
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1108.Spectral
open Polynomial

private theorem tail_constant {p : ℤ[X]} {a : ℤ}
    (h : constantCoeff p = a) (ha : a ≠ 0) : p.trailingCoeff = a := by
  have h' : p.coeff 0 = a := h
  exact (trailingCoeff_eq_coeff_zero (h'.trans_ne ha)).trans h'

/-- Exact binomial quotient and its constant coefficient after removing
the linear term, valid at every integral polynomial base point. -/
private theorem second_term (k : ℕ) {f h : ℤ[X]} {A : ℤ}
    (hf : constantCoeff f = A) (hh : constantCoeff h = A) :
    ∃ S : ℤ[X], h^(k+2) = f^(k+2) + ((k:ℤ[X])+2)*f^(k+1)*(h-f) + (h-f)^2*S ∧
      2 * constantCoeff S = ((k:ℤ)+2)*(k+1)*A^k := by
  induction k with
  | zero => exact ⟨1,by norm_num; ring, by norm_num⟩
  | succ k ih =>
    obtain ⟨S,he,hc⟩ := ih
    refine ⟨h*S + ((k:ℤ[X])+2)*f^(k+1),?_,?_⟩
    · rw [show k.succ + 2 = k+2+1 by omega, pow_succ h, he, Nat.cast_succ]
      ring
    · simp only [map_add,map_mul,map_pow,map_natCast,hf,hh,Nat.cast_succ]
      norm_num at hc ⊢
      linear_combination A * hc

/-- Integrality obstruction at the first differing coefficient, for exponent
k+2. The statement is also valid when f and g are identical. -/
theorem top_coefficient (k : ℕ) {f g h : ℤ[X]} {A : ℤ}
    (hf : constantCoeff f = A) (hh : constantCoeff h = A) (ha : A ≠ 0)
    (he : h^(k+2) = f^(k+1)*g) :
    2*((k:ℤ)+2)*A ∣ ((k:ℤ)+1)*(g-f).trailingCoeff^2 := by
  obtain ⟨S,hs,hc⟩ := second_term k hf hh
  let u := h-f
  let K : ℤ[X] := (k:ℤ[X])+2
  let F := f^(k+1)
  let V := g-f-K*u
  have hF : constantCoeff F = A^(k+1) := by simp only [F,map_pow,hf]
  have hF0 := pow_ne_zero (k+1) ha
  have hFt := tail_constant hF hF0
  have hK : constantCoeff K = (k:ℤ)+2 := by simp [K]
  have hu : constantCoeff u = 0 := by unfold u; rw [map_sub,hh,hf,sub_self]
  have hpos : (k:ℤ)+2 ≠ 0 := by positivity
  have ht : (K*F+u*S).trailingCoeff = ((k:ℤ)+2)*A^(k+1) :=
    tail_constant (by rw [map_add,map_mul,map_mul,hK,hF,hu,zero_mul,add_zero])
      (mul_ne_zero hpos hF0)
  have hc0 : constantCoeff S ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hc
    exact (mul_ne_zero (by positivity) (pow_ne_zero k ha)) hc.symm
  have heq : F*(g-f) = u*(K*F+u*S) := by
    unfold F K u
    rw [mul_sub,← he]
    rw [hs]
    ring
  have hs2 : F*V = u^2*S := by
    unfold V
    rw [mul_sub,heq]
    ring
  have h1 := congrArg trailingCoeff heq
  rw [trailingCoeff_mul,trailingCoeff_mul,hFt,ht] at h1
  have h2 := congrArg trailingCoeff hs2
  rw [trailingCoeff_mul,trailingCoeff_mul,sq,trailingCoeff_mul,hFt,tail_constant rfl hc0] at h2
  have h3 : (g-f).trailingCoeff = ((k:ℤ)+2)*u.trailingCoeff := by
    apply mul_left_cancel₀ hF0
    rw [h1]
    ring
  have h4 : 2*A*V.trailingCoeff = ((k:ℤ)+2)*(k+1)*u.trailingCoeff^2 := by
    apply mul_left_cancel₀ (pow_ne_zero k ha)
    linear_combination 2*h2 + u.trailingCoeff^2 * hc
  refine ⟨V.trailingCoeff,?_⟩
  rw [h3]
  linear_combination -((k:ℤ)+2)*h4

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.top_coefficient
