module
public import Cofactor
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- The fixed signed template yields a nonzero integer at each offset.
At a compatible starting point the cutoff prime has to divide it. -/
theorem template_prime (s : Finset ℕ) (c : ℕ → ℤ) {x h p : ℕ}
    (hx : 0 < x) (hp : p.Prime) (hh : 3 ≤ h) (he : x+h = 2*p)
    (hd : p^2 ∣ x.factorial * (scaledDigits s c x).natAbs) :
    scaledDigits s c (-(h : ℤ)) ≠ 0 ∧ (p : ℤ) ∣ scaledDigits s c (-(h : ℤ)) := by
  constructor
  · intro hz
    have hb : (scaledDigits s c (-(h : ℤ))).natAbs < ((1-(h : ℤ))+h).natAbs := by
      rw [hz]
      omega
    apply tail_missing_divisor s c (1-(h : ℤ)) h (by omega) hb
    rw [sub_add_cancel]
    exact one_dvd _
  · have hmod : scaledDigits s c x ≡ scaledDigits s c (-(h : ℤ)) [ZMOD p] := by
      unfold scaledDigits
      apply Int.ModEq.add_left
      apply Int.ModEq.sum
      intro i hi
      apply Int.ModEq.mul_left
      apply Int.ModEq.prod
      intro j hj
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      exact ⟨2, by omega⟩
    refine hmod.dvd_iff.mp ?_
    let a := (scaledDigits s c x).natAbs
    have ha : p ∣ a := by
      by_contra hn
      have hnz : a ≠ 0 := fun h0 => hn (by rw [h0]; exact dvd_zero _)
      have hv := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero
        x.factorial_ne_zero hnz)).mp hd
      have hlog : Nat.log p x < 2 :=
        (Nat.log_lt_iff_lt_pow hp.one_lt hx.ne').mpr (by nlinarith [hp.two_le])
      rw [Nat.factorization_mul x.factorial_ne_zero hnz, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero,
        Nat.factorization_factorial hp hlog,
        show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, pow_one] at hv
      have := (Nat.le_div_iff_mul_le hp.pos).mp hv
      omega
    exact Int.natCast_dvd.mpr ha

/-- A pair (offset,prime) can account for only one start. -/
theorem template_starts (S : Finset ℕ) (P : Finset (ℕ × ℕ)) (K : ℕ)
    (h : ∀ x ∈ S, K ≤ #(P.filter fun a => x + a.1 = 2*a.2)) :
    S.card * K ≤ P.card := by
  calc
    _ = ∑ _x ∈ S, K := by simp
    _ ≤ ∑ x ∈ S, #(P.filter fun a => x + a.1 = 2*a.2) := sum_le_sum h
    _ = ∑ a ∈ P, #(S.filter fun x => x + a.1 = 2*a.2) := by
      have hs := sum_comm (s := S) (t := P) (f := fun x a =>
        if x + a.1 = 2*a.2 then (1:ℕ) else 0)
      simpa only [sum_boole, Nat.cast_id] using hs
    _ ≤ ∑ _a ∈ P, 1 := by
      refine sum_le_sum fun a _ => card_le_one.mpr ?_
      intro x hx y hy
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      omega
    _ = _ := by simp

end Erdos1108.Spectral

#print axioms Erdos1108.Spectral.template_prime
#print axioms Erdos1108.Spectral.template_starts
