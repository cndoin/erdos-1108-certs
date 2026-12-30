/-
Adapted from LowJets.lean and HeightBridge.lean by Florent Tariolle, copyright 2026.
Apache-2.0, see LICENSE and NOTICE in this directory.
Recomputed the short and long rates and global overhead at q = 2.
The long side now needs only multiplicity two for a nonnegative gain.
-/
module
public import HeightBridge
import all HeightBridge
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

@[expose] public def powerRate (s : Bool) : ℝ := if s then 0.364 else 0

lemma powerRate_ok (s : Bool) : 2 * powerRate s ≤ score 2 (hex.weightLog s) 1 1 := by
  cases s <;> simp only [powerRate, score, weightLog, Bool.false_eq_true, ite_false, ite_true] <;> beal_num

/-- This avoids any Full condition, including for primes dividing exactly once. -/
@[expose] public def powerGain (p : Nat.Primes) (s : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1/2 else
  powerRate s * ((k:ℝ) - 2 - if p.val = 3 then 3 else 0)

public theorem powerMarked (s : Bool) {k : ℕ} (hk : 0 < k) (h3 : p.val = 3 → 5 ≤ k)
    (h : JBound (x - ε s) ((k:ℝ)/2) ((k:ℝ)/2 - 1)) :
    hex.Local p 2 x (powerGain p s k) := by
  rw [powerGain, ite_eq_right hk.ne']
  by_cases hp : p.val = 3
  · have hk' : (5:ℝ) ≤ k := by exact_mod_cast h3 hp
    rw [ite_eq_right (show k ≠ 1 by have := h3 hp; omega), ite_eq_left hp]
    refine Local.scaled s ((k:ℝ)/2 - 5/2) 1 (2 * powerRate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (powerRate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [powerRate, vd, vf, wild, n, hp]; linarith
  · rw [ite_eq_right hp]
    by_cases h1 : k = 1
    · rw [ite_eq_left h1]
      refine .light s h ?_ ?_
      · norm_num [h1, vd, wild, n, hp]
      · cases s <;> norm_num [h1, depth, vd, vf, wild, n, hp]
    rw [ite_eq_right h1]
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    refine Local.scaled s ((k:ℝ)/2 - 1) 1 (2 * powerRate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (powerRate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [powerRate, vd, vf, wild, n, hp]; linarith

private lemma overhead_two :
    log 2 + hex.delta + max 0 (log 3 + budget 2) ≤ 3 := by
  simp only [delta, e, budget]
  beal_num

@[expose] public def powerContribution (A J : ℕ) (p : Nat.Primes) : ℝ :=
  powerGain p true (A.factorization p.val) + powerGain p false (J.factorization p.val)

public lemma finite_powerContribution (A J : ℕ) : (powerContribution A J).HasFiniteSupport := by
  refine ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization J).fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  exact h (by simp [powerContribution, powerGain, he.1, he.2])

public theorem powerLocal (h : PrimitiveSum A J 1)
    (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p 2 ((y+x)/(y-x)) (powerContribution A J p) ∧ hex.padMin (y+x) (y-x) = 0 := by
  obtain ⟨hr, ht, near, far⟩ := jets (p:=p) h hX hY hd hx hy
  refine ⟨?_, by rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]⟩
  have hp3 : p.val = 3 → 5 ≤ A.factorization p.val + J.factorization p.val := by
    intro hp; rwa [hp]
  unfold powerContribution
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    rw [Nat.factorization_eq_zero_of_not_dvd pj] at hp3 ⊢
    rw [show powerGain p false 0 = 0 from rfl, add_zero]
    exact powerMarked true (p.property.factorization_pos_of_dvd h.a_pos.ne' pa)
      (by simpa using hp3) near
  have pa' := Nat.factorization_eq_zero_of_not_dvd pa
  rw [pa'] at hp3 ⊢
  rw [show powerGain p true 0 = 0 from rfl, zero_add]
  by_cases pj : p.val ∣ J
  · exact powerMarked false (p.property.factorization_pos_of_dvd h.b_pos.ne' pj)
      (by simpa using hp3) far
  have pj' := Nat.factorization_eq_zero_of_not_dvd pj
  have p3 : p.val ≠ 3 := by rw [pj'] at hp3; omega
  have p2 : p.val ≠ 2 := by
    intro pe; rw [pe] at pa' pj'; omega
  have hu := (unitRoot hX h.a_pos hx pa' p2).bound
  have hv := (unitRoot hY h.b_pos hy pj' p2).bound
  have hz : JExact ((y+x)/(y-x)) 0 (0-0) := by
    simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)
  rw [pj', show powerGain p false 0 = 0 from rfl]
  exact Local.inactive hz le_rfl (by norm_num [vd,wild,n,p3])

/-- Only the global spectral inequality is assumed. The low-order places are
    included; neither A nor J is required to be powerful. -/
public theorem powerHeight (hg : Global Shape.Local)
    (h : PrimitiveSum A J 1) (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    primeSum (powerContribution A J) ≤ max (logHt A J 1 / 3) 10 + 3 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let L := max (logHt A J 1 / 3) 10
  have hb : primeSum (powerContribution A J) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 2) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 2 _ (powerContribution A J)
      (fun _ ↦ 0) hω stable avoid (fun _ ↦ mem) (by norm_num)
      (finite_powerContribution A J) HasPrimeSum.zero.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro q σ
      simp only [map_add, map_sub]
      obtain ⟨loc, pad⟩ := powerLocal (p:=q) (x:=σ x) (y:=σ y) h h2 h3 hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      exact ⟨fun _ ↦ powerContribution A J q, fun _ ↦ ⟨loc, pad.le⟩, by simp [pad]⟩
    · have hL : 10 ≤ L := le_max_right ..
      rw [HasPrimeSum.zero.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linarith only [hb,overhead_two]

#print axioms powerRate_ok
#print axioms powerMarked
#print axioms powerLocal
#print axioms powerHeight
end OAI.NumberTheory.Beal.Cyclic.Brocard
