import Mathlib

/-!
Finite combinatorial steps in docs/REPEATED_DIFFERENCES.md.
In particular, the final estimate takes the multiplicity bound K and the
set T of possible short signed differences as inputs. It does not assume
a global claim about perfect powers.
-/

namespace Erdos1108

open Finset

theorem square_mixed_step (x w t : ℤ) :
    (x+w+t)^2 - (x+w)^2 - (x+t)^2 + x^2 = 2*w*t := by
  ring

/-- Projection onto positions sufficient to distinguish any two starts. -/
theorem difference_projection {α ι : Type*} (s : Finset α) (P : Finset ι)
    (bits : α → ι → Bool)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i ∈ P, bits x i ≠ bits y i) :
    s.card ≤ 2^P.card := by
  classical
  let f : α → (↥P → Bool) := fun x i => bits x i
  have hin : Set.InjOn f (↑s : Set α) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨i, hi, hdiff⟩ := h x hx y hy hne
    exact hdiff (congrFun he ⟨i, hi⟩)
  have hc := card_le_card_of_injOn (s := s) (t := univ) f
    (fun _ _ => mem_univ _) hin
  simpa [Fintype.card_fun] using hc

theorem one_bit_distance {α : Type*} (s : Finset α) (b : α → Bool) :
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

abbrev BitWord (A : ℕ) := Fin A → Bool

def bitDist {A : ℕ} (p : BitWord A × BitWord A) : ℕ :=
  ∑ i : Fin A, if p.1 i ≠ p.2 i then 1 else 0

def closePairs {A : ℕ} (s : Finset (BitWord A)) :=
  (s ×ˢ s).filter fun p => 2 * bitDist p ≤ A

theorem short_pair_lower {A : ℕ} (s : Finset (BitWord A)) :
    s.card^2 ≤ (A+1) * (closePairs s).card := by
  have avg : 2 * (∑ p ∈ s ×ˢ s, bitDist p) ≤ A * s.card^2 := by
    unfold bitDist
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ _i : Fin A, s.card^2 := by
        exact sum_le_sum fun i _ => one_bit_distance s (fun x => x i)
      _ = _ := by simp
  have aux : (A+1) * s.card^2 ≤
      2 * (∑ p ∈ s ×ˢ s, bitDist p) + (A+1) * (closePairs s).card := by
    have point : ∑ _p ∈ s ×ˢ s, (A+1) ≤
        ∑ p ∈ s ×ˢ s, (2 * bitDist p + (A+1) * (if 2 * bitDist p ≤ A then 1 else 0)) := by
      apply sum_le_sum
      intro p _
      split <;> simp
      omega
    rw [sum_const, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole] at point
    simpa [closePairs, sq, mul_comm] using point
  nlinarith

def signedStep {A : ℕ} (p : BitWord A × BitWord A) (i : Fin A) : ℤ :=
  (p.2 i).toNat - ((p.1 i).toNat : ℤ)

theorem signed_zero_iff {A : ℕ} (p : BitWord A × BitWord A) :
    signedStep p = 0 ↔ p.1 = p.2 := by
  constructor
  · intro h
    funext i
    have he := congrFun h i
    cases hx : p.1 i <;> cases hy : p.2 i <;> simp_all [signedStep]
  · intro h
    funext i
    simp [signedStep, h]

/-- From the multiplicity per signed vector, get the total quadratic
bound on the number of solutions for a fixed exterior. -/
theorem signed_row_bound {A : ℕ} {ι : Type*} (I : Finset ι)
    (R : ι → Finset (BitWord A)) (T : Finset (Fin A → ℤ)) (K : ℕ)
    (hT : ∀ i ∈ I, ∀ p ∈ closePairs (R i), signedStep p ≠ 0 → signedStep p ∈ T)
    (hK : ∀ v ∈ T, (∑ i ∈ I, ((closePairs (R i)).filter
      (fun p => signedStep p = v)).card) ≤ K) :
    (∑ i ∈ I, (R i).card)^2 ≤
      I.card * ((A+1) * ((∑ i ∈ I, (R i).card) + T.card * K)) := by
  have splitRow (i : ι) (hi : i ∈ I) : (closePairs (R i)).card ≤
      (R i).card + ∑ v ∈ T, ((closePairs (R i)).filter
        (fun p => signedStep p = v)).card := by
    let s := closePairs (R i)
    have diag : (s.filter (fun p => signedStep p = 0)).card ≤ (R i).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      intro p hp q hq he
      have h1 := (signed_zero_iff p).mp (mem_filter.mp hp).2
      have h2 := (signed_zero_iff q).mp (mem_filter.mp hq).2
      exact Prod.ext he (h1.symm.trans (he.trans h2))
    rw [sum_card_fiberwise_eq_card_filter]
    have off : (s.filter (fun p => ¬signedStep p = 0)).card ≤
        (s.filter (fun p => signedStep p ∈ T)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp1, hT i hi p hp1 hp2⟩
    have h := Nat.add_le_add diag off
    rw [card_filter_add_card_filter_not] at h
    exact h
  have total : (∑ i ∈ I, (closePairs (R i)).card) ≤
      (∑ i ∈ I, (R i).card) + T.card * K := by
    apply le_trans (sum_le_sum splitRow)
    rw [sum_add_distrib, sum_comm (s := I) (t := T)]
    apply Nat.add_le_add_left
    simpa using (sum_le_sum hK)
  have cs : (∑ i ∈ I, (R i).card)^2 ≤ I.card * (∑ i ∈ I, (R i).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => 1) (fun i => (R i).card)
  apply cs.trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum (fun i (_ : i ∈ I) => short_pair_lower (R i)))
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ total


/-- Any set of short signed vectors has size at most 2^A * 2^(A/2),
with the half rounded down. Group by support, then project to signs. -/
theorem short_vector_count {A : ℕ} (T : Finset (Fin A → ℤ))
    (hsmall : ∀ v ∈ T, (univ.filter fun i => v i ≠ 0).card ≤ A / 2)
    (hval : ∀ v ∈ T, ∀ i, -1 ≤ v i ∧ v i ≤ 1) :
    T.card ≤ 2^A * 2^(A/2) := by
  let supp (v : Fin A → ℤ) := univ.filter fun i => v i ≠ 0
  have ht : Set.MapsTo supp (↑T : Set (Fin A → ℤ))
      (↑(univ : Finset (Finset (Fin A))) : Set (Finset (Fin A))) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise ht]
  have term (S : Finset (Fin A)) (_ : S ∈ univ) :
      (T.filter (fun v => supp v = S)).card ≤ 2^(A/2) := by
    by_cases h : (T.filter (fun v => supp v = S)).Nonempty
    · obtain ⟨v,hv⟩ := h
      obtain ⟨hv, he⟩ := mem_filter.mp hv
      have hs : S.card ≤ A/2 := by rw [← he]; exact hsmall v hv
      refine le_trans (difference_projection _ S (fun v i => decide (v i = 1)) ?_)
        (Nat.pow_le_pow_right (by decide) hs)
      intro x hx y hy hne
      obtain ⟨hx, ex⟩ := mem_filter.mp hx
      obtain ⟨hy, ey⟩ := mem_filter.mp hy
      by_contra! hall
      apply hne
      funext i
      have ix : i ∈ S ↔ x i ≠ 0 := by rw [← ex]; simp [supp]
      have iy : i ∈ S ↔ y i ≠ 0 := by rw [← ey]; simp [supp]
      by_cases hi : i ∈ S
      · have hxv := hval x hx i
        have hyv := hval y hy i
        have heq := hall i hi
        simp only [decide_eq_decide] at heq
        have hx0 := ix.mp hi
        have hy0 := iy.mp hi
        by_cases h1 : x i = 1
        · exact h1.trans (heq.mp h1).symm
        have h2 : y i ≠ 1 := mt heq.mpr h1
        omega
      · simp [not_ne_iff.mp (mt ix.mpr hi), not_ne_iff.mp (mt iy.mpr hi)]
    · simp [not_nonempty_iff_eq_empty.mp h]
  simpa [Fintype.card_finset] using (sum_le_sum term)

#print axioms short_vector_count
#print axioms square_mixed_step
#print axioms difference_projection
#print axioms one_bit_distance
#print axioms short_pair_lower
#print axioms signed_zero_iff
#print axioms signed_row_bound

end Erdos1108
