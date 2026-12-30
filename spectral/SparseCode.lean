module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section
namespace Erdos1108.Spectral
open Finset

def dropFirst (s : Finset ℕ) : Finset ℕ :=
  if h : s.Nonempty then s.erase (s.min' h) else ∅

/-- Within one residue class, the first chosen position can be reconstructed
from the others when the individual weights are distinct. -/
theorem sparse_delete {G : Type*} [AddCancelCommMonoid G] (I : Finset ℕ)
    (w : ℕ → G) (hw : Set.InjOn w (↑I)) {S T : Finset ℕ}
    (hs : S ⊆ I) (ht : T ⊆ I) (hS : S.Nonempty) (hT : T.Nonempty)
    (he : ∑ i ∈ S, w i = ∑ i ∈ T, w i) (hc : dropFirst S = dropFirst T) :
    S = T := by
  have hsm := S.min'_mem hS
  have htm := T.min'_mem hT
  simp only [dropFirst, dite_eq_left hS, dite_eq_left hT] at hc
  rw [← add_sum_erase S w hsm, ← add_sum_erase T w htm, hc] at he
  have hm := hw (hs hsm) (ht htm) (add_right_cancel he)
  calc
    S = insert (S.min' hS) (S.erase (S.min' hS)) := (insert_erase hsm).symm
    _ = T := by rw [hc, hm, insert_erase htm]

/-- Upper bound on the generating function of one fibre, allowing
the empty word separately. The target may depend on earlier digits. -/
theorem sparse_weight {G : Type*} [AddCancelCommMonoid G] (I : Finset ℕ)
    (w : ℕ → G) (hw : Set.InjOn w (↑I)) (a : G)
    (F : Finset (Finset ℕ)) (hf : ∀ S ∈ F, S ⊆ I ∧ ∑ i ∈ S, w i = a)
    {z : ℚ} (hz : 0 ≤ z) :
    ∑ S ∈ F, z^S.card ≤ 1 + z * (1+z)^I.card := by
  let A := F.erase ∅
  have hn : ∀ S ∈ A, S.Nonempty :=
    fun S h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  have ha : ∀ S ∈ A, S ⊆ I ∧ ∑ i ∈ S, w i = a :=
    fun S h => hf S (mem_erase.mp h).2
  have hi : Set.InjOn dropFirst (↑A) := by
    intro S hS T hT hc
    exact sparse_delete I w hw (ha S hS).1 (ha T hT).1 (hn S hS) (hn T hT)
      ((ha S hS).2.trans (ha T hT).2.symm) hc
  have hx : A.image dropFirst ⊆ I.powerset := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    rw [mem_powerset, dropFirst, dite_eq_left (hn S hS)]
    exact (erase_subset _ _).trans (ha S hS).1
  have hsum : (∑ T ∈ I.powerset, z^T.card) = (1+z)^I.card := by
    simpa using (prod_one_add (f := fun _ : ℕ => z) I).symm
  calc
    _ ≤ ∑ S ∈ insert ∅ A, z^S.card := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro S hS
        by_cases he : S = ∅
        · simp [he]
        · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hS⟩)
      · exact fun S _ _ => pow_nonneg hz _
    _ = 1 + z * ∑ T ∈ A.image dropFirst, z^T.card := by
      rw [sum_insert (show ∅ ∉ A from notMem_erase _ _), card_empty, pow_zero,
          sum_image hi, mul_sum]
      congr 1
      apply sum_congr rfl
      intro S hS
      rw [dropFirst, dite_eq_left (hn S hS), card_erase_of_mem (S.min'_mem (hn S hS)),
          ← pow_succ', Nat.sub_add_cancel (card_pos.mpr (hn S hS))]
    _ ≤ _ := by
      rw [← hsum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => pow_nonneg hz _)) hz) _

end Erdos1108.Spectral

#print axioms Erdos1108.Spectral.sparse_delete
#print axioms Erdos1108.Spectral.sparse_weight
