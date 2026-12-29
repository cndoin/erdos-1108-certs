module
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Erdos1108.Spectral
open Finset MvPolynomial

/-- An exceptional polynomial in the actual values bounds a whole cluster.
Coordinates may repeat, so no Vandermonde factor is necessary. -/
theorem cluster_grid {k : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (P : MvPolynomial (Fin k) R) (hp : P ≠ 0) (S : Finset R)
    (hz : ∀ x : Fin k → R, (∀ i, x i ∈ S) → eval x P = 0) :
    #S ≤ P.totalDegree := by
  by_contra! h
  exact hp (eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => lt_of_le_of_lt (P.degreeOf_le_totalDegree i) h) hz)

/-- If all tuples sharing the high digits are exceptional, count the words.
The encoding can be any function injective on the given family. -/
theorem cluster_words {k N L : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (P : MvPolynomial (Fin k) R) (hp : P ≠ 0)
    (F : Finset (Finset ℕ)) (f : Finset ℕ → R)
    (hi : Set.InjOn f (↑F))
    (hz : ∀ T ⊆ Ioc L N, ∀ x : Fin k → R,
      (∀ i, ∃ A ∈ F, A ∩ Ioc L N = T ∧ f A = x i) → eval x P = 0) :
    #F ≤ P.totalDegree * 2^(N-L) := by
  classical
  have ht : #(Ioc L N).powerset = 2^(N-L) := by simp
  rw [← ht]
  refine card_le_mul_card_image_of_maps_to (f := fun A => A ∩ Ioc L N)
    (fun A _ => mem_powerset.mpr inter_subset_right) _ ?_
  intro T hT
  let B := F.filter (fun A => A ∩ Ioc L N = T)
  have hb : Set.InjOn f (↑B) := hi.mono (filter_subset _ _)
  change #B ≤ _
  rw [← card_image_of_injOn hb]
  apply cluster_grid P hp
  intro x hx
  apply hz T (mem_powerset.mp hT) x
  intro i
  obtain ⟨A,ha,he⟩ := mem_image.mp (hx i)
  exact ⟨A,(mem_filter.mp ha).1,(mem_filter.mp ha).2,he⟩

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.cluster_grid
#print axioms Erdos1108.Spectral.cluster_words
