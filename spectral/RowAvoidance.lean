module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- A row lowering the new point relative to both predecessors removes
the previous tied vertex. Later translations of all three preserve this. -/
theorem hull_removal {a b x y z : ℤ} (ha : 0 < a)
    (ht : a*(z-x) = b*(y-x)) (n t : ℤ) (hn : 0 < n) :
    a*((z+t-n)-(x+t)) < b*((y+t)-(x+t)) := by
  have hpos := mul_pos ha hn
  linarith only [hpos,ht]

/-- Each nonconstant affine condition forbids at most one integer.
There is a usable count of copies of this row in [0, |S|]. -/
theorem avoid_row {ι : Type*} (S : Finset ι) (a b : ι → ℤ)
    (ha : ∀ i ∈ S, a i ≠ 0) :
    ∃ n : ℕ, n ≤ S.card ∧ ∀ i ∈ S, a i * n + b i ≠ 0 := by
  classical
  let f (i : ι) : ℕ := if h : ∃ n : ℕ, a i * n + b i = 0 then h.choose else 0
  have hsmall : ¬range (S.card+1) ⊆ S.image f := by
    intro hs
    have ht := (card_le_card hs).trans card_image_le
    rw [card_range] at ht
    omega
  obtain ⟨n,hn,hf⟩ := not_subset.mp hsmall
  refine ⟨n, Nat.le_of_lt_succ (mem_range.mp hn), ?_⟩
  intro i hi hh
  apply hf
  apply mem_image.mpr
  refine ⟨i,hi,?_⟩
  have he : ∃ m : ℕ, a i * m + b i = 0 := ⟨n,hh⟩
  dsimp only [f]
  rw [dite_eq_left he]
  have hmul := add_right_cancel (he.choose_spec.trans hh.symm)
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (ha i hi) hmul)

/-- If exactly one term survives reduction after dividing by the
common prime power, the original integer sum is nonzero. -/
theorem unique_lowest {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℤ)
    {i : ι} (hi : i ∈ S) (p : ℤ) (v : ℕ) (hl : ¬p^(v+1) ∣ x i)
    (hr : ∀ j ∈ S, j ≠ i → p^(v+1) ∣ x j) :
    ∑ j ∈ S, x j ≠ 0 := by
  have hd : p^(v+1) ∣ ∑ j ∈ S.erase i, x j := by
    apply dvd_sum
    intro j hj
    exact hr j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  intro h
  rw [← add_sum_erase S x hi] at h
  apply hl
  have he : x i = -(∑ j ∈ S.erase i, x j) := eq_neg_of_add_eq_zero_left h
  rw [he]
  exact dvd_neg.mpr hd

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.hull_removal
#print axioms Erdos1108.Spectral.avoid_row
#print axioms Erdos1108.Spectral.unique_lowest
