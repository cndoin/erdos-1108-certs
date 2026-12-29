module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- The steeper line at a tie can never minimize at a later argument. -/
theorem steeper_loses {a b c d t u : ℤ} (hs : c < a) (ht : t < u)
    (he : a*t+b = c*t+d) : c*u+d < a*u+b := by
  have hp := mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)
  linarith only [hp,he]

/-- Assign a steeper and a shallower minimizing line at each tie in T.
The steeper lines are all distinct, and none has minimal slope. -/
theorem tie_budget {ι : Type*} (S : Finset ι) (T : Finset ℤ) (a b : ι → ℤ)
    (f g : ℤ → ι) (i : ι) (hi : i ∈ S) (hmin : ∀ j ∈ S, a i ≤ a j)
    (hf : ∀ t ∈ T, f t ∈ S) (hg : ∀ t ∈ T, g t ∈ S)
    (hs : ∀ t ∈ T, a (g t) < a (f t))
    (he : ∀ t ∈ T, a (f t)*t+b (f t) = a (g t)*t+b (g t))
    (hm : ∀ t ∈ T, ∀ j ∈ S, a (f t)*t+b (f t) ≤ a j*t+b j) :
    T.card + 1 ≤ S.card := by
  classical
  have diff : ∀ t ∈ T, ∀ u ∈ T, t < u → f t ≠ f u := by
    intro t ht u hu hlt h
    have hw := steeper_loses (hs t ht) hlt (he t ht)
    rw [h] at hw
    exact (not_lt_of_ge (hm u hu _ (hg t ht))) hw
  have hc : T.card ≤ (S.erase i).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      apply mem_erase.mpr
      refine ⟨?_,hf t ht⟩
      intro heq
      have hl := hs t ht
      rw [heq] at hl
      exact (not_lt_of_ge (hmin _ (hg t ht))) hl
    · intro t ht u hu heq
      rcases lt_trichotomy t u with h|h|h
      · exact False.elim (diff t ht u hu h heq)
      · exact h
      · exact False.elim (diff u hu t ht h heq.symm)
  exact (Nat.add_le_add_right hc 1).trans_eq (card_erase_add_one hi)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.steeper_loses
#print axioms Erdos1108.Spectral.tie_budget
