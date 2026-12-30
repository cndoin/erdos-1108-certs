module
public import TruncatedGap
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

private theorem above_strict {S : Finset ℕ} {m b : ℕ} (hb : b ∈ S) (h : m < b) :
    (S.filter (b < ·)).card < (S.filter (m < ·)).card := by
  apply card_lt_card
  refine ⟨fun x hx => ?_,fun hsub => ?_⟩
  · obtain ⟨hs,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,lt_trans h hl⟩
  · exact (lt_irrefl b) (mem_filter.mp (hsub (mem_filter.mpr ⟨hb,h⟩))).2

/-- Sum the gap bounds over the indices starting at any positive member m
of the prefix. For m the minimum there are exactly S.card such gaps. -/
theorem joint_span {N m w : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hw : 0 < w) (hj : JointFull N w (∑ i ∈ S, i.factorial)) :
    ((N-m:ℕ):ℝ)*log N < S.card * (41*N + 29*log w) := by
  let B : ℝ := 41*N + 29*log w
  have hbpos : 0 < B := by
    have hw0 := Real.log_nonneg (by exact_mod_cast hw : (1:ℝ) ≤ w)
    have hN : (2000:ℝ) ≤ N := by exact_mod_cast hn
    unfold B
    linarith
  have aux (k : ℕ) : ∀ a ∈ S, 1 ≤ a → (S.filter (a < ·)).card < k →
      ((N-a:ℕ):ℝ)*log N < k*B := by
    induction k with
    | zero => intro a ha _ h; omega
    | succ k ih =>
      intro a ha hap hcard
      have haN := ht a ha
      let T := S.filter (a < ·)
      by_cases hT : T.Nonempty
      · let b := T.min' hT
        have hmem : b ∈ S ∧ a < b := mem_filter.mp (min'_mem T hT)
        have hbN := ht b hmem.1
        have hgap : ∀ i ∈ S, i ≤ a ∨ b ≤ i := by
          intro i hi
          by_cases h : i ≤ a
          · exact Or.inl h
          · exact Or.inr (min'_le T i (mem_filter.mpr ⟨hi,lt_of_not_ge h⟩))
        have h1 : ((b-a:ℕ):ℝ)*log N < B :=
          joint_gap_set hn hap hmem.2 hbN.le ha ht hgap hw hj
        have hlt := above_strict hmem.1 hmem.2
        have h2 := ih b hmem.1 (by omega) (by omega)
        rw [show N-a = (b-a)+(N-b) by omega,Nat.cast_add,Nat.cast_succ]
        linarith only [h1,h2]
      · have hgap : ∀ i ∈ S, i ≤ a ∨ N ≤ i := by
          intro i hi
          exact Or.inl (le_of_not_gt fun hh => hT ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩)
        have h1 : ((N-a:ℕ):ℝ)*log N < B :=
          joint_gap_set hn hap haN le_rfl ha ht hgap hw hj
        rw [Nat.cast_succ]
        linarith only [h1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hbpos.le]
  have hcard : (S.filter (m < ·)).card < S.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun sub => ?_⟩
    exact (lt_irrefl m) (mem_filter.mp (sub hs)).2
  exact aux S.card m hs hm hcard

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.joint_span
