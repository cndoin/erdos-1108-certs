module
public import ShiftCore
public import Mathlib.Data.Nat.Sqrt
import Cert144
import Cert9
import Cert25
import Cert121
import Cert5041
import Cert5184

@[expose] public section
namespace Erdos1108.Spectral
open Erdos1108.Window

set_option maxHeartbeats 1000000

private theorem classify (h : PairEstimate) {c : ℕ} (P : ℕ → Prop)
    (hc : 0 < c) (hc' : 3*c+8 ≤ 1000000)
    (hf : ∀ {n y : ℕ}, 8 ≤ n → n < 1000000 → n.factorial + c ≠ y^2)
    (hs : ∀ i : Fin 8, (i.val.factorial+c).sqrt^2 = i.val.factorial+c ↔ P i.val)
    (hp : ∀ i : ℕ, P i → i < 8) (n : ℕ) :
    (∃ y : ℕ, n.factorial+c = y^2) ↔ P n := by
  constructor
  · rintro ⟨y,he⟩
    have hl : n < 1000000 := (cutoff_of_pair h hc he).elim id (fun hlt => hlt.trans_le hc')
    have hi : n < 8 := by
      by_contra! h8
      exact hf h8 hl he
    apply (hs ⟨n,hi⟩).mp
    change (n.factorial+c).sqrt^2 = n.factorial+c
    rw [he, Nat.sqrt_eq']
  · intro hn
    exact ⟨_, ((hs ⟨n,hp n hn⟩).mpr hn).symm⟩

theorem class144_of_pair (h : PairEstimate) (n : ℕ) :
    (∃ y : ℕ, n.factorial + 144 = y^2) ↔ n = 7 :=
  classify h (c := 144) (fun i => i = 7) (by decide) (by decide) (@finite144)
    (by decide +kernel) (by intro i hi; omega) n

theorem class9_of_pair (h : PairEstimate) (n : ℕ) :
    (∃ y : ℕ, n.factorial + 9 = y^2) ↔ n = 6 :=
  classify h (c := 9) (fun i => i = 6) (by decide) (by decide) (@finite9)
    (by decide +kernel) (by intro i hi; omega) n

theorem class25_of_pair (h : PairEstimate) (n : ℕ) :
    (∃ y : ℕ, n.factorial + 25 = y^2) ↔ n = 4 :=
  classify h (c := 25) (fun i => i = 4) (by decide) (by decide) (@finite25)
    (by decide +kernel) (by intro i hi; omega) n

theorem class121_of_pair (h : PairEstimate) (n : ℕ) :
    (∃ y : ℕ, n.factorial + 121 = y^2) ↔ n = 6 :=
  classify h (c := 121) (fun i => i = 6) (by decide) (by decide) (@finite121)
    (by decide +kernel) (by intro i hi; omega) n

theorem class5041_of_pair (h : PairEstimate) (n : ℕ) :
    (∃ y : ℕ, n.factorial + 5041 = y^2) ↔ False :=
  classify h (c := 5041) (fun _ => False) (by decide) (by decide) (@finite5041)
    (by decide +kernel) (by intro _ hi; exact hi.elim) n

theorem class5184_of_pair (h : PairEstimate) (n : ℕ) :
    (∃ y : ℕ, n.factorial + 5184 = y^2) ↔ False :=
  classify h (c := 5184) (fun _ => False) (by decide) (by decide) (@finite5184)
    (by decide +kernel) (by intro _ hi; exact hi.elim) n

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.class144_of_pair
#print axioms Erdos1108.Spectral.class9_of_pair
#print axioms Erdos1108.Spectral.class25_of_pair
#print axioms Erdos1108.Spectral.class121_of_pair
#print axioms Erdos1108.Spectral.class5041_of_pair
#print axioms Erdos1108.Spectral.class5184_of_pair
