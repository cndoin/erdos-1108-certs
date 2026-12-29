module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq

@[expose] public section
namespace Erdos1108.Spectral

def nodeTable : List (ℕ × ℕ) := [(2,3), (3,3), (5,4), (7,3), (11,4), (13,4)]

/-- Evaluate the remaining digits of a rising factorial polynomial at
a negative integer. The first available multiplier is -j. -/
def evalNode (w : ℕ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, a, _ => a
  | j+1, a, b =>
    let c := b * (-((j+1 : ℕ) : ℤ))
    evalNode w j (if w (j+1) then a+c else a) c

private def nodesOK (M : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, a, _ => !(a % M == 0)
  | j+1, a, b =>
    let c := b * (-((j+1 : ℕ) : ℤ))
    nodesOK M j a c && nodesOK M j (a+c) c

private theorem nodes_spec {M : ℤ} {j : ℕ} {a b : ℤ} (w : ℕ → Bool)
    (hc : nodesOK M j a b = true) : ¬ M ∣ evalNode w j a b := by
  induction j generalizing a b with
  | zero => simpa [nodesOK, evalNode, Int.dvd_iff_emod_eq_zero] using hc
  | succ j ih =>
    rw [nodesOK] at hc
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hc
    rw [evalNode]
    cases w (j+1)
    · exact ih h0
    · exact ih h1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem node_certificate :
    nodeTable.all (fun r => (List.range r.1).all (fun i =>
      nodesOK ((r.1 : ℤ)^(r.2+1)) (i+2) 1 1)) = true := by
  decide +kernel

/-- A complete residue system of negative arguments with bounded
orders at each of the six indicated primes, for every binary word. -/
theorem bounded_node {p d h : ℕ} (hr : (p,d) ∈ nodeTable)
    (hl : 3 ≤ h) (hu : h ≤ p+2) (w : ℕ → Bool) :
    ¬ (p : ℤ)^(d+1) ∣ evalNode w (h-1) 1 1 := by
  have hc := List.all_eq_true.mp node_certificate (p,d) hr
  have ht := List.all_eq_true.mp hc (h-3) (List.mem_range.mpr (by dsimp; omega))
  rw [show h-1 = h-3+2 by omega]
  exact nodes_spec w ht

/-- Eliminating the exponent from a shifted factor kt+1. -/
theorem shifted_elimination {k t B r h : ℤ} (hd : k*t+1 ∣ k*B+r+h) :
    k*t+1 ∣ t*(r+h)-B := by
  rw [show t*(r+h)-B = t*(k*B+r+h) - (k*t+1)*B by ring]
  obtain ⟨z,hz⟩ := hd
  exact ⟨t*z-B, by rw [hz]; ring⟩

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.bounded_node
#print axioms Erdos1108.Spectral.shifted_elimination
