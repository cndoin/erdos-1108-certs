import Mathlib
import Erdos1108Certs.Core

/-!
# Erdős #1108 — residue-based prefix pruning

`Erdos1108Certs.SquarePruning`

## The pruning principle

Fix a modulus `M` and a prefix `P`. Every `n ≥ d` has `M ∣ n!` whenever `M ∣ d!`, because `d!`
divides `n!`. So `factSum (P ∪ Q) ≡ factSum P (mod M)` whenever every `n ∈ Q` is at least `d`.

Hence if `factSum P` is **not** a quadratic residue mod `M`, no extension of `P` can ever be a
perfect square — regardless of how long the suffix grows. This turns an unbounded search into a
finite prefix tree: a node dies the moment its residue is not a square.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **`M ∣ n!` for every `n ≥ d` when `M ∣ d!`.** -/
theorem dvd_factorial_of_dvd_factorial_of_le {M d n : ℕ} (hM : M ∣ d.factorial) (hdn : d ≤ n) :
    M ∣ n.factorial :=
  dvd_trans hM (Nat.factorial_dvd_factorial hdn)

/-- **The suffix sum is a multiple of `M`.** -/
theorem dvd_sum_factorial_of_le {Q : Finset ℕ} {M d : ℕ} (hM : M ∣ d.factorial)
    (hQ : ∀ n ∈ Q, d ≤ n) : M ∣ ∑ n ∈ Q, n.factorial :=
  Finset.dvd_sum (fun n hn => dvd_factorial_of_dvd_factorial_of_le hM (hQ n hn))

/-- **The square-pruning lemma.**

If `M ∣ d!`, every `n ∈ Q` is at least `d`, and no `x < M` squares to `factSum P` modulo `M`,
then `factSum (P ∪ Q)` is never a perfect square — for a suffix of any length. -/
theorem not_sq_of_mod_ne {P Q : Finset ℕ} {M d : ℕ}
    (hdisj : Disjoint P Q) (hM : M ∣ d.factorial) (hQ : ∀ n ∈ Q, d ≤ n)
    (hMpos : 0 < M)
    (hres : ∀ x, x < M → (x * x) % M ≠ (factSum P) % M) :
    ¬ ∃ y, y ^ 2 = factSum (P ∪ Q) := by
  rintro ⟨y, hy⟩
  have hsplit : factSum (P ∪ Q) = factSum P + ∑ n ∈ Q, n.factorial := by
    rw [factSum, Finset.sum_union hdisj]
    rfl
  obtain ⟨k, hk⟩ := dvd_sum_factorial_of_le hM hQ
  have hval : factSum (P ∪ Q) = factSum P + M * k := by
    rw [hsplit, hk, Nat.mul_comm]
  -- `y ^ 2 ≡ factSum P (mod M)`
  have hy2 : y * y = factSum P + M * k := by rw [← pow_two, hy, hval]
  have hcong : (y * y) % M = (factSum P) % M := by
    rw [hy2, Nat.add_mul_mod_self_left]
  refine hres (y % M) (Nat.mod_lt _ hMpos) ?_
  calc (y % M * (y % M)) % M = (y * y) % M := by
        rw [← Nat.mul_mod]
    _ = (factSum P) % M := hcong

end Erdos1108
