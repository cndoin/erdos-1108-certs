import Erdos1108Certs.Core
import Erdos1108Certs.PowerfulReduction
import Erdos1108Certs.InfiniteFamilies
import Erdos1108Certs.GeneralPowerLocking
import Erdos1108Certs.TwoAdicDensity
import Erdos1108Certs.EffectiveTwoThree
import Erdos1108Certs.FiniteClassification
import Erdos1108Certs.LockedExclusions
import Erdos1108Certs.Classification8
import Erdos1108Certs.PositiveCases8
import Erdos1108Certs.ValuationObstructions8
import Erdos1108Certs.Closure8
import Erdos1108Certs.Closure8Full
import Erdos1108Certs.SquarePruning
import Erdos1108Certs.SquareClassification15
import Erdos1108Certs.SquareClosure15
import Erdos1108Certs.SquareClosure15Full
import Erdos1108Certs.PowerfulClassification10
import Erdos1108Certs.PowerfulClosure10
import Erdos1108Certs.PowerfulClosure12
import Erdos1108Certs.ShiftedTails
import Erdos1108Certs.ABCBoundary
import Erdos1108Certs.AnalyticBridge
import Erdos1108Certs.PrefixLocking
import Erdos1108Certs.CubeTailClosure
import Erdos1108Certs.GeneralREffective
import Erdos1108Certs.TwoLargePrimeDensity
import Erdos1108Certs.TwoScaleDensityOne
import Erdos1108Certs.CongruenceObstructions

/-!
# Erdős #1108 certificates

Aggregate root for the `Erdos1108Certs` library: seventeen modules, four complete bidirectional
classifications, and two infinite excluded families. Every statement here is proved outright —
there is no proof hole anywhere, no kernel-bypassing evaluation tactic, and only the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) throughout.

## Foundations

* `Core` — `IsFull`, `IsPowerful`, `FactorialSums`, `factSum`, and the valuation-locking lemmas,
  including the pivot `pow_dvd_add_and_not_of_exact` and the exclusion
  `not_powerful_of_factorization_eq_one`;
* `InfiniteFamilies` — two infinite excluded families:
  `m = 2p - 1` (never powerful, never a `k`-th power),
  and `m = 2tp - 1` (never a square, for `p > 2t`). At minimum index `q - 1` for prime `q`,
  the locked valuation is zero. For example, `4! + 5! = 144 = 12^2`;
* `LockedExclusions` — the criterion `v_p(m!) = 1 ↔ p ≤ m < 2p`, the theorem that valuation-one locking
  excludes exactly the `2p - 1` family, and the bridge from `p ∣ n ∧ ¬ p ^ 2 ∣ n` to
  `v_p(n) = 1`.

## The `8!` powerful classification

* `Classification8` — reusable powerfulness lemmas for prime-power factorisations;
* `PositiveCases8` — all twenty powerful subsets of `{1, …, 8}`;
* `ValuationObstructions8` — a valuation-`1` prime for each of the other 235;
* `Closure8` — the witness half;
* `Closure8Full` — **the top-level bidirectional powerful classification at `8!`**,
  `powerful_iff_mem_powerfulSets8Full`.

## Prefix pruning

* `SquarePruning` — residues and frozen valuations: a prefix whose sum is not a square residue
  modulo some `M ∣ (d - 1)!`, or whose odd valuation is already frozen, can never extend to a
  square **at any length**. This is what keeps the trees small.
* `SquareClassification15` — the complete square classification at `15!`, including the largest
  known solution `1183893 ^ 2`;
* `SquareClosure15` — the witness half;
* `SquareClosure15Full` — **the top-level bidirectional square classification at `15!`**,
  `square_iff_mem_squares15Full`.

## The powerful classification at `10!` and `12!`

* `PowerfulClassification10` — the pruned enumeration at `10!`;
* `PowerfulClosure10` — **the bidirectional powerful classification at `10!`**,
  `powerful_iff_mem_powerfulSets10Full`;
* `PowerfulClosure12` — **the bidirectional powerful classification at `12!`**,
  `powerful_iff_mem_powerfulSets12Full`.

The `10!` and `12!` closures are proved in sixteen residue shards `S.sum % 16`, because
`IsPowerful` quantifies over `Nat.primeFactors` and therefore has no `Decidable` instance: no
`decide` can evaluate it directly, so each shard first decides a purely combinatorial split and
then discharges its own witnesses. A single lemma with a thousand-way case split does not
elaborate.

Indices are positive, and the classifications cover nonempty finite subsets.
-/
