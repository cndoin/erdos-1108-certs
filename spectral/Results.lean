module
public import Cluster
public import ShiftFinite
import ShiftHeight
import PowerBook
public import SmallCardinality
public import RootCutoff
public import IntegralTop
public import TopCoefficient
public import DegreeGrid
public import EndpointGrid
public import PowerBands
public import OuterEdges
public import ResidueRadical
public import PrimitiveDegree
public import RowAvoidance
public import TieBudget
public import CutRoot
public import ThinPair
public import Cofactor
public import ClusterGrid
public import FreshSimple
public import OffsetLock
public import BranchOrder
public import MinimumTwo
public import OffsetDivisor
public import OddPairs
public import PrefixList
public import SparseCode
public import Template
public import ModulusSimple
public import NextOrder
public import ColumnSums
public import CommonPower
public import SmallScale
public import Crossing
public import Nodes
public import InnerOrder
public import MomentEvent
public import OrderPatterns
public import SplitPrimes
public import CutBudget
public import CutThreshold
public import Balance
public import MixedCut
public import RootCut
public import LowOrders
public import CompletionCount
import Solution

@[expose] public section
namespace Erdos1108.Spectral
open Real

theorem arbitrary_shift {n c Q w : ℕ} (hn : 1000000 ≤ n)
    (hc : 0 < c) (hq : 0 < Q) (hw : 0 < w) (hp : Covers w (n.factorial*Q+c)) :
    (0.092 * log n - 3.69) * n < 2.5 * log Q + 2 * log c + 1.5 * log w :=
  arbitrary_shift_of_global brocard_global hn hc hq hw hp

theorem powerful_shift {n c : ℕ} (hn : 1000000 ≤ n) (hc : 0 < c)
    (hp : ∀ p ∈ (n.factorial+c).primeFactors, p^2 ∣ n.factorial+c) :
    (0.046 * log n - 1.845) * n < log c := by
  have hh : Covers 1 (n.factorial*1+c) := by
    rw [mul_one]
    exact fun p h => Or.inl (hp p h)
  have hb := arbitrary_shift hn hc (by decide : 0 < 1) (by decide) hh
  rw [Nat.cast_one, log_one] at hb
  linarith only [hb]

theorem pair_estimate : PairEstimate := pair_of_global brocard_global
theorem powerful_estimate : PowerfulEstimate := powerful_of_global brocard_global

theorem square_cutoff {n c y : ℕ} (hc : 0 < c) (he : n.factorial+c = y^2) :
    n < 1000000 ∨ n < 3*c+8 :=
  cutoff_of_pair pair_estimate hc he

theorem powerful_cutoff {n c : ℕ} (hc : 0 < c)
    (hp : ∀ p ∈ (n.factorial+c).primeFactors, p^2 ∣ n.factorial+c) :
    n < 10^18 ∨ n < 3*c+8 :=
  powerful_cutoff_of_estimate powerful_estimate hc (fun p hpr hd =>
    hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩))

theorem powerful_indices {c : ℕ} (hc : 0 < c) :
    Set.Finite {n : ℕ | ∀ p ∈ (n.factorial+c).primeFactors, p^2 ∣ n.factorial+c} :=
  powerful_indices_of_estimate powerful_estimate hc

theorem square_cluster (C : ℕ) :
    (clusterValues C 109 (fun v => ∃ y : ℕ, v = y^2)).Finite :=
  square_cluster_of_pair pair_estimate C

theorem powerful_cluster (C : ℕ) :
    (clusterValues C 103 (fun v => ∀ p ∈ v.primeFactors, p^2 ∣ v)).Finite :=
  powerful_cluster_of_estimate powerful_estimate C

theorem square_gap {n N c y : ℕ} {S : Finset ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hs : 3*c+8 ≤ n)
    (hne : S.Nonempty) (hr : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (he : (∑ i ∈ S, i.factorial)+c = y^2) :
    10001*n < 10000*N ∧ (170 ≤ log n → 109*n < 100*N) :=
  gaps_of_pair pair_estimate hn hc hs hne hr he

theorem powerful_gap {n N c : ℕ} {S : Finset ℕ}
    (hn : 10^18 ≤ n) (hc : 0 < c) (hs : 3*c+8 ≤ n)
    (hne : S.Nonempty) (hr : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (hp : ∀ p ∈ ((∑ i ∈ S, i.factorial)+c).primeFactors, p^2 ∣ (∑ i ∈ S, i.factorial)+c) :
    1001*n < 1000*N ∧ (220 ≤ log n → 103*n < 100*N) :=
  power_gaps_of_estimate powerful_estimate hn hc hs hne hr hp

theorem class1 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 1 = y^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  _root_.erdos_398 n

theorem class144 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 144 = y^2) ↔ n = 7 :=
  class144_of_pair pair_estimate n

theorem class9 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 9 = y^2) ↔ n = 6 :=
  class9_of_pair pair_estimate n

theorem class25 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 25 = y^2) ↔ n = 4 :=
  class25_of_pair pair_estimate n

theorem class121 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 121 = y^2) ↔ n = 6 :=
  class121_of_pair pair_estimate n

theorem class5041 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 5041 = y^2) ↔ False :=
  class5041_of_pair pair_estimate n

theorem class5184 (n : ℕ) :
    (∃ y : ℕ, n.factorial + 5184 = y^2) ↔ False :=
  class5184_of_pair pair_estimate n

theorem four_five_tail (n : ℕ) :
    (∃ y : ℕ, Nat.factorial 4 + Nat.factorial 5 + n.factorial = y^2) ↔ n = 7 := by
  rw [show Nat.factorial 4 + Nat.factorial 5 = 144 by decide, Nat.add_comm 144]
  exact class144 n

end Erdos1108.Spectral
#print axioms Erdos398.erdos_398
#print axioms brocard_global
#print axioms Erdos1108.Spectral.pair_estimate
#print axioms Erdos1108.Spectral.powerful_estimate
#print axioms Erdos1108.Spectral.square_cutoff
#print axioms Erdos1108.Spectral.powerful_cutoff
#print axioms Erdos1108.Spectral.powerful_indices
#print axioms Erdos1108.Spectral.square_cluster
#print axioms Erdos1108.Spectral.powerful_cluster
#print axioms Erdos1108.Spectral.square_gap
#print axioms Erdos1108.Spectral.powerful_gap
#print axioms Erdos1108.Spectral.class1
#print axioms Erdos1108.Spectral.class144
#print axioms Erdos1108.Spectral.class9
#print axioms Erdos1108.Spectral.class25
#print axioms Erdos1108.Spectral.class121
#print axioms Erdos1108.Spectral.class5041
#print axioms Erdos1108.Spectral.class5184
#print axioms Erdos1108.Spectral.four_five_tail
#print axioms Erdos1108.Spectral.arbitrary_shift
#print axioms Erdos1108.Spectral.powerful_shift
#print axioms Erdos1108.Spectral.cut_bound
#print axioms Erdos1108.Spectral.cut_gap
#print axioms Erdos1108.Spectral.penultimate_gap
#print axioms Erdos1108.Spectral.cube_square_scale
#print axioms Erdos1108.Spectral.square_root_cutoff
#print axioms Erdos1108.Spectral.prefix_table_cutoff
#print axioms Erdos1108.Spectral.penultimate_effective
#print axioms Erdos1108.Spectral.two_small_min
#print axioms Erdos1108.Spectral.three_small_min
#print axioms Erdos1108.Spectral.tail_contact
#print axioms Erdos1108.Spectral.tail_degree
#print axioms Erdos1108.Spectral.root_shift
#print axioms Erdos1108.Spectral.root_cut
#print axioms Erdos1108.Spectral.root_penultimate
#print axioms Erdos1108.Spectral.weighted_truncated_height
#print axioms Erdos1108.Spectral.truncated_height
#print axioms Erdos1108.Spectral.joint_factor
#print axioms Erdos1108.Spectral.joint_gap
#print axioms Erdos1108.Spectral.joint_gap_set
#print axioms Erdos1108.Spectral.high_power_gaps
#print axioms Erdos1108.Spectral.joint_span
#print axioms Erdos1108.Spectral.lowOrders_full
#print axioms Erdos1108.Spectral.powerful_prefix_weight
#print axioms Erdos1108.Spectral.full_prefix_weight
#print axioms Erdos1108.Spectral.power_prefix_weight
#print axioms Erdos1108.Spectral.supported_pair
#print axioms Erdos1108.Spectral.completion_gap
#print axioms Erdos1108.Spectral.completion_unique
#print axioms Erdos1108.Spectral.completion_gcd
#print axioms Erdos1108.Spectral.completion_window
#print axioms Erdos1108.Spectral.digit_injective
#print axioms Erdos1108.Spectral.completion_count
#print axioms Erdos1108.Spectral.three_full_count
#print axioms Erdos1108.Spectral.weighted_pair
#print axioms Erdos1108.Spectral.weighted_gcd
#print axioms Erdos1108.Spectral.weighted_window
#print axioms Erdos1108.Spectral.weighted_count
#print axioms Erdos1108.Spectral.bivariate_budget
#print axioms Erdos1108.Spectral.bivariate_order
#print axioms Erdos1108.Spectral.bivariate_lift
#print axioms Erdos1108.Spectral.graded_margin
#print axioms Erdos1108.Spectral.graded_order
#print axioms Erdos1108.Spectral.slow_ratio_budget
#print axioms Erdos1108.Spectral.projection_orders
#print axioms Erdos1108.Spectral.power_range_budget
#print axioms Erdos1108.Spectral.floor_alternative
#print axioms Erdos1108.Spectral.separate_orders
#print axioms Erdos1108.Spectral.integral_top
#print axioms Erdos1108.Spectral.trinomial_obstruction
#print axioms Erdos1108.Spectral.top_coefficient
#print axioms Erdos1108.Spectral.split_degrees
#print axioms Erdos1108.Spectral.separated_identity
#print axioms Erdos1108.Spectral.degree_grid
#print axioms Erdos1108.Spectral.endpoint_gap
#print axioms Erdos1108.Spectral.endpoint_slopes
#print axioms Erdos1108.Spectral.crossing_prime
#print axioms Erdos1108.Spectral.crossing_product
#print axioms Erdos1108.Spectral.power_band
#print axioms Erdos1108.Spectral.primitive_edge
#print axioms Erdos1108.Spectral.odd_edge
#print axioms Erdos1108.Spectral.edge_width
#print axioms Erdos1108.Spectral.mixed_multiple
#print axioms Erdos1108.Spectral.residue_radical
#print axioms Erdos1108.Spectral.residue_forced
#print axioms Erdos1108.Spectral.repeated_lead
#print axioms Erdos1108.Spectral.simple_degree
#print axioms Erdos1108.Spectral.vertex_product
#print axioms Erdos1108.Spectral.hull_removal
#print axioms Erdos1108.Spectral.avoid_row
#print axioms Erdos1108.Spectral.unique_lowest
#print axioms Erdos1108.Spectral.steeper_loses
#print axioms Erdos1108.Spectral.tie_budget
#print axioms Erdos1108.Spectral.normalized_cut_root
#print axioms Erdos1108.Spectral.thin_first_pair
#print axioms Erdos1108.Spectral.thin_second_pair
#print axioms Erdos1108.Spectral.thin_third_pair
#print axioms Erdos1108.Spectral.cofactor_count
#print axioms Erdos1108.Spectral.cofactor_triangle
#print axioms Erdos1108.Spectral.tail_missing_divisor
#print axioms Erdos1108.Spectral.cluster_grid
#print axioms Erdos1108.Spectral.cluster_words
#print axioms Erdos1108.Spectral.fresh_square
#print axioms Erdos1108.Spectral.fresh_scale
#print axioms Erdos1108.Spectral.offset_lock
#print axioms Erdos1108.Spectral.offset_exponent
#print axioms Erdos1108.Spectral.branch_return
#print axioms Erdos1108.Spectral.branch_stable
#print axioms Erdos1108.Spectral.minimum_two_order
#print axioms Erdos1108.Spectral.minimum_two_power
#print axioms Erdos1108.Spectral.minimum_two_sharp
#print axioms Erdos1108.Spectral.offset_divisor
#print axioms Erdos1108.Spectral.offset_divisor_count
#print axioms Erdos1108.Spectral.odd_pair_order
#print axioms Erdos1108.Spectral.odd_pair_power
#print axioms Erdos1108.Spectral.odd_pair_sharp
#print axioms Erdos1108.Spectral.integral_coverage
#print axioms Erdos1108.Spectral.prefix_list
#print axioms Erdos1108.Spectral.sparse_delete
#print axioms Erdos1108.Spectral.sparse_weight
#print axioms Erdos1108.Spectral.template_prime
#print axioms Erdos1108.Spectral.template_starts
#print axioms Erdos1108.Spectral.reduced_radical
#print axioms Erdos1108.Spectral.modulus_simple
#print axioms Erdos1108.Spectral.full_next
#print axioms Erdos1108.Spectral.power_next
#print axioms Erdos1108.Spectral.multiplier_dvd
#print axioms Erdos1108.Spectral.completed_radical
#print axioms Erdos1108.Spectral.column_count
#print axioms Erdos1108.Spectral.comparable_terms
#print axioms Erdos1108.Spectral.common_completion
#print axioms Erdos1108.Spectral.common_power
#print axioms Erdos1108.Spectral.avoid_signed_sums
#print axioms Erdos1108.Spectral.affine_diameter
#print axioms Erdos1108.Spectral.falling_correction
#print axioms Erdos1108.Spectral.legendre_compare
#print axioms Erdos1108.Spectral.unique_crossing
#print axioms Erdos1108.Spectral.crossing_divisor
#print axioms Erdos1108.Spectral.bounded_node
#print axioms Erdos1108.Spectral.shifted_elimination
#print axioms Erdos1108.Spectral.strip_quotient
#print axioms Erdos1108.Spectral.order_level
#print axioms Erdos1108.Spectral.inner_residue
#print axioms Erdos1108.Spectral.moment_event
#print axioms Erdos1108.Spectral.ternary_cost
#print axioms Erdos1108.Spectral.locked_valuation
#print axioms Erdos1108.Spectral.pattern_escape
#print axioms Erdos1108.Spectral.pattern_product
#print axioms Erdos1108.Spectral.fresh_excluded
#print axioms Erdos1108.Spectral.fresh_cut_product
#print axioms Erdos1108.Spectral.cut_radical
#print axioms Erdos1108.Spectral.cut_cost
#print axioms Erdos1108.Spectral.cut_threshold
#print axioms Erdos1108.Spectral.bare_cost
#print axioms Erdos1108.Spectral.bare_threshold
#print axioms Erdos1108.Spectral.full_balance
#print axioms Erdos1108.Spectral.power_balance
#print axioms Erdos1108.Spectral.full_coefficient
#print axioms Erdos1108.Spectral.power_coefficient
#print axioms Erdos1108.Spectral.four_upper_cost
#print axioms Erdos1108.Spectral.five_total_cost
#print axioms Erdos1108.Spectral.cube_total_cost
#print axioms Erdos1108.Spectral.cube_upper_cost
#print axioms Erdos1108.Spectral.mixed_coefficients
