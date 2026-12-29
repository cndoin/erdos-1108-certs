module
public import BivariateTail
import ShiftCore
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1108.Spectral
open Filter Topology Finset

/-- The leading dimension inequality for any positive growth degree. -/
theorem graded_margin {q β : ℝ} {l : ℕ} (hl : 0 < l) (hq : 1 < q*β) :
    ∃ ε : ℝ, 0 < ε ∧ (1+ε)^l-1 < q*((1+β*ε)^l-1) := by
  let f (x : ℝ) := ∑ i ∈ range l, (1+x)^i
  let g (x : ℝ) := q*β*∑ i ∈ range l, (1+β*x)^i
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh : f 0 < g 0 := by
    simpa [f,g] using mul_lt_mul_of_pos_right hq (by positivity : (0:ℝ) < l)
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < g x :=
    (hf.continuousAt.eventually_lt hg.continuousAt hh).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,he⟩ := (hev.and (self_mem_nhdsWithin :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x)).exists
  refine ⟨ε,he,?_⟩
  have hm := mul_lt_mul_of_pos_right hε he
  unfold f g at hm
  have h1 := geom_sum_mul (1+ε) l
  have h2 := geom_sum_mul (1+β*ε) l
  rw [add_sub_cancel_left] at h1 h2
  rw [← h1,← h2]
  convert hm using 1
  ring

/-- Support-to-order implication for any finite collection of factorial variables. -/
theorem graded_order {ι κ : Type} {p : ℤ} {e : ℕ} {m t : ℝ}
    (J : Finset ι) (I : Finset κ) (x : ι → ℤ) (r : ι → ℕ) (R : ι → ℝ)
    (ν : κ → ι → ℕ) (f : κ → ℤ)
    (hx : ∀ i ∈ J, p^(r i) ∣ x i) (hm : 0 ≤ m) (hs : ∀ i ∈ J, R i*m ≤ r i)
    (he : (e:ℝ) ≤ t*m) (hw : ∀ k ∈ I, t ≤ ∑ i ∈ J, R i*ν k i) :
    p^e ∣ ∑ k ∈ I, f k * ∏ i ∈ J, x i ^ ν k i := by
  apply dvd_sum
  intro k hk
  apply dvd_mul_of_dvd_right
  have h : e ≤ ∑ i ∈ J, r i * ν k i := by
    have hh := he.trans (mul_le_mul_of_nonneg_right (hw k hk) hm)
    rw [sum_mul] at hh
    have ht : (e:ℝ) ≤ ∑ i ∈ J, (r i:ℝ)*ν k i := by
      refine hh.trans (sum_le_sum ?_)
      intro i hi
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hs i hi) (Nat.cast_nonneg _)
    exact_mod_cast ht
  apply (pow_dvd_pow p h).trans
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro i hi
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (hx i hi) _

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.graded_margin
#print axioms Erdos1108.Spectral.graded_order
