module
public import CompletionGcd
public import WeightedGcd
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import all ShiftWidth

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

def digitSum (S : Finset ℕ) := ∑ i ∈ S, i.factorial

private theorem digit_small {S : Finset ℕ} {N : ℕ} (hs : S ⊆ Icc 1 N) :
    digitSum S < (N+1).factorial := by
  induction N generalizing S with
  | zero =>
    have he : S = ∅ := by simpa using hs
    simp [digitSum,he]
  | succ N ih =>
    have ht : S.erase (N+1) ⊆ Icc 1 N := by
      intro i hi
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      have := mem_Icc.mp (hs hi')
      exact mem_Icc.mpr (by omega)
    have hh := ih ht
    have hu : digitSum S ≤ digitSum (S.erase (N+1)) + (N+1).factorial := by
      by_cases hh' : N+1 ∈ S
      · exact le_of_eq (sum_erase_add S Nat.factorial hh').symm
      · rw [erase_eq_of_notMem hh']
        omega
    have hb : 2*(N+1).factorial ≤ (N+1+1).factorial := by
      rw [Nat.factorial_succ (N+1)]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem digit_injective {S T : Finset ℕ} {N : ℕ} (hs : S ⊆ Icc 1 N) (ht : T ⊆ Icc 1 N)
    (he : digitSum S = digitSum T) : S = T := by
  induction N generalizing S T with
  | zero =>
    have hs' : S = ∅ := by simpa using hs
    have ht' : T = ∅ := by simpa using ht
    exact hs'.trans ht'.symm
  | succ N ih =>
    have part (A : Finset ℕ) (ha : A ⊆ Icc 1 (N+1)) :
        A.erase (N+1) ⊆ Icc 1 N ∧
        digitSum A = digitSum (A.erase (N+1)) + if N+1 ∈ A then (N+1).factorial else 0 := by
      constructor
      · intro i hi
        obtain ⟨hne,hi'⟩ := mem_erase.mp hi
        have := mem_Icc.mp (ha hi')
        exact mem_Icc.mpr (by omega)
      · split
        · rename_i hx
          exact (sum_erase_add A Nat.factorial hx).symm
        · rename_i hx
          rw [erase_eq_of_notMem hx,add_zero]
    obtain ⟨hs',hs1⟩ := part S hs
    obtain ⟨ht',ht1⟩ := part T ht
    have hlu := digit_small hs'
    have hlv := digit_small ht'
    have hmem : N+1 ∈ S ↔ N+1 ∈ T := by
      rw [hs1,ht1] at he
      constructor
      · intro a
        by_contra b
        rw [ite_eq_left a, ite_eq_right b, add_zero] at he
        exact (not_lt_of_ge ((Nat.le_add_left _ _).trans he.le) hlv)
      · intro b
        by_contra a
        rw [ite_eq_right a, ite_eq_left b, add_zero] at he
        exact (not_lt_of_ge ((Nat.le_add_left _ _).trans he.ge) hlu)
    have ha := ih hs' ht' (by simp only [hmem] at hs1; omega)
    ext i
    by_cases hx : i = N+1
    · subst i; exact hmem
    · simpa [hx] using (show i ∈ S.erase (N+1) ↔ i ∈ T.erase (N+1) by rw [ha])

private theorem restrict_digits (S : Finset ℕ) (n j : ℕ) :
    digitSum (S.filter (· ≤ j) |>.filter (· ≤ n)) + digitSum (S ∩ Ioc j n) ≡
      digitSum S [MOD (n+1).factorial] := by
  have he : digitSum (S.filter (· ≤ j) |>.filter (· ≤ n)) + digitSum (S ∩ Ioc j n) =
      digitSum (S.filter (· ≤ n)) := by
    have h1 : (S.filter (· ≤ j) |>.filter (· ≤ n)) = ((S.filter (· ≤ n)).filter (· ≤ j)) := by
      ext; simp [and_left_comm,and_comm]
    have h2 : S ∩ Ioc j n = ((S.filter (· ≤ n)).filter (fun i => ¬i ≤ j)) := by
      ext; simp [and_assoc,and_left_comm,and_comm]
    rw [h1,h2]
    exact sum_filter_add_sum_filter_not _ _ Nat.factorial
  rw [he]
  have hd : (n+1).factorial ∣ digitSum (S.filter (fun i => ¬i ≤ n)) :=
    dvd_sum (fun i hi => Nat.factorial_dvd_factorial (Nat.lt_of_not_ge (mem_filter.mp hi).2))
  have hx : digitSum (S.filter (· ≤ n)) + digitSum (S.filter (fun i => ¬i ≤ n)) =
      digitSum S := sum_filter_add_sum_filter_not _ _ _
  rw [← hx]
  simpa using (hd.modEq_zero_nat.add_left (digitSum (S.filter (· ≤ n)))).symm


private theorem low_part {N j n d : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 N) (hj : j ≤ N) (hd : 0 < d)
    (hb : 0 < j → 2*N^j < d) :
    digitSum (S.filter (· ≤ j) |>.filter (· ≤ n)) < d := by
  by_cases he : j = 0
  · have hem : (S.filter (· ≤ j) |>.filter (· ≤ n)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hi).1
      have := mem_Icc.mp (hs h1)
      omega
    simpa [hem,digitSum] using hd
  have hsub : (S.filter (· ≤ j) |>.filter (· ≤ n)) ⊆ range (j+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (mem_filter.mp hi).1).2)
  calc
    _ ≤ ∑ i ∈ range (j+1), i.factorial := sum_le_sum_of_subset hsub
    _ ≤ 2*j.factorial := factorial_series (by omega)
    _ ≤ 2*N^j := Nat.mul_le_mul_left _ ((Nat.factorial_le_pow j).trans
      (Nat.pow_le_pow_left hj j))
    _ < d := hb (by omega)

private theorem window_code {N n j d : ℕ} {F : Finset (Finset ℕ)}
    (hs : ∀ S ∈ F, S ⊆ Icc 1 N) (hj : j ≤ N)
    (hinj : ∀ S ∈ F, ∀ T ∈ F, digitSum S ≡ digitSum T [MOD (n+1).factorial] → S = T)
    (hd : 0 < d) (hdn : d ∣ n.factorial)
    (hc : ∀ S ∈ F, d ∣ digitSum S) (hb : 0 < j → 2*N^j < d) :
    F.card ≤ 2^(n-j) := by
  have hd' := hdn.trans (Nat.factorial_dvd_factorial (Nat.le_succ n))
  have h : F.card ≤ (Ioc j n).powerset.card := by
    refine card_le_card_of_injOn (fun S => S ∩ Ioc j n)
      (fun S _ => mem_powerset.mpr inter_subset_right) ?_
    intro S hS T hT he
    have h1 := restrict_digits S n j
    have h2 := restrict_digits T n j
    change S ∩ Ioc j n = T ∩ Ioc j n at he
    rw [he] at h1
    have hl := Nat.ModEq.add_right_cancel' (digitSum (T ∩ Ioc j n))
      (((h1.of_dvd hd').trans (hc S hS).modEq_zero_nat).trans
        ((h2.of_dvd hd').trans (hc T hT).modEq_zero_nat).symm)
    have heq := hl.eq_of_lt_of_lt (low_part (n:=n) (hs S hS) hj hd hb)
      (low_part (n:=n) (hs T hT) hj hd hb)
    rw [heq] at h1
    exact hinj S hS T hT (h1.symm.trans h2)
  simpa only [card_powerset,Nat.card_Ioc] using h


private theorem count_group {N K D : ℕ} {H : ℕ → Prop} {F : Finset (Finset ℕ)}
    (hn : 2000 ≤ N) (hs : ∀ S ∈ F, S ⊆ Icc 1 N)
    (hp : ∀ S ∈ F, 0 < digitSum S ∧ H (digitSum S))
    (hwnd : ∀ {n U V : ℕ}, 1 ≤ n → n ≤ N → 0 < U → U < V → V ≤ 2*N.factorial →
      U ≡ V [MOD n.factorial] → H U → H V → K < n → 2*N^(n-K) < Nat.gcd U n.factorial)
    (hg : ∀ S ∈ F, Nat.gcd (digitSum S) N.factorial = D) :
    F.card ≤ 2^K := by
  classical
  let P (n : ℕ) := ∀ S ∈ F, ∀ T ∈ F, digitSum S ≡ digitSum T [MOD (n+1).factorial] → S = T
  have hpN : P N := fun S hS T hT he => digit_injective (hs S hS) (hs T hT)
    (he.eq_of_lt_of_lt (digit_small (hs S hS)) (digit_small (hs T hT)))
  have hex : ∃ n, P n := ⟨N,hpN⟩
  let n := Nat.find hex
  have hnN : n ≤ N := Nat.find_min' hex hpN
  have hinj : P n := Nat.find_spec hex
  by_cases hkn : K < n
  · have hh : ¬ P (n-1) := Nat.find_min hex (show n-1 < n by omega)
    unfold P at hh
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hh
    push Not at hh
    obtain ⟨S,hS,T,hT,he,hne⟩ := hh
    have order : ∃ A ∈ F, ∃ B ∈ F, digitSum A < digitSum B ∧
        digitSum A ≡ digitSum B [MOD n.factorial] := by
      rcases lt_trichotomy (digitSum S) (digitSum T) with h | h | h
      · exact ⟨S,hS,T,hT,h,he⟩
      · exact (hne (digit_injective (hs S hS) (hs T hT) h)).elim
      · exact ⟨T,hT,S,hS,h,he.symm⟩
    obtain ⟨A,hA,B,hB,hab,hmod⟩ := order
    have hub : digitSum B ≤ 2*N.factorial := by
      have hsub : B ⊆ range (N+1) :=
        fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hs B hB hi)).2)
      exact (sum_le_sum_of_subset (f:=Nat.factorial) hsub).trans (factorial_series (by omega))
    have hw := hwnd (by omega) hnN (hp A hA).1 hab hub hmod
      (hp A hA).2 (hp B hB).2 hkn
    let d := Nat.gcd (digitSum A) n.factorial
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (hp A hA).1
    have hd' : d ∣ n.factorial := Nat.gcd_dvd_right _ _
    have hdD : d ∣ D := by
      rw [← hg A hA]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (hd'.trans (Nat.factorial_dvd_factorial hnN))
    have hc : ∀ X ∈ F, d ∣ digitSum X := by
      intro X hX
      rw [← hg X hX] at hdD
      exact hdD.trans (Nat.gcd_dvd_left _ _)
    have hb := window_code (j:=n-K) hs (by omega) hinj hd hd' hc (fun _ => hw)
    rwa [show n-(n-K) = K by omega] at hb
  · have hb := window_code (j:=0) hs (by omega) hinj (by decide : 0 < (1:ℕ))
      (one_dvd _) (fun _ _ => one_dvd _) (by omega)
    exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))


private theorem count_from_window {N K : ℕ} {H : ℕ → Prop} {F : Finset (Finset ℕ)}
    (hn : 2000 ≤ N) (hs : ∀ S ∈ F, S ⊆ Icc 1 N)
    (hp : ∀ S ∈ F, 0 < digitSum S ∧ H (digitSum S))
    (hwnd : ∀ {n U V : ℕ}, 1 ≤ n → n ≤ N → 0 < U → U < V → V ≤ 2*N.factorial →
      U ≡ V [MOD n.factorial] → H U → H V → K < n → 2*N^(n-K) < Nat.gcd U n.factorial) :
    F.card ≤ N.factorial.divisors.card * 2^K := by
  let G (S : Finset ℕ) := Nat.gcd (digitSum S) N.factorial
  have hm : Set.MapsTo G (↑F) (↑N.factorial.divisors) :=
    fun S _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,Nat.factorial_ne_zero N⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ N.factorial.divisors, 2^K := by
      apply sum_le_sum
      intro D _
      exact count_group (D:=D) (H:=H) hn (fun S hS => hs S (mem_filter.mp hS).1)
        (fun S hS => hp S (mem_filter.mp hS).1) hwnd (fun _ hS => (mem_filter.mp hS).2)
    _ = _ := by simp

/-- All subset sizes at once. Weight L only covers order-two primes above N,
since the first prime-order hypothesis rules out order one there. -/
theorem completion_count {N K : ℕ} {L : ℝ} {F : Finset (Finset ℕ)}
    (hn : 2000 ≤ N) (hk : 898*N*log N + 966*N + 648*L ≤ 921*K*log N)
    (hs : ∀ S ∈ F, S ⊆ Icc 1 N)
    (hp : ∀ S ∈ F, 0 < digitSum S ∧ LargeFull N 1 2 (digitSum S) ∧
      log (lowOrders N 3 (digitSum S)) ≤ L) :
    F.card ≤ N.factorial.divisors.card * 2^K := by
  refine count_from_window (H:=fun U => LargeFull N 1 2 U ∧ log (lowOrders N 3 U) ≤ L)
    hn hs hp ?_
  intro n U V h1 hnN hu hlt hv hd hU hV hkn
  exact completion_window hn h1 hnN hu hlt hv hd hU.1 hV.2 hk hkn

/-- Allow both simple and double prime factors above N, weighted at 7/2
and 1 respectively. No restriction on the number of factorials. -/
theorem weighted_count {N K : ℕ} {L : ℝ} {F : Finset (Finset ℕ)}
    (hn : 2000 ≤ N) (hk : 648*N*log N + 966*N + 250*L ≤ 671*K*log N)
    (hs : ∀ S ∈ F, S ⊆ Icc 1 N)
    (hp : ∀ S ∈ F, 0 < digitSum S ∧ orderCost N (digitSum S) ≤ L) :
    F.card ≤ N.factorial.divisors.card * 2^K := by
  refine count_from_window (H:=fun U => orderCost N U ≤ L) hn hs hp ?_
  intro n U V h1 hnN hu hlt hv hd hU hV hkn
  exact weighted_window hn h1 hnN hu hlt hv hd hU hV hk hkn

/-- No local conditions are needed at primes up to N. -/
theorem three_full_count {N K : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2000 ≤ N) (hk : 898*N*log N + 966*N ≤ 921*K*log N)
    (hs : ∀ S ∈ F, S ⊆ Icc 1 N)
    (hp : ∀ S ∈ F, S.Nonempty ∧ LargeFull N 1 3 (digitSum S)) :
    F.card ≤ N.factorial.divisors.card * 2^K := by
  apply completion_count (L:=0) hn (by simpa using hk) hs
  intro S hS
  obtain ⟨hne,h3⟩ := hp S hS
  have hpos : 0 < digitSum S := sum_pos (fun i _ => Nat.factorial_pos i) hne
  refine ⟨hpos,fun p hq hr ht hu => le_trans (by decide : 2 ≤ 3) (h3 p hq hr ht hu),?_⟩
  have hem : ((digitSum S).primeFactors.filter
      (fun p => N < p ∧ (digitSum S).factorization p < 3)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨h1,h2,h4⟩ := mem_filter.mp h
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp h1
    exact (not_lt_of_ge (h3 p hq h2 hq.not_dvd_one hd) h4)
  simp [lowOrders,hem]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.digit_injective
#print axioms Erdos1108.Spectral.completion_count
#print axioms Erdos1108.Spectral.three_full_count
#print axioms Erdos1108.Spectral.weighted_count
