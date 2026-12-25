module

public import SquareFold.WeightTrial

/-! Bisect the weight one X site at a time. A site can increase
the weight by at most two, even after regrouping. -/
@[expose] public section
namespace SquareFold.Units.Arc

variable {s A B : Finset ℤ} {p v : ℤ}

theorem pieces (d : Disjoint A B) (eq : A ∪ B = s) : count s ≤ count A + count B := by
  have sub : A ⊆ s := eq ▸ Finset.subset_union_left
  have sub' : B ⊆ s := eq ▸ Finset.subset_union_right
  have dis : Disjoint (pairs A) (pairs B) :=
    Finset.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp d (start a) (start b)
  have site (x : ℤ) (m : x ∈ pairs A ∪ pairs B) : x ∈ s ∧ x+2 ∈ s := by
    rcases Finset.mem_union.mp m with h|h
    · exact ⟨sub (start h),sub (finish h)⟩
    exact ⟨sub' (start h),sub' (finish h)⟩
  have sep (x : ℤ) (m : x ∈ pairs A ∪ pairs B) : x+2 ∉ pairs A ∪ pairs B := by
    intro n
    rcases Finset.mem_union.mp m with a|b <;> rcases Finset.mem_union.mp n with i|j
    · exact apart a i
    · exact Finset.disjoint_left.mp d (finish a) (start j)
    · exact Finset.disjoint_left.mp d (start i) (finish b)
    exact apart b j
  have le : (pairs A ∪ pairs B).card ≤ (pairs s).card := by
    apply Finset.card_le_card_of_injOn (fun x => if x ∈ pairs s then x else x+2)
    · intro x m
      change (if x ∈ pairs s then x else x+2) ∈ pairs s
      split
      · assumption
      rename_i no
      exact by_contra fun h => no ((criterion _ _).mpr ⟨(site x m).1,(site x m).2,h⟩)
    intro x a y b e
    have n : x+2 ≠ y := fun k => sep x a (k ▸ b)
    have n' : y+2 ≠ x := fun k => sep y b (k ▸ a)
    dsimp only at e
    split_ifs at e <;> omega
  rw [Finset.card_union_of_disjoint dis] at le
  have k := Finset.card_union_of_disjoint d
  rw [eq] at k
  have := pair_count s
  have := pair_count A
  have := pair_count B
  omega

def takeSites (s : Finset ℤ) (p : ℤ) (n : ℕ) := s.filter fun x => slot s p x < n

def weight (s : Finset ℤ) := s.card + count s

theorem site_step (s : Finset ℤ) (p : ℤ) (n : ℕ) (h : n < s.card) :
    weight (takeSites s p (n+1)) ≤ weight (takeSites s p n)+2 := by
  obtain ⟨v,m,e⟩ := cut s p h
  have a : takeSites s p (n+1) ⊆ insert v (takeSites s p n) := by
    intro x i
    obtain ⟨j,k⟩ := Finset.mem_filter.mp i
    by_cases same : x = v
    · exact Finset.mem_insert.mpr (Or.inl same)
    have o : lt p x v := by
      by_contra l
      have := strict m ((flip same).mp l)
      omega
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨j,by have := strict j o; omega⟩))
  have b : takeSites s p n ⊆ takeSites s p (n+1) :=
    Finset.monotone_filter_right _ fun _ _ k => Nat.lt_succ_of_lt k
  have := (Finset.card_le_card a).trans (Finset.card_insert_le _ _)
  have := doubles_sub _ b
  have := pair_count (takeSites s p (n+1))
  have := pair_count (takeSites s p n)
  unfold weight
  omega

def priorSites (s : Finset ℤ) (p v : ℤ) := s.filter fun x => lt p x v

def restSites (s : Finset ℤ) (p v : ℤ) := s.filter fun x => ¬ lt p x v

theorem partition_sites (s : Finset ℤ) (p v : ℤ) :
    Disjoint (priorSites s p v) (restSites s p v) ∧ priorSites s p v ∪ restSites s p v = s := by
  refine ⟨Finset.disjoint_left.mpr fun _ a b => (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2,?_⟩
  exact Finset.filter_union_filter_not_eq _ _

theorem site_bisect (s : Finset ℤ) (p : ℤ) (big : 3 ≤ weight s) :
    ∃ v ∈ s, weight s ≤ 2*weight (priorSites s p v)+1 ∧
      weight s ≤ 2*weight (restSites s p v)+2 := by
  let T := weight s/2
  have full : takeSites s p s.card = s := Finset.filter_eq_self.mpr fun _ m => slot_lt m p
  have ex : ∃ n, T ≤ weight (takeSites s p n) :=
    ⟨s.card,by rw [full]; unfold T; omega⟩
  let n := Nat.find ex
  have z : n ≤ s.card := Nat.find_min' ex (by rw [full]; unfold T; omega)
  have lo : T ≤ weight (takeSites s p n) := Nat.find_spec ex
  have pos : 0 < n := by
    by_contra! h
    have e : takeSites s p 0 = ∅ := by simp [takeSites]
    rw [show n = 0 by omega,e] at lo
    have := pair_count ∅
    rw [Finset.card_empty] at this
    unfold weight at lo
    rw [Finset.card_empty] at lo
    unfold T weight at *
    omega
  have a : ¬T ≤ weight (takeSites s p (n-1)) := Nat.find_min ex (show n-1 < n by omega)
  have b := site_step s p (n-1) (by omega)
  rw [Nat.sub_add_cancel pos] at b
  have small : n < s.card := by
    by_contra! k
    rw [show n = s.card by omega] at a b
    rw [full] at b
    unfold T at a
    omega
  obtain ⟨v,m,h⟩ := cut s p small
  have eq : takeSites s p n = priorSites s p v := by
    ext x
    rw [takeSites,priorSites,Finset.mem_filter,Finset.mem_filter,← h]
    exact and_congr_right fun j => compare_slot j m
  rw [eq] at lo b
  obtain ⟨d,e⟩ := partition_sites s p v
  have := pieces d e
  have k := Finset.card_union_of_disjoint d
  rw [e] at k
  refine ⟨v,m,?_⟩
  unfold T weight at *
  omega

end SquareFold.Units.Arc
