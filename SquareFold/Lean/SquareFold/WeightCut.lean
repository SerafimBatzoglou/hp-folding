module

public import SquareFold.BlockTrial

/-! Cut the cyclic list of X units by total weight. Singles weigh
two and doubles three. A prefix meeting the lower target overshoots
it by at most two. -/
@[expose] public section
namespace SquareFold.Units.Arc

def prefixAt (s : Finset ℤ) (u : ℤ) (n : ℕ) :=
  (heads s).filter fun x => slot (heads s) (u+1) x < n

def wt (s : Finset ℤ) (u : ℤ) (n : ℕ) :=
  (prefixAt s u n).card + (keep s (prefixAt s u n)).card

variable {s : Finset ℤ} {u x v : ℤ} {n : ℕ}

theorem slot_lt (a : x ∈ s) (u : ℤ) : slot s u x < s.card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨x,a,?_⟩
  rw [Finset.mem_filter]
  simp [lt]

theorem compare_slot (a : x ∈ s) (b : v ∈ s) :
    slot s u x < slot s u v ↔ lt u x v := by
  refine ⟨fun h => ?_,strict a⟩
  have n : x ≠ v := fun eq => by rw [eq] at h; omega
  by_contra k
  exact h.not_ge (strict b ((flip n).mp k)).le

theorem wt_full (h : (heads s).card ≤ n) (u : ℤ) : wt s u n = count s+s.card := by
  have e : prefixAt s u n = heads s := Finset.filter_eq_self.mpr fun _ m =>
    (slot_lt m _).trans_le h
  have f : keep s (heads s) = s := Finset.filter_eq_self.mpr fun _ m => rep_mem m
  rw [wt,e,f,card_heads]

theorem wt_step (s : Finset ℤ) (u : ℤ) (n : ℕ) :
    wt s u (n+1) ≤ wt s u n+3 := by
  by_cases h : (heads s).card ≤ n
  · rw [wt_full h,wt_full (h.trans (Nat.le_succ _))]
    omega
  obtain ⟨v,m,e⟩ := cut (heads s) (u+1) (lt_of_not_ge h)
  have a : prefixAt s u (n+1) ⊆ insert v (prefixAt s u n) := by
    intro x i
    obtain ⟨p,t⟩ := Finset.mem_filter.mp i
    by_cases k : x = v
    · exact Finset.mem_insert.mpr (Or.inl k)
    have r : lt (u+1) x v := by
      by_contra r
      have := strict m ((flip k).mp r)
      omega
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨p,e ▸ strict p r⟩))
  have b : keep s (prefixAt s u (n+1)) ⊆
      (s.filter fun z => rep s z = v) ∪ keep s (prefixAt s u n) := by
    intro x i
    obtain ⟨p,t⟩ := Finset.mem_filter.mp i
    rcases Finset.mem_insert.mp (a t) with l|l
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p,l⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨p,l⟩)
  have := (Finset.card_le_card a).trans (Finset.card_insert_le _ _)
  have z := (Finset.card_le_card b).trans (Finset.card_union_le _ _)
  rw [mass_fiber m] at z
  have le : mass s v ≤ 2 := by unfold mass; split <;> omega
  unfold wt
  omega

theorem weighted_cut (s : Finset ℤ) (u : ℤ) (big : 4 ≤ count s + s.card) :
    ∃ v ∈ heads s,
      count s+s.card ≤ 2*(count (late s u v)+(late s u v).card)+3 ∧
      count s+s.card ≤ 2*(count (early s u v)+(early s u v).card)+3 := by
  let T := (count s+s.card-1)/2
  have ex : ∃ n, T ≤ wt s u n := ⟨_,by rw [wt_full (le_refl (heads s).card)]; unfold T; omega⟩
  let n := Nat.find ex
  have lo : T ≤ wt s u n := Nat.find_spec ex
  have z : wt s u 0 = 0 := by simp [wt,prefixAt,keep]
  have hi : wt s u n ≤ T+2 := by
    have a : 0 < n := by by_contra! h; rw [show n = 0 by omega,z] at lo; unfold T at lo; omega
    have b : ¬T ≤ wt s u (n-1) := Nat.find_min ex (show n-1 < n by omega)
    have t := wt_step s u (n-1)
    rw [Nat.sub_add_cancel a] at t
    omega
  have small : n < (heads s).card := by
    by_contra! e
    rw [wt_full e] at hi
    unfold T at hi
    omega
  obtain ⟨v,m,k⟩ := cut (heads s) (u+1) small
  have eq : prefixAt s u n = (heads s).filter (fun x => lt (u+1) x v) := by
    ext x
    rw [prefixAt,Finset.mem_filter,Finset.mem_filter,← k]
    exact and_congr_right fun a => compare_slot a m
  have val : wt s u n = count (late s u v)+(late s u v).card := by
    rw [wt,eq,late_units]
    rfl
  rw [val] at lo hi
  refine ⟨v,m,?_⟩
  have := both_sites s u v
  have := early_units s u v
  have := late_units s u v
  unfold T at lo hi
  omega

end SquareFold.Units.Arc
