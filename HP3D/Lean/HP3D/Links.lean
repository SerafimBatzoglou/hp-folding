module

public import HP3D.Geometric

/-! Count only edges paid for by a construction. The occupied H set
may contain additional sites and the lattice may have additional
edges, including edges across nonconsecutive pieces. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Finset

def links (s t : Finset Site) := ∑ x ∈ s, (star x ∩ t).card

theorem links_sum (s t : Finset Site) :
    links s t = ∑ x ∈ s, ∑ y ∈ t, if Adj x y then 1 else 0 := by
  refine sum_congr rfl fun x _ => ?_
  have eq : star x ∩ t = t.filter (Adj x) := by ext; simp [and_comm]
  rw [eq,card_filter]

theorem links_comm (s t : Finset Site) : links s t = links t s := by
  rw [links_sum,sum_comm,links_sum t]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact if_congr ⟨adj_symm,adj_symm⟩ rfl rfl

theorem links_mono {s t u v : Finset Site} (a : s ⊆ u) (b : t ⊆ v) : links s t ≤ links u v :=
  le_trans (sum_le_sum (fun _ _ => card_le_card (inter_subset_inter (Subset.refl _) b)))
    (sum_le_sum_of_subset_of_nonneg a (by intros; omega))

theorem volume_mono {s t : Finset Site} (a : s ⊆ t) : volume s ≤ volume t :=
  links_mono a a

theorem links_union {s t : Finset Site} (h : Disjoint s t) (u : Finset Site) :
    links (s ∪ t) u = links s u + links t u := sum_union h

theorem volume_union {s t : Finset Site} (h : Disjoint s t) :
    volume (s ∪ t) = volume s + volume t + 2*links s t := by
  change links (s ∪ t) (s ∪ t) = links s s + links t t + _
  rw [links_union h,links_comm s (s ∪ t),links_comm t (s ∪ t),
    links_union h,links_union h,links_comm t s]
  omega

def shift (d : Site) (s : Finset Site) := s.image (d+·)

theorem links_shift (d : Site) (s t : Finset Site) :
    links (shift d s) (shift d t) = links s t := by
  simp only [links_sum,shift,sum_image (add_right_injective d).injOn,Adj,add_sub_add_left_eq_sub]

theorem volume_shift (d : Site) (s : Finset Site) : volume (shift d s) = volume s :=
  links_shift d s s

def paid : List (Finset Site) → ℕ
  | [] => 0
  | [s] => volume s
  | s :: t :: rest => volume s + 2*links s t + paid (t :: rest)

def sites (ss : List (Finset Site)) := ss.foldr (· ∪ ·) ∅

@[simp] theorem mem_sites {ss : List (Finset Site)} {x : Site} :
    x ∈ sites ss ↔ ∃ s ∈ ss, x ∈ s := by
  induction ss <;> simp_all [sites]

theorem paid_le (ss : List (Finset Site)) (h : ss.Pairwise Disjoint) : paid ss ≤ volume (sites ss) := by
  induction ss with
  | nil => simp [paid,volume,sites]
  | cons s ss ih =>
    obtain ⟨d,r⟩ := List.pairwise_cons.mp h
    have e : Disjoint s (sites ss) := by
      apply disjoint_left.mpr
      intro x a b
      obtain ⟨t,ht,u⟩ := mem_sites.mp b
      exact disjoint_left.mp (d _ ht) a u
    change _ ≤ volume (s ∪ sites ss)
    rw [volume_union e]
    specialize ih r
    cases ss with
    | nil => rw [paid]; omega
    | cons t rest =>
      have b : t ⊆ sites (t::rest) := fun _ a => mem_sites.mpr ⟨t,List.mem_cons_self ..,a⟩
      have := links_mono (Subset.refl s) b
      rw [paid]
      omega

theorem paid_credit {ss : List (Finset Site)} {s : Finset Site} (d : ss.Pairwise Disjoint)
    (h : sites ss ⊆ s) (a : Gaps) :
    117520*(paid ss : ℤ) + 322820*(positives a : ℤ) + 130140*(groups a : ℤ) +
      133920*(longs a : ℤ) - 1116440*(a.length : ℤ) ≤ credit a s := by
  have := (paid_le ss d).trans (volume_mono h)
  unfold credit
  omega

end HP3D.Lower
