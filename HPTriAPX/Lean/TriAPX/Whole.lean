module
public import TriAPX.Select

/-! A private-port set contains whole alternating blocks. Count their
starts directly in word coordinates. -/
@[expose] public section
namespace TriAPX.Fold
open Finset
variable {w : Word} {f : Fold w} {C : Finset Site} {i j : Idx w}

def Whole (f : Fold w) (C : Finset Site) : Prop :=
  ∀ i ∈ hs w, ∀ j ∈ hs w, i.val+2 = j.val → (f.pos i ∈ C ↔ f.pos j ∈ C)

theorem gap_eq (cap : Isolated w) (hi : i ∈ hs w) (hj : j ∈ hs w)
    (e : i.val+2 = j.val) : nextIdx i = prev j := by
  have := cap.prev_eq hj
  have := cap.next_eq hi
  exact Fin.ext (by omega)

theorem whole_clean (cap : Isolated w) (c : Clean f.ports f.black C) : f.Whole C := by
  intro i hi j hj eq
  have p : f.pos (nextIdx i) ∈ f.ports (f.pos i) := by simp [f.ports_eq hi]
  have q : f.pos (nextIdx i) ∈ f.ports (f.pos j) := by
    simp [f.ports_eq hj,gap_eq cap hi hj eq]
  constructor
  · intro h
    exact c.privatePorts _ (f.pos_black.mpr hj) _ q (mem_biUnion.mpr ⟨_,h,p⟩)
  intro h
  exact c.privatePorts _ (f.pos_black.mpr hi) _ p (mem_biUnion.mpr ⟨_,h,q⟩)

def members (f : Fold w) (C : Finset Site) :=
  (hs w).filter fun i => f.pos i ∈ C

def heads (f : Fold w) (C : Finset Site) :=
  (starts w).filter fun i => f.pos i ∈ C

theorem count_members (s : C ⊆ f.black) : (f.members C).card = C.card := by
  have h : (f.members C).image f.pos = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (s hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  exact (card_image_of_injective _ f.avoid).symm.trans (congrArg Finset.card h)

theorem Whole.ports (u : f.Whole C) (cap : Isolated w) (s : C ⊆ f.black) :
    C.biUnion f.ports = f.rightPorts (f.members C) ∪ f.leftPorts (f.heads C) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (s ha)
    rw [f.ports_eq hj, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl
    · by_cases k : j ∈ starts w
      · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨k,ha⟩,rfl⟩)
      have a : ¬∀ i ∈ hs w, i.val+2 ≠ j.val :=
        fun b => k (mem_filter.mpr ⟨hj,b⟩)
      obtain ⟨i,r⟩ := not_forall.mp a
      obtain ⟨hi,r⟩ := not_imp.mp r
      have eq : i.val+2 = j.val := not_not.mp r
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(u i hi j hj eq).mpr ha⟩,
        congrArg f.pos (gap_eq cap hi hj eq)⟩)
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩)
  intro h
  rcases mem_union.mp h with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hh,hc⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨_,hc,by simp [f.ports_eq hh]⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hh,hc⟩ := mem_filter.mp hi
  have := (mem_filter.mp hh).1
  exact mem_biUnion.mpr ⟨_,hc,by simp [f.ports_eq this]⟩

theorem Whole.count (u : f.Whole C) (cap : Isolated w) (s : C ⊆ f.black) :
    (C.biUnion f.ports).card = C.card + (f.heads C).card := by
  have a : f.members C ⊆ hs w := filter_subset ..
  have b : f.heads C ⊆ starts w := filter_subset ..
  have bs : starts w ⊆ hs w := filter_subset ..
  have d : Disjoint (f.rightPorts (f.members C)) (f.leftPorts (f.heads C)) :=
    (f.start_disjoint cap).mono (image_mono (fun i => f.pos (nextIdx i)) a) (image_mono (fun i => f.pos (prev i)) b)
  rw [u.ports cap s, card_union_of_disjoint d, f.card_right cap a,
    f.card_left cap (b.trans bs),count_members s]

theorem six_heads (cap : Isolated w) (c : Clean f.ports f.black C) :
    (f.heads C).card = 6 := by
  have h := (c.counts (f.external cap)).2.1
  rw [(whole_clean cap c).count cap c.sub] at h
  exact Nat.add_left_cancel h

theorem all_heads (f : Fold w) : f.heads f.black = starts w := by
  ext i
  rw [heads,mem_filter,pos_black]
  exact ⟨And.left,fun h => ⟨h,(mem_filter.mp h).1⟩⟩

theorem ports_count (f : Fold w) (cap : Isolated w) :
    (f.black.biUnion f.ports).card = (hs w).card + (starts w).card := by
  have u : f.Whole f.black := fun _ hi _ hj _ =>
    iff_of_true (f.pos_black.mpr hi) (f.pos_black.mpr hj)
  rw [u.count cap (Subset.refl _), f.all_heads, f.card_black]

theorem loss_eq_deficit (f : Fold w) (cap : Isolated w) :
    loss f.ports f.black = deficit f := by
  have h := (f.external cap).loss_eq
  rw [f.ordered_isolated cap,f.ports_count cap,f.card_black] at h
  have := deficit_eq f cap
  omega

end TriAPX.Fold
