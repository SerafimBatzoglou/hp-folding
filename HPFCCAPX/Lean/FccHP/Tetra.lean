module

public import FccHP.Link

/-! The four common neighbors of an FCC edge form two disjoint edges.
This is a graph statement without any hypotheses on colors or on a fold. -/
@[expose] public section
namespace FccHP

variable {x y a b z t : Site}

theorem Adj.ne (h : Adj x y) : x ≠ y := by
  rintro rfl
  exact adj_irrefl _ h

@[simp] theorem mem_common : a ∈ common x y ↔ Adj x a ∧ Adj y a := by
  simp only [common, Finset.mem_filter, mem_star]

@[simp] theorem mem_shared :
    t ∈ shared x y a ↔ Adj x t ∧ Touch y t ∧ Touch a t := by
  simp only [shared, Finset.mem_filter, mem_star]

structure Tet (x y a b : Site) : Prop where
  xy : Adj x y
  xa : Adj x a
  xb : Adj x b
  ya : Adj y a
  yb : Adj y b
  ab : Adj a b

theorem Tet.swap (q : Tet x y a b) : Tet y x a b :=
  ⟨adj_symm q.xy,q.ya,q.yb,q.xa,q.xb,q.ab⟩

theorem Tet.flip (q : Tet x y a b) : Tet x y b a :=
  ⟨q.xy,q.xb,q.xa,q.yb,q.ya,adj_symm q.ab⟩

theorem Tet.pivot (q : Tet x y a b) : Tet x a y b :=
  ⟨q.xa,q.xy,q.xb,adj_symm q.ya,q.ab,q.yb⟩

theorem Tet.exchange (q : Tet x y a b) : Tet a b x y :=
  ⟨q.ab,adj_symm q.xa,adj_symm q.ya,adj_symm q.xb,adj_symm q.yb,q.xy⟩

theorem Tet.left (q : Tet x y a b) : a ∈ common x y := mem_common.mpr ⟨q.xa,q.ya⟩

theorem Tet.right (q : Tet x y a b) : b ∈ common x y := q.flip.left

set_option maxHeartbeats 2000000 in
theorem complete_triangle (h : Adj x y) (i : Adj x a) (j : Adj y a) :
    ∃ b, Tet x y a b := by
  have finite : ∀ u ∈ dirs, ∀ v ∈ dirs, Adj u v →
      ∃ t ∈ dirs, Adj u t ∧ Adj v t := by decide +kernel
  obtain ⟨t,ht,hy,ha⟩ := finite _ h _ i ((adj_sub x y a).mpr j)
  refine ⟨x+t,h,i,adj_add ht x,j,?_,?_⟩
  · rw [← adj_sub x y (x+t),add_sub_cancel_left]
    exact hy
  · rw [← adj_sub x a (x+t),add_sub_cancel_left]
    exact ha

theorem Tet.shared_eq (q : Tet x y a b) : shared x y a = {y,a,b} := by
  have le := (shared_bound q.xy q.xa (Adj.ne q.ya)).1
  have incl : ({y,a,b} : Finset Site) ⊆ shared x y a := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_shared.mpr ⟨q.xy,Or.inl rfl,Or.inr (adj_symm q.ya)⟩
    · exact mem_shared.mpr ⟨q.xa,Or.inr q.ya,Or.inl rfl⟩
    · exact mem_shared.mpr ⟨q.xb,Or.inr q.yb,Or.inr q.ab⟩
  symm
  apply Finset.eq_of_subset_of_card_le incl
  simpa [Adj.ne q.ya,Adj.ne q.yb,Adj.ne q.ab] using le

theorem Tet.unique (q : Tet x y a b) (l : t ∈ common x y) (r : Adj a t) : t = b := by
  obtain ⟨i,j⟩ := mem_common.mp l
  have h := mem_shared.mpr (show Adj x t ∧ Touch y t ∧ Touch a t from
    ⟨i,Or.inr j,Or.inr r⟩)
  rw [q.shared_eq] at h
  simpa [Ne.symm (Adj.ne j),Ne.symm (Adj.ne r)] using h

theorem Tet.separate (q : Tet x y a b) (l : z ∈ common x y)
    (na : z ≠ a) (nb : z ≠ b) : ¬ Touch a z ∧ ¬ Touch b z :=
  ⟨fun e => e.elim na (fun h => nb (q.unique l h)),
   fun e => e.elim nb (fun h => na (q.flip.unique l h))⟩

structure Other (x y a b z t : Site) : Prop where
  first : Tet x y a b
  second : Tet x y z t
  za : z ≠ a
  zb : z ≠ b
  ta : t ≠ a
  tb : t ≠ b

theorem Tet.other (q : Tet x y a b) : ∃ z t, Other x y a b z t := by
  obtain ⟨z,h,na,nb⟩ : ∃ z ∈ common x y, z ≠ a ∧ z ≠ b := by
    by_contra! none
    have sub : common x y ⊆ ({a,b} : Finset Site) := by
      intro u hu
      by_cases e : u = a
      · simp [e]
      · simp [none u hu e]
    have le := (Finset.card_le_card sub).trans Finset.card_le_two
    rw [four_common q.xy] at le
    omega
  obtain ⟨u,d⟩ := complete_triangle q.xy (mem_common.mp h).1 (mem_common.mp h).2
  obtain ⟨l,r⟩ := q.separate h na nb
  exact ⟨z,u,q,d,na,nb,fun e => l (Or.inr (e ▸ adj_symm d.ab)),
    fun e => r (Or.inr (e ▸ adj_symm d.ab))⟩

theorem Other.cases {u : Site} (o : Other x y a b z t) (h : u ∈ common x y) :
    u = a ∨ u = b ∨ u = z ∨ u = t := by
  have sub : ({z,t,a,b} : Finset Site) ⊆ common x y := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨o.second.left,o.second.right,o.first.left,o.first.right⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [four_common o.first.xy]
    simp [o.za,o.zb,o.ta,o.tb,Adj.ne o.first.ab,Adj.ne o.second.ab])
  rw [← eq] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  exact h.elim (fun e => .inr (.inr (.inl e)))
    (fun s => s.elim (fun e => .inr (.inr (.inr e)))
      (fun d => d.elim Or.inl (fun e => .inr (.inl e))))

end FccHP
