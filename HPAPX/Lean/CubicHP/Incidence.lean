module

public import CubicHP.Roster

/-! The incidence budget. Middle adjacency suffices even at defective
    triples. In a clean slab the incident pairs are transverse translates. -/
@[expose] public section
namespace CubicHP.Spell

variable {g m : ℕ} {ss : List Strand} {i j : Idx (word g m ss)}
  {f : Fold (word g m ss)}

def owners (f : Fold (word g m ss)) (i : Idx (word g m ss)) :=
  (hubs g m ss).filter fun j => Adj (f.pos i) (f.pos j)

def neighbors (f : Fold (word g m ss)) (j : Idx (word g m ss)) :=
  (leaves g m ss).filter fun i => Adj (f.pos i) (f.pos j)

def missed (f : Fold (word g m ss)) :=
  (leaves g m ss).filter fun i => (owners f i).card = 0

def overlap (f : Fold (word g m ss)) :=
  (leaves g m ss).filter fun i => 1 < (owners f i).card

theorem mem_owners : j ∈ owners f i ↔ j ∈ hubs g m ss ∧ Adj (f.pos i) (f.pos j) :=
  Finset.mem_filter

theorem four_neighbors (f : Fold (word g m ss)) (a : j ∈ hubs g m ss) :
    (neighbors f j).card ≤ 4 := by
  have s := syntax_word g m ss
  have hj := middle_of_roster a
  refine (Finset.card_le_card ?_).trans (f.degree_le s.capped hj.1)
  intro u hu
  obtain ⟨m,adj⟩ := Finset.mem_filter.mp hu
  have hi := middle_of_roster m
  exact f.mem_mates.mpr ⟨hi.1,fun h => (s.next_terminal hj h).not_middle hi,adj_symm adj⟩

private theorem filtered_size {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem incidence (f : Fold (word g m ss)) :
    ∑ i ∈ leaves g m ss, (owners f i).card ≤ 4*(hubs g m ss).card := by
  have eq : ∑ i ∈ leaves g m ss, (owners f i).card =
      ∑ j ∈ hubs g m ss, (neighbors f j).card := by
    simp only [owners,neighbors,filtered_size]
    exact Finset.sum_comm
  rw [eq]
  have le := Finset.sum_le_sum fun j hj => four_neighbors (j := j) f hj
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm _ 4] using le

theorem overlap_bound (f : Fold (word g m ss))
    (count : (leaves g m ss).card = 4*(hubs g m ss).card) :
    (overlap f).card ≤ (missed f).card := by
  have p : (leaves g m ss).card + (overlap f).card ≤
      (∑ i ∈ leaves g m ss, (owners f i).card) + (missed f).card := by
    have one : (leaves g m ss).card = ∑ _ ∈ leaves g m ss, (1 : ℕ) := by simp
    rw [one,overlap,missed,filtered_size,filtered_size,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> omega
  have h := incidence f
  omega

theorem owner_unique (a : i ∈ leaves g m ss) (out : i ∉ overlap f)
    {u v} (x : u ∈ owners f i) (y : v ∈ owners f i) : u = v := by
  have le : (owners f i).card ≤ 1 :=
    Nat.le_of_not_gt fun h => out (Finset.mem_filter.mpr ⟨a,h⟩)
  exact Finset.card_le_one.mp le _ x _ y

end CubicHP.Spell

theorem CubicHP.Graph.overlap_bound {g M w : ℕ} (G : Graph g)
    (name : Vertex → Name M w) (pos : 0 < w) (f : Fold (G.word name)) :
    (Spell.overlap f).card ≤ (Spell.missed f).card := by
  obtain ⟨a,b⟩ := G.roster_counts name pos
  exact Spell.overlap_bound f (a.trans (congrArg (4*·) b.symm))
