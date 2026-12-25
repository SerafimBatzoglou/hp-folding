module

public import SquareFold.ArcRepresent
public import SquareFold.ArcForbid
public import SquareFold.BlockSplit

/-! Passing from isolated Y sites to midpoints preserves the order
relative to every X site when reading from an X head. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
open Sites (Board)
variable {w : Word} {b : Board w} {U V S R T : Finset ℤ}
  {u v t a x y : ℤ}

theorem read_roll (hx : t ≤ x ∧ x < t + b.n) (hy : t ≤ y ∧ y < t + b.n) :
    roll b.n a x < roll b.n a y ↔ Arc.lt a x y := by
  unfold roll Arc.lt
  split_ifs <;> omega

theorem near_rep (g : Arc.Gap T S u) (i : y ∈ reps V S) :
    ∃ z ∈ S, (z = y-1 ∨ z = y+1) ∧
      ∀ x ∈ T, (x < y ↔ x < z) ∧ x ≠ y := by
  rcases (Finset.mem_filter.mp i).2 with m|m
  · refine ⟨_,m,.inl rfl,fun r j => ?_⟩
    have := g.space _ m _ j
    omega
  refine ⟨_,m,.inr rfl,fun r j => ?_⟩
  have := g.space _ m _ j
  omega

theorem Frame.rep_read (p : Frame b U V t) (g : Arc.Gap T S u) (even : EvenSpace T)
    (aH : a ∈ heads T) (k : x ∈ T) (hx : t ≤ x ∧ x < t + b.n) (i : y ∈ reps V S) :
    roll b.n a x < roll b.n a y ↔ ¬ Arc.lt (u+1) (rep T x) a := by
  obtain ⟨z,m,_,f⟩ := near_rep g i
  rw [read_roll hx (p.tokens _ (reps_sub i)),← g.read even aH m k]
  have := f _ k
  have := f _ (head_mem aH)
  have := g.space _ m _ k
  have := g.space _ m _ (head_mem aH)
  unfold Arc.lt
  omega

theorem Frame.cluster (p : Frame b U V t) (g : Arc.Gap T S u) (even : EvenSpace T)
    (sub : U ⊆ T) (aH : a ∈ heads T) (ne : (turn b (reps V S) a).Nonempty) :
    ∃ e, Cluster (turn b U a) (turn b V a) (turn b (reps V S) a) e := by
  let P := turn b (reps V S) a
  refine ⟨P.min' ne,Finset.image_mono _ reps_sub,P.min'_mem ne,
    fun x i => Finset.min'_le _ _ i,?_⟩
  intro y i x j
  obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨s,l,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨q,m,e⟩ := Finset.mem_image.mp (P.min'_mem ne)
  rw [← e, p.rep_read g even aH (sub l) (p.sites _ l) h,
    p.rep_read g even aH (sub l) (p.sites _ l) m]

theorem Frame.bin_order (p : Frame b U V t) (g : Arc.Gap T S u) (h : Arc.Gap T R v)
    (ne : u ≠ v) (hv : t ≤ v ∧ v < t + b.n) :
    Before (turn b (reps V S) u) (turn b (reps V R) u) := by
  intro x i y j
  obtain ⟨r,m,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨s,k,rfl⟩ := Finset.mem_image.mp j
  apply lt_trans (b := roll b.n u v)
  · rw [read_roll (p.tokens _ (reps_sub m)) hv]
    obtain ⟨z,l,_,f⟩ := near_rep g m
    have dz : z ∉ heads T := fun a => (g.space _ l _ (head_mem a)).1 rfl
    have o := Arc.next_order g.head h.head (g.owner _ l) dz ne
    have := f _ (head_mem g.head)
    have := f _ (head_mem h.head)
    unfold Arc.between at o
    unfold Arc.lt
    omega
  rw [read_roll hv (p.tokens _ (reps_sub k))]
  obtain ⟨z,l,_,f⟩ := near_rep h k
  have dz : z ∉ heads T := fun a => (h.space _ l _ (head_mem a)).1 rfl
  have o := Arc.next_order h.head g.head (h.owner _ l) dz ne.symm
  have := f _ (head_mem g.head)
  have := f _ (head_mem h.head)
  unfold Arc.between at o
  unfold Arc.lt
  omega

end SquareFold.Swing.Arcs
