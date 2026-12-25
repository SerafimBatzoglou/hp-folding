module

public import CubicHP.RowRange

/-! Orient a supply row in the direction of increasing logical levels.
    The return has the opposite orientation in the binary word. -/
@[expose] public section
namespace CubicHP.Spell
open Fold
variable {g m B n a b : ℕ} {ss : List Strand} {s : Strand}
  {f : Fold (word g m ss)} {i j k : Idx (word g m ss)}

def axisAt {w : Word} (f : Fold w) (i : Idx w) := f.axis (i.val-2)

structure Spoke (f : Fold (word g m ss)) (i j : Idx (word g m ss)) : Prop where
  leaf : i ∈ leaves g m ss
  hub : j ∈ hubs g m ss
  dir : axisAt f i = -axisAt f j
  side : ∃ t, Across (axisAt f i) t ∧ f.pos i = f.pos j + t

theorem Spoke.adj (p : Spoke f i j) : Adj (f.pos j) (f.pos i) := by
  obtain ⟨t,h,e⟩ := p.side
  rw [e]
  exact adj_add h.unit _

theorem Spoke.only (p : Spoke f i j) (c : Clear f 1 (f.pos j))
    (u : k ∈ owners f i) : j = k :=
  owner_unique p.leaf (fun h => c.single _ h (adj_box p.adj))
    (mem_owners.mpr ⟨p.hub,adj_symm p.adj⟩) u

theorem spoke_of_wing (p : f.Wing a b) (u : i.val = a+2) (v : j.val = b+2)
    (leaf : i ∈ leaves g m ss) (hub : j ∈ hubs g m ss) : Spoke f i j := by
  obtain ⟨dir,t,h,eq⟩ := p
  rw [f.pt_eq u,f.pt_eq v] at eq
  have x : axisAt f i = f.axis a := by rw [axisAt,u,Nat.add_sub_cancel]
  have y : axisAt f j = f.axis b := by rw [axisAt,v,Nat.add_sub_cancel]
  exact ⟨leaf,hub,by rw [x,y,dir],t,by rwa [x],eq⟩

theorem Occurs.leaf (a : Occurs i n s b) (col : s.white = false)
    (even : span (s.gates.take b) % 2 = 0) : i ∈ leaves g m ss := by
  obtain ⟨_,_,_,_,d,_,rfl⟩ := a
  rw [d.gates,List.take_left] at even
  exact d.roster_iff.mpr ⟨col,even⟩

theorem Occurs.pose (a : Occurs j n s b) (c : f.Ready 53 (f.pos j)) :
    f.Pose (j.val-2) := by
  obtain ⟨pre,post,l,r,d,_,_⟩ := a
  have atp : At (word g m ss) (offset g m pre s) (l++r) := by
    rw [← d.gates,d.strand]
    exact located ..
  have eq := d.index
  rw [eq,Nat.add_sub_cancel]
  exact (At.skip l atp).pose (syntax_word ..) (fun i x y => c.index (by omega) (by omega))

theorem Occurs.forward (a : Occurs j n s b) (role : Roles B ss)
    (hub : j ∈ hubs g m ss) (c : Clear f (50*B+131) (f.pos j)) :
    ∃ q, FiveLane f (f.pos j + -axisAt f j) (-axisAt f j) q := by
  have p := a.pose c.ready.weaken
  have hit : f.pt (j.val-2+2) = f.pos j := by
    have := a.coord
    exact f.pt_eq (by omega)
  have face := p.stop
  rw [p.lo_mid,hit] at face
  have u := face.1.unit
  have clear : Clear f (50*B+130) (f.pos j + -axisAt f j) := c.move u
  have ctr := (face_hub role face clear.ready.clean.weaken
    (j := j) (by simp)).mp hub
  exact five_lane role ctr face clear

end CubicHP.Spell
