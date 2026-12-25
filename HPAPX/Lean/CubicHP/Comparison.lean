module

public import CubicHP.Follow

/-! Apply the packet decoder to the two physical trajectories.
    The absolute packet numbers remain independent. All three starts
    are witnessed in the same fold at the same physical level. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w l b c : ℕ} {G : Graph g} {name : Vertex → Name M w} {e : Fin g}
  {f : Fold (G.word name)} {j i k : Idx (G.word name)} {r s : Reader g}
  {p u v : Fin g × Fin M} {a d : Fin M}

structure Comparison (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (p u v : Fin g × Fin M) : Prop where
  agreeA : name (.A (G.ab u.1).1) u.2 = name (.A (G.ac p.1).1) p.2
  agreeB : name (.B (G.ab u.1).2) u.2 = name (.B (G.bc v.1).1) v.2
  agreeC : name (.C (G.bc v.1).2) v.2 = name (.C (G.ac p.1).2) p.2
  starts : ∃ j i k, G.Reference name p j ∧ Clear f 1 (f.pos j) ∧
    G.DataRef name .AB u i ∧ G.DataRef name .BC v k ∧
    Adj (f.pos i) (f.pos j) ∧ Adj (f.pos k) (f.pos j)

theorem Comparison.ab_start (h : G.Comparison name f p u v) :
    G.UsesStart name f p .AB u := by
  obtain ⟨j,i,k,ref,clear,ab,_,adj,_⟩ := h.starts
  exact ⟨j,i,ref,clear,ab,adj⟩

theorem Comparison.bc_start (h : G.Comparison name f p u v) :
    G.UsesStart name f p .BC v := by
  obtain ⟨j,i,k,ref,clear,_,bc,_,adj⟩ := h.starts
  exact ⟨j,k,ref,clear,bc,adj⟩

theorem Ride.atPacket (h : G.Ride name f j r b i) (u : (G.window name r b).atPacket a) :
    G.DataRef name r.side (r.edge,a) i := by
  have idx : b = K w*a.val := by
    have d : r.rev = false := u.1
    simpa only [window,d,Bool.false_eq_true,↓reduceIte] using u.2
  subst b
  exact h.occ

theorem comparison_of_match (ref : G.Reference name p j) (cl : Clear f 1 (f.pos j))
    (left : G.Ride name f j r b i) (right : G.Ride name f j s c k)
    (lu : (G.window name r b).atPacket a) (rv : (G.window name s c).atPacket d)
    (good : PacketMatch (G.acLeft name p.1) (G.acRight name p.1) p.2
      (G.window name r b) a (G.window name s c) d) :
    G.Comparison name f p (r.edge,a) (s.edge,d) := by
  obtain ⟨side,side',A,B,C⟩ := good
  have x := left.atPacket lu
  have y := right.atPacket rv
  change r.side = .AB at side
  change s.side = .BC at side'
  simp only [window,side,side'] at A B C
  rw [side] at x
  rw [side'] at y
  exact ⟨A,B,C,j,i,k,ref,cl,x,y,left.adj,right.adj⟩

theorem Corridor.start {d : ℕ} (walk : G.Corridor name f e l d j) : G.Station name f e l j := by
  cases walk with
  | stop node | step node => exact node

theorem Corridor.compare (pos : 0 < w) (ref : G.Reference name p j)
    (walk : G.Corridor name f p.1 (K w*p.2.val) (K w) j) :
    ∃ u v, G.Comparison name f p u v := by
  obtain ⟨r,s,b,c,i,k,left,right,ne⟩ := walk.start.readers pos
  have cl : Clear f 1 (f.pos j) := by
    obtain ⟨_,_,_,_,h,_⟩ := walk.start
    exact h.clear.weaken
  obtain ⟨a,d,lu,rv,good|good⟩ := (walk.follow pos left right ne).compares.decode pos
  · exact ⟨_,_,comparison_of_match ref cl left right lu rv good⟩
  · exact ⟨_,_,comparison_of_match ref cl right left rv lu good⟩

end CubicHP.Graph
