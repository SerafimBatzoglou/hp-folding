module

public import CubicHP.Reader

/-! Carry the ordered readers through the physical gate. The changed
    transverse positions preserve the direction of both word readings. -/
@[expose] public section
namespace CubicHP
open Spell Fold
variable {g m d b : ℕ} {ss : List Strand} {s : Strand}
  {f : Fold (word g m ss)} {i : Idx (word g m ss)} {n y : Site} {rev : Bool}

theorem Spell.Occurs.land (o : Occurs i d s b) (c : f.Ready 53 (f.pos i))
    (tri : f.Three y (-n)) (eq : port f i (!rev) = y) :
    facing f i rev = n ∧ port f i rev = back y (-n) := by
  cases rev with
  | false => exact o.arrive c tri eq
  | true => exact o.arrive_rev c tri eq

namespace Graph
variable {g M w l b c q : ℕ} {G : Graph g} {name : Vertex → Name M w} {e : Fin g}
  {f : Fold (G.word name)} {j u i k x : Idx (G.word name)}
  {t : Site} {a : Gate} {r s : Reader g}

theorem Trip.land (h : G.Trip name f r b i x q) (go : Row.Advance f j u a)
    (tr : Across (-axisAt f j) t)
    (eq : port f x (!r.rev) = acrossGate (inTip f j) (-axisAt f j) a.width + t) :
    Seat f u x r.rev t := by
  have tri := (go.lanes.far.leaf _ tr.neg).1
  obtain ⟨dir,hit⟩ := h.occ.land h.ready tri eq
  rw [back_slide,← onward,← go.move] at hit
  change f.pos x + facing f x r.rev = f.pos u + -axisAt f u + t at hit
  erw [dir,← go.direction,
    add_right_comm (f.pos u) (-axisAt f u)] at hit
  exact ⟨by erw [go.direction]; exact tr,add_right_cancel hit,dir.trans go.direction.symm⟩

theorem Station.carry (node : G.Station name f e l j) (pos : 0 < w)
    (go : Row.Advance f j u a)
    (left : G.Ride name f j r b i) (right : G.Ride name f j s c k) (ne : i ≠ k) :
    0 < b ∧ 0 < c ∧ ∃ x y q m,
      G.Ride name f u r (ahead r.rev b) x ∧ G.Ride name f u s (ahead s.rev c) y ∧ x ≠ y ∧
      G.Reads name r b q ∧ G.Reads name s c m ∧ SplitGate a q m := by
  obtain ⟨t,p⟩ := left.seat
  obtain ⟨v,h⟩ := right.seat
  obtain ⟨x,q,first⟩ := left.travel node
  obtain ⟨y,m,second⟩ := right.travel node
  obtain ⟨split,atx,aty,hx,hy,diff,ex,ey⟩ :=
    node.split pos go left.data right.data p h ne first.transit second.transit
      first.no_turn second.no_turn
  have rx := first.land go hx ex
  have ry := second.land go hy ey
  exact ⟨first.pos,second.pos,x,y,q,m,⟨first.occ,_,rx⟩,⟨second.occ,_,ry⟩,
    (rx.distinct ry).mpr diff,first.read,second.read,split⟩

end Graph
end CubicHP
