module

public import SquareHP.LinkSlab

/-! Attach the two prescribed guard links. The actual program
    supplies exclusivity on its entire support, including both seams. -/
@[expose] public section
namespace SquareHP.Draw.Board
open Rails.Size
variable {B : Board} (g : B.Good) {l : ℕ}

def column (x : ℤ) (l r : ℕ) : Site := (x,↑(l+r))
def across (B : Board) (l : ℕ) (S : Regions) :=
  mergeSites (mergeSites (B.ingress l) S) (B.egress l)

theorem rack (x : ℤ) (l : ℕ) : Rack (column x l) := by
  intro r _
  apply neighbor
  dsimp only [column]
  omega

include g

theorem Good.side_lanes (a : Program.Block l) :
    Bundle (column 0 l) (B.west l) (fun _ => B.linkCost l) (B.ingress l) ∧
    Bundle (B.east l) (column B.S l) (fun _ => B.linkCost l) (B.egress l) ∧
    Apart (B.ingress l) (B.egress l) := by
  have f (r) (i : r ≤ 4) : Fits l r := .inl ⟨a,i⟩
  refine ⟨⟨fun _ i => g.left_run (f _ i),?_⟩,⟨fun _ i => g.right_run (f _ i),?_⟩,?_⟩
  · exact fun r i s j _ u v => (g.same_ingress (f r i) (f s j) u v).2
  · exact fun r i s j p u v =>
      (g.same_ingress (p := reflectAt B.S p) (f r i) (f s j) u v).2
  exact fun r i s j _ => g.sides_apart (f r i) (f s j)

end SquareHP.Draw.Board

namespace SquareHP.Rails.Instance
open Draw
variable {A : Instance} {l : ℕ} {E : Finset ℕ} {S : Regions}

structure ThroughCore (l : ℕ) (E : Finset ℕ) (T : Regions) : Prop where
  read : Spelled (A.plan.timer l) E A.s.baseLink (A.plan.finish l+1)
    (Board.column 0 l) (Board.column A.board.S l) T
  room : ∀ r, r ≤ 4 → ∀ p, T r p → A.board.slab l r p

theorem MountedCore.connect (v : A.MountedCore l E S) (a : Size.Program.Block l) :
    A.ThroughCore l E (A.board.across l S) := by
  have g := A.board_good
  have mono (r : ℕ) (_ : r ≤ 4) := (A.plan.timer_mono l r).monotone
  obtain ⟨x,y,z⟩ := g.side_lanes a
  have f := v.read.paths mono
  have b : Touch (A.board.ingress l) S (A.board.west l) := by
    apply f.first_touch
    intro r i s j p m n
    have k := g.ingress_room (.inl ⟨a,i⟩) m
    exact k.2.2.2.2 (le_antisymm k.2.1 (v.room s j p n).1)
  have d : Touch S (A.board.egress l) (A.board.east l) := by
    apply f.last_touch
    intro r i s j p m n
    have k := g.egress_room (.inl ⟨a,j⟩) n
    exact k.2.2.2.2 (le_antisymm (v.room r i p m).2.1 k.1)
  have k := x.spell (c := A.plan.timer l) (E := E) A.s.baseLink
    (fun r _ => (A.link_ticks a r).1) (Board.rack _ _) (east_rack _ _)
  have t := y.spell (c := A.plan.timer l) (E := E) (A.plan.finish l)
    (fun r _ => (A.link_ticks a r).2) (east_rack _ _) (Board.rack _ _)
  rw [show A.s.baseLink+1 = A.s.guards/2 from A.plan.guard_eq.symm] at k
  refine ⟨(k.join v.read mono b).join t mono (d.prepend z),?_⟩
  intro r i p u
  apply g.slab_of (.inl ⟨a,i⟩)
  exact Or.imp (Or.imp id (v.room r i p)) id u

end SquareHP.Rails.Instance
