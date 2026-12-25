module

public import CubicHP.Transfer

/-! Consecutive supply rows have common orientation, exact physical
    advance and the prescribed gate action, also at the two turns. -/
@[expose] public section
namespace CubicHP
open Spell Fold
namespace Row

variable {g m B n : ℕ} {ss : List Strand} {ds : List ℕ} {gs : List Gate}
  {z y : Row B gs ds} {f : Fold (word g m ss)}
  {i j k l u v : Idx (word g m ss)} {a : Gate}

structure Advance (f : Fold (word g m ss)) (j u : Idx (word g m ss)) (a : Gate) : Prop where
  lanes : FiveLane f (inTip f j) (-axisAt f j) a.width
  direction : -axisAt f u = -axisAt f j
  move : inTip f u = onward (inTip f j) (-axisAt f j) a.width
  action : (a.hit = false ∧ Quiet f (inTip f j) (-axisAt f j) a.width) ∨
    (a = trigger ∧ ∃ b d, Exchange f (inTip f j) (-axisAt f j) b d)

theorem Step.interior (s : z.Step y a) (p : z.Frame f n i j k) (r : y.Frame f n l u v)
    (plain : a.width = 0 ∨ a.width = 2) (no : a.hit = false) (adj : z.back = y.back+1) :
    Advance f j u a := by
  have idx := s.read
  rw [adj,Nat.add_sub_cancel,no] at idx
  have go : Transit f (inTip f j) a.width (outTip f u) :=
    (r.returnAt.transit p.returnAt adj idx p.clear.ready.weaken).reverse
  obtain ⟨q,c⟩ := p.next
  have act : Quiet f (inTip f j) (-axisAt f j) q := by
    rcases c.pattern with ⟨rfl,h⟩|⟨rfl,h|⟨_,_,e⟩⟩
    · exact h
    · exact h
    · have := (go.unique e.left).1
      omega
  obtain ⟨eq,land⟩ := go.unique act.1
  subst q
  obtain ⟨dir,next⟩ := r.returnAt.arrive_rev r.clear.ready.weaken c.far.face land
  exact ⟨c,dir,next,.inl ⟨no,act⟩⟩

theorem Step.boundary (s : z.Step y trigger) (p : z.Frame f n i j k) (r : y.Frame f n l u v)
    (adj : y.first = z.third+1) (two : ds[z.third]? = some 2) :
    Advance f j u trigger := by
  have lo := s.positive
  obtain ⟨a,occ⟩ := occurs_at g m p.returnAt.lookup.1 (i := z.back-1)
    (Nat.sub_le _ _ |>.trans p.returnAt.lookup.2)
  have turn : Transit f (inTip f j) 1 (outTip f a) :=
    (occ.transit p.returnAt (by omega) s.read p.clear.ready.weaken).reverse
  obtain ⟨q,c⟩ := p.next
  have hit : q = 2 ∧ ∃ b d, Exchange f (inTip f j) (-axisAt f j) b d := by
    rcases c.pattern with ⟨rfl,h⟩|⟨rfl,h|e⟩
    · have := (turn.unique h.1).1; omega
    · have := (turn.unique h.1).1; omega
    · exact ⟨rfl,e⟩
  obtain ⟨rfl,e⟩ := hit
  have here : f.Ready 53 (f.pos l) := r.clear.ready.near (adj_box r.firstSide.adj)
  have go := p.thirdAt.transit r.firstAt adj two here
  obtain ⟨t,tr,eq⟩ := p.thirdSide.tip
  rw [eq] at go
  have center : Clear f 51 (inTip f j) := p.clear.move c.start.face.1.unit
  have near : f.Ready 50 (inTip f j + t) := center.ready.move tr.unit
  have atL := (c.start.leaf t tr).1
  have w := c.width.shift (syntax_word ..) center.ready.clean.weaken tr
  obtain ⟨_,endpt,arrival⟩ := ((go.law atL near (.inr w)).2.2.1 rfl).1
  obtain ⟨dir,tip⟩ := r.firstAt.arrive here arrival rfl
  rw [endpt,← onward,onward_slide] at tip
  obtain ⟨_,d⟩ := r.next
  obtain ⟨aligned,move⟩ := c.next.center_of_spoke r.firstSide d.start.center tr dir tip
  exact ⟨c,aligned,move,.inr ⟨rfl,e⟩⟩

theorem Step.advance (s : z.Step y a) (p : z.Frame f n i j k) (r : y.Frame f n l u v)
    (plain : a.width = 0 ∨ a.width = 2) : Advance f j u a := by
  rcases s.change with ⟨no,adj⟩|⟨rfl,adj,two⟩
  · exact s.interior p r plain no adj
  · exact s.boundary p r adj two

end Row
end CubicHP
